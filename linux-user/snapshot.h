#ifndef BINRADAR_SNAPSHOT_H
#define BINRADAR_SNAPSHOT_H

#include "qemu/osdep.h"
#include "qemu.h"

#include <stdlib.h>
#include <stdio.h>
#include <string.h>
#include <stdint.h>
#include <stdbool.h>
#include <stdarg.h>

#include "../tcg/symbolic/symbolic-struct.h"

bool snapshot_mem_trace_enabled(void);
bool snapshot_shadow_copy_observation_enabled(void);
void trace_mem(const char* fmt, ...);
void log_msg(const char *fmt, ...);

extern bool restoring_to_snapshot;
extern target_ulong binradar_entrypoint;
extern bool binradar_entrypoint_reached;
extern unsigned char afl_fork_child;

#define SNAPSHOT_PAGE_SIZE 4096
#define SNAPSHOT_PAGE_MASK ~(SNAPSHOT_PAGE_SIZE - 1)

#define MAX_POINTER_ACCESS 4096
#define MAX_PRIMITIVE_ACCESS 4096

typedef struct {
    target_ulong addr;
    int perms;
    void *data;
} SnapshotPageInfo;

typedef struct {
    target_ulong access_cache[4];
    int access_cache_idx;
    GHashTable *dirty_pages;
} SnapshotTLS;

typedef struct {
    target_ulong start;
    target_ulong len;
} SnapshotMapping;

typedef struct {
    GHashTable *pages;
    target_ulong start_brk;
    target_ulong start_mmap;
    
    GList *new_mappings;
    
    CPUArchState *cpu_state;
    
    bool is_snapshot_taken;
} SnapshotState;

typedef struct {
    bool         is_heap;
    bool         is_stack; // else: global
    // For stack: base is the top of the stack frame
    // For heap/global: base is the lowest address
    target_ulong base;
    target_ulong size;
    target_ulong pc;
} SnapshotMemRegion;

typedef struct {
    bool         valid;
    target_ulong size;
    target_ulong pc;
} PendingAlloc;

typedef struct {
    bool symbolic_addr;
    bool symbolic_value;
    /* Set by the caller when it copied `size` physical bytes into target[]. */
    bool observed_valid;
    /* True only on the successful TCG scalar-load path, not helper copies. */
    bool successful_load;
    uintptr_t addr;
    uintptr_t pc;
    uint8_t target[8];
    uint8_t *ptr;
    uintptr_t size;
} SnapshotMemAccess;

/* How the finalized machine-width load root extends the retained memory
 * bytes.  The concrete read-event token below carries this so the parent can
 * lower a synthesized value back to memory width without guessing signedness
 * from an optimized expression shape. */
typedef enum SnapshotRootExtension {
    SNAPSHOT_ROOT_IDENTITY = 0,
    SNAPSHOT_ROOT_ZEXT = 1,
    SNAPSHOT_ROOT_SEXT = 2,
} SnapshotRootExtension;

/* Event token for one retained read record.  It names the record by
 * epoch/lane/slot/access id, never by raw address: the address is application
 * data.  Finalizing a token requires all four fields to still name the same
 * record, so replacement, LRU slot reuse, lane replacement, or an epoch change
 * invalidates the token.  valid == 0 means the read was not retained. */
typedef struct SnapshotReadToken {
    uint64_t run_epoch;
    uint64_t access_id;
    uint32_t slot;
    uint8_t lane;
    uint8_t valid;
    uint16_t reserved;
} SnapshotReadToken;

typedef enum SnapshotReadLane {
    SNAPSHOT_READ_LANE_PRIMITIVE = 0,
    SNAPSHOT_READ_LANE_POINTER = 1,
} SnapshotReadLane;

typedef struct {
    uintptr_t base;
    uint64_t offset;
} PointerDecomposition;

typedef struct {
    int shared_index;
    uintptr_t key;
    void *data;
    GList *node;
} OrderedMapEntry;

// Ordered map
// Key: uintptr_t
typedef struct {
    GHashTable *table;
    GQueue *queue;
    int max_size;
} OrderedMap;

typedef struct {
    uint64_t from;
    uint64_t to;
} CoverageEdge;

typedef struct ArgumentInfo {
    uint8_t reg;
    const char *reg_name;
    target_ulong value;
    Expr *expr;
} ArgumentInfo;

void add_exclude_regions(uintptr_t load_bias);
void parse_e9_exclude_ranges(uintptr_t load_bias);
bool is_in_e9_exclude_region(target_ulong pc);
/* Exact artifact-bound identity. Memcheck additionally requires an original
 * main-image instruction; range membership alone never authorizes a check. */
bool e9_original_instruction_pc(target_ulong pc, target_ulong *original);
void parse_e9_relocated_calls(uintptr_t load_bias);
void check_all_env_var(void);

void snapshot_init_binradar_patch_shm(uintptr_t key);
const char *snapshot_mem_region_str(SnapshotMemRegion *mr);

guint coverage_edge_hash(gconstpointer key);
gboolean coverage_edge_equal(gconstpointer a, gconstpointer b);
CoverageEdge* coverage_edge_copy(const CoverageEdge* edge);

bool is_valid_address(target_ulong addr, bool for_snapshot);

OrderedMap *ordered_map_init(int max_size);
OrderedMapEntry *ordered_map_insert(OrderedMap *map, uintptr_t key, void *data);
OrderedMapEntry* ordered_map_lookup(OrderedMap *map, uintptr_t key);

bool snapshot_is_binradar(void);

/* Non-BINRADAR only: called after publishing the capacity terminal/status. */
QEMU_NORETURN void snapshot_stop_collection(SymbolicCollectionStopReason reason);

/* Only after a whole instruction or synchronous model/request completes. */
void snapshot_finding_stop_boundary(void);
void snapshot_record_guest_normal_exit(CPUArchState *cpu_env, int exit_code, const char *reason);
void snapshot_record_guest_crash(CPUArchState *cpu_env, int target_signal,
                                 int host_signal, int si_code,
                                 target_ulong fault_addr,
                                 uintptr_t host_fault_addr,
                                 const char *reason);

void snapshot_init(void);
bool snapshot_is_taken(void);
void snapshot_save(void);
// void snapshot_restore(CPUArchState *cpu);

void snapshot_write_access(SnapshotMemAccess *mem_access);
SnapshotReadToken snapshot_read_access(CPUArchState *env,
                                       SnapshotMemAccess *mem_access);
/* Finalize the read token once the load's machine-width root expression and
 * its admitted BINRADAR_CONCRETIZATION query are known.  Returns false (and
 * changes nothing) when the token no longer names the retained record, when
 * the indexes are unusable, or when the load's width disagrees with the
 * record. */
bool snapshot_finalize_read_token(SnapshotReadToken token,
                                  int64_t expr_index, int64_t query_index,
                                  SnapshotRootExtension root_extension);

void snapshot_trace_pending_allocs(target_ulong size, target_ulong pc);
PendingAlloc snapshot_trace_get_pending_allocs(target_ulong pc);
void snapshot_trace_alloc(target_ulong base, target_ulong size, target_ulong pc);
void snapshot_trace_free(target_ulong base, target_ulong pc);
void snapshot_trace_stack_call(target_ulong sp, target_ulong call_pc, target_ulong ret_pc);
void snapshot_trace_stack_ret(target_ulong sp, target_ulong actual_ret_pc);
void snapshot_trace_stack_push(target_ulong sp, target_ulong pc);
void snapshot_trace_stack_pop(target_ulong sp);
void snapshot_trace_global_add(target_ulong base, target_ulong size, target_ulong pc, const char *name);
SnapshotMemRegion *snapshot_mem_region_search_with_size(target_ulong addr, target_ulong size);
SnapshotMemRegion *snapshot_mem_region_search(target_ulong addr);
void snapshot_protect_mapping(target_ulong addr, target_ulong len);
bool snapshot_addr_is_protected(target_ulong addr);

/* ---- QASAN-like concrete bounds checking ---- */
extern int binradar_memcheck_enabled;

typedef enum {
    MEMCHECK_OK = 0,
    MEMCHECK_HEAP_OOB,
    MEMCHECK_HEAP_UAF,
} MemcheckResult;

MemcheckResult snapshot_memcheck_access(target_ulong addr, target_ulong size);
void snapshot_memcheck_helper(target_ulong addr, target_ulong size, target_ulong pc);

/* Only the single-threaded resident generation/CASE child gets a nonzero
 * snapshot identity. Sender conversion rewrites only its real host PID. */
pid_t snapshot_replay_identity(bool thread);
pid_t snapshot_replay_sender_pid(pid_t host_pid);
/* Strict audit: refuse protected replacements, file remaps, execute upgrades and shared
 * file write upgrades before host dispatch. Private writes remain COW. */
const char *snapshot_replay_mapping_refusal(int nr, abi_ulong addr, abi_ulong len,
                                            abi_ulong arg3, abi_ulong flags,
                                            abi_ulong new_addr);
/* Host channels are private even in the prefix. Only the patch writers
 * accept guest write/writev; never allow descriptor replacement or aliasing. */
bool snapshot_private_fd(int fd);
bool snapshot_patch_output_fd(int fd);
bool snapshot_replay_auditing(void);
/* Successful pre-snapshot mapping changes, then one-time installation of
 * runtime ELF/TLS mutation exclusions at the actual snapshot boundary. */
void snapshot_elf_mapping(CPUArchState *env, uintptr_t nr, uintptr_t a0,
                          uintptr_t a1, uintptr_t a2, uintptr_t a3,
                          uintptr_t a4, uintptr_t a5, uintptr_t result);
void snapshot_elf_protect_runtime(CPUArchState *env);
/* Async-signal-safe: invalidate any child exit and record host diagnostics
 * in existing shared memory. Never publishes guest evidence. */
void snapshot_record_host_failure(int host_signal, uintptr_t host_fault_addr);

/* Strict audit: mark post-snapshot nondeterminism without changing execution. */
void snapshot_replay_mark_external(void);
/* Exact marked thunk plus live private pipe identity; never a generic fd exemption. */
bool snapshot_observation_probe(CPUArchState *env, uintptr_t nr,
                                 uintptr_t fd, uintptr_t arg1, uintptr_t arg2);
/* Project a successful stat of a tracked input before target conversion.
 * Return a binding failure to the syscall audit; untracked FDs are classified
 * there, after authentication of the observation channel. */
const char *snapshot_replay_project_stat(int fd, struct stat *st);

void snapshot_syscall(CPUArchState *env, uintptr_t syscall_no,
                      uintptr_t syscall_arg0, uintptr_t syscall_arg1,
                      uintptr_t syscall_arg2, uintptr_t syscall_arg3,
                      uintptr_t syscall_arg4, uintptr_t syscall_arg5,
                      uintptr_t syscall_arg6, uintptr_t ret_val,
                      const char *replay_refusal);
void snapshot_syscall_munmap(target_ulong addr, target_ulong len);
int snapshot_is_unmap_allowed(target_ulong addr, target_ulong len);

void snapshot_add_mapping(target_ulong addr, target_ulong len);
SnapshotMemRegion *mr_manager_heap_search_pub(target_ulong addr);
void snapshot_remove_mapping(target_ulong addr, target_ulong len);

void snapshot_fork_setup(void);
/* retaddr is GETPC() from the insn_start helper, for exact restart before
 * executing the first guest instruction with observation-only translations. */
void snapshot_forkserver(CPUState *cpu, CPUArchState *cpu_env,
                         const ArgumentInfo *arg_info, size_t num_arg_regs,
                         uintptr_t retaddr);
void snapshot_maybe_forkserver(CPUState *cpu, CPUArchState *cpu_env, target_ulong pc);

uint8_t snapshot_on_entrypoint_hit(target_ulong pc);

/* Record that this process has entered the patch function.  Idempotent;
 * called by the symbolic entrypoint hook and by the memcheck-only TB pass,
 * so both execution modes publish the same window boundary. */
void snapshot_mark_entrypoint_reached(void);

#endif /* BINRADAR_SNAPSHOT_H */
