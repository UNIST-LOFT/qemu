#include "snapshot.h"
#include "provenance.h"
#include "gpe-qasan.h"
#include "observation-analysis.h"
#include "sem-events.h"
#include "osprey.h"
#include "osprey-internal.h"
#include "snapshot-mutation.h"
#include "snapshot-mutation-internal.h"
#include "snapshot-mutation-symbolic.h"
#include "snapshot-observation.h"
#include "snapshot-osprey-adapter.h"
#include "binradar-cache.h"
#include "binradar-forkserver.h"
#include "e9-ranges.h"
#include "../tcg/symbolic/symbolic-struct.h"
#include "sbsv.h"
#include "qemu/path.h"
#include "qemu/rcu.h"
#include "exec/exec-all.h"
#include <sys/syscall.h>

#include <dirent.h>
#include <fcntl.h>
#include <poll.h>
#include <stdio.h>
#include <stdint.h>
#include <inttypes.h>
#include <limits.h>
#include <sys/sysmacros.h>

#define SNAPSHOT_BT_DEPTH 64
// #define SNAPSHOT_DEBUG

#ifdef SNAPSHOT_DEBUG
#include <execinfo.h>
#include <signal.h>
#include <unistd.h>
#endif

#include <sys/mman.h>
#include <sys/ipc.h>
#include <sys/shm.h>
#include <unistd.h>

/* Phase 4: exact syscall output sizes.  Verify the target ABI struct
 * sizes at compile time so snapshot_syscall() can invalidate exactly the
 * bytes the kernel wrote, replacing the old conservative 256-byte windows. */
_Static_assert(sizeof(struct target_stat) == 144, "x86_64 target_stat ABI size");
_Static_assert(sizeof(struct target_statfs) == 120, "x86_64 target_statfs ABI size");
_Static_assert(sizeof(struct target_statx) == 256, "x86_64 target_statx ABI size");

extern target_ulong target_brk;
bool restoring_to_snapshot;
target_ulong binradar_entrypoint = (target_ulong)-1;

/* Set once the guest reaches BINRADAR_ENTRYPOINT in this process (parent
 * prefix or a forkserver child).  A deferred finding published before this
 * point lies in the pre-snapshot prefix: PROBE observes it as the POC's first
 * fault, but a forkserver child resumes after the snapshot and can never
 * reproduce it.  Comparing such a child against the PROBE reference is
 * therefore a structural mismatch, not a filtering decision. */
bool binradar_entrypoint_reached;

extern Query *query_queue;
extern Query *next_query;
extern uint64_t symbolic_start_code;
extern uint64_t symbolic_end_code;

static uint64_t binradar_entrypoint_hit_count   = 0;
static int      binradar_forkserver_enable      = -1;
static int      binradar_solver_mutation_mode   = -1;
static int      binradar_forkserver_ctrl_r = -1;
static int      binradar_forkserver_stat_w = -1;
static char*    binradar_probe_file     = NULL;
static char*    binradar_query_window_file = NULL;
static uint8_t  binradar_query_window_dumped    = 0;

bool forkserver_installed = false;
unsigned char afl_fork_child;
unsigned int  afl_forksrv_pid;
/* Exact E9 exclusion intervals (loader + RESERVE + TRAMPOLINE maps of the
 * executing artifact), parsed from E9_EXCLUDE_RANGES.  Missing or empty
 * means no E9 regions. */
static e9_exclude_region *binradar_exclude_regions = NULL;
static size_t binradar_exclude_regions_len = 0;
static size_t binradar_exclude_regions_cap = 0;
static e9_relocated_instruction *e9_instructions = NULL;
static size_t e9_instructions_len = 0;

static e9_relocated_call *e9_relocated_calls = NULL;
static size_t e9_relocated_calls_len = 0;

GHashTable *coverage_log_edges_cnt = NULL;
static SnapshotState g_snapshot;

#define SNAPSHOT_MEM_REG_CACHE 4
#define SNAPSHOT_STACK_LAZY_WINDOW (SNAPSHOT_PAGE_SIZE * 16)
typedef struct SnapshotMemRegionManager {
    // Determine region by address
    SnapshotMemRegion stack_region;
    // Cache
    // Don't use stack cache for now
    // int stack_cache_index;
    int heap_cache_index;
    int global_cache_index;
    // SnapshotMemRegion* stack_cache[SNAPSHOT_MEM_REG_CACHE];
    SnapshotMemRegion* heap_cache[SNAPSHOT_MEM_REG_CACHE];
    SnapshotMemRegion* global_cache[SNAPSHOT_MEM_REG_CACHE];
    // Data
    GArray *stack_data;
    GTree *heap_data;
    GArray *global_data;
} SnapshotMemRegionManager;

typedef struct DynStackFrame {
    uint64_t frame_id;
    target_ulong entry_sp;
    target_ulong min_sp;
    target_ulong call_pc;
    target_ulong ret_pc;
    target_ulong maybe_rbp;
    bool has_rbp;
    bool imprecise;
    bool synthetic;
    SnapshotMemRegion region;
} DynStackFrame;

static uint64_t next_dyn_frame_id = 1;

static SnapshotMemRegionManager mr_manager;
static GArray *pending_allocs = NULL;

/* ---- QASAN-like concrete bounds checking ---- */
int binradar_memcheck_enabled = 0;
#define HEAP_QUARANTINE_MAX_BYTES (50 * 1024 * 1024)
static GQueue *heap_quarantine = NULL;
static size_t heap_quarantine_bytes = 0;


typedef struct ModificationManager {
    GQueue *modifications; // Queue<SnapshotMutationPlan *>
    SnapshotMutationPlan *current;
} ModificationManager;






static SharedTraceData *shared_trace_data = NULL;
/* OSPREY in-process structural type analysis (Stage 1: shared-run fact
 * transport).  The parent allocates one fixed-layout MAP_SHARED run and
 * resets it before each fork; the child attaches and the parent merges the
 * completed sample after waitpid. */
static OspreyContext *g_osprey_ctx = NULL;
static OspreySharedRun *g_osprey_shared_run = NULL;
static GList *binradar_protected_mappings = NULL;

static OrderedMap *g_read_access_tainted_primitives = NULL;
static OrderedMap *g_read_access_pointers = NULL;

static GHashTable *g_read_access_tainted_primitives_original = NULL;
static GHashTable *g_read_access_pointers_original = NULL;

static GHashTable *g_read_access_tainted_primitives_all = NULL;
static GHashTable *g_read_access_pointers_all = NULL;

static ModificationManager *mod_manager = NULL;
/* Separate lifetime state from the owned manager pointer: after the queue is
 * exhausted the manager is destroyed, but analysis must not restart and trace
 * collection must stay disabled. */
static bool mutation_analysis_started = false;
static uint64_t next_snapshot_mutation_epoch = 0;
static int64_t snapshot_mutation_query_start = -1;
static int64_t snapshot_mutation_expr_start = -1;
static SnapshotMutationBaseline *snapshot_mutation_baseline = NULL;
static SnapshotExitInfo original_exit_info;
static SnapshotMutationReadWitnessDescriptor snapshot_child_read_witness;
static uint64_t snapshot_child_read_witness_epoch;
static bool snapshot_child_read_witness_armed;

static BinradarManager *binradar_manager = NULL;
typedef struct SnapshotReplayPlan {
    uint32_t mutation;
    SnapshotMutationPlan *plan;
    bool external_unsupported;
} SnapshotReplayPlan;
static GArray *snapshot_replay_plans;
static bool snapshot_replay_strict;
static int snapshot_cancel_fd = -1;
static int snapshot_patch_fd = -1;
static int snapshot_capture_fd = -1;
/* FD -> open-file description. A fresh open never inherits the old ID,
 * even when it returns the same FD, flags and inode. */
static GHashTable *snapshot_guest_fds;
static uintptr_t snapshot_next_description;
static GArray *snapshot_immutable_maps;
static pid_t snapshot_vpid, snapshot_vtid;
static bool snapshot_restart_entrypoint;
typedef struct SnapshotReplayInput {
    int fd;
    uintptr_t description;
    int flags;
    int fd_flags;
    off_t offset;
    struct stat identity;
    bool null_device;
    bool invalidated;
} SnapshotReplayInput;
static GArray *snapshot_replay_inputs;
static uint32_t *snapshot_replay_external;
static bool snapshot_replay_boundary_unsupported;
static bool snapshot_replay_mapped_input;
static struct stat snapshot_replay_mapped_identity;
typedef struct SnapshotReplayPath {
    const char *name;
    struct stat identity;
} SnapshotReplayPath;
static SnapshotReplayPath snapshot_replay_testcase, snapshot_replay_null;
static bool snapshot_replay_active;
static bool snapshot_replay_syscall_reported;
/* Diagnostic negatives only: never captures, outcomes or vector equivalence.
 * Keys include the complete descriptor and mutation in this live snapshot. */
static GHashTable *snapshot_replay_failures;
#define SNAPSHOT_REPLAY_FAILURE_LIMIT 1024u

static void snapshot_replay_release_plans(void);
static uint32_t snapshot_replay_plan_ids(uint32_t **ids_out);


bool snapshot_is_binradar(void)
{
    return binradar_manager != NULL;
}

static void trace_mem_flush(void);
static void snapshot_modification_manager_reset(bool analysis_started);
static void exit_with_status(int status);
bool is_e9_relocated_call(target_ulong pc, target_ulong *call_site,
                          target_ulong *ret_addr);

/* Parse E9_EXCLUDE_RANGES: a canonical comma-separated list of half-open
 * intervals.  Missing or empty initializes an empty collection.  A
 * malformed non-empty value is a configuration error: emit one structured
 * diagnostic and terminate before guest execution rather than continue
 * with a partial list.  The getenv() storage is never modified. */
void parse_e9_exclude_ranges(uintptr_t load_bias) {
    const char *value = getenv("E9_EXCLUDE_RANGES");
    if (value == NULL || value[0] == '\0') {
        return;
    }
    size_t len = 0;
    size_t cap = 0;
    if (e9_parse_exclude_ranges(value, load_bias, &binradar_exclude_regions,
                                &len, &cap) != 0) {
        log_msg("[snapshot] [parse-e9-exclude-range] [invalid-format] "
                "[value %s]\n", value);
        exit_with_status(1);
    }
    binradar_exclude_regions_len = len;
    binradar_exclude_regions_cap = cap;
    for (size_t i = 0; i < len; i++) {
        log_msg("[snapshot] [parse-e9-exclude-range] [start %lx] [end %lx]\n",
                (unsigned long)binradar_exclude_regions[i].start,
                (unsigned long)binradar_exclude_regions[i].end);
    }
}

static void check_env_var(const char *name) {
    char *value = getenv(name);
    if (value == NULL) {
        log_msg("[snapshot] [check-env-var] [name %s] [not-set]\n", name);
    } else {
        log_msg("[snapshot] [check-env-var] [name %s] [value %s]\n", name, value);
    }
}

void parse_e9_relocated_calls(uintptr_t load_bias) {
    const char *value = getenv("E9_RELOCATED_CALL_JUMPS");
    if (e9_parse_relocated_calls(value, load_bias,
                                binradar_exclude_regions,
                                binradar_exclude_regions_len,
                                &e9_relocated_calls,
                                &e9_relocated_calls_len) != 0) {
        log_msg("[snapshot] [e9-relocated-call] [invalid-format]\n");
        exit_with_status(1);
    }
    for (size_t i = 0; i < e9_relocated_calls_len; i++) {
        log_msg("[snapshot] [e9-relocated-call] [jump %lx] [site %lx] [ret %lx]\n",
                (unsigned long)e9_relocated_calls[i].jump_addr,
                (unsigned long)e9_relocated_calls[i].call_site,
                (unsigned long)e9_relocated_calls[i].ret_addr);
    }
}

bool is_e9_relocated_call(target_ulong pc, target_ulong *call_site,
                          target_ulong *ret_addr) {
    for (size_t i = 0; i < e9_relocated_calls_len; i++) {
        if (e9_relocated_calls[i].jump_addr == pc) {
            if (call_site != NULL) {
                *call_site = e9_relocated_calls[i].call_site;
            }
            if (ret_addr != NULL) {
                *ret_addr = e9_relocated_calls[i].ret_addr;
            }
            return true;
        }
    }
    return false;
}

void check_all_env_var(void) {
    // Log
    check_env_var("BINRADAR_TRACER_LOG_FILE");
    check_env_var("BINRADAR_TRACE_FILE");
    // Fuzzolic
    check_env_var("SYMBOLIC_INJECT_INPUT_MODE");
    check_env_var("SYMBOLIC_TESTCASE_NAME");
    check_env_var("PLT_INFO_FILE");
    // Forkserver releated
    check_env_var("BINRADAR_FORKSERVER_ENABLE");
    check_env_var("BINRADAR_ENTRYPOINT");
    check_env_var("BINRADAR_FORKSERVER_CTRL_R");
    check_env_var("BINRADAR_FORKSERVER_STAT_W");
    check_env_var("BINRADAR_PROBE_FILE");
    check_env_var("BINRADAR_QUERY_WINDOW_FILE");
    check_env_var("BINRADAR_FORKSERVER_CHILD_TIMEOUT");
    check_env_var("BINRADAR_REPLAY_CHILD_TIMEOUT");
    check_env_var("BINRADAR_REPLAY_NO_OBSERVATION_LIMIT");
    check_env_var("BINRADAR_REPLAY_STRICT_AUDIT");
    check_env_var("BINRADAR_FORKSERVER_ITERATION_TIMEOUT");
    // Memcheck related
    check_env_var("BINRADAR_MEMCHECK_ENABLE");
    check_env_var("BINRADAR_MEMCHECK_POLICY");
    // Patch related
    check_env_var("BINRADAR_PATCH_FD_R");
    check_env_var("PATCH_FD"); // Used by brpatch
    check_env_var("PATCH_ID"); // Used by brpatch, 123456
    check_env_var("BINRADAR_PATCH_CNT");
    check_env_var("BINRADAR_PATCH_FILTER_FILE");
    check_env_var("BINRADAR_EVIDENCE_FILE");
    check_env_var("BINRADAR_PATCH_CACHE_ENABLE");
    check_env_var("BINRADAR_PATCH_MANIFEST");
    check_env_var("BINRADAR_PATCH_CACHED_FD_R");
    check_env_var("PATCH_CACHED_FD");
    // e9tool patch region related
    check_env_var("E9_EXCLUDE_RANGES");
    // E9Patch relocated call jumps (jump-addr:call-site:ret-addr, comma separated)
    check_env_var("E9_RELOCATED_CALL_JUMPS");
    /* E9_RELOCATED_INSTRUCTIONS is validated once at executable loading;
     * do not duplicate its potentially large contents in startup logs. */
    // Symbolic transport
    check_env_var("NO_EXTERNAL_SOLVER");
    // Shared memory
    check_env_var("EXPR_POOL_SHM_KEY");
    check_env_var("QUERY_SHM_KEY");
    check_env_var("BITMAP_SHM_KEY");
    check_env_var("BINRADAR_PATCH_SHM_KEY");
    // Symbolic boundary advisor (BinRadar only)
    check_env_var("BINRADAR_SYMBOLIC_MUTATION_MODE");
    check_env_var("BINRADAR_SYMBOLIC_SCHEDULE");
    check_env_var("BINRADAR_SYMBOLIC_MAX_WORK");
    check_env_var("BINRADAR_SYMBOLIC_MAX_BYTES");
    check_env_var("BINRADAR_SYMBOLIC_DEADLINE_MS");
    check_env_var("BINRADAR_SYMBOLIC_TEST_DETAIL");
}

/* A single image-bound syscall instruction is a capability, never an E9 range
 * or an fd number. Pipe identity is established only by its real prefix pipe2. */
static struct {
    target_ulong pc;
    bool configured, bound, invalidated, attempted;
    int fd[2];
    dev_t dev;
    ino_t ino;
} brobs_channel;

static void snapshot_brobs_configure(uintptr_t load_bias)
{
    const char *pc = getenv("BINRADAR_BROBS_PC");
    const char *count = getenv("BINRADAR_BROBS_COUNT");
    const char *crc = getenv("BINRADAR_BROBS_CRC32");
    const char *sha = getenv("BINRADAR_BROBS_SHA256");
    char *end;
    if (!pc && !count && !crc && !sha) return;
    if (!pc || !count || !crc || !sha || !g_ascii_isdigit(*count) ||
        !g_ascii_isdigit(*crc) || !g_ascii_isxdigit(*pc) || strlen(sha) != 64)
        goto invalid;
    for (size_t i = 0; i < 64; i++)
        if (!((sha[i] >= '0' && sha[i] <= '9') ||
              (sha[i] >= 'a' && sha[i] <= 'f'))) goto invalid;
    errno = 0;
    unsigned long long n = strtoull(count, &end, 10);
    if (errno || *end || n > BRCACHE_MAX_OBSERVATIONS) goto invalid;
    errno = 0;
    unsigned long long checksum = strtoull(crc, &end, 10);
    if (errno || *end || checksum > UINT32_MAX) goto invalid;
    errno = 0;
    unsigned long long value = strtoull(pc, &end, 16);
    if (errno || *end || value > UINT64_MAX - load_bias) goto invalid;
    if (n == 0) {
        if (value || checksum || strspn(sha, "0") != 64) goto invalid;
        const char *gpe_pc = getenv("BINRADAR_GPE_PROBE_PC");
        if (g_strcmp0(getenv("BINRADAR_GPE_ENABLE"), "1") != 0 || !gpe_pc)
            return;
        if (!g_ascii_isxdigit(*gpe_pc)) goto invalid;
        errno = 0;
        value = strtoull(gpe_pc, &end, 16);
        if (errno || *end || value > UINT64_MAX - load_bias) goto invalid;
        /* The BRGM is admitted before guest execution. Its bound plan must
         * actually require this same existing read-only scalar channel. */
    }
    if (value < 8) goto invalid;
    brobs_channel.pc = value + load_bias;
    brobs_channel.configured = true;
    return;
invalid:
    log_msg("[brobs] [fatal invalid-capability]\n");
    exit_with_status(1);
}

static bool snapshot_brobs_pc(CPUArchState *env)
{
#if defined(TARGET_X86_64) && !defined(TARGET_ABI32)
    static const uint8_t marker[] = {0x0f,0x1f,0x84,0x00,0x42,0x52,0x4f,0x42,0x0f,0x05,0xc3};
    target_ulong pc = brobs_channel.pc;
    if (!brobs_channel.configured || !env ||
        (env->eip != pc && env->eip != pc + 2) ||
        !is_in_e9_exclude_region(pc - 8) ||
        !is_in_e9_exclude_region(pc + 2)) return false;
    for (target_ulong p = pc - 8; p <= pc + 2; p++) {
        int flags = page_get_flags(p);
        if ((flags & (PAGE_VALID | PAGE_READ | PAGE_EXEC | PAGE_WRITE)) !=
            (PAGE_VALID | PAGE_READ | PAGE_EXEC)) return false;
    }
    const uint8_t *bytes = lock_user(VERIFY_READ, pc - 8, sizeof(marker), 1);
    if (!bytes) return false;
    bool same = memcmp(bytes, marker, sizeof(marker)) == 0;
    unlock_user((void *)bytes, pc - 8, 0);
    return same;
#else
    return false;
#endif
}

static bool snapshot_brobs_binding(void)
{
    if (!brobs_channel.bound || brobs_channel.invalidated) return false;
    int saved = errno;
    bool valid = true;
    for (size_t i = 0; i < 2; i++) {
        struct stat st;
        int flags = fcntl(brobs_channel.fd[i], F_GETFL);
        if (fstat(brobs_channel.fd[i], &st) || !S_ISFIFO(st.st_mode) ||
            st.st_dev != brobs_channel.dev || st.st_ino != brobs_channel.ino ||
            flags != ((i ? O_WRONLY : O_RDONLY) | O_NONBLOCK) ||
            fcntl(brobs_channel.fd[i], F_GETFD) != FD_CLOEXEC) valid = false;
    }
    errno = saved;
    if (!valid) brobs_channel.invalidated = true;
    return valid;
}

bool snapshot_observation_probe(CPUArchState *env, uintptr_t nr,
                                 uintptr_t fd, uintptr_t arg1, uintptr_t arg2)
{
    if (!snapshot_brobs_pc(env) || !snapshot_brobs_binding()) return false;
    int endpoint = (int32_t)(uint32_t)fd;
    if (nr == TARGET_NR_read || nr == TARGET_NR_write)
        return arg2 >= 1 && arg2 <= 8 &&
            endpoint == brobs_channel.fd[nr == TARGET_NR_write];
    if (endpoint != brobs_channel.fd[0] && endpoint != brobs_channel.fd[1])
        return false;
    return nr == TARGET_NR_fstat ||
        (nr == TARGET_NR_fcntl && (arg1 == TARGET_F_GETFD || arg1 == TARGET_F_GETFL));
}

static bool snapshot_brobs_syscall(CPUArchState *env, uintptr_t nr,
                                  uintptr_t a0, uintptr_t a1, uintptr_t a2,
                                  abi_long result)
{
    bool probe = snapshot_observation_probe(env, nr, a0, a1, a2);
    if (nr == TARGET_NR_pipe2 && snapshot_brobs_pc(env) &&
        !afl_fork_child && !brobs_channel.attempted) {
        brobs_channel.attempted = true;
        if (result == 0 && a1 == (TARGET_O_NONBLOCK | TARGET_O_CLOEXEC)) {
            uint32_t r, w;
            if (!get_user_u32(r, a0) && !get_user_u32(w, a0 + 4) &&
                r != w && r <= INT_MAX && w <= INT_MAX) {
                struct stat st;
                brobs_channel.fd[0] = r;
                brobs_channel.fd[1] = w;
                if (fstat(r, &st) == 0) {
                    brobs_channel.dev = st.st_dev;
                    brobs_channel.ino = st.st_ino;
                    brobs_channel.bound = true;
                    if (!snapshot_brobs_binding()) brobs_channel.bound = false;
                }
            }
        }
    }
    if (result >= 0 && brobs_channel.bound) {
        /* Permission restoration must not resurrect rewritten/rebound thunk
         * pages. Observe successful mapping changes even outside replay. */
        target_ulong begin = brobs_channel.pc - 8, end = brobs_channel.pc + 3;
        bool source_overlap = a1 && a0 < end &&
            (a0 >= begin || a1 > begin - a0);
        if ((nr == TARGET_NR_mprotect || nr == TARGET_NR_munmap ||
             nr == TARGET_NR_mremap) && source_overlap)
            brobs_channel.invalidated = true;
        uintptr_t length = nr == TARGET_NR_mremap ? a2 : a1;
        if ((nr == TARGET_NR_mmap || nr == TARGET_NR_mremap) && length &&
            (uintptr_t)result < end && ((uintptr_t)result >= begin ||
                                       length > begin - (uintptr_t)result))
            brobs_channel.invalidated = true;
        int fd = (int32_t)(uint32_t)a0;
        if ((nr == TARGET_NR_close ||
             (nr == TARGET_NR_fcntl && (a1 == TARGET_F_SETFL || a1 == TARGET_F_SETFD))) &&
            (fd == brobs_channel.fd[0] || fd == brobs_channel.fd[1]))
            brobs_channel.invalidated = true;
        if ((nr == TARGET_NR_dup || nr == TARGET_NR_dup2 || nr == TARGET_NR_dup3 ||
             (nr == TARGET_NR_fcntl && (a1 == TARGET_F_DUPFD || a1 == TARGET_F_DUPFD_CLOEXEC))) &&
            (result == brobs_channel.fd[0] || result == brobs_channel.fd[1]) &&
            !(nr == TARGET_NR_dup2 && fd == result)) brobs_channel.invalidated = true;
    }
    if (!probe) return false;
    if (nr == TARGET_NR_read || nr == TARGET_NR_write)
        return (result >= 0 && (uint64_t)result <= a2) ||
            result == -TARGET_EAGAIN || result == -TARGET_EFAULT || result == -TARGET_EINTR;
    if (nr == TARGET_NR_fstat) return result == 0;
    return result >= 0;
}

/* No child runs concurrently with this drain. A killed child may leave a
 * partial scalar in the shared pipe; it must never reach the next child. */
static bool snapshot_brobs_drain(void)
{
    if (!brobs_channel.configured) return true;
    if (!snapshot_brobs_binding()) return false;
    uint8_t bytes[256];
    for (size_t n = 0; n < 4096; n++) {
        ssize_t got = read(brobs_channel.fd[0], bytes, sizeof(bytes));
        if (got < 0 && errno == EINTR) continue;
        if (got < 0 && (errno == EAGAIN || errno == EWOULDBLOCK)) return true;
        if (got <= 0) break;
    }
    brobs_channel.invalidated = true;
    return false;
}

void add_exclude_regions(uintptr_t load_bias) {
    snapshot_brobs_configure(load_bias);
    parse_e9_exclude_ranges(load_bias);
    const char *value = getenv("E9_RELOCATED_INSTRUCTIONS");
    if (e9_parse_relocated_instructions(value, load_bias,
                                        binradar_exclude_regions,
                                        binradar_exclude_regions_len,
                                        &e9_instructions,
                                        &e9_instructions_len) != 0) {
        log_msg("[snapshot] [e9-relocated-instructions] [invalid-format]\n");
        exit_with_status(1);
    }
}

bool e9_original_instruction_pc(target_ulong pc, target_ulong *original) {
    uintptr_t mapped;
    if (!e9_lookup_original_instruction(e9_instructions, e9_instructions_len,
                                        pc, &mapped)) return false;
    *original = mapped;
    return true;
}

bool is_in_e9_exclude_region(target_ulong pc) {
    return e9_is_in_exclude_region(binradar_exclude_regions,
                                   binradar_exclude_regions_len, pc);
}

void snapshot_protect_mapping(target_ulong addr, target_ulong len) {
    if (addr == (target_ulong)-1 || len == 0) {
        return;
    }
    SnapshotMapping *map = g_new(SnapshotMapping, 1);
    map->start = addr;
    map->len = len;
    binradar_protected_mappings = g_list_prepend(binradar_protected_mappings, map);
}

static bool snapshot_mapping_overlaps(const SnapshotMapping *map,
                                      target_ulong addr, target_ulong len)
{
    return len && map->len && (addr < map->start ? map->start - addr < len
                                                : addr - map->start < map->len);
}

static bool snapshot_range_is_protected(target_ulong addr, target_ulong len)
{
    for (GList *node = binradar_protected_mappings; node; node = node->next) {
        if (snapshot_mapping_overlaps(node->data, addr, len)) return true;
    }
    return false;
}

bool snapshot_addr_is_protected(target_ulong addr)
{
    return snapshot_range_is_protected(addr, 1);
}

static void exit_with_status(int status) {
    trace_mem_flush();
    if (!afl_fork_child) {
        if (snapshot_replay_active && mod_manager != NULL)
            mod_manager->current = NULL;
        snapshot_replay_release_plans();
    }
    if (!afl_fork_child && binradar_manager != NULL)
        binradar_replay_release(binradar_manager);
    if (!afl_fork_child && snapshot_replay_inputs != NULL)
        g_array_free(snapshot_replay_inputs, TRUE);
    if (!afl_fork_child && snapshot_guest_fds != NULL)
        g_hash_table_destroy(snapshot_guest_fds);
    if (!afl_fork_child && snapshot_replay_external != NULL)
        munmap(snapshot_replay_external, sizeof(*snapshot_replay_external));
    snapshot_modification_manager_reset(false);
    if (!afl_fork_child && snapshot_immutable_maps != NULL)
        g_array_free(snapshot_immutable_maps, TRUE);
    /* Only the parent owns staged feedback and its publication. */
    if (binradar_manager != NULL && !afl_fork_child) {
        binradar_cache_feedback_release(binradar_manager);
    }
    exit(status);
}

void snapshot_init_binradar_patch_shm(uintptr_t key) {
    const char *var;
    size_t shm_size = sizeof(uint32_t) * 2u;
    binradar_manager = g_new0(BinradarManager, 1);
    binradar_manager->replay_mode =
        g_strcmp0(getenv("BINRADAR_REPLAY_SERVER"), "1") == 0;
    if (binradar_manager->replay_mode) {
        snapshot_replay_strict = g_strcmp0(getenv("BINRADAR_REPLAY_STRICT_AUDIT"), "1") == 0;
        var = getenv("BINRADAR_REPLAY_CANCEL_FD");
        if (var) snapshot_cancel_fd = atoi(var);
    }
    var = getenv("PATCH_FD");
    if (var) snapshot_patch_fd = atoi(var);
    var = getenv("PATCH_CACHED_FD");
    if (var) snapshot_capture_fd = atoi(var);
    binradar_manager->patch_cnt = 1;
    binradar_manager->patch_fd_r = -1;
    binradar_manager->cache_fd_r = -1;

    var = getenv("BINRADAR_PATCH_CNT");
    if (var == NULL || atoi(var) < 0) {
        log_msg("BINRADAR_PATCH_CNT not set or invalid\n");
        exit_with_status(1);
    }
    binradar_manager->patch_cnt = (uint32_t)atoi(var);
    binradar_manager->patch_max_id = binradar_manager->replay_mode
        ? 1u : binradar_manager->patch_cnt;
    var = getenv("BINRADAR_PATCH_FILTER_FILE");
    if (var != NULL && var[0] != '\0' &&
        !binradar_cache_load_filter(binradar_manager, var)) {
        exit_with_status(1);
    }

    var = getenv("BINRADAR_EVIDENCE_FILE");
    if (var == NULL || var[0] == '\0') {
        log_msg("[binradar] [evidence] [error missing-path]\n");
        exit_with_status(1);
    }
    binradar_manager->evidence_file = fopen(var, "wb");
    if (binradar_manager->evidence_file == NULL ||
        !br_evidence_write_header(binradar_manager->evidence_file,
                                  BR_EVIDENCE_KIND_BINRADAR) ||
        fflush(binradar_manager->evidence_file) != 0) {
        log_msg("[binradar] [evidence] [error open] [file %s]\n", var);
        exit_with_status(1);
    }
    log_msg("[binradar] [evidence] [file %s] [version %u]\n", var,
            BR_EVIDENCE_VERSION_BINRADAR);

    var = getenv("BINRADAR_PATCH_CACHE_ENABLE");
    binradar_manager->cache_enabled = var != NULL && strcmp(var, "1") == 0;
    if (g_strcmp0(getenv("BINRADAR_GPE_ENABLE"), "1") == 0 &&
        !binradar_manager->cache_enabled) {
        log_msg("[gpe] [fatal cache-required]\n");
        exit_with_status(1);
    }
    binradar_manager->cache_inference_enabled =
        binradar_manager->cache_enabled;
    if (binradar_manager->replay_mode &&
        (!binradar_manager->cache_enabled || binradar_manager->patch_cnt != 0 ||
         getenv("BINRADAR_REPLAY_DIR") == NULL)) {
        log_msg("[replay] [fatal invalid-mode]\n");
        exit_with_status(1);
    }
    if (binradar_manager->cache_enabled) {
        const char *manifest = getenv("BINRADAR_PATCH_MANIFEST");
        const char *cache_fd = getenv("BINRADAR_PATCH_CACHED_FD_R");
        if (manifest == NULL || manifest[0] == '\0' || cache_fd == NULL ||
            atoi(cache_fd) <= 2 ||
            !binradar_cache_load_manifest(binradar_manager, manifest)) {
            log_msg("[binradar] [cache-manifest] [fatal configuration]\n");
            exit_with_status(1);
        }
        binradar_manager->cache_fd_r = atoi(cache_fd);
        if (binradar_manager->cache_family == BRCACHE_FAMILY_GPE) {
            const BrGpePlan *plan = &binradar_manager->gpe_plan;
            bool needs_probe = plan->stack_size != 0;
            for (unsigned i = 0; i < plan->operand_count; i++)
                needs_probe |= plan->operands[i].kind == 2;
            const char *probe = getenv(plan->observation_count
                ? "BINRADAR_BROBS_PC" : "BINRADAR_GPE_PROBE_PC");
            if ((needs_probe && (!probe || !*probe || strspn(probe, "0") == strlen(probe))) ||
                (getenv("BINRADAR_GPE_PROBE_PC") &&
                 (!needs_probe || plan->observation_count))) {
                log_msg("[gpe] [fatal scalar-probe-binding]\n");
                exit_with_status(1);
            }
        }
        uint64_t required = 0;
        if (binradar_manager->cache_family == BRCACHE_FAMILY_CWE805) {
            for (uint32_t i = 0; i < binradar_manager->patch_cnt; i++) {
                uint32_t id = binradar_manager->patch_list != NULL
                    ? binradar_manager->patch_list[i] : i + 1u;
                BinradarCachePredicate *predicate =
                    &binradar_manager->cache_predicates[id];
                required = MAX(required, predicate->stack_bytes);
            }
        }
        const char *stack_size = getenv("BRCACHE_STACK_SIZE");
        char *end = NULL;
        errno = 0;
        uint64_t parsed = stack_size != NULL
            ? strtoull(stack_size, &end, 0) : 0;
        if (stack_size == NULL || !g_ascii_isdigit(stack_size[0]) ||
            errno != 0 || end == stack_size || *end != '\0' ||
            parsed < required || parsed > (1u << 20) ||
            (binradar_manager->cache_family == BRCACHE_FAMILY_GPE &&
             parsed != binradar_manager->gpe_plan.stack_size)) {
            log_msg("[binradar] [cache-manifest] "
                    "[error invalid-stack-size] [required %" PRIu64 "]\n",
                    required);
            exit_with_status(1);
        }
        binradar_manager->cache_stack_size = (uint32_t)parsed;
        shm_size = binradar_manager->selector_size;
        binradar_manager->cache_bytes = g_byte_array_new();
    }

    const char *feedback_dir = getenv("BINRADAR_FEEDBACK_DIR");
    if (feedback_dir != NULL && feedback_dir[0] != '\0') {
        if (!binradar_manager->cache_enabled) {
            log_msg("[binradar] [feedback] [disabled] "
                    "[reason brcached-required]\n");
        } else {
            if (!g_file_test(feedback_dir, G_FILE_TEST_IS_DIR)) {
                log_msg("[binradar] [feedback] [error configuration]\n");
                exit_with_status(1);
            }
            binradar_manager->feedback_dir = g_strdup(feedback_dir);
            log_msg("[binradar] [feedback] [enabled] [dir %s]\n",
                    feedback_dir);
        }
    }

    int shmid = shmget((key_t)key, shm_size, 0666 | IPC_CREAT);
    if (shmid == -1) {
        perror("shmget failed");
        exit_with_status(1);
    }
    uint32_t *shm = shmat(shmid, NULL, 0);
    if (shm == (void *)-1) {
        perror("shmat failed");
        exit_with_status(1);
    }
    memset(shm, 0, shm_size);
    binradar_manager->cur_patch_id = shm;
    binradar_manager->cur_iter = shm + 1;
    if (binradar_manager->cache_enabled) {
        binradar_manager->selector = (BinradarPatchSelector *)shm;
        /* Iteration 0 is unpublished.  An E9 call may run before the guest
         * reaches BINRADAR_ENTRYPOINT and starts the forkserver; the cached
         * runtime must preserve original control flow until iteration 1. */
        binradar_manager->selector->patch_id = 0;
        binradar_manager->selector->iteration = 0;
        binradar_manager->selector->descriptor_length = 0;
        binradar_manager->selector->descriptor_capacity =
            (uint32_t)(shm_size - offsetof(BinradarPatchSelector,
                                           descriptor));
        binradar_manager->selector->descriptor[0] = '\0';
    }

    var = getenv("BINRADAR_PATCH_FD_R");
    if (var == NULL || atoi(var) <= 2) {
        log_msg("BINRADAR_PATCH_FD_R not set\n");
        exit_with_status(1);
    }
    binradar_manager->patch_fd_r = atoi(var);
    binradar_manager->current = binradar_cache_new_iteration(
        binradar_manager);
    binradar_manager->patch_result_parser = sbsv_parser_new(
        SBSV_PARSER_DEFAULT);
    sbsv_parser_add_schema(binradar_manager->patch_result_parser,
        "[patch] [id: int] [br: int] [v: int]");
}

static void snapshot_load_binradar_env(void) {
    if (binradar_forkserver_enable != -1) return;

    binradar_forkserver_enable      = 1;
    binradar_solver_mutation_mode = 0;

    const char* var = getenv("BINRADAR_FORKSERVER_ENABLE");
    if (var) {
        binradar_forkserver_enable = atoi(var) != 0;
    }

    var = getenv("BINRADAR_FORKSERVER_CTRL_R");
    if (var) {
        binradar_forkserver_ctrl_r = atoi(var);
    }
    var = getenv("BINRADAR_FORKSERVER_STAT_W");
    if (var) {
        binradar_forkserver_stat_w = atoi(var);
    }

    binradar_probe_file = getenv("BINRADAR_PROBE_FILE");
    if (binradar_probe_file && binradar_probe_file[0] == '\0') {
        binradar_probe_file = NULL;
    }

    binradar_query_window_file = getenv("BINRADAR_QUERY_WINDOW_FILE");
    if (binradar_query_window_file && binradar_query_window_file[0] == '\0') {
        binradar_query_window_file = NULL;
    }

    var = getenv("BINRADAR_MEMCHECK_ENABLE");
    if (var) {
        binradar_memcheck_enabled = atoi(var) != 0;
    }
    var = getenv("BINRADAR_MEMCHECK_POLICY");
    if (binradar_memcheck_enabled) {
        if (var != NULL && strcmp(var, BINRADAR_MEMCHECK_POLICY) != 0) {
            log_msg("[memcheck] [invalid-policy %s]\n", var);
            exit_with_status(1);
        }
        log_msg("[memcheck] [policy %s]\n", BINRADAR_MEMCHECK_POLICY);
    }
    log_msg("[snapshot-load-binradar] [forkserver %d] [probe-file %s] [query-window-file %s] [memcheck %d]\n",
              binradar_forkserver_enable,
              binradar_probe_file ? binradar_probe_file : "null",
              binradar_query_window_file ? binradar_query_window_file : "null",
              binradar_memcheck_enabled);
}

static void snapshot_dump_query_window(int64_t start, int64_t end)
{
    snapshot_load_binradar_env();
    if (binradar_query_window_dumped || binradar_query_window_file == NULL) return;

    /* Convert raw half-open cursors to zero-based query ordinals, excluding
     * the handshake slot. The on-disk end remains inclusive; an empty suffix
     * has end == start - 1. The solver starts only after the summary. */
    FILE *fp = fopen(binradar_query_window_file, "w");
    if (fp == NULL) {
        perror("opening query window");
        exit_with_status(1);
    }
    bool written = fprintf(fp, "[query-window] [start %lld] [end %lld]\n",
                           (long long)start - 1, (long long)end - 2) >= 0;
    if (fclose(fp) != 0) written = false;
    if (!written) {
        log_msg("[snapshot] [query-window] [error publication]\n");
        exit_with_status(1);
    }
    binradar_query_window_dumped = 1;
}

uint8_t snapshot_on_entrypoint_hit(target_ulong pc) {
    if (snapshot_restart_entrypoint) {
        /* Restarted the untouched instruction, not a second function call. */
        snapshot_restart_entrypoint = false;
        return 0;
    }
    snapshot_load_binradar_env();
    binradar_entrypoint_hit_count += 1;
    /* This process has now entered the patch function.  A finding published
     * before this point is outside the forkserver child's executable window
     * (the snapshot precedes the entrypoint instruction, so every child
     * resumes at or after it); the publication path uses this to keep such a
     * finding diagnostic instead of an oracle identity.  Set before the
     * snapshot below, so children inherit the marker. */
    snapshot_mark_entrypoint_reached();

    /* Patch-zero generation and CASE can re-enter millions of times. Keep
     * the snapshot boundary and exact [exit] count, not each intermediate hit. */
    if (binradar_entrypoint_hit_count == 1 || binradar_manager == NULL ||
        !binradar_manager->cache_enabled || binradar_manager->patch_cnt != 0) {
        log_msg("[snapshot] [entrypoint-hit] [pc %lx] [count %lu]\n",
                pc, binradar_entrypoint_hit_count);
    }

    return binradar_forkserver_enable && binradar_entrypoint_hit_count == 1;
}

void snapshot_mark_entrypoint_reached(void) {
    /* Idempotent.  Called from the guest entrypoint hook and from the
     * memcheck-only TB pass (PROBE/preflight have no symbolic pass). */
    binradar_entrypoint_reached = true;
}

static int use_trace = -1;
static int trace_fd = -1;
static int use_log = -1;
static int log_fd = -1;
static int diagnostic_fd = -1;
static bool direct_stderr;

bool snapshot_patch_output_fd(int fd)
{
    return fd > STDERR_FILENO && (fd == snapshot_patch_fd || fd == snapshot_capture_fd);
}

bool snapshot_private_fd(int fd)
{
    if (fd <= STDERR_FILENO) return false;
    if (fd == diagnostic_fd || fd == trace_fd || fd == log_fd) return true;
    /* Children close the control channels. A subsequent guest open can
     * legitimately reuse those numbers, but not the live capture pipes. */
    if (!afl_fork_child && (fd == binradar_forkserver_ctrl_r ||
        fd == binradar_forkserver_stat_w || fd == snapshot_cancel_fd)) return true;
    return binradar_manager && (fd == binradar_manager->patch_fd_r ||
        fd == binradar_manager->cache_fd_r || snapshot_patch_output_fd(fd));
}

static void trace_mem_init(void) {
    if (use_trace != -1) return;
    char* trace_file = getenv("BINRADAR_TRACE_FILE");
    if (trace_file == NULL) {
        use_trace = 1;
        trace_fd = fileno(stderr);
    } else if (strcmp(trace_file, "none") == 0) {
        use_trace = 0;
    } else {
        use_trace = 1;
        trace_fd = open(trace_file, O_WRONLY | O_CREAT | O_APPEND, 0644);
        if (trace_fd < 0) {
            fprintf( stderr, "ERROR: cannot open trace file %s\n",
                    trace_file);
            exit_with_status(1);
        }
    }
}

static void log_msg_init(void) {
    if (use_log != -1) return;
    char* log_file = getenv("BINRADAR_TRACER_LOG_FILE");
    if (log_file == NULL) {
        use_log = 1;
        log_fd = fileno(stderr);
    } else if (strcmp(log_file, "none") == 0) {
        use_log = 0;
    } else {
        use_log = 1;
        log_fd = open(log_file, O_WRONLY | O_CREAT | O_APPEND, 0644);
        if (log_fd < 0) {
            fprintf( stderr, "ERROR: cannot open log file %s\n",
                    log_file);
            exit_with_status(1);
        }
    }
}

bool snapshot_mem_trace_enabled(void)
{
    trace_mem_init();
    return use_trace && !mutation_analysis_started;
}

bool snapshot_shadow_copy_observation_enabled(void)
{
    return forkserver_installed && shared_trace_data != NULL;
}

void trace_mem(const char* fmt, ...) {
    if (!snapshot_mem_trace_enabled()) return;
    va_list ap;
    char buf[4096];
    va_start(ap, fmt);
    int n = vsnprintf(buf, sizeof(buf), fmt, ap);
    va_end(ap);
    ssize_t wr;
    if (n < 0) {
        return;
    }
    if (n >= sizeof(buf)) {
        // This should not happen
        wr = write(trace_fd, buf, sizeof(buf) - 1);
        wr = write(trace_fd, "\n[ERROR] [TRUNCATED]\n", 21);
    } else {
        wr = write(trace_fd, buf, n);
    }
    (void)wr;
}

void log_msg(const char* fmt, ...) {
    log_msg_init();
    if (!use_log)
        return;
    va_list ap;
    char buf[4096];
    va_start(ap, fmt);
    int n = vsnprintf(buf, sizeof(buf), fmt, ap);
    va_end(ap);
    ssize_t wr;
    if (n < 0) {
        return;
    }
    if (n >= sizeof(buf)) {
        // This should not happen
        wr = write(log_fd, buf, sizeof(buf) - 1);
        wr = write(log_fd, "\n[ERROR] [TRUNCATED]\n", 21);
    } else {
        wr = write(log_fd, buf, n);
    }
    (void)wr;
}

void trace_mem_flush(void) {
    if (!use_trace) return;
    if (trace_fd > 2)
        fsync(trace_fd);
}

static void log_msg_flush(void) {
    if (!use_log) return;
    if (log_fd > 2)
        fsync(log_fd);
}

const char *snapshot_mem_region_str(SnapshotMemRegion *mr) {
    if (mr == NULL) return "NULL";
    if (mr->is_stack) {
        return "stack";
    } else if (mr->is_heap) {
        return "heap";
    } else {
        return "global";
    }
}

OrderedMap *ordered_map_init(int max_size) {
    OrderedMap *map = g_new(OrderedMap, 1);
    map->max_size = max_size;
    map->table = g_hash_table_new_full(g_direct_hash, g_direct_equal, NULL, g_free);
    map->queue = g_queue_new();
    return map;
}

OrderedMapEntry *ordered_map_insert(OrderedMap *map, uintptr_t key, void *data) {
    OrderedMapEntry *existing = g_hash_table_lookup(map->table, GSIZE_TO_POINTER(key));
    int old_index = -1;
    if (existing != NULL) {
        old_index = existing->shared_index;
        g_queue_delete_link(map->queue, existing->node);
        g_hash_table_remove(map->table, GSIZE_TO_POINTER(key));
    }

    if (map->max_size > 0 && g_queue_get_length(map->queue) >= map->max_size) {
        OrderedMapEntry *oldest_entry = (OrderedMapEntry *)g_queue_pop_head(map->queue);
        if (oldest_entry != NULL) {
            old_index = oldest_entry->shared_index;
            uintptr_t old_key = oldest_entry->key;
            g_hash_table_remove(map->table, GSIZE_TO_POINTER(old_key));
        }
    }

    OrderedMapEntry *entry = g_new(OrderedMapEntry, 1);
    memset(entry, 0, sizeof(OrderedMapEntry));
    entry->key = key;
    entry->data = data;
    entry->shared_index = old_index;

    g_queue_push_tail(map->queue, entry);
    entry->node = map->queue->tail;
    g_hash_table_insert(map->table, GSIZE_TO_POINTER(key), entry);
    return entry;
}

OrderedMapEntry* ordered_map_lookup(OrderedMap *map, uintptr_t key) {
    OrderedMapEntry *entry = (OrderedMapEntry *)g_hash_table_lookup(map->table, GSIZE_TO_POINTER(key));
    return entry;
}

guint coverage_edge_hash(gconstpointer key) {
    const CoverageEdge* edge = (const CoverageEdge*)key;
    guint h1 = g_int64_hash(&edge->from);
    guint h2 = g_int64_hash(&edge->to);
    return h1 ^ (h2 << 1);
}

gboolean coverage_edge_equal(gconstpointer a, gconstpointer b) {
    const CoverageEdge* edge_a = (const CoverageEdge*)a;
    const CoverageEdge* edge_b = (const CoverageEdge*)b;
    return (edge_a->from == edge_b->from) && (edge_a->to == edge_b->to);
}

CoverageEdge* coverage_edge_copy(const CoverageEdge* edge) {
    CoverageEdge *copy = g_new(CoverageEdge, 1);
    copy->from = edge->from;
    copy->to   = edge->to;
    return copy;
}


static SnapshotExitInfo *snapshot_exit_info_ptr(void) {
    if (shared_trace_data == NULL) return NULL;
    return &shared_trace_data->exit_info;
}

void snapshot_record_host_failure(int host_signal, uintptr_t host_fault_addr)
{
    if (shared_trace_data == NULL) return;
    SnapshotExitInfo *info = &shared_trace_data->exit_info;
    info->target_signal = 0;
    info->host_signal = host_signal;
    info->host_fault_addr = host_fault_addr;
    __atomic_store_n(&info->valid, 0, __ATOMIC_RELEASE);
}

/* Guest fatal signals terminate via _exit. A host signal outside a driver
 * deadline/cancellation always invalidates even a previously published exit. */
static bool snapshot_host_failure(int waited, uint32_t status)
{
    if (waited != 0 || !WIFSIGNALED(status)) return false;
    SnapshotExitInfo *info = snapshot_exit_info_ptr();
    log_msg("[tracer] [host-fault] [signal %d] [host_fault_addr %lx] "
            "[guest-evidence false]\n", WTERMSIG(status),
            info ? info->host_fault_addr : 0ul);
    if (info) __atomic_store_n(&info->valid, 0, __ATOMIC_RELEASE);
    return true;
}

static void snapshot_exit_info_capture(SnapshotExitInfo *info, CPUArchState *env) {
    if (!info) return;
    /* A snapshot may precede guest startup. Check the actual child before
     * publishing any outcome, even when there were no lifetime queries. */
    if (binradar_manager && binradar_manager->cache_family == BRCACHE_FAMILY_GPE &&
        br_evidence_read_u32(binradar_manager->gpe_binding + 48) == 3 &&
        !gpe_qasan_runtime_ready()) {
        log_msg("[qasan] [unavailable] [reason runtime-not-initialized]\n");
        _exit(1);
    }
    info->collection_stop_reason = symbolic_get_collection_stop_reason();
    info->query_cursor = (next_query != NULL && query_queue != NULL)
        ? (int64_t)(next_query - query_queue) : -1;
    info->expr_cursor = (next_free_expr != NULL && pool != NULL)
        ? (int64_t)(next_free_expr - pool) : -1;
    if (!env) return;
    target_ulong pc = 0;
    target_ulong cs_base = 0;
    uint32_t flags = 0;
    cpu_get_tb_cpu_state(env, &pc, &cs_base, &flags);
    info->guest_pc = pc;
    info->guest_cs_base = cs_base;
    info->guest_last_translation_block = last_translation_block;
}

static bool snapshot_child_exit_usable(const SnapshotExitInfo *info,
                                       uint32_t status, bool binradar_mode)
{
    if (info == NULL || !__atomic_load_n(&info->valid, __ATOMIC_ACQUIRE))
        return false;
    if (binradar_mode) return !info->crashed || info->fault_reference_valid;

    /* DIRECTED collects traces, not patch verdicts. Guest signals and
     * finding stops use an ordinary host exit; a missing or superseded
     * record must never pass. */
    return WIFEXITED(status) &&
        WEXITSTATUS(status) == (info->exit_code & 255) &&
        (!info->crashed || info->target_signal > 0 || info->finding_stopped);
}

static int64_t snapshot_query_cursor_index(const SnapshotExitInfo *info) {
    return info != NULL ? info->query_cursor : -1;
}

static int64_t snapshot_expr_cursor_index(const SnapshotExitInfo *info) {
    return info != NULL ? info->expr_cursor : -1;
}

/* Validate a child-published pool cursor once in the parent.  Cursors are raw
 * pointer differences into the shared pools, so they must be non-negative and
 * within the fixed capacity before any pointer is reconstructed from them. */
static bool snapshot_query_cursor_valid(int64_t cursor) {
    return cursor >= 0 && (uint64_t)cursor <= (uint64_t)EXPR_QUERY_CAPACITY;
}

static bool snapshot_expr_cursor_valid(int64_t cursor) {
    return cursor >= 0 && (uint64_t)cursor <= (uint64_t)EXPR_POOL_CAPACITY;
}

static void snapshot_directed_collection_handoff(const SnapshotExitInfo *info)
{
    int64_t end = snapshot_query_cursor_index(info);
    int64_t expr = snapshot_expr_cursor_index(info);
    if (query_queue == NULL || pool == NULL ||
        snapshot_mutation_query_start < 1 ||
        end < snapshot_mutation_query_start || end >= EXPR_QUERY_CAPACITY ||
        !snapshot_expr_cursor_valid(expr)) {
        log_msg("[snapshot] [query-window] [error invalid-cursors]\n");
        exit_with_status(1);
    }
    /* Preserve exactly the committed child arena, including capacity and
     * empty suffixes, without initializing BINRADAR mutation analysis. */
    next_query = query_queue + end;
    next_free_expr = pool + expr;
    snapshot_dump_query_window(snapshot_mutation_query_start, end);
}

typedef struct SnapshotCollectionStatus {
    bool known;
    bool unknown;
    SymbolicCollectionStopReason reason;
    int64_t query_cursor;
    int64_t expr_cursor;
} SnapshotCollectionStatus;

/* Collection completeness and guest outcome usability are independent. Keep
 * the first bounded capacity prefix even if a later representative completes
 * or fails to publish an exit. Never adopt these cursors into parent pools. */
static void snapshot_collection_status_observe(SnapshotCollectionStatus *status,
                                               const SnapshotExitInfo *info,
                                               bool usable)
{
    bool bounded = info != NULL &&
        __atomic_load_n(&info->valid, __ATOMIC_ACQUIRE) != 0 &&
        snapshot_query_cursor_valid(info->query_cursor) &&
        info->query_cursor >= 1 && info->query_cursor < EXPR_QUERY_CAPACITY &&
        snapshot_expr_cursor_valid(info->expr_cursor);
    bool capacity = bounded &&
        ((info->collection_stop_reason == SYMBOLIC_COLLECTION_QUERY_CAPACITY &&
          info->query_cursor == EXPR_QUERY_CAPACITY - 1) ||
         info->collection_stop_reason == SYMBOLIC_COLLECTION_EXPR_CAPACITY);
    if (status->known && status->reason != SYMBOLIC_COLLECTION_COMPLETE) {
        return;
    }
    if (capacity) {
        status->known = true;
        status->reason = info->collection_stop_reason;
        status->query_cursor = info->query_cursor;
        status->expr_cursor = info->expr_cursor;
    } else if (!bounded || !usable ||
               info->collection_stop_reason != SYMBOLIC_COLLECTION_COMPLETE) {
        status->unknown = true;
    } else {
        status->known = true;
        status->reason = SYMBOLIC_COLLECTION_COMPLETE;
        status->query_cursor = info->query_cursor;
        status->expr_cursor = info->expr_cursor;
    }
}

static void snapshot_collection_status_publish(
    const SnapshotCollectionStatus *status)
{
    if (status->known &&
        (status->reason != SYMBOLIC_COLLECTION_COMPLETE || !status->unknown)) {
        symbolic_publish_collection_status(status->reason,
                                           status->query_cursor,
                                           status->expr_cursor);
        return;
    }
    /* A last child's sidecar cannot stand in for the entire request when any
     * representative was unknown. Absence is the version-1 unknown result. */
    const char *path = getenv("SYMBOLIC_COLLECTION_STATUS_FILE");
    if (path != NULL && path[0] != '\0' && unlink(path) != 0 && errno != ENOENT) {
        log_msg("[snapshot] [collection-status] [error unlink] [errno %d]\n",
                errno);
        exit_with_status(1);
    }
}

static void snapshot_log_cursor_indices(const SnapshotExitInfo *info) {
    log_msg("[snapshot] [cursors] [query_cursor %ld] [expr_cursor %ld]\n",
            snapshot_query_cursor_index(info),
            snapshot_expr_cursor_index(info));
}

static void snapshot_exit_info_set_reason(SnapshotExitInfo *info, const char *reason) {
    if (!info) return;
    if (!reason) {
        info->description[0] = '\0';
        return;
    }
    g_strlcpy(info->description, reason, SNAPSHOT_EXIT_DESC_LEN);
}

QEMU_NORETURN void snapshot_stop_collection(SymbolicCollectionStopReason reason)
{
    if (reason != SYMBOLIC_COLLECTION_QUERY_CAPACITY &&
        reason != SYMBOLIC_COLLECTION_EXPR_CAPACITY) {
        log_msg("[snapshot] [collection-stop] [error invalid-reason]\n");
        exit_with_status(1);
        abort();
    }
    /* No snapshot parent will publish a suffix on a pre-entry cutoff. The
     * solver must see the missing-window fallback even in a reused run dir. */
    if (!forkserver_installed) {
        snapshot_load_binradar_env();
        if (binradar_forkserver_enable && binradar_query_window_file &&
            unlink(binradar_query_window_file) != 0 && errno != ENOENT) {
            perror("clearing stale query window");
            exit_with_status(1);
        }
    }
    SnapshotExitInfo *info = snapshot_exit_info_ptr();
    if (info != NULL) {
        memset(info, 0, sizeof(*info));
        snapshot_exit_info_capture(
            info, current_cpu != NULL ? current_cpu->env_ptr : NULL);
        info->collection_stop_reason = (uint32_t)reason;
        snapshot_exit_info_set_reason(info,
                                      symbolic_collection_reason_name(reason));
        __atomic_store_n(&info->valid, 1, __ATOMIC_RELEASE);
    }
    log_msg("[snapshot] [collection-stop] [reason %s]\n",
            symbolic_collection_reason_name(reason));
    trace_mem_flush();
    log_msg_flush();
    fflush(NULL);
    /* Do not finalize a guest exit or run parent-owned cleanup in the child.
     * The terminal and sidecar have already been published by the caller. */
    _exit(0);
}

static bool snapshot_exit_info_should_update(const SnapshotExitInfo *info, bool crashed) {
    if (info == NULL) return false;
    if (!info->valid) return true;
    if (info->finding_stopped) return false;
    if (!snapshot_is_binradar() &&
        info->collection_stop_reason != SYMBOLIC_COLLECTION_COMPLETE) {
        return false;
    }
    return crashed;  // Prevent update for exit() after error handling
}

static void dump_coverage_edge_log(gboolean update) {
    return;
    if (coverage_log_edges_cnt == NULL) return;
    GHashTableIter iter;
    gpointer key, value;
    g_hash_table_iter_init(&iter, coverage_log_edges_cnt);
    while (g_hash_table_iter_next(&iter, &key, &value)) {
        CoverageEdge *edge = (CoverageEdge *)key;
        uint64_t *cnt = (uint64_t *)value;
        if (update) {
            trace_mem("[cov] [update] [from %lx] [to %lx] [cnt %lu]\n", edge->from, edge->to, *cnt);
        } else {
            trace_mem("[cov] [base] [from %lx] [to %lx] [cnt %lu]\n", edge->from, edge->to, *cnt);
        }
    }
    if (!update) {
        g_hash_table_destroy(coverage_log_edges_cnt);
        coverage_log_edges_cnt = NULL;
    }
}

static void snapshot_emit_fault_reference(const SnapshotExitInfo *info)
{
    const char *source;
    bool valid;

    if (info == NULL) return;
    valid = info->fault_reference_valid != 0 &&
        (info->fault_reference_source ==
             SNAPSHOT_FAULT_REFERENCE_GUEST_SIGNAL ||
         info->fault_reference_source ==
             SNAPSHOT_FAULT_REFERENCE_PROVENANCE_ACCESS ||
         info->fault_reference_source ==
             SNAPSHOT_FAULT_REFERENCE_SYSCALL_REQUEST);
    source = valid ? snapshot_fault_reference_source_name(
        info->fault_reference_source) : "unavailable";
    char image[65];
    ProvenanceFaultSite site = valid ? info->fault_site : (ProvenanceFaultSite){0};
    snapshot_fault_site_image_text(&site, image);
    char callee[65], row[512];
    const ProvenanceFaultSite *callee_site = &info->fault_callee_site;
    snapshot_fault_site_image_text(callee_site, callee);
    g_snprintf(row, sizeof(row),
               "[snapshot] [fault-reference] [version 4] [valid %s] "
               "[source %s] [address %lx] [image %s] [image-offset %" PRIx64 "] "
               "[signal %d] [callee-image %s] [callee-offset %" PRIx64 "]\n",
               valid ? "true" : "false", source, valid ? info->fault_addr : 0ul,
               image, site.valid ? site.image_offset : 0, valid ? info->fault_signal : 0,
               valid ? callee : "none", valid && callee_site->valid ? callee_site->image_offset : 0);
    log_msg("%s", row);

    if (binradar_probe_file != NULL) {
        FILE *fp = fopen(binradar_probe_file, "a");
        if (fp == NULL) {
            fprintf(stderr, "Failed to open binradar probe file: %s\n",
                    binradar_probe_file);
        } else {
            fputs(row, fp);
            fclose(fp);
        }
    }
}

static void snapshot_emit_crash_rows(const SnapshotExitInfo *info)
{
    if (info == NULL) return;
    snapshot_emit_fault_reference(info);
    log_msg("[snapshot] [fault-address] [guest_fault_addr %lx] "
            "[host_fault_addr %lx] [guest_pc %lx]\n",
            info->guest_fault_addr, info->host_fault_addr, info->guest_pc);
    if (info->finding_stopped) {
        log_msg("[snapshot] [finding-stop] [version 1] "
                "[process-outcome unknown] [entrypoint-hit %lu]\n",
                binradar_entrypoint_hit_count);
    } else {
        log_msg("[snapshot] [exit] [crash] [entrypoint-hit %lu]\n",
                binradar_entrypoint_hit_count);
    }
    snapshot_log_cursor_indices(info);
    log_msg("[snapshot] [crash] [hit-count %lu] [reason %s] "
            "[guest_pc %lx] [guest_cs_base %lx] [fault_addr %lx] "
            "[host_fault_addr %lx]\n",
            binradar_entrypoint_hit_count, info->description,
            info->guest_pc, info->guest_cs_base, info->fault_addr,
            info->host_fault_addr);
    if (binradar_manager) {
        int patch_id = binradar_cache_patch_id(binradar_manager, -1);
        int iter = binradar_cache_iteration(binradar_manager, -1);
        log_msg("[binradar] [crash] [iter %d] [patch %d] [guest_pc %lx] "
                "[guest_cs_base %lx] [fault_addr %lx] "
                "[host_fault_addr %lx] [reason %s]\n",
                iter, patch_id, info->guest_pc, info->guest_cs_base,
                info->fault_addr, info->host_fault_addr, info->description);
    }
    if (binradar_probe_file != NULL) {
        FILE *fp = fopen(binradar_probe_file, "a");
        if (fp == NULL) {
            fprintf(stderr, "Failed to open binradar probe file: %s\n",
                    binradar_probe_file);
        } else {
            if (info->finding_stopped) {
                fprintf(fp, "[snapshot] [finding-stop] [version 1] "
                        "[process-outcome unknown] [entrypoint-hit %lu]\n",
                        binradar_entrypoint_hit_count);
            }
            fprintf(fp, "[snapshot] [crash] [hit-count %lu] [reason %s] "
                    "[guest_pc %lx] [guest_cs_base %lx] "
                    "[fault_addr %lx] [host_fault_addr %lx]\n",
                    binradar_entrypoint_hit_count, info->description,
                    info->guest_pc, info->guest_cs_base, info->fault_addr,
                    info->host_fault_addr);
            fclose(fp);
        }
    }
    dump_coverage_edge_log(true);
}

static void snapshot_record_guest_crash_with_reference(
    CPUArchState *cpu_env, int target_signal, int host_signal, int si_code,
    uintptr_t host_fault_addr, const char *reason,
    SnapshotFaultReferenceSource reference_source, target_ulong reference_addr,
    const ProvenanceFaultSite *reference_site)
{
    SnapshotExitInfo *info;

    snapshot_load_binradar_env();
    info = snapshot_exit_info_ptr();
    if (!snapshot_exit_info_should_update(info, true)) return;
    info->valid = 0;
    info->crashed = 1;
    info->target_signal = target_signal;
    info->host_signal = host_signal;
    info->si_code = si_code;
    info->exit_code = (host_signal > 0) ? (128 + host_signal) : -target_signal;
    info->host_fault_addr = host_fault_addr;
    /* For a signal the incoming address is si_addr, not an instruction
     * identity. Keep it diagnostic-only before resolving the guest PC. */
    info->guest_fault_addr = reference_source == SNAPSHOT_FAULT_REFERENCE_GUEST_SIGNAL
        ? reference_addr : 0;
    snapshot_exit_info_capture(info, cpu_env);
    ProvenanceFaultSite resolved_site = {0};
    if (reference_source == SNAPSHOT_FAULT_REFERENCE_GUEST_SIGNAL) {
        reference_addr = info->guest_pc;
        reference_site = &resolved_site;
        if (!provenance_signal_reference_pc(cpu_env, reference_addr,
                                            &reference_addr) ||
            !provenance_memcheck_site(reference_addr, &resolved_site)) {
            reference_source = SNAPSHOT_FAULT_REFERENCE_UNAVAILABLE;
        }
    }
    /* Published provenance findings have already resolved their identity;
     * site.valid=false there is a proven main reference, including PC zero. */
    ProvenanceFaultSite callee = {0};
    if (reference_source == SNAPSHOT_FAULT_REFERENCE_GUEST_SIGNAL && !resolved_site.valid) {
        provenance_memcheck_callee_site(info->guest_pc, &callee);
    }
    snapshot_exit_info_set_fault_reference(info, reference_source,
                                           reference_addr, reference_site,
                                           target_signal, &callee);
    char buffer[SNAPSHOT_EXIT_DESC_LEN];
    const char *base = reason ? reason : "unhandled signal";
    const char *host_name = (host_signal > 0) ? strsignal(host_signal) : NULL;
    if (host_name) {
        g_snprintf(buffer, sizeof(buffer), "%s (host=%s[%d], target=%d)",
                   base, host_name, host_signal, target_signal);
    } else {
        g_snprintf(buffer, sizeof(buffer), "%s (host=%d, target=%d)",
                   base, host_signal, target_signal);
    }
    snapshot_exit_info_set_reason(info, buffer);
    __atomic_store_n(&info->valid, 1, __ATOMIC_RELEASE);
    snapshot_emit_crash_rows(info);
}

void snapshot_finding_stop_boundary(void)
{
    /* Never terminate the snapshot owner. Children inherit its pending slot,
     * but both fork paths clear that slot before resuming guest execution. */
    if (!binradar_memcheck_enabled ||
        (forkserver_installed && !afl_fork_child)) return;
    CPUArchState *env = current_cpu != NULL ? current_cpu->env_ptr : NULL;
    if (observation_analysis_enabled) {
        observation_analysis_finding_boundary(env);
        return;
    }
    SnapshotExitInfo *info = snapshot_exit_info_ptr();
    if (info == NULL || (__atomic_load_n(&info->valid, __ATOMIC_ACQUIRE) &&
                         info->crashed)) return;
    /* Avoid copying a finding on the overwhelmingly common no-finding path. */
    PendingProvenanceFault *pending = &shared_trace_data->prov_pending_fault;
    if (!__atomic_load_n(&pending->tagged.ready, __ATOMIC_ACQUIRE) &&
        !__atomic_load_n(&pending->fallback.ready, __ATOMIC_ACQUIRE)) return;
    ProvPublishedFinding fault;
    if (!provenance_snapshot_pending_finding(&fault)) return;

    symbolic_finish_observation();
    provenance_report_pending_finding();
    memset(info, 0, sizeof(*info));
    info->crashed = 1;
    info->finding_stopped = 1;
    snapshot_exit_info_capture(info, env);
    ProvenanceFaultSite callee = {0};
    if (!fault.payload.site.valid) {
        provenance_memcheck_callee_site(fault.payload.actual_pc, &callee);
    }
    snapshot_exit_info_set_fault_reference(
        info, snapshot_fault_reference_source_for_finding(&fault.payload),
        fault.payload.access_pc, &fault.payload.site, 0, &callee);
    g_snprintf(info->description, sizeof(info->description), "oracle violation: %s",
               provenance_fault_reason());
    /* Flush every worker-owned stream before authorizing the observation.
     * Parent-side drains still independently validate BRCH/text agreement. */
    trace_mem_flush();
    log_msg_flush();
    if (fflush(NULL) != 0) _exit(1);
    __atomic_store_n(&info->valid, 1, __ATOMIC_RELEASE);
    snapshot_emit_crash_rows(info);
    log_msg_flush();
    /* No guest-exit hooks, no parent-owned cleanup, and no invented signal. */
    _exit(0);
}

void snapshot_record_guest_normal_exit(CPUArchState *cpu_env, int exit_code, const char *reason) {
    /* An exit syscall is also a safe boundary. A real signal already recorded
     * above wins; an admitted finding never becomes a fabricated SIGSEGV. */
    snapshot_finding_stop_boundary();
    provenance_report_pending_finding();

    SnapshotExitInfo *info = snapshot_exit_info_ptr();
    if (!snapshot_exit_info_should_update(info, false)) return;
    info->valid = 0;
    info->crashed = 0;
    info->exit_code = exit_code;
    snapshot_exit_info_capture(info, cpu_env);
    snapshot_exit_info_set_fault_reference(
        info, SNAPSHOT_FAULT_REFERENCE_UNAVAILABLE, 0, NULL, 0, NULL);
    snapshot_exit_info_set_reason(info, reason ? reason : "normal_exit");
    __atomic_store_n(&info->valid, 1, __ATOMIC_RELEASE);
	log_msg("[snapshot] [exit] [normal] [entrypoint-hit %lu]\n",
	        binradar_entrypoint_hit_count);
	snapshot_log_cursor_indices(info);
    if (binradar_manager) {
        int patch_id = binradar_cache_patch_id(binradar_manager, -1);
        int iter = binradar_cache_iteration(binradar_manager, -1);
        log_msg("[binradar] [normal] [iter %d] [patch %d] [guest_pc %lx] [guest_cs_base %lx] [reason %s]\n",
                  iter, patch_id, info->guest_pc, info->guest_cs_base, reason ? reason : "normal_exit");
    }
    
    dump_coverage_edge_log(true);
}

void snapshot_record_guest_crash(CPUArchState *cpu_env, int target_signal,
                                 int host_signal, int si_code,
                                 target_ulong fault_addr,
                                 uintptr_t host_fault_addr,
                                 const char *reason)
{
    snapshot_record_guest_crash_with_reference(
        cpu_env, target_signal, host_signal, si_code, host_fault_addr, reason,
        target_signal > 0 ? SNAPSHOT_FAULT_REFERENCE_GUEST_SIGNAL
                          : SNAPSHOT_FAULT_REFERENCE_UNAVAILABLE,
        fault_addr, NULL);
}

static bool reserve_read_access_index(uint32_t *counter, uint32_t capacity,
                                      uint32_t *index_out) {
    uint32_t current = __atomic_load_n(counter, __ATOMIC_RELAXED);
    for (;;) {
        if (current >= capacity) {
            return false;
        }
        uint32_t next = current + 1;
        if (__atomic_compare_exchange_n(counter, &current, next, false,
                                        __ATOMIC_RELAXED,
                                        __ATOMIC_RELAXED)) {
            *index_out = current;
            return true;
        }
    }
}

static void remove_read_access_primitive(uintptr_t addr) {
    if (g_read_access_tainted_primitives == NULL) return;
    OrderedMapEntry *entry = ordered_map_lookup(g_read_access_tainted_primitives, addr);
    if (entry == NULL) return;
    // Remove from queue
    int idx_to_remove = entry->shared_index;
    g_queue_delete_link(g_read_access_tainted_primitives->queue, entry->node);
    uint32_t count = __atomic_load_n(&shared_trace_data->prim_idx,
                                     __ATOMIC_RELAXED);
    if (idx_to_remove < 0 || count == 0 ||
        count > MAX_PRIMITIVE_ACCESS || (uint32_t)idx_to_remove >= count) {
        /* Never underflow the published count or index the fixed array
         * from inconsistent ordered-map state. */
        shared_trace_data->prim_overflow = 1;
        trace_mem("[rpi] ERROR! remove primitive failed! idx %d count %u\n",
                  idx_to_remove, count);
        g_hash_table_remove(g_read_access_tainted_primitives->table,
                            GSIZE_TO_POINTER(addr));
        return;
    }
    uint32_t last_idx = count - 1;
    __atomic_store_n(&shared_trace_data->prim_idx, last_idx,
                     __ATOMIC_RELAXED);
    if ((uint32_t)idx_to_remove < last_idx) {
        PrimitiveAccess *src = &shared_trace_data->primitives[last_idx];
        PrimitiveAccess *dst = &shared_trace_data->primitives[idx_to_remove];
        *dst = *src;
        OrderedMapEntry *moved_entry = ordered_map_lookup(g_read_access_tainted_primitives, dst->addr);
        if (moved_entry != NULL) {
            moved_entry->shared_index = idx_to_remove;
            moved_entry->data = dst;
        }
        memset(src, 0, sizeof(PrimitiveAccess));
    } else {
        memset(&shared_trace_data->primitives[idx_to_remove], 0,
               sizeof(PrimitiveAccess));
    }
    g_hash_table_remove(g_read_access_tainted_primitives->table, GSIZE_TO_POINTER(addr));
}

static void snapshot_mutation_read_witness_disarm(void)
{
    memset(&snapshot_child_read_witness, 0,
           sizeof(snapshot_child_read_witness));
    snapshot_child_read_witness_epoch = 0;
    snapshot_child_read_witness_armed = false;
}

static void snapshot_mutation_read_witness_arm(
    const SnapshotMutationPlan *plan)
{
    const SnapshotMutationReadWitnessDescriptor *witness;
    bool planned_value_found = false;

    snapshot_mutation_read_witness_disarm();
    if (plan == NULL || snapshot_mutation_baseline == NULL ||
        !plan->source_valid || !plan->source_retained ||
        !plan->read_witness_applicable ||
        plan->source_kind != SNAPSHOT_MUTATION_SOURCE_PRIMITIVE ||
        plan->source_epoch != snapshot_mutation_baseline->run_epoch ||
        !plan->read_witness.valid || shared_trace_data == NULL) {
        return;
    }
    witness = &plan->read_witness;
    if (witness->baseline_epoch != snapshot_mutation_baseline->run_epoch ||
        witness->lane != SNAPSHOT_MUTATION_LANE_PRIMITIVE ||
        witness->width == 0 || witness->width > sizeof(witness->expected_bytes)) {
        return;
    }
    for (uint32_t i = 0; i < plan->num_mods; i++) {
        const SnapshotMutationWrite *write = &plan->mods[i];
        if (write->addr == witness->addr && write->size == witness->width &&
            write->kind == SNAPSHOT_MUTATION_BYTES &&
            memcmp(write->value, witness->expected_bytes,
                   witness->width) == 0) {
            if (planned_value_found) return;
            planned_value_found = true;
        }
    }
    if (!planned_value_found) return;

    snapshot_child_read_witness = *witness;
    snapshot_child_read_witness_epoch = shared_trace_data->run_epoch;
    snapshot_child_read_witness_armed = true;
}

static void snapshot_mutation_read_witness_observe(
    SnapshotMutationLane lane, uint64_t access_id, uintptr_t pc,
    target_ulong addr, uint32_t width, uint64_t epoch,
    const uint8_t *loaded_bytes)
{
    if (!snapshot_child_read_witness_armed || shared_trace_data == NULL ||
        loaded_bytes == NULL ||
        epoch != snapshot_child_read_witness_epoch ||
        snapshot_child_read_witness.lane != lane ||
        snapshot_child_read_witness.access_id != access_id ||
        snapshot_child_read_witness.pc != pc ||
        snapshot_child_read_witness.addr != addr ||
        snapshot_child_read_witness.width != width) {
        return;
    }

    uint32_t state = __atomic_load_n(
        &shared_trace_data->mutation_read_witness.state, __ATOMIC_ACQUIRE);
    if (state == SNAPSHOT_MUTATION_READ_WITNESS_UNKNOWN) {
        uint32_t expected = SNAPSHOT_MUTATION_READ_WITNESS_UNKNOWN;
        if (__atomic_compare_exchange_n(
                &shared_trace_data->mutation_read_witness.state, &expected,
                SNAPSHOT_MUTATION_READ_WITNESS_WRITING, false,
                __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE)) {
            uint32_t result = memcmp(loaded_bytes,
                                     snapshot_child_read_witness.expected_bytes,
                                     width) == 0
                ? SNAPSHOT_MUTATION_READ_WITNESS_MATCHED_VALUE
                : SNAPSHOT_MUTATION_READ_WITNESS_DIFFERENT_VALUE;
            expected = SNAPSHOT_MUTATION_READ_WITNESS_WRITING;
            (void)__atomic_compare_exchange_n(
                &shared_trace_data->mutation_read_witness.state, &expected,
                result, false, __ATOMIC_RELEASE, __ATOMIC_RELAXED);
            return;
        }
        state = expected;
    }
    if (state == SNAPSHOT_MUTATION_READ_WITNESS_WRITING ||
        state == SNAPSHOT_MUTATION_READ_WITNESS_MATCHED_VALUE ||
        state == SNAPSHOT_MUTATION_READ_WITNESS_DIFFERENT_VALUE) {
        __atomic_store_n(&shared_trace_data->mutation_read_witness.state,
                         SNAPSHOT_MUTATION_READ_WITNESS_AMBIGUOUS,
                         __ATOMIC_RELEASE);
    }
}

static SnapshotReadToken add_read_access_pointer(CPUArchState *env,
                                                 uintptr_t addr,
                                                 uintptr_t target,
                                                 uintptr_t pc,
                                                 uint64_t access_id,
                                                 const uint8_t *observed,
                                                 uint32_t observed_size) {
    SnapshotReadToken token = {0};
    if (shared_trace_data == NULL) return token;
    if (g_read_access_pointers == NULL) g_read_access_pointers = ordered_map_init(MAX_POINTER_ACCESS);
    OrderedMapEntry *entry = ordered_map_insert(g_read_access_pointers, addr, NULL);
    PointerAccess *ptr = NULL;
    if (entry->shared_index < 0) {
        uint32_t new_index;
        if (reserve_read_access_index(&shared_trace_data->ptr_idx,
                                      MAX_POINTER_ACCESS, &new_index)) {
            entry->shared_index = (int)new_index;
            ptr = &shared_trace_data->pointers[new_index];
        }
    } else if (entry->shared_index < MAX_POINTER_ACCESS) {
        ptr = &shared_trace_data->pointers[entry->shared_index];
    }
    if (ptr == NULL) {
        /* Sticky: typed consumption must not run on an over-cap record
         * set.  The generic mutation path still exits with the previous
         * behavior. */
        shared_trace_data->ptr_overflow = 1;
        trace_mem("[rpo] ptr shared_index error!!! %d\n", entry->shared_index);
        exit_with_status(1);
    }
    ptr->addr = addr;
    ptr->target = target;
    ptr->pc = pc;
    ptr->access_id = access_id;
    ptr->run_epoch = shared_trace_data->run_epoch;
    ptr->expr = NULL;
    /* A replaced record never carries symbolic metadata from the
     * previous occupant: the event token that named it is invalid. */
    memset(ptr->observed_read_bytes, 0, sizeof(ptr->observed_read_bytes));
    ptr->observed_read_valid = 0;
    ptr->root_extension = SNAPSHOT_MUTATION_ROOT_IDENTITY;
    ptr->expr_index = -1;
    ptr->query_index = -1;
    /* The successful child load supplies the physical bytes.  They are copied
     * here, at record-write time, so a later finalization cannot be confused
     * by a rewritten cell. */
    if (observed != NULL && observed_size >= 1 &&
        observed_size <= sizeof(ptr->observed_read_bytes)) {
        memcpy(ptr->observed_read_bytes, observed, observed_size);
        ptr->observed_read_valid = 1;
    }
    /* Stage 7.1: refresh locators on every write so a replaced record
     * never carries a stale identity.  Capture failure leaves the
     * locator zeroed (valid == 0); the record stays generic-eligible. */
    memset(&ptr->cell, 0, sizeof(ptr->cell));
    memset(&ptr->target_ref, 0, sizeof(ptr->target_ref));
    if (osprey_collect_enabled && g_osprey_ctx != NULL) {
        osprey_capture_chunk_ref(env, (target_ulong)addr,
                                 (target_ulong)sizeof(target_ulong),
                                 &ptr->cell);
        if (target != 0) {
            osprey_capture_address_ref(env, (target_ulong)target,
                                       &ptr->target_ref);
        }
    }
    entry->data = ptr;
    trace_mem("[rpo] [addr %lx] [target %lx] [pc %lx] [index %d] [id %ld]\n",
              addr, target, pc, entry->shared_index, ptr->access_id);
    token.run_epoch = ptr->run_epoch;
    token.access_id = ptr->access_id;
    token.slot = (uint32_t)entry->shared_index;
    token.lane = SNAPSHOT_READ_LANE_POINTER;
    token.valid = 1;
    return token;
}

static SnapshotReadToken add_read_access_primitive(CPUArchState *env,
                                                   uintptr_t addr,
                                                   int size, uintptr_t pc,
                                                   uint64_t access_id,
                                                   const uint8_t *observed,
                                                   uint32_t observed_size) {
    SnapshotReadToken token = {0};
    if (shared_trace_data == NULL) return token;
    if (g_read_access_pointers) {
        uintptr_t aligned_addr = addr & ~(uintptr_t)0x07;
        OrderedMapEntry *ptr_entry = ordered_map_lookup(g_read_access_pointers, aligned_addr);
        if (ptr_entry != NULL) {
            remove_read_access_primitive(addr);
            return token;
        }
    }
    if (g_read_access_tainted_primitives == NULL) g_read_access_tainted_primitives = ordered_map_init(MAX_PRIMITIVE_ACCESS);
    PrimitiveAccess *prim = NULL;
    OrderedMapEntry *entry = ordered_map_insert(g_read_access_tainted_primitives, addr, NULL);
    if (entry->shared_index < 0) {
        uint32_t new_index;
        if (reserve_read_access_index(&shared_trace_data->prim_idx,
                                      MAX_PRIMITIVE_ACCESS, &new_index)) {
            entry->shared_index = (int)new_index;
            prim = &shared_trace_data->primitives[new_index];
        }
    } else if (entry->shared_index < MAX_PRIMITIVE_ACCESS) {
        prim = &shared_trace_data->primitives[entry->shared_index];
    }
    if (prim == NULL) {
        /* Sticky: see add_read_access_pointer. */
        shared_trace_data->prim_overflow = 1;
        trace_mem("[rpo] prim shared_index error!!! %d\n", entry->shared_index);
        exit_with_status(1);
    }
    prim->addr = addr;
    prim->size = size;
    prim->pc = pc;
    prim->access_id = access_id;
    prim->run_epoch = shared_trace_data->run_epoch;
    prim->expr = NULL;
    /* See add_read_access_pointer: a replaced record carries no symbolic
     * metadata, so a token captured from the previous occupant cannot be
     * finalized against it. */
    memset(prim->observed_read_bytes, 0, sizeof(prim->observed_read_bytes));
    prim->observed_read_valid = 0;
    prim->root_extension = SNAPSHOT_MUTATION_ROOT_IDENTITY;
    prim->expr_index = -1;
    prim->query_index = -1;
    /* See add_read_access_pointer: the successful child load supplies the
     * physical bytes at record-write time. */
    if (observed != NULL && observed_size >= 1 &&
        observed_size <= sizeof(prim->observed_read_bytes)) {
        memcpy(prim->observed_read_bytes, observed, observed_size);
        prim->observed_read_valid = 1;
    }
    /* Stage 7.1: refresh the cell locator (see add_read_access_pointer). */
    memset(&prim->cell, 0, sizeof(prim->cell));
    if (osprey_collect_enabled && g_osprey_ctx != NULL) {
        osprey_capture_chunk_ref(env, (target_ulong)addr,
                                 (target_ulong)size, &prim->cell);
    }
    entry->data = prim;
    trace_mem("[rpi] [addr %lx] [size %d] [pc %lx] [index %d] [id %ld]\n",
              addr, size, pc, entry->shared_index, prim->access_id);
    token.run_epoch = prim->run_epoch;
    token.access_id = prim->access_id;
    token.slot = (uint32_t)entry->shared_index;
    token.lane = SNAPSHOT_READ_LANE_PRIMITIVE;
    token.valid = 1;
    return token;
}

/* Finalize a retained read once the load's machine-width root expression and
 * the admitted BINRADAR_CONCRETIZATION query are both known.  Every field of
 * the token must still name the same record: a replacement, a lane change, an
 * LRU slot move, or a new run epoch makes the token stale and the caller
 * abstains.  The observed bytes stay as captured by the record writer. */
bool snapshot_finalize_read_token(SnapshotReadToken token,
                                  int64_t expr_index, int64_t query_index,
                                  SnapshotRootExtension root_extension) {
    if (!forkserver_installed || shared_trace_data == NULL || !token.valid ||
        expr_index < 0 || query_index < 0 ||
        (query_queue != NULL && next_query != NULL &&
         query_index >= (int64_t)(next_query - query_queue)) ||
        (root_extension != SNAPSHOT_ROOT_IDENTITY &&
         root_extension != SNAPSHOT_ROOT_ZEXT &&
         root_extension != SNAPSHOT_ROOT_SEXT)) {
        return false;
    }
    if (token.run_epoch != shared_trace_data->run_epoch) return false;

    if (token.lane == SNAPSHOT_READ_LANE_POINTER &&
        token.slot < MAX_POINTER_ACCESS) {
        PointerAccess *ptr = &shared_trace_data->pointers[token.slot];
        if (ptr->access_id == token.access_id &&
            ptr->run_epoch == token.run_epoch) {
            ptr->expr_index = expr_index;
            ptr->query_index = query_index;
            ptr->root_extension = (uint8_t)root_extension;
            return true;
        }
        return false;
    }
    if (token.lane == SNAPSHOT_READ_LANE_PRIMITIVE &&
        token.slot < MAX_PRIMITIVE_ACCESS) {
        PrimitiveAccess *prim = &shared_trace_data->primitives[token.slot];
        if (prim->access_id == token.access_id &&
            prim->run_epoch == token.run_epoch) {
            prim->expr_index = expr_index;
            prim->query_index = query_index;
            prim->root_extension = (uint8_t)root_extension;
            return true;
        }
    }
    return false;
}

bool is_valid_address(target_ulong addr, bool for_snapshot) {
    if (g_snapshot.pages == NULL) {
        trace_mem("ERROR! No valid pages\n");
        return false;
    }
    if (for_snapshot && g_hash_table_size(g_snapshot.pages) == 0) {
        return false;
    }
    target_ulong page = addr & SNAPSHOT_PAGE_MASK;
    SnapshotPageInfo *info = g_hash_table_lookup(g_snapshot.pages, GSIZE_TO_POINTER(page));
    if (info != NULL) {
        if (for_snapshot) {
            // Valid only if it has write permission
            return (info->perms & PAGE_WRITE) != 0;
        } else {
            return true;
        }
    }
    if (!for_snapshot) {
        return page_get_flags(addr) & PAGE_VALID;
    }
    return false;
}

// static GHashTable *get_pointer_access_table(void) {
//     if (g_pointer_access == NULL) {
//         g_pointer_access = g_hash_table_new_full(g_int64_hash, g_int64_equal, NULL, g_free);
//     }
//     return g_pointer_access;
// }

// static void access_pointer(target_ulong addr, target_ulong value, bool is_read) {
//     GHashTable *pointer_access = get_pointer_access_table();
//     if (is_read) {
//         trace_mem("%lx\n", (uintptr_t)pointer_access);
//     }
// }

static GArray *get_pending_allocs(void) {
    if (pending_allocs == NULL) {
        pending_allocs = g_array_new(FALSE, FALSE, sizeof(PendingAlloc));
    }
    return pending_allocs;
}

void snapshot_trace_pending_allocs(target_ulong size, target_ulong pc) {
    GArray *stack = get_pending_allocs();
    PendingAlloc alloc = {true, size, pc};
    g_array_append_val(stack, alloc);
    trace_mem("[alloc] [temp] [size %lx] [pc %lx]\n", size, pc);
}

PendingAlloc snapshot_trace_get_pending_allocs(target_ulong pc) {
    GArray *stack = get_pending_allocs();
    PendingAlloc result = {false, 0, 0};
    if (stack->len == 0) {
        // This should not happen
        return result;
    }
    result = g_array_index(stack, PendingAlloc, stack->len - 1);
    if (result.pc != pc) {
        result = (PendingAlloc){false, 0, 0};
        return result;
    }
    g_array_set_size(stack, stack->len - 1);
    return result;
}

static gint compare_regions(gconstpointer a, gconstpointer b, gpointer user_data) {
    const SnapshotMemRegion *ra = (const SnapshotMemRegion *)a;
    const SnapshotMemRegion *rb = (const SnapshotMemRegion *)b;
    if (ra->base < rb->base) return -1;
    if (ra->base > rb->base) return 1;
    return 0;
}

static gint compare_regions_ptr(gconstpointer a, gconstpointer b) {
    const SnapshotMemRegion *ra = *(const SnapshotMemRegion **)a;
    const SnapshotMemRegion *rb = *(const SnapshotMemRegion **)b;
    if (ra->base < rb->base) return -1;
    if (ra->base > rb->base) return 1;
    return 0;
}

static int check_addr_in_region(SnapshotMemRegion *mr, target_ulong addr) {
    if (mr->is_stack) {
        /* Stack grows downward: region is [base - size, base]. */
        if (mr->size != 0) {
            if (addr > mr->base) {
                return 1;
            }
            if (addr + mr->size >= mr->base) {
                return 0;
            }
            return -1;
        }

        /* size unknown: accept a lazy window below (or at) base */
        if (mr->base >= addr && mr->base - addr <= SNAPSHOT_STACK_LAZY_WINDOW) {
            return 0;
        }
        return (addr > mr->base) ? 1 : -1;
    }
    /* Heap/global regions are half-open: [base, base+size).  An access
     * exactly at base+size (one-past-end) is NOT inside. */
    if (mr->base + mr->size <= addr) return -1;
    if (mr->base > addr) return 1;
    return 0;
}

static target_ulong dyn_frame_low(const DynStackFrame *frame) {
    return frame ? frame->min_sp : 0;
}

static target_ulong dyn_frame_high(const DynStackFrame *frame) {
    return frame ? frame->entry_sp : 0;
}

static void dyn_frame_sync_region(DynStackFrame *frame) {
    if (frame == NULL) {
        return;
    }
    frame->region.is_heap = false;
    frame->region.is_stack = true;
    frame->region.base = frame->entry_sp;
    frame->region.size = frame->entry_sp >= frame->min_sp
        ? frame->entry_sp - frame->min_sp
        : 0;
    frame->region.pc = frame->frame_id;
}

static DynStackFrame *dyn_stack_top(void) {
    if (mr_manager.stack_data == NULL || mr_manager.stack_data->len == 0) {
        return NULL;
    }
    return g_array_index(mr_manager.stack_data, DynStackFrame *,
                         mr_manager.stack_data->len - 1);
}

static void dyn_stack_update_summary(void) {
    mr_manager.stack_region.is_heap = false;
    mr_manager.stack_region.is_stack = true;
    mr_manager.stack_region.pc = 0;

    if (mr_manager.stack_data == NULL || mr_manager.stack_data->len == 0) {
        mr_manager.stack_region.base = 0;
        mr_manager.stack_region.size = 0;
        return;
    }

    target_ulong high = 0;
    target_ulong low = (target_ulong)-1;
    for (guint i = 0; i < mr_manager.stack_data->len; i++) {
        DynStackFrame *frame = g_array_index(mr_manager.stack_data,
                                             DynStackFrame *, i);
        if (frame == NULL) {
            continue;
        }
        dyn_frame_sync_region(frame);
        if (frame->entry_sp > high) {
            high = frame->entry_sp;
        }
        if (frame->min_sp < low) {
            low = frame->min_sp;
        }
    }

    if (high == 0 || low == (target_ulong)-1 || low > high) {
        mr_manager.stack_region.base = 0;
        mr_manager.stack_region.size = 0;
        return;
    }
    mr_manager.stack_region.base = high;
    mr_manager.stack_region.size = high - low;
}

static bool dyn_frame_contains_access(const DynStackFrame *frame,
                                      target_ulong addr,
                                      target_ulong size) {
    if (frame == NULL || size == 0) {
        return false;
    }
    target_ulong end = addr + size;
    if (end < addr) {
        return false;
    }
    return addr >= dyn_frame_low(frame) && end <= dyn_frame_high(frame);
}

static bool dyn_frame_can_grow_for_access(const DynStackFrame *frame,
                                          target_ulong addr,
                                          target_ulong size) {
    if (frame == NULL || size == 0) {
        return false;
    }
    target_ulong end = addr + size;
    if (end < addr || end > frame->entry_sp || addr >= frame->min_sp) {
        return false;
    }
    return frame->min_sp - addr <= SNAPSHOT_STACK_LAZY_WINDOW;
}

static void dyn_stack_check_invariants(const char *where) {
    if (mr_manager.stack_data == NULL) {
        return;
    }

    for (guint i = 0; i < mr_manager.stack_data->len; i++) {
        DynStackFrame *frame = g_array_index(mr_manager.stack_data,
                                             DynStackFrame *, i);
        if (frame == NULL) {
            trace_mem("[stack-frame] [invariant-error] [where %s] "
                      "[depth %d] [reason null-frame]\n",
                      where ? where : "unknown", (int)i + 1);
            continue;
        }
        if (frame->frame_id == 0 || frame->min_sp > frame->entry_sp) {
            trace_mem("[stack-frame] [invariant-error] [where %s] "
                      "[fid %lx] [entry-sp %lx] [min-sp %lx] "
                      "[reason bad-frame-range]\n",
                      where ? where : "unknown",
                      (unsigned long)frame->frame_id, frame->entry_sp,
                      frame->min_sp);
        }

        if (i > 0) {
            DynStackFrame *caller = g_array_index(mr_manager.stack_data,
                                                  DynStackFrame *, i - 1);
            if (caller != NULL && caller->min_sp > frame->entry_sp) {
                trace_mem("[stack-frame] [invariant-error] [where %s] "
                          "[caller-fid %lx] [callee-fid %lx] "
                          "[caller-min-sp %lx] [callee-entry-sp %lx] "
                          "[reason caller-does-not-reach-call-sp]\n",
                          where ? where : "unknown",
                          (unsigned long)caller->frame_id,
                          (unsigned long)frame->frame_id,
                          caller->min_sp, frame->entry_sp);
            }
        }
    }
}

static void dyn_frame_grow_to_access(DynStackFrame *frame,
                                     target_ulong addr,
                                     target_ulong size,
                                     const char *reason) {
    if (frame == NULL) {
        return;
    }
    if (addr < frame->min_sp) {
        frame->min_sp = addr;
        frame->imprecise = true;
        dyn_frame_sync_region(frame);
        dyn_stack_update_summary();
        dyn_stack_check_invariants(reason);
        trace_mem("[stack-frame] [grow] [fid %lx] [addr %lx] [size %lx] "
                  "[entry-sp %lx] [min-sp %lx] [reason %s]\n",
                  (unsigned long)frame->frame_id, addr, size,
                  frame->entry_sp, frame->min_sp,
                  reason ? reason : "unknown");
    }
}

static void init_mr_manager(void) {
    mr_manager.stack_region.is_stack = true;
    if (mr_manager.stack_data == NULL) {
        mr_manager.stack_data = g_array_new(FALSE, FALSE, sizeof(DynStackFrame *));
    }
    if (mr_manager.heap_data == NULL) {
        mr_manager.heap_data = g_tree_new_full(
            (GCompareDataFunc)compare_regions,
            NULL,
            g_free,
            NULL
        );
        mr_manager.heap_cache_index = 0;
        for (int i = 0; i < SNAPSHOT_MEM_REG_CACHE; i++) {
            mr_manager.heap_cache[i] = NULL;
        }
    }
    if (mr_manager.global_data == NULL) {
        mr_manager.global_data = g_array_new(FALSE, FALSE, sizeof(SnapshotMemRegion *));
        mr_manager.global_cache_index = 0;
        for (int i = 0; i < SNAPSHOT_MEM_REG_CACHE; i++) {
            mr_manager.global_cache[i] = NULL;
        }
    }
}

static int mr_manager_search_cache(SnapshotMemRegion **mr_cache, target_ulong addr) {
    for (int i = 0; i < SNAPSHOT_MEM_REG_CACHE; i++) {
        SnapshotMemRegion *mr = mr_cache[i];
        if (mr != NULL && check_addr_in_region(mr, addr) == 0) {
            return i;
        }
    }
    return -1;
}

static int mr_manager_new_cache_index(int prev) {
    return (prev + 1) % SNAPSHOT_MEM_REG_CACHE;
}

static void mr_manager_heap_invalidate_cache(target_ulong base) {
    for (int i = 0; i < SNAPSHOT_MEM_REG_CACHE; i++) {
        SnapshotMemRegion *mr = mr_manager.heap_cache[i];
        if (mr != NULL && mr->base == base) {
            mr_manager.heap_cache[i] = NULL;
        }
    }
}

static void mr_manager_update_cache(SnapshotMemRegion **mr_cache, SnapshotMemRegion *target, int index) {
    if (index >= 0 && index < SNAPSHOT_MEM_REG_CACHE && mr_cache != NULL) {
        mr_cache[index] = target;
    }
}

static SnapshotMemRegion *mr_manager_get_cache(SnapshotMemRegion **mr_cache, int index) {
    if (index >= 0 && index < SNAPSHOT_MEM_REG_CACHE && mr_cache != NULL) {
        return mr_cache[index];
    }
    return NULL;
}

static void mr_manager_heap_insert(SnapshotMemRegion *mr) {
    /* Cache entries borrow the key. Replace both key and value together:
     * g_tree_insert frees the incoming key on a duplicate base, which would
     * leave its identical value dangling. */
    mr_manager_heap_invalidate_cache(mr->base);
    g_tree_replace(mr_manager.heap_data, mr, mr);
}


static gint search_region(gconstpointer a, gconstpointer b) {
    const SnapshotMemRegion *region = (const SnapshotMemRegion *)a;
    const target_ulong addr = *(const target_ulong *)b;
    if (addr < region->base) return -1;
    if (addr >= region->base + region->size) return 1;
    return 0;
}

static SnapshotMemRegion *mr_manager_heap_search(target_ulong addr) {
    int query_result = mr_manager_search_cache(mr_manager.heap_cache, addr);
    SnapshotMemRegion *mr = mr_manager_get_cache(mr_manager.heap_cache, query_result);
    // Cache miss
    if (mr == NULL) {
        mr = g_tree_search(mr_manager.heap_data, (GCompareFunc)search_region, &addr);
    }
    if (mr == NULL) {
        // trace_mem("[mr] [heap] [error] failed to search region for [addr %lx]\n", addr);
        return NULL;
    }
    // Update cache
    int new_cache_index = mr_manager_new_cache_index(mr_manager.heap_cache_index);
    mr_manager_update_cache(mr_manager.heap_cache, mr, new_cache_index);
    mr_manager.heap_cache_index = new_cache_index;
    return mr;
}

void snapshot_trace_alloc(target_ulong base, target_ulong size, target_ulong pc) {
    trace_mem("[alloc] [start] [base %lx] [size %lx] [pc %lx]\n", base, size, pc);
    SnapshotMemRegion *obj = g_new(SnapshotMemRegion, 1);
    obj->is_heap = true;
    obj->is_stack = false;
    obj->base = base;
    obj->size = size;
    obj->pc = pc;
    mr_manager_heap_insert(obj);
}

void snapshot_trace_free(target_ulong base, target_ulong pc) {
    trace_mem("[free] [start] [base %lx] [pc %lx]\n", base, pc);
    SnapshotMemRegion query;
    query.base = base;
    query.pc = pc;

    /* Lazily initialize the quarantine queue. */
    if (heap_quarantine == NULL) {
        heap_quarantine = g_queue_new();
    }

    mr_manager_heap_invalidate_cache(base);

    /* Free matches an allocation base, not a containing interval: empty
     * allocations must also retire, and interior pointers must not. Steal
     * transfers the key/value's ownership to the quarantine queue. */
    SnapshotMemRegion *mr = g_tree_lookup(mr_manager.heap_data, &query);
    if (mr != NULL) {
        g_tree_steal(mr_manager.heap_data, mr);
        g_queue_push_tail(heap_quarantine, mr);
        heap_quarantine_bytes += mr->size;
        trace_mem("[free] [quarantine] [base %lx] [size %lx] [pc %lx] [total %lu]\n",
                  base, mr->size, pc, heap_quarantine_bytes);

        /* Evict oldest entries until under the byte cap. */
        while (heap_quarantine_bytes > HEAP_QUARANTINE_MAX_BYTES &&
               !g_queue_is_empty(heap_quarantine)) {
            SnapshotMemRegion *old = g_queue_pop_head(heap_quarantine);
            if (old != NULL) {
                heap_quarantine_bytes -= old->size;
                g_free(old);
            }
        }
    } else {
        trace_mem("[free] [error] [base %lx] [pc %lx] not exist\n", base, pc);
    }
}

static SnapshotMemRegion *mr_manager_stack_search(target_ulong addr,
                                                   target_ulong size) {
    GArray *stack = mr_manager.stack_data;
    DynStackFrame *top;
    if (stack == NULL || stack->len == 0 || size == 0) {
        return NULL;
    }

    target_ulong end = addr + size;
    if (end < addr) {
        return NULL;
    }
    /* Push, pop and growth maintain this envelope.  Heap/global accesses
     * need not walk every frame, but a miss below it can still grow the top
     * frame through the existing lazy window.  Never grow before checking
     * existing frames: an older overlapping frame has precedence. */
    target_ulong high = mr_manager.stack_region.base;
    target_ulong low = high - mr_manager.stack_region.size;
    if (addr < low || end > high) {
        goto grow;
    }

    for (ssize_t i = stack->len - 1; i >= 0; i--) {
        DynStackFrame *frame = g_array_index(stack, DynStackFrame *, i);
        if (frame == NULL) {
            continue;
        }
        if (dyn_frame_contains_access(frame, addr, size)) {
#ifdef SNAPSHOT_STACK_TRACE_VERBOSE
            int64_t off = (int64_t)addr - (int64_t)frame->entry_sp;
            trace_mem("[stack-frame] [lookup] [fid %lx] [addr %lx] "
                      "[off %ld] [size %lx] [depth %d]\n",
                      (unsigned long)frame->frame_id, addr, (long)off,
                      size, (int)i + 1);
#endif
            return &frame->region;
        }
    }

grow:
    top = dyn_stack_top();
    if (dyn_frame_can_grow_for_access(top, addr, size)) {
        dyn_frame_grow_to_access(top, addr, size, "access-below-min-sp");
#ifdef SNAPSHOT_STACK_TRACE_VERBOSE
        int64_t off = (int64_t)addr - (int64_t)top->entry_sp;
        trace_mem("[stack-frame] [lookup-fallback] [fid %lx] [addr %lx] "
                  "[off %ld] [size %lx] [depth %d]\n",
                  (unsigned long)top->frame_id, addr, (long)off,
                  size, stack->len);
#endif
        return &top->region;
    }

#ifdef SNAPSHOT_STACK_TRACE_VERBOSE
    trace_mem("[stack-frame] [lookup-miss] [addr %lx] [size %lx] [depth %d]\n",
              addr, size, stack->len);
#endif
    return NULL;
}

void snapshot_trace_stack_call(target_ulong sp, target_ulong call_pc,
                               target_ulong ret_pc) {
    if (mr_manager.stack_data == NULL) {
        init_mr_manager();
    }

    DynStackFrame *caller = dyn_stack_top();
    if (caller != NULL && sp < caller->min_sp) {
        dyn_frame_grow_to_access(caller, sp, 1, "call-sp-below-caller-min");
    }

    DynStackFrame *frame = g_new0(DynStackFrame, 1);
    frame->frame_id = next_dyn_frame_id++;
    frame->entry_sp = sp;
    frame->min_sp = sp >= sizeof(target_ulong) ? sp - sizeof(target_ulong) : 0;
    frame->call_pc = call_pc;
    frame->ret_pc = ret_pc;
    dyn_frame_sync_region(frame);

    g_array_append_val(mr_manager.stack_data, frame);
    dyn_stack_update_summary();
    dyn_stack_check_invariants("push");

    trace_mem("[stack-frame] [push] [fid %lx] [entry-sp %lx] [min-sp %lx] "
              "[call-pc %lx] [ret-pc %lx] [depth %d]\n",
              (unsigned long)frame->frame_id, frame->entry_sp, frame->min_sp,
              frame->call_pc, frame->ret_pc, mr_manager.stack_data->len);

    /* Stack region identity: the frame's site key (call PC, else ret PC,
     * else the dynamic frame id) is the canonical stack region id for
     * OSPREY. */
    target_ulong legacy_pc = frame->call_pc != 0 ? frame->call_pc : frame->ret_pc;
    if (legacy_pc == 0) {
        legacy_pc = frame->frame_id;
    }
    trace_mem("[stack] [push] [sp %lx] [size %lx] [pc %lx] [depth %d] "
              "[sr-base %lx] [sr-size %lx]\n",
              frame->entry_sp, frame->region.size, legacy_pc,
              mr_manager.stack_data->len, mr_manager.stack_region.base,
              mr_manager.stack_region.size);
}

void snapshot_trace_stack_ret(target_ulong sp, target_ulong actual_ret_pc) {
    if (mr_manager.stack_data == NULL) {
        init_mr_manager();
    }

    GArray *stack = mr_manager.stack_data;
    if (stack->len == 0) {
        trace_mem("[stack-frame] [ret-miss] [sp %lx] [ret-pc %lx] [depth 0]\n",
                  sp, actual_ret_pc);
        return;
    }

    DynStackFrame *frame = g_array_index(stack, DynStackFrame *, stack->len - 1);
    if (frame == NULL) {
        trace_mem("[stack-frame] [ret-error] [sp %lx] [ret-pc %lx] "
                  "[depth %d] [reason null-top]\n",
                  sp, actual_ret_pc, stack->len);
        return;
    }

    if (frame->ret_pc != 0 && frame->ret_pc != actual_ret_pc) {
        frame->imprecise = true;
        trace_mem("[stack-frame] [ret-mismatch] [fid %lx] [expected %lx] "
                  "[actual %lx] [sp %lx] [depth %d]\n",
                  (unsigned long)frame->frame_id, frame->ret_pc,
                  actual_ret_pc, sp, stack->len);
    }

    if (sp < frame->entry_sp) {
        frame->imprecise = true;
        trace_mem("[stack-frame] [ret-sp-mismatch] [fid %lx] "
                  "[entry-sp %lx] [sp %lx] [ret-pc %lx] "
                  "[reason stack-not-unwound-to-entry]\n",
                  (unsigned long)frame->frame_id, frame->entry_sp, sp,
                  actual_ret_pc);
    } else if (sp > frame->entry_sp) {
        trace_mem("[stack-frame] [ret-sp-adjust] [fid %lx] "
                  "[entry-sp %lx] [sp %lx] [ret-pc %lx] "
                  "[delta %lx]\n",
                  (unsigned long)frame->frame_id, frame->entry_sp, sp,
                  actual_ret_pc, sp - frame->entry_sp);
    }

    trace_mem("[stack-frame] [pop] [fid %lx] [sp %lx] [entry-sp %lx] "
              "[min-sp %lx] [ret-pc %lx] [imprecise %d] [depth %d]\n",
              (unsigned long)frame->frame_id, sp, frame->entry_sp,
              frame->min_sp, actual_ret_pc, frame->imprecise,
              stack->len - 1);
    target_ulong legacy_pc = frame->call_pc != 0 ? frame->call_pc : frame->ret_pc;
    if (legacy_pc == 0) {
        legacy_pc = frame->frame_id;
    }
    trace_mem("[stack] [pop] [sp %lx] [base %lx] [pc %lx] [depth %d]\n",
              sp, frame->entry_sp, legacy_pc, stack->len - 1);

    g_array_set_size(stack, stack->len - 1);
    g_free(frame);
    dyn_stack_update_summary();
    dyn_stack_check_invariants("pop");
}

void snapshot_trace_stack_push(target_ulong sp, target_ulong pc) {
    snapshot_trace_stack_call(sp, 0, pc);
}

void snapshot_trace_stack_pop(target_ulong sp) {
    snapshot_trace_stack_ret(sp, 0);
}

void snapshot_trace_global_add(target_ulong base, target_ulong size, target_ulong pc, const char *name) {
    if (mr_manager.global_data == NULL) {
        init_mr_manager();
    }
    SnapshotMemRegion *mr = g_new(SnapshotMemRegion, 1);
    mr->is_heap = false;
    mr->is_stack = false;
    mr->base = base;
    mr->size = size;
    mr->pc = pc;

    g_array_append_val(mr_manager.global_data, mr);
    
    g_array_sort(mr_manager.global_data, (GCompareFunc)compare_regions_ptr);
    
    trace_mem("[global] [add] [base %lx] [size %lx] [name %s] [pc %lx]\n", 
              base, size, name ? name : "unknown", pc);
}

static SnapshotMemRegion *mr_manager_global_search(target_ulong addr) {
    // trace_mem("[mr] [global] [search] [addr %lx]\n", addr);

    int query_result = mr_manager_search_cache(mr_manager.global_cache, addr);
    SnapshotMemRegion *mr = mr_manager_get_cache(mr_manager.global_cache, query_result);
    if (mr != NULL) {
        return mr;
    }

    GArray *globals = mr_manager.global_data;
    if (globals->len == 0) return NULL;

    int low = 0;
    int high = globals->len - 1;
    SnapshotMemRegion *found = NULL;

    // Binary search
    while (low <= high) {
        int mid = low + (high - low) / 2;
        SnapshotMemRegion *mr = g_array_index(globals, SnapshotMemRegion *, mid);

        int res = check_addr_in_region(mr, addr);
        if (res == 0) {
            found = mr;
            break;
        } else if (res < 0) { // mr->base + size < addr
            low = mid + 1;
        } else { // mr->base > addr
            high = mid - 1;
        }
    }

    if (found) {
        int next_cache_idx = mr_manager_new_cache_index(mr_manager.global_cache_index);
        mr_manager_update_cache(mr_manager.global_cache, found, next_cache_idx);
        mr_manager.global_cache_index = next_cache_idx;
        return found;
    }

    // trace_mem("[mr] [global] [error] failed to search region for [addr %lx]\n", addr);
    return NULL;
}

SnapshotMemRegion *snapshot_mem_region_search_with_size(target_ulong addr,
                                                        target_ulong size) {
    SnapshotMemRegion *mr = mr_manager_stack_search(addr, size);
    if (mr != NULL) {
        return mr;
    }

    mr = mr_manager_global_search(addr);
    if (mr != NULL) {
        return mr;
    }

    mr = mr_manager_heap_search(addr);
    if (mr != NULL) {
        return mr;
    }
    return NULL;
}

SnapshotMemRegion *snapshot_mem_region_search(target_ulong addr) {
    return snapshot_mem_region_search_with_size(addr, 1);
}

/* Check whether a memory access is within bounds of a known heap
 * allocation.
 *   MEMCHECK_OK        — access is within a valid heap region, or to
 *                        stack/global/unmapped memory (handled by MMU).
 *   MEMCHECK_HEAP_OOB  — access starts inside a heap region but extends
 *                        past its recorded end (exact-bounds overrun).
 *
 * Only exact-bounds overruns are reported. We deliberately do NOT
 * flag accesses that merely fall *near* (but outside) a recorded region:
 * the region tree is built from PLT-call-site malloc/free hooks and can
 * miss regions allocated through un-modelled entry points or by libraries,
 * so a "near a known region" heuristic produces false OOB reports on
 * accesses that actually belong to an adjacent, untracked allocation.
 * (This was the source of the pre-entrypoint memcheck crashes that broke
 * 23/30 benchmark subjects.) */
MemcheckResult snapshot_memcheck_access(target_ulong addr, target_ulong size) {
    /* UNKNOWN provenance: exact-bounds fallback on LIVE objects only.
     * Do NOT report UAF from numeric quarantine — UNKNOWN provenance
     * cannot distinguish a stale pointer from a valid pointer to a
     * reused or untracked allocation at the same address.  Provenance
     * identity, not address history, is required for UAF (§7). */
    SnapshotMemRegion *mr = mr_manager_heap_search_pub(addr);
    if (mr != NULL) {
        /* Half-open containment: mr->base <= addr < region_end.
         * The tree search guarantees this, so region_end - addr is
         * well-defined (no wrap).  Access is OOB when its full interval
         * exceeds the region end. */
        target_ulong region_end = mr->base + mr->size;
        if (region_end >= mr->base &&
            addr < region_end &&
            (uint64_t)size > (uint64_t)(region_end - addr)) {
            return MEMCHECK_HEAP_OOB;
        }
    }
    return MEMCHECK_OK;
}

/* Runtime helper called from instrumented TCG code (non-symbolic mode).
 * Routes through the provenance checker with an UNKNOWN tag; the
 * provenance checker applies the exact-bounds fallback on LIVE objects
 * and records a non-fatal pending finding (deferred crash policy, §8).
 * This helper must NOT call _exit(): the raw-TCG pass inserts it AFTER the
 * guest memory op (so a real fault raises first, §4/§9), and it must not
 * terminate execution itself.  The finding is finalized at guest exit. */
void snapshot_memcheck_helper(target_ulong addr, target_ulong size, target_ulong pc) {
    if (!binradar_memcheck_enabled) return;
    if (!provenance_memcheck_pc_eligible(pc)) return;
    CPUState *cpu = thread_cpu;
    CPUArchState *env = cpu ? cpu->env_ptr : NULL;
    if (!env) return;
    /* The finding is recorded as non-fatal (pending).  Do not _exit here:
     * the raw-TCG pass inserts this helper AFTER the qemu_ld/st, so a
     * faulting access has already raised before this helper runs (§4/§9).
     * The deferred finalize path converts pending findings to synthetic
     * crashes at guest exit. */
    provenance_check_access(env, addr, size, pc, NULL, -1, 0);
}

/* Forward declaration: defined in tcg/symbolic/symbolic.c */
void memcheck_init(void);

bool snapshot_is_taken(void) {
    // return g_snapshot.is_snapshot_taken;
    return true;
}

void snapshot_init(void) {
    diagnostic_fd = fileno(stderr);
    direct_stderr = diagnostic_fd == STDERR_FILENO && fcntl(STDERR_FILENO, F_GETFD) >= 0;
    memset(&mr_manager, 0, sizeof(SnapshotMemRegionManager));
    next_dyn_frame_id = 1;
    init_mr_manager();
    memset(&g_snapshot, 0, sizeof(SnapshotState));
    g_snapshot.pages = g_hash_table_new_full(g_direct_hash, g_direct_equal, NULL, NULL);
    g_snapshot.is_snapshot_taken = false;
    // g_snapshot.cpu_state = malloc(sizeof(CPUArchState));
    // memset(g_snapshot.cpu_state, 0, sizeof(CPUArchState));
    shared_trace_data = snapshot_observation_create_shared();
    if (shared_trace_data == NULL) {
        log_msg("mmap shared memory failed");
        exit_with_status(1);
    }
    /* Load binradar env vars early so binradar_memcheck_enabled is set
     * before any memory access instrumentation runs. */
    snapshot_load_binradar_env();
    observation_analysis_init();
    /* Initialize PLT hooks for memcheck-only mode. */
    memcheck_init();
    /* OSPREY: parse config; when enabled, allocate the shared run and
     * arm the translator-side collection flag. */
    if (g_osprey_ctx == NULL) {
        OspreyConfig osprey_config;
        if (osprey_config_from_env(&osprey_config)) {
            g_osprey_ctx = osprey_new(&osprey_config);
            osprey_collect_enabled = osprey_config.enabled ? 1 : 0;
        } else {
            /* Keep forkserver startup and generic mutation fallback alive, but
             * make a rejected OSPREY configuration observable. */
            log_msg("[osprey] [config] [disabled] [reason parse-failure]\n");
        }
    }
    if (g_osprey_ctx != NULL && g_osprey_ctx->config.enabled &&
        g_osprey_shared_run == NULL) {
        size_t run_size = osprey_shared_run_size(&g_osprey_ctx->config);
        void *run_mem = mmap(NULL, run_size, PROT_READ | PROT_WRITE,
                             MAP_SHARED | MAP_ANONYMOUS, -1, 0);
        if (run_mem == MAP_FAILED) {
            log_msg("[osprey] [fatal] shared run mmap failed\n");
            exit_with_status(1);
        }
        g_osprey_shared_run = run_mem;
        osprey_shared_run_reset(g_osprey_shared_run, 0,
                                &g_osprey_ctx->config);
        osprey_child_use_shared_run(g_osprey_ctx, g_osprey_shared_run);
        log_msg("[osprey] [init] [shared-mb %zu] [run-bytes %zu]\n",
                g_osprey_ctx->config.shared_bytes / (1024u * 1024u),
                run_size);
    }
    /* Deferred provenance findings live in the shared mmap so the parent
     * can read them after waitpid even on timeout/SIGKILL. */
    provenance_set_shared_fault_ptr(&shared_trace_data->prov_pending_fault);
    provenance_init();
}

static int walk_memory_cb(void *priv, target_ulong start, target_ulong end,
                          unsigned long flags) {
    if (flags & PAGE_READ) {
        target_ulong addr;
        for (addr = start; addr < end; addr += SNAPSHOT_PAGE_SIZE) {
            SnapshotPageInfo *info = g_malloc0(sizeof(SnapshotPageInfo));
            info->addr = addr;
            info->perms = flags;
            info->data = g_malloc(SNAPSHOT_PAGE_SIZE);
            uint64_t key = addr & SNAPSHOT_PAGE_MASK;

            void *host_addr = g2h(addr);
            // memcpy(info->data, host_addr, SNAPSHOT_PAGE_SIZE);

            g_hash_table_insert(g_snapshot.pages, GSIZE_TO_POINTER(key), info);
            trace_mem("[snapshot] [memwalk] [addr %lx] [perms %ld] [host %lx]\n", (uint64_t)addr, flags, (uint64_t)host_addr);
        }
    }
    return 0;
}

void snapshot_save(void) {
    if (g_snapshot.pages == NULL) snapshot_init();
    if (g_snapshot.is_snapshot_taken) return;
    log_msg("[snapshot] [mem] [start]\n");
    // CPU state
    // if (g_snapshot.cpu_state) {
    //     trace_mem("[snapshot] [cpu] [at %lx] [size %ld]\n", (uintptr_t)cpu, sizeof(CPUArchState));
    //     memcpy(g_snapshot.cpu_state, cpu, sizeof(CPUArchState));
    // }
    // Memory
    walk_memory_regions(&g_snapshot, walk_memory_cb);

    g_snapshot.start_brk = target_brk;
    g_snapshot.start_mmap = mmap_next_start;
    
    g_snapshot.is_snapshot_taken = true;
    log_msg("[snapshot] [result] [brk %llx] [mmap %llx] [pages %d]\n", (long long int)target_brk, (long long int)mmap_next_start, g_hash_table_size(g_snapshot.pages));
    dump_coverage_edge_log(false);

    /* OSPREY Stage 2.1: freeze the pre-snapshot prefix.  Every fact
     * collected before the snapshot (entrypoint frame, init-time
     * frames) becomes the frozen prefix family; the baseline child
     * contributes the post-snapshot suffix.  The merge treats
     * `prefix ∪ baseline-child` as exactly one unmodified sample.
     * Idempotent: snapshot_save runs once. */
    if (g_osprey_ctx != NULL && g_osprey_shared_run != NULL &&
        g_osprey_ctx->config.enabled) {
        osprey_shared_run_freeze_prefix(g_osprey_ctx, g_osprey_shared_run);
    }
}

void snapshot_write_access(SnapshotMemAccess *mem_access) {
    if (!forkserver_installed) return;
    uint64_t addr = mem_access->addr;
    uint64_t size = mem_access->size;
    if (size == sizeof(target_ulong)) {
        target_ulong target;
        memcpy(&target, mem_access->target, sizeof(target_ulong));
    }
    // target_ulong start = addr & SNAPSHOT_PAGE_MASK;
    // target_ulong end = (addr + size - 1) & SNAPSHOT_PAGE_MASK;
    trace_mem("[snapshot] [waccess] [mem] [addr %lx] [size %ld]\n", addr, size);
}

SnapshotReadToken snapshot_read_access(CPUArchState *env, SnapshotMemAccess *mem_access) {
    SnapshotReadToken none = {0};
    if (!forkserver_installed || shared_trace_data == NULL) return none;
    bool witness_only = mutation_analysis_started && afl_fork_child;
    if (witness_only && !snapshot_child_read_witness_armed) return none;
    uintptr_t addr = mem_access->addr;
    uintptr_t size = mem_access->size;
    /* The successful child load supplies the physical bytes.  A caller that
     * did not populate them (out-of-range or oversized access) leaves the
     * observation invalid rather than reporting stale target bytes. */
    const uint8_t *observed = NULL;
    uint32_t observed_size = 0;
    if (mem_access->observed_valid && size >= 1 &&
        size <= sizeof(mem_access->target)) {
        observed = mem_access->target;
        observed_size = (uint32_t)size;
    }

    target_ulong target = 0;
    bool pointer_event = false;
    if (size == sizeof(target_ulong)) {
        memcpy(&target, mem_access->target, sizeof(target_ulong));
        pointer_event = is_valid_address(target, true);
    }
    SnapshotMutationLane lane = pointer_event
        ? SNAPSHOT_MUTATION_LANE_POINTER
        : SNAPSHOT_MUTATION_LANE_PRIMITIVE;
    uint64_t access_id = 0;
    if (mem_access->successful_load) {
        access_id = pointer_event
            ? __atomic_fetch_add(&shared_trace_data->ptr_access_cnt, 1,
                                 __ATOMIC_RELAXED)
            : __atomic_fetch_add(&shared_trace_data->prim_access_cnt, 1,
                                 __ATOMIC_RELAXED);
    }

    /* This hook runs on successful TCG scalar loads, including concrete
     * loads whose symbolic shadow was lost.  It compares the supplied load
     * bytes; it never rereads guest memory for a diagnostic. */
    if (mem_access->successful_load && observed != NULL) {
        snapshot_mutation_read_witness_observe(
            lane, access_id, mem_access->pc, (target_ulong)addr,
            (uint32_t)size, shared_trace_data->run_epoch, observed);
    }
    if (witness_only) return none;

    if (pointer_event) {
        SnapshotReadToken token = add_read_access_pointer(
            env, addr, target, mem_access->pc, access_id,
            observed, observed_size);
        trace_mem("[snapshot] [raccess] [pointer] [addr %lx] [target %lx] [pc %lx]\n", addr, target, mem_access->pc);
        return token;
    } else if (size == sizeof(target_ulong) && target == 0) {
        SnapshotReadToken token = add_read_access_primitive(
            env, addr, size, mem_access->pc, access_id,
            observed, observed_size);
        trace_mem("[snapshot] [raccess] [null-pointer] [addr %lx] [pc %lx]\n", addr, mem_access->pc);
        return token;
    } else if (size == sizeof(target_ulong)) {
        trace_mem("[snapshot] [raccess] [primitive] [addr %lx] [value %lx] [pc %lx]\n", addr, target, mem_access->pc);
    }
    if (mem_access->symbolic_value) {
        SnapshotReadToken token = add_read_access_primitive(
            env, addr, size, mem_access->pc, access_id,
            observed, observed_size);
        trace_mem("[snapshot] [raccess] [mem] [addr %lx] [size %ld]\n", addr, size);
        return token;
    }
    trace_mem("[snapshot] [raccess] [mem] [addr %lx] [size %ld]\n", addr, size);
    return none;
}

// Unused: replaced by fork server
// void snapshot_restore(CPUArchState *cpu) {
//     // CPU state
//     restoring_to_snapshot = true;
//     if (g_snapshot.cpu_state) {
//         trace_mem("[snapshot] [restore-cpu]\n");
//         memcpy(cpu, g_snapshot.cpu_state, sizeof(CPUArchState));
//     }
    
//     SnapshotTLS *tls = get_tls_w();
//     // mmap
//     while (g_snapshot.new_mappings != NULL) {
//         SnapshotMapping *map = (SnapshotMapping *)g_snapshot.new_mappings->data;
//         // Remove new mmap
//         trace_mem("[snapshot] [restore] [munmap] [addr %lx]\n", map->start);
//         target_munmap(map->start, map->len);
//         g_free(map);
//         g_snapshot.new_mappings = g_list_delete_link(g_snapshot.new_mappings, g_snapshot.new_mappings);
//     }

//     // brk
//     // The heap has shrunk - restore missing pages
//     if (target_brk < g_snapshot.start_brk) {
//         target_ulong aligned_new_brk = (target_brk + (SNAPSHOT_PAGE_SIZE - 1)) & (~(SNAPSHOT_PAGE_SIZE - 1));
//         trace_mem("[snapshot] [restore] [brk-s] [snap %lx] [new %lx] [aligned %lx] [size %lx]\n", target_brk, g_snapshot.start_brk, aligned_new_brk, g_snapshot.start_brk - aligned_new_brk);
//         abi_long brk_ret = do_brk(g_snapshot.start_brk);
//         if (brk_ret != g_snapshot.start_brk) {
//             trace_mem("[snapshot] [restore] [brk-s-err] [grow-failed %lx]\n", brk_ret);
//         }
//     } else if (target_brk > g_snapshot.start_brk) { // Remove new allocations
//         trace_mem("[snapshot] [restore] [brk-l] [snap %lx] [new %lx]\n", target_brk, g_snapshot.start_brk);
//     }

//     // 3. Dirty Page
//     GHashTableIter iter;
//     gpointer key, value;
//     g_hash_table_iter_init(&iter, tls->dirty_pages);

//     while (g_hash_table_iter_next(&iter, &key, &value)) {
//         target_ulong addr = *(target_ulong*)key;

//         SnapshotPageInfo *info = g_hash_table_lookup(g_snapshot.pages, &addr);
//         if (info) {
//             // memcpy with original data
//             void *host_addr = g2h(addr);

//             // mprotect(host_addr, SNAPSHOT_PAGE_SIZE, PROT_READ | PROT_WRITE); 
//             memcpy(host_addr, info->data, SNAPSHOT_PAGE_SIZE);
//             trace_mem("[snapshot] [restore] [dirty] [addr %lx]\n", (uintptr_t)addr);
//         } else {
//             // void *host_addr = g2h(addr);
//             // memset(host_addr, 0, SNAPSHOT_PAGE_SIZE);
//             trace_mem("[snapshot] [restore] [dirty-unknown] [addr %lx]\n", (uintptr_t)addr);
//         }
//     }

//     g_hash_table_remove_all(tls->dirty_pages);
//     for(int i=0; i<4; i++) tls->access_cache[i] = -1;
    
//     trace_mem("[snapshot] [restore] [fin]\n");
//     fflush(stderr);
// }

bool snapshot_replay_auditing(void)
{
    return snapshot_replay_strict && afl_fork_child && snapshot_replay_active;
}

void snapshot_replay_mark_external(void)
{
    if (snapshot_replay_auditing()) {
        __atomic_store_n(snapshot_replay_external, 1u, __ATOMIC_RELEASE);
    }
}

pid_t snapshot_replay_identity(bool thread)
{
    return afl_fork_child && snapshot_replay_active
        ? (thread ? snapshot_vtid : snapshot_vpid) : 0;
}

pid_t snapshot_replay_sender_pid(pid_t host_pid)
{
    pid_t pid = snapshot_replay_identity(false);
    return pid && host_pid == getpid() ? pid : host_pid;
}

static SnapshotReplayInput *snapshot_replay_input(int fd)
{
    if (snapshot_replay_inputs != NULL) {
        for (guint i = 0; i < snapshot_replay_inputs->len; i++) {
            SnapshotReplayInput *input = &g_array_index(
                snapshot_replay_inputs, SnapshotReplayInput, i);
            if (input->fd == fd) return input;
        }
    }
    return NULL;
}

/* atime may advance when an immutable input is read.  All other observable
 * stat fields still describe the binding/content that the snapshot audited. */
static bool snapshot_replay_same_stat(const struct stat *a, const struct stat *b)
{
    return a->st_dev == b->st_dev && a->st_ino == b->st_ino &&
        a->st_mode == b->st_mode && a->st_nlink == b->st_nlink &&
        a->st_uid == b->st_uid && a->st_gid == b->st_gid &&
        a->st_rdev == b->st_rdev && a->st_size == b->st_size &&
        a->st_blksize == b->st_blksize && a->st_blocks == b->st_blocks &&
        a->st_mtim.tv_sec == b->st_mtim.tv_sec &&
        a->st_mtim.tv_nsec == b->st_mtim.tv_nsec &&
        a->st_ctim.tv_sec == b->st_ctim.tv_sec &&
        a->st_ctim.tv_nsec == b->st_ctim.tv_nsec;
}

/* Zero old_size is meaningful for mremap. Never confuse it with a wrapped
 * alignment, or let the exclusive end of a tracked interval wrap. */
static bool snapshot_page_span(target_ulong addr, target_ulong len, target_ulong *span)
{
    target_ulong rounded = TARGET_PAGE_ALIGN(len);
    if (rounded < len || addr > (target_ulong)-1 - rounded) return false;
    *span = rounded;
    return true;
}

/* Mappings outlive their FDs. Private pages may become writable via COW;
 * both kinds retain the execution and remap restrictions until replaced. */
typedef struct {
    SnapshotMapping pages;
    bool shared;
} SnapshotReplayMapping;

static void snapshot_immutable_map(target_ulong addr, target_ulong span, bool shared)
{
    SnapshotReplayMapping map = { .pages = {addr, span}, .shared = shared };
    if (!snapshot_immutable_maps)
        snapshot_immutable_maps = g_array_new(FALSE, FALSE, sizeof(map));
    g_array_append_val(snapshot_immutable_maps, map);
}

static bool snapshot_immutable_overlap(target_ulong addr, target_ulong len,
                                       bool shared_only)
{
    if (!snapshot_immutable_maps) return false;
    for (guint i = 0; i < snapshot_immutable_maps->len; ++i) {
        SnapshotReplayMapping *map = &g_array_index(snapshot_immutable_maps,
                                                     SnapshotReplayMapping, i);
        if ((!shared_only || map->shared) &&
            snapshot_mapping_overlaps(&map->pages, addr, len)) return true;
    }
    return false;
}

/* Forget only the pages actually unmapped. A middle hole must not revoke
 * either surviving fragment's protection or taint future anonymous reuse. */
static void snapshot_immutable_unmap(target_ulong start, target_ulong len)
{
    if (!snapshot_immutable_maps) return;
    target_ulong end = start + len;
    for (guint i = snapshot_immutable_maps->len; i-- > 0;) {
        SnapshotReplayMapping *entry = &g_array_index(snapshot_immutable_maps,
                                                       SnapshotReplayMapping, i);
        SnapshotMapping *map = &entry->pages;
        if (!snapshot_mapping_overlaps(map, start, len)) continue;
        target_ulong old_end = map->start + map->len;
        if (map->start < start) {
            map->len = start - map->start;
            if (old_end > end) snapshot_immutable_map(end, old_end - end, entry->shared);
        } else if (old_end > end) {
            map->start = end;
            map->len = old_end - end;
        } else {
            g_array_remove_index_fast(snapshot_immutable_maps, i);
        }
    }
}

const char *snapshot_replay_mapping_refusal(int nr, abi_ulong addr, abi_ulong len,
                                            abi_ulong arg3, abi_ulong flags,
                                            abi_ulong new_addr)
{
    if (!snapshot_replay_auditing()) return NULL;
    if (nr == TARGET_NR_mmap && !(flags & TARGET_MAP_FIXED)) return NULL;
    if (!snapshot_page_span(addr, len, &len)) return "mapping-range-overflow";
    if (nr == TARGET_NR_mprotect) {
        if ((arg3 & (PROT_WRITE | PROT_EXEC)) &&
            snapshot_immutable_overlap(addr, len, !(arg3 & PROT_EXEC)))
            return "immutable-map-permission";
        return NULL;
    }
    if (nr == TARGET_NR_mremap) {
        /* old_size == 0 can clone a shared mapping. */
        if (snapshot_immutable_overlap(addr, len ?: TARGET_PAGE_SIZE, false))
            return "immutable-map-remap";
        if (!(flags & MREMAP_FIXED)) return NULL;
        addr = new_addr;
        if (!snapshot_page_span(addr, arg3, &len)) return "mapping-range-overflow";
        if (snapshot_immutable_overlap(addr, len, false)) return "protected-fixed-mapping";
    } else if (!(flags & TARGET_MAP_ANONYMOUS) || !(flags & TARGET_MAP_PRIVATE) ||
               (flags & TARGET_MAP_SHARED)) {
        return "child-file-or-shared-mapping";
    }
    if (snapshot_range_is_protected(addr, len)) return "protected-fixed-mapping";
    return NULL;
}

/* These hints do not change the backing object, permissions or sharing.
 * Keep unknown target bits visible even when QEMU drops them in translation. */
static uintptr_t snapshot_file_map_type(uintptr_t flags)
{
    return flags & ~(uintptr_t)(TARGET_MAP_POPULATE | TARGET_MAP_NORESERVE |
                                TARGET_MAP_DENYWRITE);
}

/* A Linux MAP_SHARED mapping opened O_RDONLY cannot acquire write access
 * via mprotect. Require the actual immutable FROM_FILE testcase, not just
 * any readable FD. Retain its identity even if the prefix closes the FD. */
static const char *snapshot_replay_shared_mapping(int fd, uintptr_t prot,
                                                  uintptr_t flags,
                                                  uintptr_t length,
                                                  uintptr_t offset)
{
    struct stat mapped, named;
    const char *path = getenv("SYMBOLIC_TESTCASE_NAME");
    if (snapshot_file_map_type(flags) != TARGET_MAP_SHARED || prot != PROT_READ)
        return "shared-map-not-read-only-file";
    if ((fcntl(fd, F_GETFL) & O_ACCMODE) != O_RDONLY ||
        fstat(fd, &mapped) != 0 || !S_ISREG(mapped.st_mode) ||
        offset > INT64_MAX || length > INT64_MAX - offset)
        return "shared-map-fd-or-extent";
    if (g_strcmp0(getenv("SYMBOLIC_INJECT_INPUT_MODE"), "FROM_FILE") != 0 ||
        path == NULL || stat(path, &named) != 0 ||
        !snapshot_replay_same_stat(&mapped, &named) ||
        (snapshot_replay_mapped_input &&
         !snapshot_replay_same_stat(&mapped, &snapshot_replay_mapped_identity)))
        return "shared-map-not-immutable-testcase";
    if (!snapshot_replay_mapped_input) {
        snapshot_replay_mapped_identity = mapped;
        snapshot_replay_mapped_input = true;
        log_msg("[replay] [shared-map] [fd %d] [source immutable-testcase]\n", fd);
    }
    return NULL;
}

static bool snapshot_replay_is_null(const struct stat *st)
{
    return S_ISCHR(st->st_mode) && major(st->st_rdev) == 1 && minor(st->st_rdev) == 3;
}

/* Never canonicalize a guest alias into permission. Require an absolute,
 * already canonical configured name, including all directory components. */
static bool snapshot_replay_named_stat(const char *name, struct stat *st)
{
    char resolved[PATH_MAX];
    return name != NULL && name[0] == '/' && realpath(name, resolved) != NULL &&
        strcmp(name, resolved) == 0 && lstat(name, st) == 0;
}

static bool snapshot_replay_path_valid(const SnapshotReplayPath *binding)
{
    struct stat now;
    return snapshot_replay_named_stat(binding->name, &now) &&
        snapshot_replay_same_stat(&binding->identity, &now);
}

/* The parent owns these bindings even when a child closes its last FD.
 * A changed name permanently disqualifies reuse, including cache hits. */
static bool snapshot_replay_paths_valid(void)
{
    if (!snapshot_replay_strict) return true;
    const char *name = getenv("SYMBOLIC_TESTCASE_NAME");
    const char *reason;
    struct stat now;
    if (snapshot_replay_mapped_input &&
        (name == NULL || stat(name, &now) != 0 ||
         !snapshot_replay_same_stat(&snapshot_replay_mapped_identity, &now))) {
        reason = "mapped-testcase-changed";
    } else if (snapshot_replay_testcase.name &&
               !snapshot_replay_path_valid(&snapshot_replay_testcase)) {
        reason = "named-testcase-changed";
    } else if (snapshot_replay_null.name &&
               !snapshot_replay_path_valid(&snapshot_replay_null)) {
        reason = "null-device-changed";
    } else {
        return true;
    }
    log_msg("[replay] [restore-failed] [reason %s]\n", reason);
    snapshot_replay_boundary_unsupported = true;
    return false;
}

static const char *snapshot_replay_input_invalid(SnapshotReplayInput *input,
                                                const struct stat *observed)
{
    struct stat now;
    const char *reason = NULL;
    int saved_errno = errno;
    if (input == NULL) return "unaudited-fd";
    if (input->invalidated) return "fd-rebound-or-flags-changed";
    if (fcntl(input->fd, F_GETFL) != input->flags ||
        fcntl(input->fd, F_GETFD) != input->fd_flags) {
        reason = "fd-flags-changed";
    } else if (observed == NULL && fstat(input->fd, &now) != 0) {
        reason = "fd-stat-failed";
    } else if (!snapshot_replay_same_stat(observed ? observed : &now,
                                          &input->identity)) {
        reason = "fd-binding-or-content-changed";
    }
    errno = saved_errno;
    return reason;
}

static const char *snapshot_replay_mmap(abi_long result, uintptr_t len,
                                        uintptr_t prot, uintptr_t flags,
                                        int fd, uintptr_t offset)
{
    /* Dispatch refusals take precedence. An actual failure installs no pages. */
    if (result < 0 || ((flags & TARGET_MAP_ANONYMOUS) && !(flags & TARGET_MAP_SHARED)))
        return NULL;
    uintptr_t type = snapshot_file_map_type(flags);
    if (prot != PROT_READ || (type != TARGET_MAP_PRIVATE && type != TARGET_MAP_SHARED))
        return "child-file-or-shared-mapping";
    SnapshotReplayInput *input = snapshot_replay_input(fd);
    const char *reason = snapshot_replay_input_invalid(input, NULL);
    if (reason) return reason;
    /* EOF is part of the immutable binding. The last partial page is zero
     * padded and access to wholly unbacked pages raises guest SIGBUS. */
    if (input->null_device || (input->flags & O_ACCMODE) != O_RDONLY ||
        offset > INT64_MAX || len > INT64_MAX - offset)
        return "child-map-fd-or-extent";
    /* This permanent parent-owned binding, unlike any assignment made by
     * the fork, survives close/munmap and is rechecked after wait and before
     * cache lookup. A matching FD alone never binds a missing/alias name. */
    if (!snapshot_replay_testcase.name ||
        !snapshot_replay_same_stat(&input->identity, &snapshot_replay_testcase.identity) ||
        !snapshot_replay_paths_valid())
        return "child-map-not-immutable-testcase";
    snapshot_immutable_map(result, len, type == TARGET_MAP_SHARED);
    return NULL;
}

/* Explicit resident metadata snapshot, not a fabricated syscall result.  The
 * caller has already performed a real successful fstat.  Preserve the normal
 * target conversion, guest-pointer checks, return value and provenance path. */
const char *snapshot_replay_project_stat(int fd, struct stat *st)
{
    if (!snapshot_replay_auditing()) return NULL;
    SnapshotReplayInput *input = snapshot_replay_input(fd);
    /* The private observation pipe is not a replay input. Only the completed
     * syscall has both the authenticated thunk and the guest copy-out result. */
    if (!input) return NULL;
    const char *reason = snapshot_replay_input_invalid(input, st);
    if (!reason) *st = input->identity;
    return reason;
}

static const SnapshotReplayPath *snapshot_replay_binding(const char *name)
{
    const SnapshotReplayPath *binding;
    if (g_strcmp0(name, snapshot_replay_testcase.name) == 0)
        binding = &snapshot_replay_testcase;
    else if (g_strcmp0(name, snapshot_replay_null.name) == 0)
        binding = &snapshot_replay_null;
    else
        return NULL;
    return strcmp(path(name), name) == 0 ? binding : NULL;
}

static const char *snapshot_replay_readlink(abi_long result, abi_ulong guest_name,
                                            abi_ulong size)
{
    /* A zero or truncated signed kernel count can itself cause EINVAL.
     * Only a real non-link failure leaves the locked pathname intact even
     * when the output aliases it. Never infer a binding from an errno. */
    if (result != -TARGET_EINVAL || !size || size > INT_MAX)
        return "readlink-not-nonlink";
    char *name = lock_user_string(guest_name);
    if (!name) return "readlink-name-unreadable";
    const SnapshotReplayPath *binding = snapshot_replay_binding(name);
    unlock_user(name, guest_name, 0);
    if (!binding) return "post-snapshot-path-lookup";
    return snapshot_replay_path_valid(binding) ? NULL : "readlink-path-changed";
}

/* Audit only the real successful syscall, before any more guest execution.
 * The single-threaded child keeps its own COW table, not a parent FD or
 * shared open-file description. Reuse of an FD must earn a fresh binding. */
static const char *snapshot_replay_open(abi_long result, int dirfd,
                                        abi_ulong guest_name, uintptr_t flags)
{
    if (result < 0) return "open-failed";
    if (dirfd != AT_FDCWD) return "openat-dirfd";
    char *name = lock_user_string(guest_name);
    if (name == NULL) return "open-name-unreadable";
    const SnapshotReplayPath *binding = snapshot_replay_binding(name);
    unlock_user(name, guest_name, 0);
    if (binding == NULL) return "post-snapshot-path-lookup";

    bool null_device = binding == &snapshot_replay_null;
    uintptr_t mode = flags & ~(uintptr_t)(TARGET_O_LARGEFILE | TARGET_O_CLOEXEC |
                                         TARGET_O_NOCTTY);
    if (null_device)
        mode &= ~(uintptr_t)(TARGET_O_CREAT | TARGET_O_TRUNC | TARGET_O_APPEND);
    else
        mode &= ~(uintptr_t)(TARGET_O_NONBLOCK | TARGET_O_NOFOLLOW);
    if (mode != TARGET_O_RDONLY &&
        !(null_device && (mode == TARGET_O_WRONLY || mode == TARGET_O_RDWR)))
        return "open-flags";
    if (!snapshot_replay_path_valid(binding)) return "open-path-changed";

    SnapshotReplayInput input = {
        .fd = (int)result,
        /* Linux x86-64 forces the kernel LARGEFILE bit even when libc's
         * O_LARGEFILE is zero. F_GETFD reports CLOEXEC separately. */
        .description = ++snapshot_next_description,
        .flags = (int)mode | TARGET_O_LARGEFILE |
            ((flags & TARGET_O_APPEND) ? O_APPEND : 0) |
            ((flags & TARGET_O_NONBLOCK) ? O_NONBLOCK : 0) |
            ((flags & TARGET_O_NOFOLLOW) ? O_NOFOLLOW : 0),
        .fd_flags = (flags & TARGET_O_CLOEXEC) ? FD_CLOEXEC : 0,
        .identity = binding->identity,
        .null_device = null_device,
    };
    const char *reason = snapshot_replay_input_invalid(&input, NULL);
    if (reason != NULL) return reason;
    if (!null_device && lseek(input.fd, 0, SEEK_CUR) != 0)
        return "open-offset-not-zero";
    SnapshotReplayInput *slot = snapshot_replay_input(input.fd);
    if (slot != NULL) *slot = input;
    else g_array_append_val(snapshot_replay_inputs, input);
    return NULL;
}

static const char *snapshot_replay_duplicate(int fd, abi_long result, bool cloexec)
{
    if (result < 0) return "dup-failed";
    SnapshotReplayInput *source = snapshot_replay_input(fd);
    const char *reason = snapshot_replay_input_invalid(source, NULL);
    /* dup2(fd, fd) preserves even the per-descriptor CLOEXEC bit. */
    if (reason || fd == result) return reason;
    SnapshotReplayInput copy = *source;
    copy.fd = result;
    copy.fd_flags = cloexec ? FD_CLOEXEC : 0;
    reason = snapshot_replay_input_invalid(&copy, NULL);
    if (reason) return reason;
    SnapshotReplayInput *slot = snapshot_replay_input(copy.fd);
    if (slot) *slot = copy;
    else g_array_append_val(snapshot_replay_inputs, copy);
    return NULL;
}

static void snapshot_replay_invalidate_fd(int fd, bool aliases)
{
    SnapshotReplayInput *input = snapshot_replay_input(fd);
    if (!input) return;
    input->invalidated = true;
    if (!aliases) return;
    for (guint i = 0; i < snapshot_replay_inputs->len; ++i) {
        SnapshotReplayInput *alias = &g_array_index(snapshot_replay_inputs,
                                                     SnapshotReplayInput, i);
        if (alias->description == input->description) alias->invalidated = true;
    }
}

// Syscall Hook
static target_ulong last_brk_end;  /* previous brk end (for shrink detection) */
/* The cached runtime writes its first branch row before applying the action.
 * Observe that boundary in the child, not when the parent drains the pipe.
 * Each fork inherits an untouched marker. Never infer order from numeric PCs. */
static bool snapshot_first_patch_row;

static void snapshot_note_patch_row(int fd)
{
    if (!afl_fork_child || snapshot_first_patch_row || !binradar_manager ||
        !binradar_manager->cache_enabled) return;
    if (fd != snapshot_patch_fd) return;
    snapshot_first_patch_row = true;
    ProvPublishedFinding finding;
    if (provenance_snapshot_pending_finding(&finding)) {
        log_msg("[prov] [pending-before-first-action] [iteration %d] [patch %d] "
                "[access_pc %lx] [actual_pc %lx]\n",
                binradar_cache_iteration(binradar_manager, -1),
                binradar_cache_patch_id(binradar_manager, -1),
                finding.payload.access_pc, finding.payload.actual_pc);
    }
}

void snapshot_syscall(CPUArchState *env, uintptr_t syscall_no,
                      uintptr_t syscall_arg0, uintptr_t syscall_arg1,
                      uintptr_t syscall_arg2, uintptr_t syscall_arg3,
                      uintptr_t syscall_arg4, uintptr_t syscall_arg5,
                      uintptr_t syscall_arg6, uintptr_t ret_val,
                      const char *replay_refusal) {
    bool bounded_effects = true;
    if (!afl_fork_child && snapshot_is_binradar() && (abi_long)ret_val >= 0 &&
        (syscall_no == TARGET_NR_mmap || syscall_no == TARGET_NR_munmap ||
         syscall_no == TARGET_NR_mremap)) {
        snapshot_elf_mapping(env, syscall_no, syscall_arg0, syscall_arg1,
                             syscall_arg2, syscall_arg3, syscall_arg4,
                             syscall_arg5, ret_val);
    }
    bool observation_probe = snapshot_brobs_syscall(env, syscall_no,
        syscall_arg0, syscall_arg1, syscall_arg2, (abi_long)ret_val);
    /* Safety refusals are independent of the optional reproducibility audit.
     * Ordinary syscalls still reach the observation/provenance hooks below. */
    if (snapshot_replay_strict || (afl_fork_child && snapshot_replay_active && replay_refusal)) {
        if (snapshot_guest_fds == NULL)
            snapshot_guest_fds = g_hash_table_new(g_direct_hash, g_direct_equal);
        abi_long result = (abi_long)ret_val;
        /* Linux fd arguments are signed int, including on a 64-bit ABI. */
        int fd = (int32_t)(uint32_t)syscall_arg0;
        bool fcntl_call = syscall_no == TARGET_NR_fcntl;
#ifdef TARGET_NR_fcntl64
        fcntl_call |= syscall_no == TARGET_NR_fcntl64;
#endif
        target_ulong span = 0;
        if (result >= 0 && (syscall_no == TARGET_NR_mmap || syscall_no == TARGET_NR_munmap)) {
            target_ulong start = syscall_no == TARGET_NR_mmap ? result : syscall_arg0;
            if (!snapshot_page_span(start, syscall_arg1, &span) || !span) {
                replay_refusal = "mapping-range-overflow";
                if (!afl_fork_child) snapshot_replay_boundary_unsupported = true;
            } else if (syscall_no == TARGET_NR_munmap || (syscall_arg3 & TARGET_MAP_FIXED)) {
                snapshot_immutable_unmap(start, span);
            }
        }
        if (!afl_fork_child && result >= 0 && !snapshot_replay_boundary_unsupported) {
            if (syscall_no == TARGET_NR_mmap && (syscall_arg3 & TARGET_MAP_SHARED)) {
                int map_fd = (int32_t)(uint32_t)syscall_arg4;
                const char *reason = snapshot_replay_shared_mapping(
                    map_fd, syscall_arg2, syscall_arg3, span, syscall_arg5);
                if (reason != NULL) {
                    snapshot_replay_boundary_unsupported = true;
                    log_msg("[replay] [unsupported-boundary] [reason %s] "
                            "[fd %d] [prot %lx] [flags %lx] [length %lu] "
                            "[offset %lu]\n", reason, map_fd, syscall_arg2,
                            syscall_arg3, syscall_arg1, syscall_arg5);
                } else {
                    snapshot_immutable_map(result, span, true);
                }
            } else if (syscall_no == TARGET_NR_mremap &&
                       (snapshot_immutable_overlap(syscall_arg0, syscall_arg1 ?: TARGET_PAGE_SIZE, false) ||
                        snapshot_immutable_overlap(result, syscall_arg2, false))) {
                snapshot_replay_boundary_unsupported = true;
                log_msg("[replay] [unsupported-boundary] [reason immutable-map-remap]\n");
            } else if (syscall_no == TARGET_NR_clone || syscall_no == TARGET_NR_fork ||
                       syscall_no == TARGET_NR_vfork) {
                snapshot_replay_boundary_unsupported = true;
                log_msg("[replay] [unsupported-boundary] [reason process-creation] "
                        "[nr %lu]\n", syscall_no);
            }
        }
        bool duplicate = syscall_no == TARGET_NR_dup || syscall_no == TARGET_NR_dup2 ||
            syscall_no == TARGET_NR_dup3 ||
            (fcntl_call && ((int)syscall_arg1 == TARGET_F_DUPFD ||
                            (int)syscall_arg1 == TARGET_F_DUPFD_CLOEXEC));
        /* A standalone diagnostic stream is output-only. Closing or replacing
         * it, even in the prefix, must not authorize a later occupant of fd 2. */
        if ((syscall_no == TARGET_NR_close && fd == STDERR_FILENO && result == 0) ||
            (duplicate && result == STDERR_FILENO && fd != STDERR_FILENO))
            direct_stderr = false;
        if (result >= 0 && (duplicate || syscall_no == TARGET_NR_open ||
                            syscall_no == TARGET_NR_openat)) {
            if (!afl_fork_child) {
                gpointer description = duplicate ? g_hash_table_lookup(
                    snapshot_guest_fds, GINT_TO_POINTER(fd)) : NULL;
                if (!description) {
                    description = GSIZE_TO_POINTER(++snapshot_next_description);
                    if (duplicate)
                        g_hash_table_insert(snapshot_guest_fds, GINT_TO_POINTER(fd), description);
                }
                g_hash_table_insert(snapshot_guest_fds, GINT_TO_POINTER((int)result), description);
            } else if (syscall_no != TARGET_NR_dup2 || fd != (int)result) {
                /* Invalidate before checking the new source, even on refusal. */
                snapshot_replay_invalidate_fd((int)result, false);
            }
        }
        if (syscall_no == TARGET_NR_close && result == 0) {
            if (!afl_fork_child)
                g_hash_table_remove(snapshot_guest_fds, GINT_TO_POINTER(fd));
            else
                snapshot_replay_invalidate_fd(fd, false);
        }
        if (fcntl_call && result >= 0 &&
            ((int)syscall_arg1 == TARGET_F_SETFL ||
             (int)syscall_arg1 == TARGET_F_SETFD))
            snapshot_replay_invalidate_fd(fd, (int)syscall_arg1 == TARGET_F_SETFL);
        /* A replay child may only repeat work whose observable effect is
         * local to this fork.  Anything it cannot isolate marks the case
         * unavailable instead of returning an unrepeatable result. */
        if (afl_fork_child && snapshot_replay_active &&
            snapshot_replay_external != NULL) {
            bool supported = true;
            const char *reason = "unsupported-syscall-family";
            SnapshotReplayInput *input;
            if (replay_refusal) {
                supported = false;
                reason = replay_refusal;
            } else if (duplicate) {
                bool cloexec = (syscall_no == TARGET_NR_dup3 &&
                                (syscall_arg2 & TARGET_O_CLOEXEC)) ||
                    (fcntl_call && (int)syscall_arg1 == TARGET_F_DUPFD_CLOEXEC);
                reason = snapshot_replay_duplicate(fd, result, cloexec);
                supported = !reason;
            } else if (!observation_probe) switch (syscall_no) {
            case TARGET_NR_read: case TARGET_NR_pread64:
            case TARGET_NR_readv: case TARGET_NR_preadv:
                if (fd < 0 && result == -TARGET_EBADF) break;
                input = snapshot_replay_input(fd);
                reason = snapshot_replay_input_invalid(input, NULL);
                supported = reason == NULL;
                if (supported && (input->flags & O_ACCMODE) == O_WRONLY) {
                    supported = result == -TARGET_EBADF;
                    reason = "read-on-write-only-fd";
                } else if (supported) {
                    supported = input->null_device ? result == 0 : result >= 0;
                    reason = "unexpected-read-result";
                }
                break;
            case TARGET_NR_write: case TARGET_NR_writev:
            case TARGET_NR_pwrite64:
#ifdef TARGET_NR_pwritev
            case TARGET_NR_pwritev:
#endif
                if (fd < 0 && result == -TARGET_EBADF) break;
                /* Captured streams without input capabilities retain the
                 * write exception. A reopened or stale FD must not inherit it. */
                input = snapshot_replay_input(fd);
                if (input == NULL && (syscall_no == TARGET_NR_write ||
                     syscall_no == TARGET_NR_writev) &&
                    (fd == STDOUT_FILENO ||
                     (fd == STDERR_FILENO && direct_stderr && result >= 0) ||
                     snapshot_patch_output_fd(fd))) break;
                reason = snapshot_replay_input_invalid(input, NULL);
                supported = reason == NULL;
                if (supported && (input->flags & O_ACCMODE) == O_RDONLY) {
                    supported = result == -TARGET_EBADF;
                    reason = "write-on-read-only-fd";
                } else if (supported && !input->null_device) {
                    supported = false;
                    reason = "write-to-mutable-fd";
                } else if (supported) {
                    supported = result >= 0;
                    reason = "unexpected-write-result";
                }
                break;
            /* newfstatat was checked on the locked path before copy-out. */
            case TARGET_NR_newfstatat:
            case TARGET_NR_fstat:
#ifdef TARGET_NR_fstat64
            case TARGET_NR_fstat64:
#endif
                if (fd < 0 && result == -TARGET_EBADF) break;
                /* Projection checked the actual host result. Only an
                 * authenticated probe may use an untracked descriptor. */
                input = snapshot_replay_input(fd);
                supported = input != NULL && result == 0;
                reason = input ? "stat-result-not-success" : "unaudited-fd";
                break;
            case TARGET_NR_fcntl:
                reason = snapshot_replay_input_invalid(snapshot_replay_input(fd), NULL);
                supported = !reason && result >= 0 &&
                    ((int)syscall_arg1 == TARGET_F_GETFD || (int)syscall_arg1 == TARGET_F_GETFL);
                break;
            case TARGET_NR_lseek:
                if (fd < 0 && result == -TARGET_EBADF) break;
                reason = snapshot_replay_input_invalid(
                    snapshot_replay_input(fd), NULL);
                supported = reason == NULL && result >= 0;
                if (reason == NULL && result < 0) reason = "seek-failed";
                break;
            case TARGET_NR_ioctl:
                if (fd < 0 && result == -TARGET_EBADF) break;
                input = snapshot_replay_input(fd);
                reason = snapshot_replay_input_invalid(input, NULL);
                supported = reason == NULL;
                if (supported) {
                    supported = input->null_device &&
                        (uint32_t)syscall_arg1 == TARGET_TCGETS &&
                        result == -TARGET_ENOTTY;
                    reason = "ioctl-not-null-tcgets-enotty";
                }
                break;
            case TARGET_NR_mmap:
                reason = snapshot_replay_mmap(result, span, syscall_arg2,
                    syscall_arg3, (int)syscall_arg4, syscall_arg5);
                supported = !reason;
                break;
            case TARGET_NR_gettid: case TARGET_NR_getpid:
                supported = result == snapshot_replay_identity(syscall_no == TARGET_NR_gettid);
                reason = "process-or-thread-identity";
                break;
            case TARGET_NR_set_tid_address:
                supported = false;
                reason = "process-or-thread-identity";
                break;
            case TARGET_NR_kill: case TARGET_NR_tgkill: case TARGET_NR_tkill:
                /* Non-self requests were refused before any host send. */
                supported = result == 0 || result == -TARGET_ERESTARTSYS ||
                    result == -TARGET_EINVAL;
                reason = "thread-directed-signal";
                break;
            case TARGET_NR_openat: case TARGET_NR_open:
                reason = syscall_no == TARGET_NR_open
                    ? snapshot_replay_open(result, AT_FDCWD, syscall_arg0, syscall_arg1)
                    : snapshot_replay_open(result, fd, syscall_arg1, syscall_arg2);
                supported = reason == NULL;
                break;
            case TARGET_NR_readlink:
                reason = snapshot_replay_readlink(result, syscall_arg0, syscall_arg2);
                supported = !reason;
                break;
            case TARGET_NR_getrandom:
                /* All host draws carry a dispatch refusal, even on success.
                 * Only the seeded resident draw can complete these 8 bytes. */
                supported = result == sizeof(uint64_t);
                reason = "getrandom-not-complete";
                break;
            /* Only fork-local operations are accepted below.  Clock, entropy
             * and process-identity queries deliberately fall through to the
             * unsupported default: an old branch vector cannot establish the
             * determinism of a child that has not executed yet. */
            case TARGET_NR_close:
                supported = result == 0 || snapshot_replay_input(fd) == NULL;
                reason = "close-failed";
                break;
            case TARGET_NR_brk: case TARGET_NR_munmap: case TARGET_NR_mprotect:
            case TARGET_NR_mremap: case TARGET_NR_madvise:
            case TARGET_NR_rt_sigaction: case TARGET_NR_rt_sigprocmask:
            case TARGET_NR_rt_sigreturn: case TARGET_NR_sigaltstack:
            case TARGET_NR_exit: case TARGET_NR_exit_group:
            case TARGET_NR_set_robust_list:
            case TARGET_NR_arch_prctl:
                break;
            default:
                supported = false;
                break;
            }
            if (!supported) {
                __atomic_store_n(snapshot_replay_external, 1u, __ATOMIC_RELEASE);
            }
            if (!supported && !snapshot_replay_syscall_reported) {
                snapshot_replay_syscall_reported = true;
                log_msg("[replay] [unsupported-syscall] [nr %lu] "
                        "[arg0 %lx] [arg1 %lx] [arg2 %lx] [arg3 %lx] "
                        "[arg4 %lx] [arg5 %lx] [ret %lld] [errno %lld] "
                        "[reason %s] [diagnostics first-only]\n",
                        (unsigned long)syscall_no, (unsigned long)syscall_arg0,
                        (unsigned long)syscall_arg1, (unsigned long)syscall_arg2,
                        (unsigned long)syscall_arg3, (unsigned long)syscall_arg4,
                        (unsigned long)syscall_arg5, (long long)result,
                        result < 0 && result >= -4095 ? -(long long)result : 0,
                        reason != NULL ? reason : "unsupported-fd-operation");
            }
        }
    }
    switch (syscall_no) {
    case TARGET_NR_read:
    case TARGET_NR_pread64: // read from file (write to buffer)
        // read(fd, buf, count) -> read count
        if ((long)ret_val > 0) {
            // addr
            SnapshotMemAccess mem_access = {
                .symbolic_addr = false,
                .symbolic_value = false,
                .addr = syscall_arg1,
                .pc = 0,
                .target = {0},
                .ptr = NULL,
                .size = ret_val
            };
            if (ret_val <= 8) {
                void *buf = g2h(syscall_arg1);
                memcpy(mem_access.target, buf, ret_val);
            }
            snapshot_write_access(&mem_access);
            /* Provenance: kernel wrote into the buffer — stale shadow
             * entries must not be reloaded. */
            sem_mem_overwrite(env, syscall_arg1, ret_val, SEM_OP_SYSCALL);
        }
        break;
    case TARGET_NR_write:
    case TARGET_NR_pwrite64: // write to file (read from buffer)
        if ((long)ret_val > 0) {
            if (syscall_no == TARGET_NR_write) snapshot_note_patch_row((int)syscall_arg0);
            SnapshotMemAccess mem_access = {
                .symbolic_addr = false,
                .symbolic_value = false,
                .observed_valid = false,
                .addr = syscall_arg1,
                .pc = 0,
                .target = {0},
                .ptr = NULL,
                .size = ret_val
            };
            if (ret_val <= 8) {
                void *buf = g2h(syscall_arg1);
                memcpy(mem_access.target, buf, ret_val);
                mem_access.observed_valid = true;
            }
            if (!observation_probe) (void)snapshot_read_access(env, &mem_access);
        }
        break;
#if defined(TARGET_NR_futex)
    case TARGET_NR_futex: // Fast user mutex
        // futex(uaddr, op, val, timeout, uaddr2, val3)
        // This QEMU version implements WAIT/WAKE/REQUEUE/CMP_REQUEUE and
        // WAKE_OP only.  Of those, only WAKE_OP writes guest memory: its
        // encoded atomic operation updates the 32-bit word at uaddr2.
        if ((long)ret_val >= 0) {
            uint32_t op = (uint32_t)syscall_arg1 & FUTEX_CMD_MASK;
            if (op == FUTEX_WAKE_OP) {
                if (syscall_arg4) {
                    sem_mem_overwrite(env, syscall_arg4, sizeof(uint32_t), SEM_OP_SYSCALL);
                }
            }
        }
        break;
#endif
#if defined(TARGET_NR_newfstatat)
    case TARGET_NR_newfstatat: // newfstatat(dirfd, pathname, statbuf, flags)
        // Kernel wrote sizeof(struct target_stat) bytes on success only.
        if ((long)ret_val == 0) {
            sem_mem_overwrite(env, syscall_arg2, sizeof(struct target_stat), SEM_OP_SYSCALL);
        }
        break;
#endif
#if defined(TARGET_NR_fstatat64)
    case TARGET_NR_fstatat64:
        if ((long)ret_val == 0) {
            sem_mem_overwrite(env, syscall_arg2, sizeof(struct target_stat64), SEM_OP_SYSCALL);
        }
        break;
#endif
#if defined(TARGET_NR_stat) || defined(TARGET_NR_lstat) || defined(TARGET_NR_fstat)
    case TARGET_NR_stat:
    case TARGET_NR_lstat:
    case TARGET_NR_fstat:
        // stat(pathname, statbuf) / lstat / fstat(fd, statbuf)
        if ((long)ret_val == 0) {
            sem_mem_overwrite(env, syscall_arg1, sizeof(struct target_stat), SEM_OP_SYSCALL);
        }
        break;
#endif
#if defined(TARGET_NR_fstat64)
    case TARGET_NR_fstat64:
        if ((abi_long)ret_val == 0) {
            sem_mem_overwrite(env, syscall_arg1, sizeof(struct target_stat64),
                              SEM_OP_SYSCALL);
        }
        break;
#endif
#if defined(TARGET_NR_statx)
    case TARGET_NR_statx: // statx(dirfd, pathname, flags, mask, statxbuf)
        if ((long)ret_val == 0) {
            sem_mem_overwrite(env, syscall_arg4, sizeof(struct target_statx), SEM_OP_SYSCALL);
        }
        break;
#endif
#if defined(TARGET_NR_statfs) || defined(TARGET_NR_fstatfs)
    case TARGET_NR_statfs:
    case TARGET_NR_fstatfs:
        // statfs(path, buf) / fstatfs(fd, buf)
        if ((long)ret_val == 0) {
            sem_mem_overwrite(env, syscall_arg1, sizeof(struct target_statfs), SEM_OP_SYSCALL);
        }
        break;
#endif
#if defined(TARGET_NR_readlink)
    case TARGET_NR_readlink: // readlink(pathname, buf, bufsiz)
        // Kernel wrote ret bytes (the link length, no NUL).
        if ((long)ret_val > 0) {
            sem_mem_overwrite(env, syscall_arg1, ret_val, SEM_OP_SYSCALL);
        }
        break;
#endif
#if defined(TARGET_NR_readlinkat)
    case TARGET_NR_readlinkat: // readlinkat(dirfd, pathname, buf, bufsiz)
        if ((long)ret_val > 0) {
            sem_mem_overwrite(env, syscall_arg2, ret_val, SEM_OP_SYSCALL);
        }
        break;
#endif
#if defined(TARGET_NR_getrandom)
    case TARGET_NR_getrandom: // getrandom(buf, buflen, flags)
        if ((long)ret_val > 0) {
            sem_mem_overwrite(env, syscall_arg0, ret_val, SEM_OP_SYSCALL);
        }
        break;
#endif
#if defined(TARGET_NR_gettimeofday)
    case TARGET_NR_gettimeofday: // gettimeofday(tv, tz)
        // QEMU's linux-user implementation writes only the timeval and
        // deliberately passes NULL for the obsolete timezone argument.
        if ((long)ret_val == 0) {
            if (syscall_arg0) {
                sem_mem_overwrite(env, syscall_arg0,
                                         sizeof(struct target_timeval), SEM_OP_SYSCALL);
            }
        }
        break;
#endif
#if defined(TARGET_NR_clock_gettime)
    case TARGET_NR_clock_gettime: // clock_gettime(clockid, tp)
        // Kernel wrote struct timespec on success only.
        if ((long)ret_val == 0 && syscall_arg1) {
            sem_mem_overwrite(env, syscall_arg1,
                                     sizeof(struct target_timespec), SEM_OP_SYSCALL);
        }
        break;
#endif
#if defined(TARGET_NR_clock_getres)
    case TARGET_NR_clock_getres: // clock_getres(clockid, res)
        if ((long)ret_val == 0 && syscall_arg1) {
            sem_mem_overwrite(env, syscall_arg1,
                                     sizeof(struct target_timespec), SEM_OP_SYSCALL);
        }
        break;
#endif
#if defined(TARGET_NR_getdents)
    case TARGET_NR_getdents: // getdents(fd, dirp, count)
        // Kernel wrote ret bytes of dirent records into dirp.
        if ((long)ret_val > 0) {
            sem_mem_overwrite(env, syscall_arg1, ret_val, SEM_OP_SYSCALL);
        }
        break;
#endif
#if defined(TARGET_NR_getdents64)
    case TARGET_NR_getdents64: // getdents64(fd, dirp, count)
        // Kernel wrote ret bytes of dirent records into dirp.
        if ((long)ret_val > 0) {
            sem_mem_overwrite(env, syscall_arg1, ret_val, SEM_OP_SYSCALL);
        }
        break;
#endif
#if defined(TARGET_NR_recvfrom)
    case TARGET_NR_recvfrom: // recvfrom(fd, buf, len, flags, src_addr, addrlen)
        // Handled exactly at the copy-out site in do_recvfrom() (payload,
        // returned sockaddr, and the in/out addrlen word).  No-op here so
        // the source hook is the single owner of socket invalidation.
        break;
#endif
#if defined(TARGET_NR_recvmsg)
    case TARGET_NR_recvmsg: // recvmsg(fd, msg, flags)
        // Handled exactly at the copy-out site in do_sendrecvmsg_locked()
        // (payload iovecs, msg_name, control data, and the returned
        // msg_namelen/msg_controllen/msg_flags header fields).  No-op here.
        break;
#endif
    /* These copy-out sites own their exact intervals, including vector
     * prefixes captured before an overlapping iovec array can be replaced. */
    case TARGET_NR_readv:
#ifdef TARGET_NR_preadv
    case TARGET_NR_preadv:
#endif
#ifdef TARGET_NR_poll
    case TARGET_NR_poll:
#endif
#ifdef TARGET_NR_ppoll
    case TARGET_NR_ppoll:
#endif
#ifdef TARGET_NR_recv
    case TARGET_NR_recv:
#endif
#ifdef TARGET_NR_getsockopt
    case TARGET_NR_getsockopt:
#endif
        break;
    case TARGET_NR_getcwd:
        if ((abi_long)ret_val > 0)
            sem_mem_overwrite(env, syscall_arg0, ret_val, SEM_OP_SYSCALL);
        break;
    case TARGET_NR_rt_sigaction:
        if ((abi_long)ret_val == 0 && syscall_arg2)
            sem_mem_overwrite(env, syscall_arg2, sizeof(struct target_sigaction), SEM_OP_SYSCALL);
        break;
    case TARGET_NR_rt_sigprocmask:
        if ((abi_long)ret_val == 0 && syscall_arg2)
            sem_mem_overwrite(env, syscall_arg2, sizeof(target_sigset_t), SEM_OP_SYSCALL);
        break;
#ifdef TARGET_NR_getrlimit
    case TARGET_NR_getrlimit:
        if ((abi_long)ret_val == 0)
            sem_mem_overwrite(env, syscall_arg1, sizeof(struct target_rlimit), SEM_OP_SYSCALL);
        break;
#endif
#ifdef TARGET_NR_prlimit64
    case TARGET_NR_prlimit64:
        if ((abi_long)ret_val == 0 && syscall_arg3)
            sem_mem_overwrite(env, syscall_arg3, sizeof(struct target_rlimit64), SEM_OP_SYSCALL);
        break;
#endif
#ifdef TARGET_NR_arch_prctl
    case TARGET_NR_arch_prctl:
        if ((abi_long)ret_val == 0 &&
            (syscall_arg0 == TARGET_ARCH_GET_FS || syscall_arg0 == TARGET_ARCH_GET_GS))
            sem_mem_overwrite(env, syscall_arg1, sizeof(abi_ulong), SEM_OP_SYSCALL);
        break;
#endif
    case TARGET_NR_ioctl:
        /* Generic ioctl conversions publish output at their successful
         * copy-out site. Unsupported commands write no guest output. */
        break;
#ifdef TARGET_NR_fcntl
    case TARGET_NR_fcntl:
#endif
#ifdef TARGET_NR_fcntl64
    case TARGET_NR_fcntl64:
#endif
        /* Scalar queries and setters do not modify caller memory; lock/owner
         * query copy-outs publish their own bounded outputs. */
        break;
    /* Audited guest-memory/lifetime no-write contracts. */
#ifdef TARGET_NR_access
    case TARGET_NR_access:
#endif
#ifdef TARGET_NR_faccessat
    case TARGET_NR_faccessat:
#endif
    case TARGET_NR_umask:
    case TARGET_NR_set_tid_address:
    case TARGET_NR_set_robust_list:
    case TARGET_NR_rt_sigreturn:
    case TARGET_NR_exit:
    case TARGET_NR_exit_group:
    case TARGET_NR_open:
    case TARGET_NR_openat:
    case TARGET_NR_close:
    case TARGET_NR_lseek:
    case TARGET_NR_dup:
    case TARGET_NR_dup2:
#ifdef TARGET_NR_dup3
    case TARGET_NR_dup3:
#endif
    case TARGET_NR_writev:
#ifdef TARGET_NR_pwritev
    case TARGET_NR_pwritev:
#endif
    case TARGET_NR_getpid:
    case TARGET_NR_getppid:
    case TARGET_NR_gettid:
    case TARGET_NR_getuid:
    case TARGET_NR_geteuid:
    case TARGET_NR_getgid:
    case TARGET_NR_getegid:
#ifdef TARGET_NR_socket
    case TARGET_NR_socket:
#endif
#ifdef TARGET_NR_bind
    case TARGET_NR_bind:
#endif
#ifdef TARGET_NR_connect
    case TARGET_NR_connect:
#endif
#ifdef TARGET_NR_listen
    case TARGET_NR_listen:
#endif
#ifdef TARGET_NR_shutdown
    case TARGET_NR_shutdown:
#endif
#ifdef TARGET_NR_send
    case TARGET_NR_send:
#endif
#ifdef TARGET_NR_sendto
    case TARGET_NR_sendto:
#endif
#ifdef TARGET_NR_sendmsg
    case TARGET_NR_sendmsg:
#endif
#ifdef TARGET_NR_setsockopt
    case TARGET_NR_setsockopt:
#endif
        break;
    case TARGET_NR_brk:
        trace_mem("New brk %lx received.\n", syscall_arg0);
        /* A failed brk returns the unchanged break, not negative errno. */
        if (last_brk_end && ret_val != last_brk_end) {
            target_ulong lo = MIN(ret_val, last_brk_end);
            target_ulong hi = MAX(ret_val, last_brk_end);
            sem_mem_overwrite(env, lo, hi - lo, SEM_OP_MAPPING);
        }
        last_brk_end = ret_val;
        break;
    case TARGET_NR_mmap:
        if ((abi_long)ret_val >= 0) {
            snapshot_add_mapping(ret_val, syscall_arg1);
            sem_mem_overwrite(env, ret_val, syscall_arg1, SEM_OP_MAPPING);
        }
        break;
    case TARGET_NR_mremap:
        if ((abi_long)ret_val >= 0) {
            snapshot_add_mapping(ret_val, syscall_arg2);
            if (ret_val != syscall_arg0) {
                sem_mem_overwrite(env, syscall_arg0, syscall_arg1, SEM_OP_MAPPING);
                sem_mem_overwrite(env, ret_val, syscall_arg2, SEM_OP_MAPPING);
            } else if (syscall_arg1 != syscall_arg2) {
                target_ulong lo = MIN(syscall_arg1, syscall_arg2);
                target_ulong hi = MAX(syscall_arg1, syscall_arg2);
                sem_mem_overwrite(env, syscall_arg0 + lo, hi - lo, SEM_OP_MAPPING);
            }
        }
        break;
    case TARGET_NR_munmap:
        if ((abi_long)ret_val == 0) {
            sem_mem_overwrite(env, syscall_arg0, syscall_arg1, SEM_OP_MAPPING);
        }
        break;
    case TARGET_NR_mprotect:
        /* Permission changes neither replace bytes nor end allocations.
         * PROT_NONE only makes the named range unavailable. */
        if (!sem_allocator_body && (abi_long)ret_val == 0 &&
            !(syscall_arg2 & (PROT_READ | PROT_WRITE | PROT_EXEC))) {
            observation_analysis_unknown("inaccessible-mapping", NULL, 0,
                                         syscall_arg0, syscall_arg1, false, false, true);
        }
        break;
    default:
        bounded_effects = false;
        break;
    }
    /* A modeled allocator owns its opaque body's effects, including arena
     * mapping changes.  Its return summary publishes payload/lifetime effects;
     * an internal syscall must not invalidate unrelated caller memory. */
    if (observation_analysis_enabled && !sem_allocator_body) {
        if (!bounded_effects) {
            /* Missing summaries are diagnostic uncertainty, not evidence of
             * arbitrary writes or allocator destruction. Observed copy-outs
             * retain their exact intervals, including partial-error outputs. */
            const unsigned regs[] = {0, 1, 11};
            observation_analysis_unknown("unmodeled-syscall-effects", regs,
                                         G_N_ELEMENTS(regs), 0, 0, false, false, false);
        }
    }
}

// Syscall Hook: munmap (linux-user/syscall.c do_syscall1())
// Do not unmap if any page in the range is in the snapshot
int snapshot_is_unmap_allowed(target_ulong addr, target_ulong len) {
    return 1;
    target_ulong end = addr + len;
    for (target_ulong p = addr; p < end; p += SNAPSHOT_PAGE_SIZE) {
        if (g_hash_table_contains(g_snapshot.pages, GSIZE_TO_POINTER(p & SNAPSHOT_PAGE_MASK))) {
            return 0; // False
        }
    }
    return 1; // True
}


void snapshot_add_mapping(target_ulong addr, target_ulong len) {
    if (addr == -1) return;
    SnapshotMapping *map = g_malloc(sizeof(SnapshotMapping));
    map->start = addr;
    map->len = len;
    g_snapshot.new_mappings = g_list_prepend(g_snapshot.new_mappings, map);
    trace_mem("[snapshot] [mmap] [add] [addr %lx] [len %ld]\n", addr, len);
}

void snapshot_remove_mapping(target_ulong addr, target_ulong len) {
    for (GList *l = g_snapshot.new_mappings; l != NULL; l = l->next) {
        SnapshotMapping *map = (SnapshotMapping *)l->data;
        g_free(map);
        trace_mem("[snapshot] [munmap] [remove] [addr %lx]\n", addr);
        return;
    }
}

void snapshot_fork_setup(void) {
    log_msg("[forkserver] [setup]\n");
}

/* Stage 7.4 owns fresh-target mapping/application.  The mapping request is
 * exactly the decoded aggregate extent; only the accepted payload interval
 * receives an OSPREY overwrite event. */
static target_ulong snapshot_alloc_pointer_target(CPUArchState *env,
                                                  uint64_t extent)
    G_GNUC_UNUSED;
static target_ulong snapshot_alloc_pointer_target(CPUArchState *env,
                                                  uint64_t extent)
{
    abi_long mapped;
    target_ulong target;

    (void)env;
    if (extent == 0 || extent > SNAPSHOT_PAGE_SIZE) {
        return (target_ulong)-1;
    }
    mapped = target_mmap(0, (abi_ulong)extent,
                         PROT_READ | PROT_WRITE,
                         MAP_PRIVATE | MAP_ANONYMOUS,
                         -1, 0);
    if (mapped == -1) {
        log_msg("[mod-pointer] [alloc-error] target_mmap failed\n");
        return (target_ulong)-1;
    }
    target = (target_ulong)(abi_ulong)mapped;
    if (target == 0 || (uint64_t)(abi_ulong)target != (uint64_t)(abi_ulong)mapped) {
        log_msg("[mod-pointer] [alloc-error] target address is not representable\n");
        return (target_ulong)-1;
    }
    log_msg("[mod-pointer] [alloc] [addr %lx] [size %llu]\n",
            target, (unsigned long long)extent);
    return target;
}

static bool snapshot_test_parse_offset(const char *text, uint64_t *out)
{
    char *end = NULL;
    uint64_t value;

    if (text == NULL || text[0] == '\0' || out == NULL) {
        return false;
    }
    errno = 0;
    value = g_ascii_strtoull(text, &end, 0);
    if (errno != 0 || end == text || *end != '\0') {
        return false;
    }
    *out = value;
    return true;
}

static bool snapshot_test_address_ref_equal(
    const OspreyRuntimeAddressRef *a, const OspreyRuntimeAddressRef *b)
{
    OspreyKey a_key;
    OspreyKey b_key;

    if (a == NULL || b == NULL) {
        return false;
    }
    a_key = osprey_addr_key(&a->address);
    b_key = osprey_addr_key(&b->address);
    return osprey_key_equal(&a_key, &b_key) && a->raw == b->raw &&
           a->instance_id == b->instance_id &&
           a->prov_object_id == b->prov_object_id &&
           a->prov_generation == b->prov_generation &&
           a->valid == b->valid;
}

static bool snapshot_test_install_applied_model(void)
{
    const char *enabled = getenv("BINRADAR_OSPREY_TEST_APPLIED_STATE");
    const char *pointer_offset_text =
        getenv("BINRADAR_OSPREY_TEST_POINTER_GLOBAL_OFFSET");
    const char *null_offset_text =
        getenv("BINRADAR_OSPREY_TEST_NULL_GLOBAL_OFFSET");
    const char *late_offset_text =
        getenv("BINRADAR_OSPREY_TEST_LATE_POINTER_GLOBAL_OFFSET");
    const char *generic_offset_text =
        getenv("BINRADAR_OSPREY_TEST_GENERIC_GLOBAL_OFFSET");
    PointerAccess *selected = NULL;
    PointerAccess *selected_late = NULL;
    PrimitiveAccess *selected_null = NULL;
    PrimitiveAccess *selected_generic = NULL;
    OspreyRuntimeAddressRef *target_ref;
    OspreyRegionInstance *target_instance = NULL;
    OspreyMutationModel *model;
    OspreyMutationEntry *entries;
    uint64_t pointer_offset = 0;
    uint64_t null_offset = 0;
    uint64_t late_offset = 0;
    uint64_t generic_offset = 0;
    uint32_t entry_count;
    uint32_t same_site_instances = 0;
    uint64_t target_extent = 13;

    if (enabled == NULL || enabled[0] == '\0' || atoi(enabled) == 0 ||
        g_osprey_ctx == NULL || shared_trace_data == NULL) {
        return false;
    }
    if (!snapshot_test_parse_offset(pointer_offset_text, &pointer_offset) ||
        !snapshot_test_parse_offset(null_offset_text, &null_offset) ||
        !snapshot_test_parse_offset(late_offset_text, &late_offset) ||
        !snapshot_test_parse_offset(generic_offset_text, &generic_offset)) {
        log_msg("[osprey] [test-model] [invalid-symbol-offsets]\n");
        return false;
    }
    for (uint32_t i = 0; i < shared_trace_data->ptr_idx &&
                           i < MAX_POINTER_ACCESS; i++) {
        PointerAccess *candidate = &shared_trace_data->pointers[i];
        uint64_t offset;

        if (candidate->cell.start.valid != 1 ||
            candidate->target_ref.valid != 1 ||
            candidate->cell.start.address.region.kind !=
                OSPREY_REGION_GLOBAL) {
            continue;
        }
        offset = (uint64_t)candidate->cell.start.address.offset;
        if (offset == pointer_offset) {
            selected = candidate;
        } else if (offset == late_offset) {
            selected_late = candidate;
        }
    }
    if (selected == NULL || selected_late == NULL ||
        !snapshot_test_address_ref_equal(&selected->target_ref,
                                         &selected_late->target_ref)) {
        log_msg("[osprey] [test-model] [missing-pointer-access]\n");
        return false;
    }
    for (uint32_t i = 0; i < shared_trace_data->prim_idx &&
                           i < MAX_PRIMITIVE_ACCESS; i++) {
        PrimitiveAccess *candidate = &shared_trace_data->primitives[i];
        uint64_t offset;

        if (candidate->size != sizeof(target_ulong) ||
            candidate->cell.start.valid != 1 ||
            candidate->cell.start.address.region.kind !=
                OSPREY_REGION_GLOBAL) {
            continue;
        }
        offset = (uint64_t)candidate->cell.start.address.offset;
        if (offset == null_offset) {
            selected_null = candidate;
        } else if (offset == generic_offset) {
            selected_generic = candidate;
        }
    }
    if (selected_null == NULL || selected_generic == NULL) {
        log_msg("[osprey] [test-model] [missing-primitive-access]\n");
        return false;
    }
    target_ref = &selected->target_ref;
    for (guint i = 0; i < g_osprey_ctx->region_instances->len; i++) {
        OspreyRegionInstance *candidate = &g_array_index(
            g_osprey_ctx->region_instances, OspreyRegionInstance, i);
        OspreyKey candidate_region = osprey_region_key(&candidate->region);
        OspreyKey target_region = osprey_region_key(
            &target_ref->address.region);

        if (!osprey_key_equal(&candidate_region, &target_region)) {
            continue;
        }
        same_site_instances++;
        if (candidate->instance_id == target_ref->instance_id &&
            candidate->raw_base <= target_ref->raw &&
            target_ref->raw < candidate->raw_max &&
            candidate->prov_object_id == target_ref->prov_object_id &&
            candidate->prov_generation == target_ref->prov_generation) {
            target_instance = candidate;
        }
    }
    if (target_instance == NULL || same_site_instances < 2 ||
        target_ref->address.region.kind != OSPREY_REGION_HEAP_SITE ||
        target_ref->raw != target_instance->raw_base ||
        target_ref->address.offset != 0 ||
        target_instance->raw_max - target_ref->raw < target_extent) {
        log_msg("[osprey] [test-model] [missing-target-instance]\n");
        return false;
    }

    entry_count = 3;
    model = g_new0(OspreyMutationModel, 1);
    entries = g_new0(OspreyMutationEntry, entry_count);
    if (model == NULL || entries == NULL) {
        g_free(entries);
        g_free(model);
        return false;
    }
    const OspreyRuntimeChunkRef *cells[3] = {
        &selected->cell, &selected_late->cell, &selected_null->cell,
    };
    for (uint32_t i = 0; i < entry_count; i++) {
        entries[i].cell.address = cells[i]->start.address;
        entries[i].cell.size = sizeof(target_ulong);
        entries[i].target_base = target_ref->address;
        entries[i].extent = target_extent;
        entries[i].support = 1;
        entries[i].kind = OSPREY_MUTATION_AGGREGATE_STRUCT;
    }
    for (uint32_t i = 1; i < entry_count; i++) {
        OspreyMutationEntry value = entries[i];
        uint32_t j = i;
        while (j > 0 && value.cell.address.offset <
                          entries[j - 1].cell.address.offset) {
            entries[j] = entries[j - 1];
            j--;
        }
        entries[j] = value;
    }
    for (uint32_t i = 0; i < entry_count; i++) entries[i].ordinal = i;
    model->version = OSPREY_MUTATION_MODEL_VERSION;
    model->entry_count = entry_count;
    model->publication_valid = 1;
    model->entries = entries;
    if (g_osprey_ctx->model != NULL) {
        osprey_model_free(g_osprey_ctx->model);
        g_osprey_ctx->model = NULL;
    }
    if (g_osprey_ctx->staged_model != NULL) {
        osprey_model_free(g_osprey_ctx->staged_model);
        g_osprey_ctx->staged_model = NULL;
    }
    osprey_mutation_model_clear(g_osprey_ctx);
    g_osprey_ctx->mutation_model = model;
    g_osprey_ctx->mutation_model_ready = true;
    g_osprey_ctx->mutation_runtime_ready = false;
    g_osprey_ctx->tx_status = OSPREY_OK;
    g_osprey_ctx->tx_stage = NULL;
    g_osprey_ctx->tx_reason = NULL;
    g_osprey_ctx->tx_model_ready = true;
    log_msg("[osprey] [test-model] [cell %lx] [late-cell %lx] "
            "[null-cell %lx] [generic-cell %lx] [target %lx] "
            "[extent %llu] [same-site %u]\n",
            (unsigned long)selected->cell.start.raw,
            (unsigned long)selected_late->cell.start.raw,
            (unsigned long)selected_null->cell.start.raw,
            (unsigned long)selected_generic->cell.start.raw,
            (unsigned long)target_ref->raw,
            (unsigned long long)target_extent, same_site_instances);
    return true;
}

static bool snapshot_apply_fresh_target(CPUArchState *env,
                                        target_ulong target,
                                        const uint8_t *bytes,
                                        uint64_t extent) G_GNUC_UNUSED;
static bool snapshot_apply_fresh_target(CPUArchState *env,
                                        target_ulong target,
                                        const uint8_t *bytes,
                                        uint64_t extent)
{
    if (env == NULL || target == 0 || bytes == NULL || extent == 0 ||
        extent > SNAPSHOT_PAGE_SIZE) {
        return false;
    }
    memcpy(g2h(target), bytes, (size_t)extent);
    sem_mem_overwrite(env, target, (target_ulong)extent,
                      SEM_OP_SNAPSHOT);
    return true;
}

/* Stage 7.5 test-only observation.  The file is opt-in, append-only, and
 * outside the forkserver protocol; production runs never open it.  Keep the
 * record fixed-width and address-bearing only for the concrete child state,
 * never host pointers or model identities. */
static uint64_t snapshot_test_observation_digest(const uint8_t *bytes,
                                                 uint64_t size)
{
    uint64_t digest = 1469598103934665603ULL;
    for (uint64_t i = 0; i < size; i++) {
        digest ^= bytes[i];
        digest *= 1099511628211ULL;
    }
    return digest;
}

static void snapshot_test_observe_write(const SnapshotMutationWrite *write,
                                        target_ulong fresh_target,
                                        target_ulong before_value,
                                        bool applied)
{
    const char *path = getenv("BINRADAR_OSPREY_TEST_OBSERVATION_FILE");
    const uint8_t *observed_target = NULL;
    uint8_t cell_bytes[sizeof(target_ulong)] = {0};
    uint64_t observed_extent = 0;
    uint64_t digest = 0;
    target_ulong cell_value = 0;
    uint8_t first = 0;
    uint8_t last = 0;
    int fd;

    if (path == NULL || path[0] == '\0' || write == NULL) return;
    if (applied && fresh_target != 0 && write->target.extent != 0) {
        observed_target = g2h(fresh_target);
        observed_extent = write->target.extent;
    } else if (applied && write->target.resolved_end >
                              write->target.resolved_raw) {
        observed_target = g2h((target_ulong)write->target.resolved_raw);
        observed_extent = write->target.resolved_end -
                          write->target.resolved_raw;
    }
    if (observed_target != NULL) {
        digest = snapshot_test_observation_digest(observed_target,
                                                   observed_extent);
        first = observed_target[0];
        last = observed_target[observed_extent - 1];
    }
    if (applied) {
        size_t cell_size = MIN((size_t)write->size, sizeof(cell_bytes));
        if (write->addr < SNAPSHOT_PAGE_SIZE) {
            memcpy(cell_bytes, write->value, cell_size);
        } else {
            memcpy(cell_bytes, g2h(write->addr), cell_size);
        }
        memcpy(&cell_value, cell_bytes, sizeof(cell_value));
    }
    fd = open(path, O_WRONLY | O_CREAT | O_APPEND, 0600);
    if (fd < 0) return;
    dprintf(fd,
            "[stage7-observation] [status %s] [kind %u] [cell %lx] "
            "[before %lx] [value %lx] [target %lx] [extent %llu] "
            "[digest %016llx] [first %02x] [last %02x] "
            "[resolved_raw %lx] [resolved_end %lx]\n",
            applied ? "ok" : "apply-failure", (unsigned)write->kind,
            (unsigned long)write->addr, (unsigned long)before_value,
            (unsigned long)cell_value, (unsigned long)fresh_target,
            (unsigned long long)observed_extent,
            (unsigned long long)digest, first, last,
            (unsigned long)write->target.resolved_raw,
            (unsigned long)write->target.resolved_end);
    close(fd);
}

static int64_t snapshot_expr_index_from_ptr(const Expr *expr)
{
    uintptr_t base;
    uintptr_t end;
    uintptr_t value;

    if (expr == NULL || pool == NULL || next_free_expr == NULL) {
        return -1;
    }
    base = (uintptr_t)pool;
    end = (uintptr_t)next_free_expr;
    value = (uintptr_t)expr;
    if (value < base || value >= end ||
        ((value - base) % sizeof(Expr)) != 0) {
        return -1;
    }
    return (int64_t)((value - base) / sizeof(Expr));
}

static SnapshotMutationPlan *snapshot_mutation_new(
    const MutationCandidate *candidate, SnapshotMutationKind kind,
    const uint8_t *value, uint32_t size, uint64_t target_extent,
    const uint8_t *target_bytes)
{
    if (candidate == NULL) {
        return NULL;
    }
    const uint8_t *source_value = value != NULL ? value : candidate->value;
    return snapshot_mutation_new_descriptor(
        (target_ulong)candidate->addr, size,
        snapshot_expr_index_from_ptr(candidate->expr), -1, kind,
        source_value, target_extent, target_bytes);
}

/* Modify guest program's state based on mod_manager. */
static void mod_manager_init(void)
{
    if (mod_manager == NULL && !mutation_analysis_started) {
        mod_manager = g_new0(ModificationManager, 1);
        mod_manager->modifications = g_queue_new();
        mod_manager->current = NULL;
        mutation_analysis_started = true;
    }
}

static void snapshot_modification_manager_free(ModificationManager *manager)
{
    if (manager == NULL) {
        return;
    }
    if (manager->modifications != NULL) {
        g_queue_free_full(manager->modifications,
                          (GDestroyNotify)snapshot_mutation_free);
    }
    snapshot_mutation_free(manager->current);
    g_free(manager);
}

static void snapshot_mutation_history_free(void)
{
    GHashTable *value_tables[] = {
        g_read_access_tainted_primitives_all,
        g_read_access_pointers_all,
    };
    GHashTable *alias_tables[] = {
        g_read_access_tainted_primitives_original,
        g_read_access_pointers_original,
    };
    for (size_t ti = 0; ti < G_N_ELEMENTS(value_tables); ti++) {
        GHashTable *table = value_tables[ti];
        if (table != NULL) {
            GHashTableIter iter;
            gpointer key, value;
            g_hash_table_iter_init(&iter, table);
            while (g_hash_table_iter_next(&iter, &key, &value)) {
                g_free(value);
            }
            g_hash_table_destroy(table);
        }
        if (ti == 0) g_read_access_tainted_primitives_all = NULL;
        if (ti == 1) g_read_access_pointers_all = NULL;
    }
    if (alias_tables[0] != NULL) {
        g_hash_table_destroy(alias_tables[0]);
        g_read_access_tainted_primitives_original = NULL;
    }
    if (alias_tables[1] != NULL) {
        g_hash_table_destroy(alias_tables[1]);
        g_read_access_pointers_original = NULL;
    }
}

static void snapshot_modification_manager_reset(bool analysis_started)
{
    snapshot_modification_manager_free(mod_manager);
    mod_manager = NULL;
    snapshot_mutation_baseline_free(snapshot_mutation_baseline);
    snapshot_mutation_baseline = NULL;
    snapshot_mutation_history_free();
    mutation_analysis_started = analysis_started;
}


bool snapshot_mutation_writable_span(target_ulong addr,
                                     uint32_t size)
{
    uint64_t end;
    target_ulong page;

    if (addr < SNAPSHOT_PAGE_SIZE || size == 0 ||
        (uint64_t)addr > UINT64_MAX - size) return false;
    end = (uint64_t)addr + size;
    if (end <= (uint64_t)addr) return false;
    page = addr & SNAPSHOT_PAGE_MASK;
    for (;;) {
        if (!is_valid_address(page, true)) return false;
        if ((uint64_t)page + SNAPSHOT_PAGE_SIZE >= end) break;
        if (page > UINT64_MAX - SNAPSHOT_PAGE_SIZE) return false;
        page += SNAPSHOT_PAGE_SIZE;
    }
    return true;
}

typedef struct SnapshotMutationApplyContext {
    CPUArchState *cpu_env;
    int remaining;
} SnapshotMutationApplyContext;

static bool snapshot_mutation_child_read_cell(void *opaque,
                                              target_ulong addr,
                                              uint32_t size,
                                              target_ulong *value_out)
{
    SnapshotMutationApplyContext *context = opaque;
    if (context == NULL || context->cpu_env == NULL || value_out == NULL) {
        return false;
    }
    *value_out = 0;
    if (addr < SNAPSHOT_PAGE_SIZE) {
        if (addr >= CPU_NB_REGS) return false;
        *value_out = context->cpu_env->regs[(size_t)addr];
        return true;
    }
    if (!snapshot_mutation_writable_span(addr, size)) return false;
    memcpy(value_out, g2h(addr), size);
    return true;
}

static target_ulong snapshot_mutation_child_allocate_target(
    void *opaque, uint64_t extent)
{
    SnapshotMutationApplyContext *context = opaque;
    return snapshot_alloc_pointer_target(context->cpu_env, extent);
}

static bool snapshot_mutation_child_initialize_target(
    void *opaque, target_ulong target, const uint8_t *bytes, uint64_t extent)
{
    SnapshotMutationApplyContext *context = opaque;
    return snapshot_apply_fresh_target(context->cpu_env, target, bytes, extent);
}

static void snapshot_mutation_child_publish_cell(
    void *opaque, const SnapshotMutationWrite *write, const uint8_t *value)
{
    SnapshotMutationApplyContext *context = opaque;
    CPUArchState *cpu_env = context->cpu_env;
    if (write->addr < SNAPSHOT_PAGE_SIZE) {
        target_ulong reg_value = 0;
        memcpy(&reg_value, value, sizeof(reg_value));
        cpu_env->regs[(size_t)write->addr] = reg_value;
        sem_reg_overwrite(cpu_env, (int)write->addr, SEM_OP_SNAPSHOT);
        log_msg("[mod-reg] [register %ld] [size %ld] [total %d]\n",
                write->addr, write->size, context->remaining);
    } else {
        memcpy(g2h(write->addr), value, write->size);
        sem_mem_overwrite(cpu_env, write->addr, write->size,
                          SEM_OP_SNAPSHOT);
        log_msg("[mod] [addr %lx] [size %ld] [total %d]\n",
                write->addr, write->size, context->remaining);
    }
}

static void snapshot_mutation_child_observe(
    void *opaque, const SnapshotMutationWrite *write,
    target_ulong fresh_target, target_ulong before_value, bool applied)
{
    (void)opaque;
    snapshot_test_observe_write(write, fresh_target, before_value, applied);
}

static const SnapshotMutationApplyHost snapshot_mutation_child_host = {
    .read_cell = snapshot_mutation_child_read_cell,
    .allocate_target = snapshot_mutation_child_allocate_target,
    .initialize_target = snapshot_mutation_child_initialize_target,
    .publish_cell = snapshot_mutation_child_publish_cell,
    .observe_write = snapshot_mutation_child_observe,
};

/* Called after fork to apply the immutable current plan to the child's view. */
static void snapshot_modify_memory(CPUArchState *cpu_env)
{
    SnapshotMutationApplyContext context;
    SnapshotMutationApplyResult result;

    snapshot_mutation_read_witness_disarm();
    if (mod_manager == NULL) return;
    context.cpu_env = cpu_env;
    context.remaining = g_queue_get_length(mod_manager->modifications);
    result = snapshot_mutation_apply(mod_manager->current,
                                     &snapshot_mutation_child_host,
                                     &context);
    if (result == SNAPSHOT_MUTATION_APPLY_OK) {
        if (shared_trace_data != NULL && mod_manager->current != NULL) {
            __atomic_store_n(&shared_trace_data->mutation_plan_applied, 1,
                             __ATOMIC_RELEASE);
            if (mod_manager->current->advisor_id ==
                    SNAPSHOT_SYMBOLIC_ADVISOR_ID) {
                shared_trace_data->symbolic_advisor_plan_applied = 1;
            }
        }
        /* The child-local matcher becomes live only after every plan write
         * has passed preflight and been atomically published. */
        snapshot_mutation_read_witness_arm(mod_manager->current);
        return;
    }

    static const char *const errors[] = {
        [SNAPSHOT_MUTATION_APPLY_EMPTY] = "empty mutation plan",
        [SNAPSHOT_MUTATION_APPLY_ALLOCATION] =
            "child write staging allocation failed",
        [SNAPSHOT_MUTATION_APPLY_KIND] = "invalid mutation kind",
        [SNAPSHOT_MUTATION_APPLY_WIDTH] = "invalid mutation width",
        [SNAPSHOT_MUTATION_APPLY_TARGET] = "invalid fresh target",
        [SNAPSHOT_MUTATION_APPLY_REGISTER] = "invalid mutation register",
        [SNAPSHOT_MUTATION_APPLY_DUPLICATE_REGISTER] = "duplicate register",
        [SNAPSHOT_MUTATION_APPLY_DESTINATION] = "unwritable destination",
        [SNAPSHOT_MUTATION_APPLY_OVERLAP] = "overlapping destinations",
        [SNAPSHOT_MUTATION_APPLY_FRESH_TARGET] = "fresh target failed",
    };
    const char *message = result < G_N_ELEMENTS(errors) ? errors[result] : NULL;
    log_msg("[mod] [apply-error] %s\n", message != NULL ? message : "unknown");
    exit_with_status(1);
}

#ifdef SNAPSHOT_DEBUG
static void snapshot_sig_handler(int sig, siginfo_t *si, void *ctx) {
    CPUState *cpu = thread_cpu;
    CPUArchState *env = cpu ? cpu->env_ptr : NULL;
    snapshot_record_guest_crash(env, 0, sig, si ? si->si_code : 0, 0, si ? (uintptr_t)si->si_addr : 0, "host crashed!!");
    void *frames[SNAPSHOT_BT_DEPTH];
    int n = backtrace(frames, SNAPSHOT_BT_DEPTH);
    dprintf(STDERR_FILENO, "[forkserver-child] fata signal %d (%s) addr=%p\n", sig, strsignal(sig), si ? si->si_addr : NULL);
    backtrace_symbols_fd(frames, n, STDERR_FILENO);
    exit_with_status(128 + sig);
}

static void snapshot_install_crash_handler(void) {
    struct sigaction sa = {
        .sa_sigaction = snapshot_sig_handler,
        .sa_flags = SA_SIGINFO | SA_RESETHAND
    };
    sigemptyset(&sa.sa_mask);
    sigaction(SIGSEGV, &sa, NULL);
    sigaction(SIGBUS, &sa, NULL);
    sigaction(SIGABRT, &sa, NULL);
}
#endif

static void flip_bits(uint8_t *target, int size) {
    for (int i = 0; i < size; i++) {
        target[i] = ~target[i];
    }
}

static void snapshot_mutation_copy_value(uint8_t *dst,
                                          const MutationCandidate *source)
{
    memcpy(dst, source->value,
           sizeof(((SnapshotMutationWrite *)0)->value));
}

/* Generic primitive generation is built completely off-queue.  The source
 * candidate is never modified, and the whole batch becomes visible at once. */
static bool add_modification_primitive(GQueue *modifications,
                                       const MutationCandidate *source)
{
    if (modifications == NULL || source == NULL || source->size == 0 ||
        source->size > sizeof(((SnapshotMutationWrite *)0)->value)) {
        return false;
    }

    uint8_t values[3][sizeof(target_ulong)];
    uint8_t legacy_work[sizeof(target_ulong)];
    memset(values, 0, sizeof(values));
    snapshot_mutation_copy_value(legacy_work, source);
    uint32_t count = 0;
    uint64_t original = 0;
    memcpy(&original, source->value, source->size);

    if (source->size == 1) {
        if (original != 0) {
            legacy_work[0] = 0;
            memcpy(values[count++], legacy_work, sizeof(legacy_work));
        }
        if (original != 1) {
            memcpy(values[count], legacy_work, sizeof(legacy_work));
            values[count++][0] = 1;
        }
        flip_bits(legacy_work, source->size);
        memcpy(values[count++], legacy_work, sizeof(legacy_work));
    } else if (source->size == 2) {
        if (original != 0) {
            snapshot_mutation_copy_value(values[count], source);
            memset(values[count++], 0, source->size);
        }
        if (original != 1) {
            snapshot_mutation_copy_value(values[count], source);
            memset(values[count], 0, source->size);
            values[count++][0] = 1;
            memset(legacy_work, 0, source->size);
            legacy_work[0] = 1;
        }
        flip_bits(legacy_work, source->size);
        memcpy(values[count++], legacy_work, sizeof(legacy_work));
    } else if (source->size == 4 || source->size == 8) {
        if (original != 0) {
            snapshot_mutation_copy_value(values[count], source);
            memset(values[count], 0, source->size);
            count++;
        }
        if (original != 1) {
            snapshot_mutation_copy_value(values[count], source);
            memset(values[count], 0, source->size);
            values[count][0] = 1;
            count++;
        }
        snapshot_mutation_copy_value(values[count], source);
        flip_bits(values[count], source->size);
        count++;
    } else if (source->size < 8) {
        snapshot_mutation_copy_value(values[0], source);
        flip_bits(values[0], source->size);
        count = 1;
    } else {
        /* Preserve the existing no-op policy for unsupported widths. */
        return false;
    }

    SnapshotMutationPlan *batch[3] = {NULL, NULL, NULL};
    for (uint32_t i = 0; i < count; i++) {
        batch[i] = snapshot_mutation_new(source, SNAPSHOT_MUTATION_BYTES,
                                          values[i], source->size, 0, NULL);
        if (batch[i] == NULL) {
            snapshot_mutation_free_batch(batch, count);
            return false;
        }
    }
    return snapshot_mutation_enqueue_batch(modifications, batch, count);
}

static bool add_untyped_pointer_candidate(GQueue *modifications,
                                          const MutationCandidate *source)
{
    uint8_t null_value[sizeof(target_ulong)] = {0};
    SnapshotMutationPlan *mod = snapshot_mutation_new(
        source, SNAPSHOT_MUTATION_POINTER_NULL, null_value, source->size,
        0, NULL);
    if (mod == NULL) {
        return false;
    }
    return snapshot_mutation_enqueue_one(modifications, mod);
}

typedef enum SnapshotPointerSource {
    SNAPSHOT_POINTER_FROM_PRIMITIVE = 0,
    SNAPSHOT_POINTER_FROM_ACCESS = 1,
} SnapshotPointerSource;
/* Resolve one baseline pointer access and enqueue its complete typed batch.
 * This focused Stage 7 source lane uses the same compact resolver as the
 * production coordinator sink below; it does not adapt a decoded full model. */
static bool add_pointer_typed_candidate(
    GQueue *modifications, const MutationCandidate *source,
    const OspreyRuntimeChunkRef *cell,
    const OspreyRuntimeAddressRef *target_ref, bool typed_allowed,
    SnapshotPointerSource source_kind) G_GNUC_UNUSED;

static bool add_pointer_typed_candidate(
    GQueue *modifications, const MutationCandidate *source,
    const OspreyRuntimeChunkRef *cell,
    const OspreyRuntimeAddressRef *target_ref, bool typed_allowed,
    SnapshotPointerSource source_kind)
{
    const OspreyMutationModel *model = NULL;
    OspreyRuntimePointerResolution resolution;
    OspreyRuntimeResolveStatus status;
    uint8_t zero_value[sizeof(target_ulong)] = {0};
    target_ulong concrete_value;
    uint32_t count = 0;
    SnapshotMutationPlan *batch[3] = {NULL, NULL, NULL};

    if (!typed_allowed || source == NULL ||
        source->size != sizeof(target_ulong) || cell == NULL ||
        cell->start.valid != 1 || cell->size != source->size ||
        cell->start.raw != (uint64_t)source->addr || g_osprey_ctx == NULL ||
        !g_osprey_ctx->config.enabled || !osprey_collect_enabled ||
        !osprey_runtime_mutation_prepare(g_osprey_ctx)) {
        goto generic;
    }
    model = osprey_runtime_mutation_model(g_osprey_ctx);
    if (model == NULL) goto generic;
    memcpy(&concrete_value, source->value, sizeof(concrete_value));
    status = osprey_runtime_resolve_pointer(
        g_osprey_ctx, model, cell, concrete_value, target_ref,
        &resolution);
    if (getenv("BINRADAR_OSPREY_TEST_APPLIED_STATE") != NULL) {
        log_msg("[osprey] [test-plan] [addr %lx] [value %lx] [status %d] "
                "[extent %llu] [target-valid %u] [runtime-target %u]\n",
                (unsigned long)source->addr,
                (unsigned long)concrete_value, (int)status,
                (unsigned long long)resolution.target_extent,
                resolution.target_valid, resolution.has_runtime_target);
    }
    if (status != OSPREY_RUNTIME_RESOLVED || resolution.target_extent == 0 ||
        resolution.target_extent > SNAPSHOT_PAGE_SIZE) {
        goto generic;
    }

    if (concrete_value == 0) {
        uint8_t fills[3][SNAPSHOT_PAGE_SIZE];
        memset(fills[0], 0, sizeof(fills[0]));
        memset(fills[1], 1, sizeof(fills[1]));
        memset(fills[2], 0xff, sizeof(fills[2]));
        for (uint32_t i = 0; i < G_N_ELEMENTS(fills); i++) {
            batch[count++] = snapshot_mutation_new(
                source, SNAPSHOT_MUTATION_POINTER_FRESH, zero_value,
                sizeof(target_ulong), resolution.target_extent,
                fills[i]);
            if (batch[count - 1] == NULL) {
                snapshot_mutation_free_batch(batch, count);
                goto generic;
            }
        }
    } else {
        uint64_t target_raw;
        uint64_t target_end;
        uint64_t oob;
        target_ulong oob_value;
        uint8_t oob_bytes[sizeof(target_ulong)];

        if (!resolution.has_runtime_target || !resolution.target_valid ||
            target_ref == NULL) {
            goto generic;
        }
        target_raw = resolution.target.raw;
        if (target_raw > UINT64_MAX - resolution.target_extent) {
            goto generic;
        }
        target_end = target_raw + resolution.target_extent;
        if (target_end <= target_raw || target_end > UINT64_MAX - 0x10u) {
            goto generic;
        }
        oob = target_end + 0x10u;
        if (oob < target_end ||
            (oob >= target_raw && oob < target_end)) {
            goto generic;
        }
        oob_value = (target_ulong)oob;
        if ((uint64_t)oob_value != oob) goto generic;
        memcpy(oob_bytes, &oob_value, sizeof(oob_value));

        batch[count++] = snapshot_mutation_new(
            source, SNAPSHOT_MUTATION_POINTER_NULL, zero_value,
            sizeof(target_ulong), 0, NULL);
        batch[count++] = snapshot_mutation_new(
            source, SNAPSHOT_MUTATION_POINTER_OOB, oob_bytes,
            sizeof(target_ulong), 0, NULL);
        if (batch[0] == NULL || batch[1] == NULL) {
            snapshot_mutation_free_batch(batch, count);
            goto generic;
        }
        batch[0]->mods[0].target.resolved_raw = target_raw;
        batch[0]->mods[0].target.resolved_end = target_end;
        batch[1]->mods[0].target.resolved_raw = target_raw;
        batch[1]->mods[0].target.resolved_end = target_end;
    }
    if (snapshot_mutation_enqueue_batch(modifications, batch, count)) {
        return true;
    }

generic:
    if (source_kind == SNAPSHOT_POINTER_FROM_ACCESS) {
        return add_untyped_pointer_candidate(modifications, source);
    }
    return add_modification_primitive(modifications, source);
}

static bool snapshot_mutation_legacy_emit_family(
    SnapshotOspreyAdapter *adapter,
    const SnapshotMutationBaselineEntry *entry,
    SnapshotMutationProposalSink *sink)
{
    OspreyRuntimePointerResolution resolution;
    OspreyRuntimeResolveStatus status;
    SnapshotMutationProposalFamily family;
    SnapshotMutationProposalVariant variants[3];
    SnapshotMutationProposalWrite writes[3];
    uint8_t fills[3][SNAPSHOT_PAGE_SIZE];
    target_ulong concrete_value;
    uint32_t count;

    if (entry == NULL || sink == NULL ||
        (entry->source_kind != SNAPSHOT_MUTATION_SOURCE_PRIMITIVE &&
         entry->source_kind != SNAPSHOT_MUTATION_SOURCE_POINTER)) {
        return false;
    }
    memcpy(&concrete_value, entry->planner_bytes, sizeof(concrete_value));
    status = snapshot_osprey_adapter_resolve_pointer(
        adapter, entry, concrete_value, &resolution);
    if (getenv("BINRADAR_OSPREY_TEST_APPLIED_STATE") != NULL) {
        log_msg("[osprey] [test-plan] [addr %lx] [value %lx] [status %d] "
                "[extent %llu] [target-valid %u] [runtime-target %u]\n",
                (unsigned long)entry->addr, (unsigned long)concrete_value,
                (int)status, (unsigned long long)resolution.target_extent,
                resolution.target_valid, resolution.has_runtime_target);
    }
    if (status != OSPREY_RUNTIME_RESOLVED || resolution.target_extent == 0 ||
        resolution.target_extent > SNAPSHOT_PAGE_SIZE) {
        return false;
    }

    memset(&family, 0, sizeof(family));
    memset(variants, 0, sizeof(variants));
    memset(writes, 0, sizeof(writes));
    family.advisor_id = 1; /* first in-process advisor: OSPREY type */
    family.advisor_priority = 0;
    family.family_id = entry->token.source_ordinal;
    family.primary_seed = entry->token;
    family.seed_semantics = SNAPSHOT_MUTATION_SEED_SNAPSHOT_STATE;
    family.variants = variants;
    memset(fills, 0, sizeof(fills));

    if (concrete_value == 0) {
        memset(fills[1], 1, sizeof(fills[1]));
        memset(fills[2], 0xff, sizeof(fills[2]));
        count = 3;
        for (uint32_t i = 0; i < count; i++) {
            variants[i].variant_id = i;
            variants[i].write_count = 1;
            variants[i].writes = &writes[i];
            writes[i].destination = entry->token;
            writes[i].kind = SNAPSHOT_MUTATION_POINTER_FRESH;
            writes[i].size = sizeof(target_ulong);
            writes[i].target_extent = resolution.target_extent;
            writes[i].target_bytes = fills[i];
            memcpy(writes[i].value, entry->planner_bytes,
                   sizeof(writes[i].value));
        }
    } else {
        uint64_t target_raw;
        uint64_t target_end;
        uint64_t oob;
        target_ulong oob_value;

        if (!resolution.has_runtime_target || !resolution.target_valid ||
            !entry->target_ref_valid) {
            return false;
        }
        target_raw = resolution.target.raw;
        if (target_raw > UINT64_MAX - resolution.target_extent) return false;
        target_end = target_raw + resolution.target_extent;
        if (target_end <= target_raw || target_end > UINT64_MAX - 0x10u) {
            return false;
        }
        oob = target_end + 0x10u;
        if (oob < target_end ||
            (oob >= target_raw && oob < target_end)) return false;
        oob_value = (target_ulong)oob;
        if ((uint64_t)oob_value != oob) return false;
        count = 2;
        for (uint32_t i = 0; i < count; i++) {
            variants[i].variant_id = i;
            variants[i].write_count = 1;
            variants[i].writes = &writes[i];
            writes[i].destination = entry->token;
            writes[i].size = sizeof(target_ulong);
            writes[i].target_extent = 0;
            writes[i].target_bytes = NULL;
            writes[i].resolved_raw = target_raw;
            writes[i].resolved_end = target_end;
        }
        writes[0].kind = SNAPSHOT_MUTATION_POINTER_NULL;
        writes[1].kind = SNAPSHOT_MUTATION_POINTER_OOB;
        memcpy(writes[1].value, &oob_value, sizeof(oob_value));
    }
    family.variant_count = count;
    return snapshot_mutation_sink_submit(sink, &family);
}

static void snapshot_mutation_legacy_advisor(
    SnapshotOspreyAdapter *adapter,
    const SnapshotMutationBaseline *baseline,
    SnapshotMutationProposalSink *sink)
{
    if (adapter == NULL || baseline == NULL || sink == NULL) return;
    for (uint32_t i = 0; i < baseline->entry_count; i++) {
        (void)snapshot_mutation_legacy_emit_family(
            adapter, &baseline->entries[i], sink);
    }
}

// In parent process, called after child execution
// Return: remaining modifications
static int select_next_modification(SnapshotExitInfo *exit_info) {
    (void)exit_info;

    if (mod_manager == NULL) {
        return 0;
    }

    if (mod_manager->current != NULL) {
        snapshot_mutation_free(mod_manager->current);
        mod_manager->current = NULL;
    }
    mod_manager->current = g_queue_pop_head(mod_manager->modifications);
    if (mod_manager->current == NULL) {
        log_msg("[analyze] [done] consumed all modifications\n");
        if (shared_trace_data != NULL) {
            memset(shared_trace_data, 0, sizeof(SharedTraceData));
        }
        if (binradar_manager == NULL || !binradar_manager->replay_mode)
            snapshot_modification_manager_reset(true);
        return 0;
    }

    // Finished: reset shared_trace_data
    memset(shared_trace_data, 0, sizeof(SharedTraceData));
    return g_queue_get_length(mod_manager->modifications) + 1;
}

/* Retire the plan one discarded attempt ran and own the next queued plan,
 * without publishing any evidence or analysis for the discarded attempt.
 * Returns the number of plans that have not been executed yet, including the
 * plan popped here.  A discarded attempt consumes its plan exactly once; a
 * no-observation or unusable attempt therefore never stalls the queue and
 * never commits a fabricated frame. */
static uint32_t snapshot_advance_modification_plan(void)
{
    return (uint32_t)select_next_modification(NULL);
}

static bool snapshot_mutation_baseline_add_history(
    const SnapshotObservationView *observations)
{
    const uint32_t prim_count = observations->primitive_count;
    const uint32_t ptr_count = observations->pointer_count;
    if (g_read_access_tainted_primitives_original == NULL) {
        g_read_access_tainted_primitives_original =
            g_hash_table_new_full(g_direct_hash, g_direct_equal, NULL, NULL);
        g_read_access_pointers_original =
            g_hash_table_new_full(g_direct_hash, g_direct_equal, NULL, NULL);
        g_read_access_tainted_primitives_all =
            g_hash_table_new_full(g_direct_hash, g_direct_equal, NULL, NULL);
        g_read_access_pointers_all =
            g_hash_table_new_full(g_direct_hash, g_direct_equal, NULL, NULL);
    }
    for (uint32_t i = 0; i < prim_count; i++) {
        PrimitiveAccess *copy = g_try_malloc(sizeof(*copy));
        if (copy == NULL) return false;
        *copy = observations->primitives[i];
        g_hash_table_insert(g_read_access_tainted_primitives_original,
                            GSIZE_TO_POINTER(copy->addr), copy);
        g_hash_table_insert(g_read_access_tainted_primitives_all,
                            GSIZE_TO_POINTER(copy->addr), copy);
    }
    for (uint32_t i = 0; i < ptr_count; i++) {
        PointerAccess *copy = g_try_malloc(sizeof(*copy));
        if (copy == NULL) return false;
        *copy = observations->pointers[i];
        g_hash_table_insert(g_read_access_pointers_original,
                            GSIZE_TO_POINTER(copy->addr), copy);
        g_hash_table_insert(g_read_access_pointers_all,
                            GSIZE_TO_POINTER(copy->addr), copy);
    }
    return true;
}

static void snapshot_mutation_baseline_fill_common(
    SnapshotMutationBaselineEntry *entry, uint64_t epoch,
    uint32_t ordinal, SnapshotMutationLane lane,
    SnapshotMutationSourceKind source_kind, uintptr_t addr, uint32_t size,
    uintptr_t pc, uint64_t access_id, int64_t expr_index,
    int64_t query_index)
{
    memset(entry, 0, sizeof(*entry));
    entry->token.run_epoch = epoch;
    entry->token.source_ordinal = ordinal;
    entry->lane = lane;
    entry->source_kind = source_kind;
    entry->access_id = access_id;
    entry->pc = pc;
    entry->addr = (target_ulong)addr;
    entry->size = size;
    entry->eligible = true;
    entry->typed_eligible = true;
    entry->protected_addr = snapshot_range_is_protected(entry->addr, size);
    entry->expr_index = expr_index;
    entry->query_index = query_index;
}

static SnapshotMutationBaseline *snapshot_mutation_baseline_build(
    const SnapshotObservationView *observations,
    const ArgumentInfo *arg_info, size_t num_arg_regs)
{
    if (observations == NULL) return NULL;
    const SnapshotExitInfo *exit_info = &observations->exit_info;
    const uint32_t prim_count = observations->primitive_count;
    const uint32_t ptr_count = observations->pointer_count;
    const bool counts_valid = observations->counts_valid;
    size_t argument_count = 0;
    size_t total;
    uint64_t epoch;
    SnapshotMutationBaseline *baseline;
    uint32_t ordinal = 0;

    for (size_t i = 0; i < num_arg_regs; i++) {
        if (arg_info != NULL && arg_info[i].expr != NULL) argument_count++;
    }
    total = (size_t)prim_count + (size_t)ptr_count + argument_count;
    if (total > UINT32_MAX || total > SIZE_MAX / sizeof(*baseline->entries)) {
        return NULL;
    }
    baseline = snapshot_mutation_try_malloc0(sizeof(*baseline));
    if (baseline == NULL) return NULL;
    epoch = observations->run_epoch;
    baseline->run_epoch = epoch;
    baseline->entry_count = (uint32_t)total;
    baseline->counts_valid = counts_valid;
    baseline->query_start = snapshot_mutation_query_start;
    baseline->query_end = snapshot_query_cursor_index(exit_info);
    baseline->expr_start = snapshot_mutation_expr_start;
    baseline->expr_end = snapshot_expr_cursor_index(exit_info);
    /* Half-open [start, end) windows over raw pool differences.  An entry
     * beyond the exit or an unpublished cursor makes the window unusable, so
     * the advisor sees no window rather than a reversed or unbounded one. */
    if (baseline->query_start < 0 || baseline->query_end < 0 ||
        baseline->query_start > baseline->query_end ||
        !snapshot_query_cursor_valid(baseline->query_end)) {
        baseline->query_start = -1;
        baseline->query_end = -1;
    }
    if (baseline->expr_start < 0 || baseline->expr_end < 0 ||
        baseline->expr_start > baseline->expr_end ||
        !snapshot_expr_cursor_valid(baseline->expr_end)) {
        baseline->expr_start = -1;
        baseline->expr_end = -1;
    }
    if (total != 0) {
        baseline->entries = snapshot_mutation_try_malloc0(
            total * sizeof(*baseline->entries));
        if (baseline->entries == NULL) {
            snapshot_mutation_baseline_free(baseline);
            return NULL;
        }
    }

    if (!snapshot_mutation_baseline_add_history(observations)) {
        snapshot_mutation_baseline_free(baseline);
        snapshot_mutation_history_free();
        return NULL;
    }

    for (uint32_t i = 0; i < prim_count; i++, ordinal++) {
        const PrimitiveAccess *source = &observations->primitives[i];
        SnapshotMutationBaselineEntry *entry = &baseline->entries[ordinal];
        bool epoch_valid = source->run_epoch == epoch;
        snapshot_mutation_baseline_fill_common(
            entry, epoch, ordinal, SNAPSHOT_MUTATION_LANE_PRIMITIVE,
            SNAPSHOT_MUTATION_SOURCE_PRIMITIVE, source->addr,
            source->size > 0 ? (uint32_t)source->size : 0, source->pc,
            source->access_id, source->expr_index, source->query_index);
        if (source->size <= 0 ||
            (uint32_t)source->size > sizeof(entry->planner_bytes)) {
            entry->eligible = false;
            entry->typed_eligible = false;
        } else {
            memcpy(entry->planner_bytes, g2h(source->addr),
                   (size_t)source->size);
        }
        if (epoch_valid && counts_valid) {
            entry->cell = source->cell;
            /* Symbolic metadata is trustworthy only inside the epoch that
             * produced it; the indexes were validated by the finalizer. */
            if (source->observed_read_valid &&
                source->expr_index >= 0 && source->query_index >= 0 &&
                source->expr_index < baseline->expr_end &&
                source->query_index >= baseline->query_start &&
                source->query_index < baseline->query_end &&
                snapshot_expr_cursor_valid(source->expr_index) &&
                snapshot_query_cursor_valid(source->query_index) &&
                source->root_extension <= SNAPSHOT_MUTATION_ROOT_SEXT) {
                memcpy(entry->observed_read_bytes,
                       source->observed_read_bytes,
                       sizeof(entry->observed_read_bytes));
                entry->observed_read_valid = true;
                entry->root_extension =
                    (SnapshotMutationRootExtension)source->root_extension;
            } else {
                entry->observed_read_valid = false;
                entry->expr_index = -1;
                entry->query_index = -1;
            }
        } else {
            memset(&entry->cell, 0, sizeof(entry->cell));
            entry->observed_read_valid = false;
            entry->expr_index = -1;
            entry->query_index = -1;
            entry->typed_eligible = false;
        }
        log_msg("[analyze] [primitive] [index %u] [addr %lx] [size %d] [id %llu]\n",
                i, source->addr, source->size,
                (unsigned long long)source->access_id);
    }
    for (uint32_t i = 0; i < ptr_count; i++, ordinal++) {
        const PointerAccess *source = &observations->pointers[i];
        SnapshotMutationBaselineEntry *entry = &baseline->entries[ordinal];
        bool epoch_valid = source->run_epoch == epoch;
        snapshot_mutation_baseline_fill_common(
            entry, epoch, ordinal, SNAPSHOT_MUTATION_LANE_POINTER,
            SNAPSHOT_MUTATION_SOURCE_POINTER, source->addr,
            sizeof(target_ulong), source->pc, source->access_id,
            source->expr_index, source->query_index);
        memcpy(entry->planner_bytes, &source->target,
               sizeof(target_ulong));
        if (epoch_valid && counts_valid) {
            entry->cell = source->cell;
            entry->target_ref = source->target_ref;
            entry->target_ref_valid = source->target != 0 &&
                                      source->target_ref.valid == 1;
            if (source->observed_read_valid &&
                source->expr_index >= 0 && source->query_index >= 0 &&
                source->expr_index < baseline->expr_end &&
                source->query_index >= baseline->query_start &&
                source->query_index < baseline->query_end &&
                snapshot_expr_cursor_valid(source->expr_index) &&
                snapshot_query_cursor_valid(source->query_index) &&
                source->root_extension <= SNAPSHOT_MUTATION_ROOT_SEXT) {
                memcpy(entry->observed_read_bytes,
                       source->observed_read_bytes,
                       sizeof(entry->observed_read_bytes));
                entry->observed_read_valid = true;
                entry->root_extension =
                    (SnapshotMutationRootExtension)source->root_extension;
            } else {
                entry->observed_read_valid = false;
                entry->expr_index = -1;
                entry->query_index = -1;
            }
        } else {
            memset(&entry->cell, 0, sizeof(entry->cell));
            memset(&entry->target_ref, 0, sizeof(entry->target_ref));
            entry->target_ref_valid = false;
            entry->observed_read_valid = false;
            entry->expr_index = -1;
            entry->query_index = -1;
            entry->typed_eligible = false;
        }
        log_msg("[analyze] [pointer] [index %u] [addr %lx] [target %lx] [id %llu]\n",
                i, source->addr, source->target,
                (unsigned long long)source->access_id);
    }
    for (size_t i = 0; i < num_arg_regs; i++) {
        const ArgumentInfo *source = &arg_info[i];
        SnapshotMutationBaselineEntry *entry;
        if (source->expr == NULL) continue;
        entry = &baseline->entries[ordinal];
        bool pointer = is_valid_address(source->value, false);
        snapshot_mutation_baseline_fill_common(
            entry, epoch, ordinal, SNAPSHOT_MUTATION_LANE_ARGUMENT,
            pointer ? SNAPSHOT_MUTATION_SOURCE_ARGUMENT_POINTER
                    : SNAPSHOT_MUTATION_SOURCE_ARGUMENT_PRIMITIVE,
            source->reg, sizeof(target_ulong), 0, i,
            snapshot_expr_index_from_ptr(source->expr), -1);
        memcpy(entry->planner_bytes, &source->value,
               sizeof(target_ulong));
        entry->eligible = !pointer;
        entry->typed_eligible = false;
        entry->protected_addr = snapshot_addr_is_protected(entry->addr);
        log_msg("[analyze] [sym-arg] [%s] [reg %zu] [expr %p]\n",
                pointer ? "ptr" : "prim", i, (void *)source->expr);
        ordinal++;
    }
    return baseline;
}

static void snapshot_mutation_candidate_from_entry(
    const SnapshotMutationBaselineEntry *entry, MutationCandidate *candidate)
{
    memset(candidate, 0, sizeof(*candidate));
    candidate->addr = entry->addr;
    candidate->size = entry->size;
    candidate->kind = entry->source_kind == SNAPSHOT_MUTATION_SOURCE_POINTER
        ? 1 : 0;
    if (entry->expr_index >= 0 && pool != NULL && next_free_expr != NULL) {
        uintptr_t index = (uintptr_t)entry->expr_index;
        uintptr_t count = ((uintptr_t)next_free_expr - (uintptr_t)pool) /
                          sizeof(Expr);
        if (index < count) candidate->expr = pool + index;
    }
    memcpy(candidate->value, entry->planner_bytes,
           sizeof(candidate->value));
}

static bool snapshot_mutation_stage_generic(
    SnapshotMutationCoordinator *coordinator,
    const SnapshotMutationBaselineEntry *entry)
{
    MutationCandidate candidate;
    GQueue *temporary;
    bool ok;

    if (entry == NULL || !entry->eligible || entry->protected_addr ||
        entry->source_kind == SNAPSHOT_MUTATION_SOURCE_ARGUMENT_POINTER) {
        return true;
    }
    snapshot_mutation_candidate_from_entry(entry, &candidate);
    temporary = g_queue_new();
    if (temporary == NULL) return false;
    if (entry->source_kind == SNAPSHOT_MUTATION_SOURCE_POINTER) {
        ok = add_untyped_pointer_candidate(temporary, &candidate);
    } else {
        ok = add_modification_primitive(temporary, &candidate);
    }
    if (!ok) {
        g_queue_free_full(temporary,
                          (GDestroyNotify)snapshot_mutation_free);
        return false;
    }
    while (!g_queue_is_empty(temporary)) {
        SnapshotMutationPlan *plan = g_queue_pop_head(temporary);
        snapshot_mutation_plan_set_source(
            plan, coordinator->baseline, entry->token,
            SNAPSHOT_MUTATION_SEED_SNAPSHOT_STATE, false, 0);
        g_ptr_array_add(coordinator->staged, plan);
    }
    g_queue_free(temporary);
    return true;
}

typedef struct SnapshotMutationQueueBins {
    uint64_t total;
    uint64_t generic_primitive;
    uint64_t generic_primitive_retained;
    uint64_t generic_pointer;
    uint64_t generic_pointer_retained;
    uint64_t generic_argument_primitive;
    uint64_t generic_argument_primitive_retained;
    uint64_t generic_argument_pointer;
    uint64_t generic_argument_pointer_retained;
    uint64_t osprey_primitive;
    uint64_t osprey_primitive_retained;
    uint64_t osprey_pointer;
    uint64_t osprey_pointer_retained;
    uint64_t symbolic_primitive;
    uint64_t symbolic_primitive_retained;
    uint64_t symbolic_pointer;
    uint64_t symbolic_pointer_retained;
    uint64_t unknown;
} SnapshotMutationQueueBins;

static void snapshot_mutation_log_queue_bins(const GQueue *queue)
{
    SnapshotMutationQueueBins bins = {0};
    if (queue != NULL) {
        for (const GList *node = queue->head; node != NULL;
             node = node->next) {
            const SnapshotMutationPlan *plan = node->data;
            if (plan == NULL) {
                bins.total++;
                bins.unknown++;
                continue;
            }
            bins.total++;
            if (!plan->source_valid) {
                bins.unknown++;
                continue;
            }
            switch (plan->advisor_id) {
            case 0:
                switch (plan->source_kind) {
                case SNAPSHOT_MUTATION_SOURCE_PRIMITIVE:
                    bins.generic_primitive++;
                    if (plan->source_retained) {
                        bins.generic_primitive_retained++;
                    }
                    break;
                case SNAPSHOT_MUTATION_SOURCE_POINTER:
                    bins.generic_pointer++;
                    if (plan->source_retained) {
                        bins.generic_pointer_retained++;
                    }
                    break;
                case SNAPSHOT_MUTATION_SOURCE_ARGUMENT_PRIMITIVE:
                    bins.generic_argument_primitive++;
                    if (plan->source_retained) {
                        bins.generic_argument_primitive_retained++;
                    }
                    break;
                case SNAPSHOT_MUTATION_SOURCE_ARGUMENT_POINTER:
                    bins.generic_argument_pointer++;
                    if (plan->source_retained) {
                        bins.generic_argument_pointer_retained++;
                    }
                    break;
                default:
                    bins.unknown++;
                    break;
                }
                break;
            case 1:
                if (plan->source_kind == SNAPSHOT_MUTATION_SOURCE_PRIMITIVE) {
                    bins.osprey_primitive++;
                    if (plan->source_retained) bins.osprey_primitive_retained++;
                } else if (plan->source_kind == SNAPSHOT_MUTATION_SOURCE_POINTER) {
                    bins.osprey_pointer++;
                    if (plan->source_retained) bins.osprey_pointer_retained++;
                } else {
                    bins.unknown++;
                }
                break;
            case SNAPSHOT_SYMBOLIC_ADVISOR_ID:
                if (plan->source_kind == SNAPSHOT_MUTATION_SOURCE_PRIMITIVE) {
                    bins.symbolic_primitive++;
                    if (plan->source_retained) {
                        bins.symbolic_primitive_retained++;
                    }
                } else if (plan->source_kind == SNAPSHOT_MUTATION_SOURCE_POINTER) {
                    bins.symbolic_pointer++;
                    if (plan->source_retained) {
                        bins.symbolic_pointer_retained++;
                    }
                } else {
                    bins.unknown++;
                }
                break;
            default:
                bins.unknown++;
                break;
            }
        }
    }
    log_msg("[binradar] [queue-bins] [version 1] [total %llu] "
            "[generic-primitive %llu] [generic-primitive-retained %llu] "
            "[generic-pointer %llu] [generic-pointer-retained %llu] "
            "[generic-argument-primitive %llu] "
            "[generic-argument-primitive-retained %llu] "
            "[generic-argument-pointer %llu] "
            "[generic-argument-pointer-retained %llu] "
            "[osprey-primitive %llu] [osprey-primitive-retained %llu] "
            "[osprey-pointer %llu] [osprey-pointer-retained %llu] "
            "[symbolic-primitive %llu] [symbolic-primitive-retained %llu] "
            "[symbolic-pointer %llu] [symbolic-pointer-retained %llu] "
            "[unknown %llu]\n",
            (unsigned long long)bins.total,
            (unsigned long long)bins.generic_primitive,
            (unsigned long long)bins.generic_primitive_retained,
            (unsigned long long)bins.generic_pointer,
            (unsigned long long)bins.generic_pointer_retained,
            (unsigned long long)bins.generic_argument_primitive,
            (unsigned long long)bins.generic_argument_primitive_retained,
            (unsigned long long)bins.generic_argument_pointer,
            (unsigned long long)bins.generic_argument_pointer_retained,
            (unsigned long long)bins.osprey_primitive,
            (unsigned long long)bins.osprey_primitive_retained,
            (unsigned long long)bins.osprey_pointer,
            (unsigned long long)bins.osprey_pointer_retained,
            (unsigned long long)bins.symbolic_primitive,
            (unsigned long long)bins.symbolic_primitive_retained,
            (unsigned long long)bins.symbolic_pointer,
            (unsigned long long)bins.symbolic_pointer_retained,
            (unsigned long long)bins.unknown);
}

/* Scheduling policy for the mutation queue.  Unset or invalid text keeps the
 * historical order, so a rollout cannot change execution order by accident and
 * an unparseable value cannot silently select an experiment. */
static SnapshotMutationSchedule snapshot_schedule_policy(void)
{
    static bool configured = false;
    static SnapshotMutationSchedule schedule =
        SNAPSHOT_MUTATION_SCHEDULE_EXISTING;
    const char *text;
    bool valid = true;

    if (configured) return schedule;
    configured = true;
    text = getenv("BINRADAR_SYMBOLIC_SCHEDULE");
    schedule = snapshot_mutation_schedule_parse(text, &valid);
    if (!valid) {
        log_msg("[binradar] [schedule] [invalid-value %s] [using existing]\n",
                text == NULL ? "" : text);
    }
    return schedule;
}

static SnapshotMutationPortfolio snapshot_portfolio_policy(void)
{
    static bool configured = false;
    static SnapshotMutationPortfolio portfolio =
        SNAPSHOT_MUTATION_PORTFOLIO_REPLACEMENT;
    const char *text;
    bool valid = true;

    if (configured) return portfolio;
    configured = true;
    text = getenv("BINRADAR_MUTATION_PORTFOLIO");
    portfolio = snapshot_mutation_portfolio_parse(text, &valid);
    if (!valid) {
        log_msg("[binradar] [portfolio] [invalid-value %s] "
                "[using replacement]\n", text == NULL ? "" : text);
    }
    return portfolio;
}

static uint64_t snapshot_mutation_plan_owned_bytes(
    const SnapshotMutationPlan *plan)
{
    uint64_t bytes;

    if (plan == NULL || plan->mods == NULL) return 0;
    bytes = sizeof(*plan) + (uint64_t)plan->num_mods * sizeof(*plan->mods);
    for (uint32_t i = 0; i < plan->num_mods; i++) {
        if (plan->mods[i].kind == SNAPSHOT_MUTATION_POINTER_FRESH) {
            bytes += plan->mods[i].target.extent;
        }
    }
    return bytes;
}

static bool snapshot_mutation_coordinator_build(
    SnapshotMutationBaseline *baseline, GQueue *queue)
{
    SnapshotMutationCoordinator coordinator;
    SnapshotMutationProposalSink sink;
    SnapshotOspreyAdapter osprey_adapter;
    SnapshotMutationPortfolio portfolio = snapshot_portfolio_policy();
    bool *specialized;
    bool *boundary_specialized = NULL;
    uint64_t generic_extra_plans = 0;
    uint64_t generic_extra_bytes = 0;

    if (baseline == NULL || queue == NULL) return false;
    if (!snapshot_mutation_coordinator_init(&coordinator, baseline)) {
        return false;
    }
    sink.coordinator = &coordinator;
    sink.advisor_id = 1;
    sink.advisor_priority = 0;
    snapshot_osprey_adapter_init(
        &osprey_adapter, g_osprey_ctx,
        g_osprey_ctx != NULL && g_osprey_ctx->config.enabled &&
            osprey_collect_enabled,
        g_osprey_ctx != NULL && g_osprey_ctx->config.analysis_mode ==
            OSPREY_ANALYSIS_MODE_MUTATION);
    if (snapshot_osprey_adapter_is_mutation_mode(&osprey_adapter)) {
        (void)snapshot_osprey_adapter_prepare(&osprey_adapter);
    }
    snapshot_mutation_legacy_advisor(&osprey_adapter, baseline, &sink);

    /* Symbolic boundary advice runs after compact OSPREY preparation and
     * before family sorting.  Capacity is decided by the per-advisor quotas,
     * not by invocation order, so a disabled advisor cannot change OSPREY's
     * accepted set. */
    if (snapshot_symbolic_mode() != SNAPSHOT_SYMBOLIC_OFF) {
        SnapshotSymbolicView view;
        SnapshotMutationProposalSink symbolic_sink;

        memset(&view, 0, sizeof(view));
        view.expr_base = pool;
        view.query_base = query_queue;
        view.expr_entry = baseline->expr_start;
        view.expr_exit = baseline->expr_end;
        view.query_entry = baseline->query_start;
        view.query_exit = baseline->query_end;
        view.baseline = baseline;
        view.run_epoch = baseline->run_epoch;
        symbolic_sink.coordinator = &coordinator;
        symbolic_sink.advisor_id = SNAPSHOT_SYMBOLIC_ADVISOR_ID;
        symbolic_sink.advisor_priority = SNAPSHOT_SYMBOLIC_ADVISOR_PRIORITY;
        if (view.expr_entry < 0 || view.expr_exit < 0 ||
            view.query_entry < 0 || view.query_exit < 0) {
            log_msg("[symbolic-advisor] [summary] [mode skip] "
                    "[reason invalid-window]\n");
        } else {
            (void)snapshot_symbolic_run(
                &view,
                snapshot_symbolic_mode() == SNAPSHOT_SYMBOLIC_BOUNDARY
                    ? &symbolic_sink : NULL);
        }
    }

    snapshot_mutation_coordinator_sort(&coordinator);
    specialized = g_try_malloc0((size_t)baseline->entry_count *
                                sizeof(*specialized));
    if (portfolio == SNAPSHOT_MUTATION_PORTFOLIO_MIXED) {
        boundary_specialized = g_try_malloc0(
            (size_t)baseline->entry_count * sizeof(*boundary_specialized));
    }
    if ((specialized == NULL ||
         (portfolio == SNAPSHOT_MUTATION_PORTFOLIO_MIXED &&
          boundary_specialized == NULL)) && baseline->entry_count != 0) {
        g_free(specialized);
        g_free(boundary_specialized);
        snapshot_mutation_coordinator_clear(&coordinator);
        return false;
    }
    for (guint fi = 0; fi < coordinator.families->len; fi++) {
        SnapshotMutationProposalFamily *family =
            g_ptr_array_index(coordinator.families, fi);
        const SnapshotMutationBaselineEntry *primary =
            snapshot_mutation_lookup_entry(baseline, family->primary_seed);
        bool staged = snapshot_mutation_stage_family(&coordinator, family);
        if (staged && primary != NULL) {
            uint32_t ordinal = primary->token.source_ordinal;

            specialized[ordinal] = true;
            if (boundary_specialized != NULL &&
                family->advisor_id == SNAPSHOT_SYMBOLIC_ADVISOR_ID) {
                boundary_specialized[ordinal] = true;
            }
        }
    }
    for (uint32_t i = 0; i < baseline->entry_count; i++) {
        const SnapshotMutationBaselineEntry *entry = &baseline->entries[i];
        bool extra_generic =
            portfolio == SNAPSHOT_MUTATION_PORTFOLIO_MIXED &&
            boundary_specialized[i] &&
            entry->source_kind == SNAPSHOT_MUTATION_SOURCE_PRIMITIVE;
        bool needs_generic = !specialized[i] || extra_generic;
        guint before = coordinator.staged->len;

        if (needs_generic &&
            !snapshot_mutation_stage_generic(&coordinator, entry)) {
            g_free(specialized);
            g_free(boundary_specialized);
            snapshot_mutation_coordinator_clear(&coordinator);
            return false;
        }
        if (extra_generic) {
            generic_extra_plans += coordinator.staged->len - before;
            for (guint pi = before; pi < coordinator.staged->len; pi++) {
                generic_extra_bytes += snapshot_mutation_plan_owned_bytes(
                    g_ptr_array_index(coordinator.staged, pi));
            }
        }
    }
    g_free(specialized);
    g_free(boundary_specialized);
    {
        SnapshotMutationPortfolioStats portfolio_stats;
        bool portfolio_ok = snapshot_mutation_coordinator_portfolio(
            &coordinator, portfolio, &portfolio_stats);

        log_msg("[binradar] [portfolio] [version 1] [policy %s] "
                "[staged-input %llu] [staged-output %llu] "
                "[osprey-plans %llu] [boundary-plans %llu] "
                "[generic-plans %llu] [generic-extra-plans %llu] "
                "[generic-extra-bytes %llu] "
                "[suppressed-duplicates %llu] [allocation-failure %s]\n",
                portfolio == SNAPSHOT_MUTATION_PORTFOLIO_MIXED
                    ? "mixed" : "replacement",
                (unsigned long long)portfolio_stats.staged_input,
                (unsigned long long)portfolio_stats.staged_output,
                (unsigned long long)portfolio_stats.osprey_plans,
                (unsigned long long)portfolio_stats.boundary_plans,
                (unsigned long long)portfolio_stats.generic_plans,
                (unsigned long long)generic_extra_plans,
                (unsigned long long)generic_extra_bytes,
                (unsigned long long)portfolio_stats.suppressed_duplicates,
                portfolio_stats.allocation_failure ? "true" : "false");
        if (!portfolio_ok) {
            snapshot_mutation_coordinator_clear(&coordinator);
            return false;
        }
    }
    {
        SnapshotMutationScheduleStats schedule_stats;
        SnapshotMutationSchedule schedule = snapshot_schedule_policy();
        char plan_content_digest[
            SNAPSHOT_MUTATION_SCHEDULE_DIGEST_HEX_LEN + 1];
        char cursor_fingerprint[
            SNAPSHOT_MUTATION_SCHEDULE_DIGEST_HEX_LEN + 1];

        snapshot_mutation_coordinator_schedule(&coordinator, schedule,
                                               &schedule_stats);
        for (uint32_t lane = 0;
             lane < SNAPSHOT_MUTATION_SCHEDULE_DIGEST_LANES; lane++) {
            g_snprintf(
                plan_content_digest + lane * 16,
                sizeof(plan_content_digest) - lane * 16,
                "%016llx",
                (unsigned long long)
                    schedule_stats.plan_content_digest[lane]);
            g_snprintf(
                cursor_fingerprint + lane * 16,
                sizeof(cursor_fingerprint) - lane * 16,
                "%016llx",
                (unsigned long long)schedule_stats.cursor_fingerprint[lane]);
        }
        log_msg("[binradar] [schedule] [version 1] [policy %s] "
                "[staged %llu] [witness-capable %llu] [moved %llu] "
                "[plan-content-digest %s] [cursor-fingerprint %s] "
                "[allocation-failure %s]\n",
                schedule == SNAPSHOT_MUTATION_SCHEDULE_RETAINED_FIRST
                    ? "retained-first" : "existing",
                (unsigned long long)schedule_stats.staged,
                (unsigned long long)schedule_stats.witness_capable,
                (unsigned long long)schedule_stats.moved,
                plan_content_digest, cursor_fingerprint,
                schedule_stats.allocation_failure ? "true" : "false");
    }
    bool published = snapshot_mutation_coordinator_publish(&coordinator,
                                                            queue);
    if (published && binradar_manager != NULL) {
        snapshot_mutation_log_queue_bins(queue);
    }
    snapshot_mutation_coordinator_clear(&coordinator);
    return published;
}

static int analyze_collected_data(const ArgumentInfo *arg_info,
                                  size_t num_arg_regs)
{
    SnapshotObservationView observations;
    SnapshotExitInfo *exit_info;
    int remaining;

    if (!snapshot_observation_capture(shared_trace_data, &observations)) {
        log_msg("[analyze] [observation-error] capture failed\n");
        exit_with_status(1);
    }
    exit_info = &observations.exit_info;
    if (!exit_info->valid) {
        log_msg("[analyze] [exit-error] no exit info!!!\n");
        snapshot_observation_view_clear(&observations);
        return 0;
    }
    if (exit_info->crashed) {
        const char *host_name = exit_info->host_signal > 0
            ? strsignal(exit_info->host_signal) : NULL;
        if (exit_info->target_signal == 0 && !exit_info->finding_stopped) {
            log_msg("[analyze] [host-crash] [exit %d] [addr %lx] "
                    "[reason %s] [name %s] [last %lx] Host crashed!!!\n",
                    exit_info->host_signal, exit_info->host_fault_addr,
                    exit_info->description,
                    host_name != NULL ? host_name : "unknown",
                    exit_info->guest_last_translation_block);
            exit_with_status(1);
        }
        log_msg("[analyze] [crash] [exit %d] [target %d] [host %d] "
                "[name %s] [fault-addr %lx] [guest-pc %lx] [guest-cs %lx] "
                "[si-code %d] [last %lx]\n",
                exit_info->exit_code, exit_info->target_signal,
                exit_info->host_signal,
                host_name != NULL ? host_name : "unknown",
                exit_info->fault_addr, exit_info->guest_pc,
                exit_info->guest_cs_base, exit_info->si_code,
                exit_info->guest_last_translation_block);
    } else {
        log_msg("[analyze] [normal] [exit %d] [guest-pc %lx] "
                "[guest-cs %lx] [reason %s] [last %lx]\n",
                exit_info->exit_code, exit_info->guest_pc,
                exit_info->guest_cs_base, exit_info->description,
                exit_info->guest_last_translation_block);
    }

    if (!observations.counts_valid) {
        log_msg("[analyze] [count-clamp] [prim %u->%u] [ptr %u->%u] "
                "[prim-ovf %u] [ptr-ovf %u] typed-unavailable\n",
                observations.raw_primitive_count,
                observations.primitive_count,
                observations.raw_pointer_count,
                observations.pointer_count,
                observations.primitive_overflow,
                observations.pointer_overflow);
    }

    /* First run freezes the copied view.  Later iterations only retire the
     * current immutable plan; they never revisit the child-writable arrays. */
    if (!mutation_analysis_started) {
        SnapshotMutationBaseline *baseline;
        mod_manager_init();
        original_exit_info = *exit_info;
        baseline = snapshot_mutation_baseline_build(
            &observations, arg_info, num_arg_regs);
        if (baseline == NULL) {
            log_msg("[analyze] [mutation-error] baseline allocation failed\n");
            exit_with_status(1);
        }
        snapshot_mutation_baseline_free(snapshot_mutation_baseline);
        snapshot_mutation_baseline = baseline;
        if (!snapshot_mutation_coordinator_build(
                snapshot_mutation_baseline, mod_manager->modifications)) {
            log_msg("[analyze] [mutation-error] coordinator publication failed\n");
            exit_with_status(1);
        }
        log_msg("[analyze] [baseline] [epoch %llu] [entries %u] "
                "[counts-valid %s] [query-end %lld] [expr-end %lld]\n",
                (unsigned long long)baseline->run_epoch,
                baseline->entry_count,
                baseline->counts_valid ? "true" : "false",
                (long long)baseline->query_end,
                (long long)baseline->expr_end);
        log_msg("[analyze] [queue] [len %d]\n",
                g_queue_get_length(mod_manager->modifications));
    }
    remaining = select_next_modification(exit_info);
    snapshot_observation_view_clear(&observations);
    return remaining;
}

static void snapshot_prepare_mutation_epoch(void)
{
    uint64_t epoch;
    if (shared_trace_data == NULL) return;
    /* Half-open raw pool cursors: the baseline child's query suffix and
     * expression arena start here. */
    snapshot_mutation_query_start =
        (query_queue != NULL && next_query != NULL)
            ? (int64_t)(next_query - query_queue) : -1;
    snapshot_mutation_expr_start =
        (pool != NULL && next_free_expr != NULL)
            ? (int64_t)(next_free_expr - pool) : -1;
    epoch = ++next_snapshot_mutation_epoch;
    if (epoch == 0) epoch = ++next_snapshot_mutation_epoch;
    shared_trace_data->run_epoch = epoch;
    /* The retained read lanes are per-representative observations, so their
     * cursors restart here.  Each child records its own successful loads
     * through a private ordered map and receives fresh lane indexes; leaving
     * the cursors cumulative across representatives lets a long sweep exhaust
     * the fixed arrays and then kills every later child inside the record
     * writer (the over-cap guard in add_read_access_*), which discards whole
     * attempts and trips the consecutive-bad-attempt failure limit. */
    __atomic_store_n(&shared_trace_data->prim_idx, 0, __ATOMIC_RELAXED);
    __atomic_store_n(&shared_trace_data->ptr_idx, 0, __ATOMIC_RELAXED);
    /* Access IDs describe lane-local events within one representative, not
     * a cumulative counter across siblings of the same attempt. */
    __atomic_store_n(&shared_trace_data->prim_access_cnt, 0,
                     __ATOMIC_RELAXED);
    __atomic_store_n(&shared_trace_data->ptr_access_cnt, 0,
                     __ATOMIC_RELAXED);
    __atomic_store_n(&shared_trace_data->mutation_plan_applied, 0,
                     __ATOMIC_RELAXED);
    __atomic_store_n(&shared_trace_data->mutation_read_witness.state,
                     SNAPSHOT_MUTATION_READ_WITNESS_UNKNOWN,
                     __ATOMIC_RELEASE);
    snapshot_mutation_read_witness_disarm();
}

/* Parent-side deferred-finding reporter: after the child died (or was
 * killed on timeout), surface any provenance finding the child recorded
 * in shared memory.  Returns true if a finding was reported. */
static bool report_shared_prov_finding(void *opaque, uint32_t *status_out) {
    (void)opaque;
    if (shared_trace_data == NULL) return false;
    /* Acquire-load the shared publication state and copy the whole
     * record once, so a promotion cannot be observed half-written. */
    ProvPublishedFinding fault;
    if (!provenance_snapshot_pending_finding(&fault)) {
        return false;
    }
    /* Pending rows salvage diagnostics only. A kill cannot complete capture,
     * authorize cursors, invent a signal or publish a usable exit record. */
    (void)status_out;
    provenance_report_pending_finding();
    return true;
}

typedef struct SnapshotPlanAttemptDiagnostic {
    bool plan_present;
    bool family_valid;
    bool source_valid;
    bool source_retained;
    bool read_witness_applicable;
    bool read_witness_valid;
    uint32_t advisor_id;
    uint32_t source_ordinal;
    uint32_t source_kind;
    uint32_t write_count;
    uint64_t family_id;
    uint64_t source_epoch;
    SnapshotMutationSeedSemantics seed_semantics;
    SnapshotExitInfo patch0_exit;
    bool patch0_exit_record_valid;
    bool patch0_applied_known;
    bool patch0_applied;
    bool patch0_site_known;
    bool patch0_site;
    bool patch0_witness_complete;
    SnapshotMutationReadWitnessState patch0_witness_state;
    bool committed;
} SnapshotPlanAttemptDiagnostic;

static const char *snapshot_mutation_source_kind_name(uint32_t source_kind)
{
    switch (source_kind) {
    case SNAPSHOT_MUTATION_SOURCE_PRIMITIVE: return "primitive";
    case SNAPSHOT_MUTATION_SOURCE_POINTER: return "pointer";
    case SNAPSHOT_MUTATION_SOURCE_ARGUMENT_PRIMITIVE:
        return "argument-primitive";
    case SNAPSHOT_MUTATION_SOURCE_ARGUMENT_POINTER:
        return "argument-pointer";
    default: return "unknown";
    }
}

static const char *snapshot_mutation_seed_semantics_name(
    SnapshotMutationSeedSemantics semantics)
{
    switch (semantics) {
    case SNAPSHOT_MUTATION_SEED_SNAPSHOT_STATE: return "snapshot-state";
    case SNAPSHOT_MUTATION_SEED_OBSERVED_READ: return "observed-read";
    default: return "unknown";
    }
}

static const char *snapshot_plan_attempt_read_witness_name(
    const SnapshotPlanAttemptDiagnostic *diagnostic)
{
    if (diagnostic == NULL || !diagnostic->source_valid) return "unknown";
    if (diagnostic->source_kind == SNAPSHOT_MUTATION_SOURCE_POINTER ||
        diagnostic->source_kind ==
            SNAPSHOT_MUTATION_SOURCE_ARGUMENT_PRIMITIVE ||
        diagnostic->source_kind ==
            SNAPSHOT_MUTATION_SOURCE_ARGUMENT_POINTER) {
        return "not-applicable";
    }
    if (diagnostic->source_kind != SNAPSHOT_MUTATION_SOURCE_PRIMITIVE) {
        return "unknown";
    }
    if (!diagnostic->read_witness_applicable) return "not-applicable";
    if (!diagnostic->read_witness_valid || !diagnostic->patch0_applied ||
        !diagnostic->patch0_witness_complete) {
        return "unknown";
    }
    switch (diagnostic->patch0_witness_state) {
    case SNAPSHOT_MUTATION_READ_WITNESS_MATCHED_VALUE:
        return "matched-value";
    case SNAPSHOT_MUTATION_READ_WITNESS_DIFFERENT_VALUE:
        return "different-value";
    default:
        return "unknown";
    }
}

static void snapshot_plan_attempt_log(
    uint32_t attempt, BinradarForkserverAttemptResult attempt_result,
    const SnapshotPlanAttemptDiagnostic *diagnostic)
{
    char epoch[32] = "unknown";
    char attempt_text[32];
    char advisor_id[32] = "unknown";
    char family_id[32] = "unknown";
    char source_ordinal[32] = "unknown";
    char source_kind[32] = "unknown";
    char seed_semantics[32] = "unknown";
    char write_count[32] = "unknown";
    char applied[8] = "unknown";
    char patch_site[8] = "unknown";
    char fault_valid[8] = "unknown";
    char fault_addr[2 + sizeof(target_ulong) * 2 + 1] = "unknown";
    char fault_image[65] = "unknown";
    char callee_image[65] = "none";
    uint64_t callee_offset = 0;
    int fault_signal = 0;
    char fault_image_offset[17] = "unknown";
    const char *patch_exit = "unusable";
    const char *fault_source = "unknown";
    const char *retained = "unknown";
    const char *committed = "false";

    if (diagnostic == NULL) return;
    g_snprintf(attempt_text, sizeof(attempt_text), "%u", attempt);
    if (diagnostic->plan_present) {
        g_snprintf(advisor_id, sizeof(advisor_id), "%u",
                   diagnostic->advisor_id);
        g_snprintf(write_count, sizeof(write_count), "%u",
                   diagnostic->write_count);
    }
    if (diagnostic->source_valid) {
        g_snprintf(epoch, sizeof(epoch), "%llu",
                   (unsigned long long)diagnostic->source_epoch);
        g_snprintf(source_ordinal, sizeof(source_ordinal), "%u",
                   diagnostic->source_ordinal);
        g_strlcpy(source_kind,
                  snapshot_mutation_source_kind_name(
                      diagnostic->source_kind), sizeof(source_kind));
        g_strlcpy(seed_semantics,
                  snapshot_mutation_seed_semantics_name(
                      diagnostic->seed_semantics), sizeof(seed_semantics));
        retained = diagnostic->source_retained ? "true" : "false";
    }
    if (diagnostic->family_valid) {
        g_snprintf(family_id, sizeof(family_id), "%llu",
                   (unsigned long long)diagnostic->family_id);
    }
    if (diagnostic->patch0_applied_known) {
        g_strlcpy(applied, diagnostic->patch0_applied ? "true" : "false",
                  sizeof(applied));
    }
    if (diagnostic->patch0_site_known) {
        g_strlcpy(patch_site, diagnostic->patch0_site ? "yes" : "no",
                  sizeof(patch_site));
    }
    if (diagnostic->patch0_exit_record_valid) {
        const SnapshotExitInfo *info = &diagnostic->patch0_exit;
        patch_exit = info->crashed ? "crash" : "normal";
        g_strlcpy(fault_valid,
                  info->fault_reference_valid ? "true" : "false",
                  sizeof(fault_valid));
        fault_source = info->fault_reference_valid
            ? snapshot_fault_reference_source_name(
                  info->fault_reference_source)
            : "unavailable";
        if (info->fault_reference_valid) {
            g_snprintf(fault_addr, sizeof(fault_addr), "%lx",
                       (unsigned long)info->fault_addr);
            snapshot_fault_site_image_text(&info->fault_site, fault_image);
            fault_signal = info->fault_signal;
            snapshot_fault_site_image_text(&info->fault_callee_site, callee_image);
            callee_offset = info->fault_callee_site.image_offset;
            g_snprintf(fault_image_offset, sizeof(fault_image_offset), "%llx",
                       (unsigned long long)info->fault_site.image_offset);
        }
    }
    committed = diagnostic->committed ? "true" : "false";
    log_msg("[binradar] [plan-attempt] [version 3] [epoch %s] "
            "[attempt %s] [advisor-id %s] [family-id %s] "
            "[source-ordinal %s] [source-kind %s] "
            "[seed-semantics %s] [source-retained %s] "
            "[write-count %s] [patch0-applied %s] "
            "[patch0-read-witness %s] [patch0-site %s] "
            "[patch0-exit %s] [patch0-fault-valid %s] "
            "[patch0-fault-source %s] [patch0-fault-addr %s] "
            "[patch0-fault-image %s] [patch0-fault-image-offset %s] "
            "[patch0-fault-signal %d] [patch0-fault-callee-image %s] "
            "[patch0-fault-callee-offset %" PRIx64 "] "
            "[attempt-result %s] [committed %s]\n",
            epoch, attempt_text, advisor_id, family_id, source_ordinal,
            source_kind, seed_semantics, retained, write_count, applied,
            snapshot_plan_attempt_read_witness_name(diagnostic), patch_site,
            patch_exit, fault_valid, fault_source, fault_addr,
            fault_image, fault_image_offset, fault_signal, callee_image, callee_offset,
            binradar_forkserver_attempt_result_name((uint32_t)attempt_result),
            committed);
}

static bool snapshot_replay_capture_input(int fd)
{
    SnapshotReplayInput input = {.fd = fd};
    if (snapshot_private_fd(fd)) return false;
    if (snapshot_replay_input(fd) != NULL) return true;
    if (snapshot_guest_fds)
        input.description = GPOINTER_TO_SIZE(g_hash_table_lookup(
            snapshot_guest_fds, GINT_TO_POINTER(fd)));
    if (!input.description) input.description = ++snapshot_next_description;
    input.flags = fcntl(fd, F_GETFL);
    input.fd_flags = fcntl(fd, F_GETFD);
    if (input.flags < 0 || input.fd_flags < 0 ||
        fstat(fd, &input.identity) != 0) return false;
    /* Linux /dev/null is the immutable character device 1:3, not merely a
     * pathname (which could have been replaced or redirected). */
    input.null_device = snapshot_replay_is_null(&input.identity);
    if (!input.null_device &&
        (!S_ISREG(input.identity.st_mode) ||
         (input.flags & O_ACCMODE) != O_RDONLY ||
         (input.offset = lseek(fd, 0, SEEK_CUR)) < 0)) return false;
    g_array_append_val(snapshot_replay_inputs, input);
    return true;
}

/* A fork shares its open-file descriptions with the snapshot parent. Record
 * the actual readable, seekable FDs, including launch-time inheritance and
 * O_RDWR inputs, without tracking every open and dup during the prefix. */
static void snapshot_replay_capture_offset(int fd)
{
    if (snapshot_private_fd(fd)) return;
    int flags = fcntl(fd, F_GETFL);
    if (flags < 0 || (flags & O_ACCMODE) == O_WRONLY) return;
    off_t offset = lseek(fd, 0, SEEK_CUR);
    if (offset < 0) return;
    SnapshotReplayInput input = { .fd = fd, .offset = offset };
    g_array_append_val(snapshot_replay_inputs, input);
}

static void snapshot_replay_capture_offsets(void)
{
    DIR *fds = opendir("/proc/self/fd");
    if (!fds) {
        /* procfs can be absent in a minimal chroot. */
        int limit = getdtablesize();
        for (int fd = 0; fd < limit; fd++) snapshot_replay_capture_offset(fd);
        return;
    }
    struct dirent *entry;
    while ((entry = readdir(fds))) {
        if (!g_ascii_isdigit(entry->d_name[0])) continue;
        int fd = atoi(entry->d_name);
        if (fd != dirfd(fds)) snapshot_replay_capture_offset(fd);
    }
    closedir(fds);
}

/* Strict diagnostics additionally bind inherited state to the prefix. */
static void snapshot_replay_audit(void)
{
    snapshot_vpid = getpid();
    snapshot_vtid = syscall(SYS_gettid);
    snapshot_replay_plans = g_array_new(FALSE, FALSE, sizeof(SnapshotReplayPlan));
    snapshot_replay_inputs = g_array_new(FALSE, FALSE, sizeof(SnapshotReplayInput));
    snapshot_replay_external = mmap(NULL, sizeof(*snapshot_replay_external),
        PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS, -1, 0);
    if (snapshot_replay_external == MAP_FAILED) {
        snapshot_replay_external = NULL;
        exit_with_status(1);
    }
    if (!snapshot_replay_strict) {
        snapshot_replay_capture_offsets();
        log_msg("[replay] [audit] [inputs %u] [unsupported false] [strict false]\n",
                snapshot_replay_inputs->len);
        return;
    }
    const char *name = getenv("SYMBOLIC_TESTCASE_NAME");
    if (g_strcmp0(getenv("SYMBOLIC_INJECT_INPUT_MODE"), "FROM_FILE") == 0 &&
        snapshot_replay_named_stat(name, &snapshot_replay_testcase.identity) &&
        S_ISREG(snapshot_replay_testcase.identity.st_mode))
        snapshot_replay_testcase.name = name;
    if (snapshot_replay_named_stat("/dev/null", &snapshot_replay_null.identity) &&
        snapshot_replay_is_null(&snapshot_replay_null.identity))
        snapshot_replay_null.name = "/dev/null";
    if (snapshot_guest_fds != NULL) {
        GHashTableIter iter;
        gpointer key;
        g_hash_table_iter_init(&iter, snapshot_guest_fds);
        while (g_hash_table_iter_next(&iter, &key, NULL)) {
            int fd = GPOINTER_TO_INT(key);
            if (fd < 3 || fcntl(fd, F_GETFL) < 0) continue;
            if (!snapshot_replay_capture_input(fd)) {
                snapshot_replay_boundary_unsupported = true;
                log_msg("[replay] [unsupported inherited-fd] [fd %d] "
                        "[reason not-immutable-input-or-null]\n", fd);
            }
        }
    }
    /* Stdio may be a regular immutable input or /dev/null.  Other inherited
     * streams gain no read/metadata capability and are rejected on use. */
    for (int fd = 0; fd < 3; fd++)
        snapshot_replay_capture_input(fd);
    log_msg("[replay] [audit] [inputs %u] [unsupported %s] [strict true]\n",
            snapshot_replay_inputs->len,
            snapshot_replay_boundary_unsupported ? "true" : "false");
}

static bool snapshot_replay_restore_inputs(void)
{
    bool supported = !snapshot_replay_boundary_unsupported &&
        snapshot_replay_paths_valid();
    for (guint i = 0; i < snapshot_replay_inputs->len; i++) {
        SnapshotReplayInput *input = &g_array_index(snapshot_replay_inputs,
                                                   SnapshotReplayInput, i);
        const char *reason = snapshot_replay_strict
            ? snapshot_replay_input_invalid(input, NULL) : NULL;
        if (reason == NULL && !input->null_device &&
            lseek(input->fd, input->offset, SEEK_SET) != input->offset)
            reason = "input-offset-restore-failed";
        if (reason != NULL) {
            log_msg("[replay] [restore-failed] [fd %d] [reason %s]\n",
                    input->fd, reason);
            if (snapshot_replay_strict) supported = false;
        }
    }
    if (!supported) snapshot_replay_boundary_unsupported = true;
    return supported;
}

static SnapshotReplayPlan *snapshot_replay_plan(uint32_t mutation)
{
    /* Retention follows attempt order; discarded attempts leave gaps. */
    guint lo = 0, hi = snapshot_replay_plans ? snapshot_replay_plans->len : 0;
    while (lo < hi) {
        guint mid = lo + (hi - lo) / 2;
        SnapshotReplayPlan *plan = &g_array_index(snapshot_replay_plans,
                                                  SnapshotReplayPlan, mid);
        if (plan->mutation == mutation) return plan;
        if (plan->mutation < mutation) lo = mid + 1;
        else hi = mid;
    }
    return NULL;
}

/* Retain one committed generation attempt's complete plan.  The plan must
 * still be owned by the parent at this point; the queue entry is replaced by
 * a copy so advancing the generation queue can never free replay state. */
static bool snapshot_replay_retain_plan(uint32_t mutation,
                                        const SnapshotMutationPlan *plan,
                                        const char *capture,
                                        BinradarReplayOutcome outcome,
                                        bool finding_stopped)
{
    SnapshotMutationPlan *copy;
    SnapshotReplayPlan retained = {.mutation = mutation};
    if (snapshot_replay_plans == NULL || plan == NULL || plan->mods == NULL ||
        plan->num_mods == 0) {
        return true;
    }
    guint count = snapshot_replay_plans->len;
    if (count && mutation <= g_array_index(snapshot_replay_plans,
                                           SnapshotReplayPlan, count - 1).mutation) {
        return snapshot_replay_plan(mutation) != NULL;
    }
    /* The representative capture is the only record of the executed
     * pre-branch state.  Without it the plan cannot be replayed from this
     * snapshot, so retention fails loudly instead of advertising a case that
     * every request would then report unavailable. */
    if (capture == NULL || binradar_manager == NULL ||
        !binradar_replay_register_capture(binradar_manager, mutation,
                                          capture, outcome, finding_stopped, true)) {
        log_msg("[replay] [retain-error] [mutation %u] [reason capture]\n",
                mutation);
        return false;
    }
    copy = g_new0(SnapshotMutationPlan, 1);
    *copy = *plan;
    copy->mods = g_new0(SnapshotMutationWrite, plan->num_mods);
    for (uint32_t i = 0; i < plan->num_mods; i++) {
        copy->mods[i] = plan->mods[i];
        if (plan->mods[i].target.bytes != NULL && plan->mods[i].target.extent) {
            copy->mods[i].target.bytes = g_malloc(plan->mods[i].target.extent);
            memcpy(copy->mods[i].target.bytes, plan->mods[i].target.bytes,
                   plan->mods[i].target.extent);
        }
    }
    retained.plan = copy;
    g_array_append_val(snapshot_replay_plans, retained);
    log_msg("[replay] [retain] [mutation %u] [retained %u]\n", mutation,
            snapshot_replay_plans->len);
    return true;
}

static uint32_t snapshot_replay_plan_ids(uint32_t **ids_out)
{
    uint32_t *ids = NULL;
    if (snapshot_replay_plans == NULL) {
        if (ids_out != NULL) *ids_out = NULL;
        return 0;
    }
    if (snapshot_replay_plans->len != 0) {
        ids = g_new(uint32_t, snapshot_replay_plans->len);
        for (guint i = 0; i < snapshot_replay_plans->len; i++) {
            ids[i] = g_array_index(snapshot_replay_plans,
                                   SnapshotReplayPlan, i).mutation;
        }
    }
    if (ids_out != NULL) *ids_out = ids;
    return snapshot_replay_plans->len;
}

/* Revision is the append-only plan count, not an execution cursor. Stream
 * small wire batches directly from retained storage, never a full LIST scan. */
static void snapshot_replay_inventory(BinradarForkserverDriver *driver)
{
    uint32_t after;
    uint32_t revision = snapshot_replay_plans ? snapshot_replay_plans->len : 0;
    if (binradar_forkserver_read_exact(driver->control_fd, &after,
                                       sizeof(after)) < 0 || after > revision)
        exit_with_status(2);
    uint32_t header[] = {BINRADAR_REPLAY_REPLY_INVENTORY, driver->request_id,
                          revision, revision - after};
    if (binradar_forkserver_write_exact(driver->status_fd, header,
                                        sizeof(header)) < 0)
        exit_with_status(7);
    while (after < revision) {
        uint32_t ids[32];
        uint32_t count = MIN((uint32_t)G_N_ELEMENTS(ids), revision - after);
        for (uint32_t i = 0; i < count; i++)
            ids[i] = g_array_index(snapshot_replay_plans,
                                   SnapshotReplayPlan, after + i).mutation;
        if (binradar_forkserver_write_exact(driver->status_fd, ids,
                                            count * sizeof(*ids)) < 0)
            exit_with_status(7);
        after += count;
    }
}

static void snapshot_replay_release_plans(void)
{
    if (snapshot_replay_failures != NULL) {
        g_hash_table_destroy(snapshot_replay_failures);
        snapshot_replay_failures = NULL;
    }
    if (snapshot_replay_plans == NULL) return;
    for (guint i = 0; i < snapshot_replay_plans->len; i++) {
        snapshot_mutation_free(g_array_index(snapshot_replay_plans,
                                             SnapshotReplayPlan, i).plan);
    }
    g_array_free(snapshot_replay_plans, TRUE);
    snapshot_replay_plans = NULL;
}

/* Decide while the capture is still in memory. A useful but unsupported
 * mutation must retain its diagnostic frame/pair, never reuse authority. */
static bool snapshot_replay_useful(const SnapshotPlanAttemptDiagnostic *diagnostic)
{
    return mod_manager && mod_manager->current && diagnostic->patch0_applied_known &&
        diagnostic->patch0_applied && diagnostic->patch0_site_known &&
        diagnostic->patch0_site && diagnostic->patch0_exit_record_valid &&
        (!diagnostic->patch0_exit.crashed ||
         binradar_matches_poc(binradar_manager, &diagnostic->patch0_exit));
}

/* Copy the committed plan and register its patch-zero capture before
 * advancing the generation queue releases its original storage. */
static void snapshot_replay_commit_plan(
    uint32_t attempt, const SnapshotPlanAttemptDiagnostic *diagnostic)
{
    const char *feedback_dir = binradar_manager->feedback_dir;
    char *capture = NULL;
    if (feedback_dir != NULL && feedback_dir[0] == '/') {
        capture = g_strdup_printf("%s/iteration-%08u-patch-%08u.%s",
                                  feedback_dir, attempt, 0u,
                                  binradar_manager->cache_family == BRCACHE_FAMILY_GPE
                                      ? "brgc" : "brch");
        if (!g_file_test(capture, G_FILE_TEST_EXISTS)) {
            char *compressed = g_strconcat(capture, ".zlib", NULL);
            g_free(capture);
            capture = compressed;
        }
    }
    const SnapshotExitInfo *observed = &diagnostic->patch0_exit;
    BinradarReplayOutcome outcome = !observed->crashed
        ? BINRADAR_REPLAY_OUTCOME_NORMAL
        : binradar_matches_poc(binradar_manager, observed)
            ? BINRADAR_REPLAY_OUTCOME_TARGET_CRASH
            : BINRADAR_REPLAY_OUTCOME_OTHER_CRASH;
    if (!snapshot_replay_retain_plan(attempt, mod_manager->current, capture, outcome,
                                     diagnostic->patch0_exit.finding_stopped != 0)) {
        g_free(capture);
        log_msg("[replay] [retain-error] [mutation %u]\n", attempt);
        exit_with_status(1);
    }
    g_free(capture);
}

/* JSON quoting for trusted filesystem paths as well as ASCII descriptors. */
static char *snapshot_replay_quote(const char *value)
{
    GString *quoted = g_string_new("\"");
    for (const unsigned char *p = (const unsigned char *)value; *p; p++) {
        if (*p == '"' || *p == '\\') {
            g_string_append_c(quoted, '\\');
            g_string_append_c(quoted, *p);
        } else if (*p < 0x20) {
            g_string_append_printf(quoted, "\\u%04x", *p);
        } else {
            g_string_append_c(quoted, *p);
        }
    }
    g_string_append_c(quoted, '"');
    return g_string_free(quoted, FALSE);
}

typedef struct SnapshotReplayFailure {
    BinradarReplayReason reason;
    BinradarReplaySource source;
    bool prefix_fired;
} SnapshotReplayFailure;

static SnapshotReplayFailure snapshot_replay_failure(uint32_t mutation,
                                                      const char *descriptor)
{
    if (snapshot_replay_failures == NULL) return (SnapshotReplayFailure){0};
    char *key = g_strdup_printf("%u:%s", mutation, descriptor);
    SnapshotReplayFailure *saved = g_hash_table_lookup(snapshot_replay_failures, key);
    g_free(key);
    return saved ? *saved : (SnapshotReplayFailure){0};
}

static void snapshot_replay_remember(uint32_t mutation, const char *descriptor,
                                     BinradarReplayReason reason, BinradarReplaySource source,
                                     bool prefix_fired)
{
    if (snapshot_replay_failures == NULL)
        snapshot_replay_failures = g_hash_table_new_full(
            g_str_hash, g_str_equal, g_free, g_free);
    if (g_hash_table_size(snapshot_replay_failures) >= SNAPSHOT_REPLAY_FAILURE_LIMIT)
        g_hash_table_remove_all(snapshot_replay_failures);
    SnapshotReplayFailure *saved = g_new(SnapshotReplayFailure, 1);
    *saved = (SnapshotReplayFailure){reason, source, prefix_fired};
    g_hash_table_replace(snapshot_replay_failures,
                         g_strdup_printf("%u:%s", mutation, descriptor), saved);
}

static void snapshot_replay_case_reply(BinradarForkserverDriver *driver,
                                       uint32_t mutation, uint32_t source,
                                       BinradarReplayOutcome outcome,
                                       BinradarReplayReason reason,
                                       const BinradarReplayResult *result)
{
    log_msg("[replay] [case] [mutation %u] [source %s] [outcome %s] "
            "[reason %s]\n", mutation,
            source == BINRADAR_REPLAY_SOURCE_CACHE ? "cache" : "executed",
            binradar_replay_outcome_name(outcome),
            binradar_replay_reason_name(reason));
    char *capture = g_strdup("null");
    if (result != NULL && result->capture != NULL) {
        char *path = snapshot_replay_quote(result->capture);
        char *descriptor = snapshot_replay_quote(result->descriptor);
        g_free(capture);
        capture = g_strdup_printf(
            "{\"mutation\":%u,\"path\":%s,\"sha256\":\"%s\","
            "\"descriptor\":%s,\"patch_id\":%u,\"reuse\":\"%s\","
            "\"finding_stopped\":%s,"
            "\"observation\":{\"schema_version\":1,\"count\":%u,"
            "\"plan_sha256\":\"%s\",\"plan_crc32\":%u}}",
            mutation, path, result->sha256, descriptor, result->selected,
            result->reuse, result->finding_stopped ? "true" : "false",
            binradar_manager->observation_count,
            binradar_manager->observation_sha256, binradar_manager->observation_crc32);
        g_free(path);
        g_free(descriptor);
        if (binradar_manager->cache_family == BRCACHE_FAMILY_GPE) {
            char *binding = brgpe_hex(binradar_manager->gpe_binding, BRGPE_BINDING_SIZE);
            char *bound = g_strdup_printf("%.*s,\"gpe_binding\":\"%s\"}",
                (int)strlen(capture) - 1, capture, binding);
            g_free(binding);
            g_free(capture);
            capture = bound;
        }
    }
    char *text = g_strdup_printf(
        "{\"mutation\":%u,\"capture\":%s%s}", mutation, capture,
        result && !result->capture && result->prefix_fired
            ? ",\"prefix_fired\":true" : "");
    g_free(capture);
    if (!binradar_forkserver_send_replay_case(driver, source, (uint32_t)outcome,
                                              (uint32_t)reason, text)) {
        g_free(text);
        exit_with_status(7);
    }
    g_free(text);
}

/* Run one requested predicate against one retained mutation.  Returns true
 * only in the disposable child, which then resumes guest execution from the
 * unchanged snapshot; the parent always frames the complete reply. */
static bool snapshot_replay_case_execute(BinradarForkserverDriver *driver,
                                         CPUArchState *cpu_env, uint32_t mutation,
                                         const char *descriptor)
{
    BinradarManager *manager = binradar_manager;
    SnapshotReplayPlan *retained = snapshot_replay_plan(mutation);
    BinradarReplayResult result = {0};

    if (retained == NULL) {
        snapshot_replay_case_reply(driver, mutation,
            BINRADAR_REPLAY_SOURCE_EXECUTED,
            BINRADAR_REPLAY_OUTCOME_UNAVAILABLE,
            BINRADAR_REPLAY_REASON_UNKNOWN_MUTATION, NULL);
        return false;
    }
    if (!binradar_replay_descriptor(manager, descriptor)) {
        snapshot_replay_case_reply(driver, mutation,
            BINRADAR_REPLAY_SOURCE_EXECUTED,
            BINRADAR_REPLAY_OUTCOME_UNAVAILABLE,
            BINRADAR_REPLAY_REASON_INVALID_DESCRIPTOR, NULL);
        return false;
    }
    SnapshotReplayFailure failure = snapshot_replay_failure(mutation, descriptor);
    result.prefix_fired = failure.prefix_fired;
    /* A previously authenticated positive trap must survive later audit
     * failures. Diagnostic memoization never supplies a capture or verdict. */
    if (failure.reason == BINRADAR_REPLAY_REASON_PREDICATE_TRAP) {
        snapshot_replay_case_reply(driver, mutation, failure.source,
            BINRADAR_REPLAY_OUTCOME_UNAVAILABLE, failure.reason, &result);
        return false;
    }
    /* Only committed unmutated artifact attempt 1 supplies this oracle. A
     * legitimate normal baseline has none; executing more children cannot
     * repair its absence, and original PROBE is never a substitute. */
    if (!manager->poc_fault_valid) {
        snapshot_replay_case_reply(driver, mutation,
            BINRADAR_REPLAY_SOURCE_EXECUTED,
            BINRADAR_REPLAY_OUTCOME_UNAVAILABLE,
            BINRADAR_REPLAY_REASON_INCOMPLETE_OBSERVATION, NULL);
        return false;
    }
    if (retained->external_unsupported || !snapshot_replay_restore_inputs()) {
        snapshot_replay_case_reply(driver, mutation,
            BINRADAR_REPLAY_SOURCE_EXECUTED,
            BINRADAR_REPLAY_OUTCOME_IGNORED,
            BINRADAR_REPLAY_REASON_UNSUPPORTED_EXTERNAL_STATE, NULL);
        return false;
    }
    if (failure.reason == BINRADAR_REPLAY_REASON_TIMEOUT) {
        snapshot_replay_case_reply(driver, mutation, failure.source,
            BINRADAR_REPLAY_OUTCOME_IGNORED, failure.reason, &result);
        return false;
    }
    if (binradar_replay_lookup(manager, mutation, &result)) {
        if (result.reason == BINRADAR_REPLAY_REASON_PREDICATE_TRAP)
            snapshot_replay_remember(mutation, descriptor, result.reason,
                                     result.source, result.prefix_fired);
        snapshot_replay_case_reply(driver, mutation,
            BINRADAR_REPLAY_SOURCE_CACHE, result.outcome,
            result.reason, &result);
        g_free(result.capture);
        return false;
    }
    /* One child owns the selector and both capture channels. */
    if (manager->current == NULL ||
        !binradar_cache_publish_selector(manager, 1, mutation)) {
        log_msg("[replay] [error selector-publication]\n");
        exit_with_status(5);
    }
    binradar_cache_reset_child(manager);
    memset(&shared_trace_data->exit_info, 0, sizeof(shared_trace_data->exit_info));
    __atomic_store_n(&shared_trace_data->mutation_plan_applied, 0,
                     __ATOMIC_RELAXED);
    __atomic_store_n(snapshot_replay_external, 0u, __ATOMIC_RELEASE);
    provenance_clear_pending_fault();
    snapshot_prepare_mutation_epoch();
    mod_manager->current = retained->plan;
    snapshot_replay_active = true;
    /* CASE has its independent cap (also bounded by the existing child cap),
     * never the expired generation attempt budget. */
    driver->attempt_deadline_us = -1;
    driver->replay_case = true;
    snapshot_replay_syscall_reported = false;
    fflush(NULL);
    trace_mem_flush();
    log_msg_flush();
    if (!snapshot_brobs_drain()) {
        manager->capture_status = BRCACHE_CAPTURE_INVALID;
        __atomic_store_n(snapshot_replay_external, 1u, __ATOMIC_RELEASE);
    }
    pid_t child = fork();
    if (child < 0) exit_with_status(4);
    if (child == 0) {
        afl_fork_child = 1;
        /* Retained plans inherit the parent's post-baseline freeze. */
        snapshot_modify_memory(cpu_env);
        snapshot_mutation_read_witness_disarm();
        provenance_clear_pending_fault();
        binradar_forkserver_child_close(driver);
        return true;
    }
    uint32_t status = 0;
    int waited = binradar_forkserver_wait_child(
        driver, child, manager, &status, NULL, NULL);
    if (!snapshot_brobs_drain())
        __atomic_store_n(snapshot_replay_external, 1u, __ATOMIC_RELEASE);
    mod_manager->current = NULL;
    snapshot_replay_active = false;
    driver->replay_case = false;
    if (waited < 0) exit_with_status(6);
    SnapshotExitInfo *outcome = snapshot_exit_info_ptr();
    bool external = !snapshot_replay_paths_valid() ||
        __atomic_load_n(snapshot_replay_external, __ATOMIC_ACQUIRE) != 0;
    if (external) retained->external_unsupported = true;
    bool applied = __atomic_load_n(&shared_trace_data->mutation_plan_applied,
                                    __ATOMIC_ACQUIRE) != 0;
    bool host_failure = snapshot_host_failure(waited, status);
    bool reusable = waited == 0 && !host_failure && !external && applied;
    if (reusable) binradar_cache_record_outcome(manager, 1, outcome);
    /* Complete authenticated br=2 evidence is a rejection even if no usable
     * exit/oracle exists, or a later audit/deadline made the child unobserved.
     * NULL outcome forbids reuse while preserving that positive evidence. */
    if (applied && binradar_replay_admit(manager, mutation, 1, descriptor,
                                         reusable ? outcome : NULL, &result)) {
        if (result.reason == BINRADAR_REPLAY_REASON_PREDICATE_TRAP)
            snapshot_replay_remember(mutation, descriptor, result.reason,
                                     result.source, result.prefix_fired);
        snapshot_replay_case_reply(driver, mutation,
            BINRADAR_REPLAY_SOURCE_EXECUTED, result.outcome,
            result.reason, &result);
        g_free(result.capture);
    } else {
        BinradarReplayReason reason = host_failure
            ? BINRADAR_REPLAY_REASON_INCOMPLETE_OBSERVATION
            : driver->cancel_requested ? BINRADAR_REPLAY_REASON_CANCELLED
            : waited > 0 ? BINRADAR_REPLAY_REASON_TIMEOUT
            : external ? BINRADAR_REPLAY_REASON_UNSUPPORTED_EXTERNAL_STATE
            : BINRADAR_REPLAY_REASON_INCOMPLETE_OBSERVATION;
        bool ignored = reason == BINRADAR_REPLAY_REASON_TIMEOUT ||
            reason == BINRADAR_REPLAY_REASON_UNSUPPORTED_EXTERNAL_STATE;
        if (reason == BINRADAR_REPLAY_REASON_TIMEOUT)
            snapshot_replay_remember(mutation, descriptor, reason,
                                     BINRADAR_REPLAY_SOURCE_EXECUTED, result.prefix_fired);
        snapshot_replay_case_reply(driver, mutation,
            BINRADAR_REPLAY_SOURCE_EXECUTED,
            ignored ? BINRADAR_REPLAY_OUTCOME_IGNORED
                    : BINRADAR_REPLAY_OUTCOME_UNAVAILABLE, reason, &result);
    }
    return false;
}

/* A CASE borrows a retained plan without retiring the generation queue's
 * already-popped next plan. All parent returns (including cache hits and
 * rejected descriptors) pass through this single restoration boundary. */
static bool snapshot_replay_case(BinradarForkserverDriver *driver,
                                 CPUArchState *cpu_env, uint32_t mutation,
                                 const char *descriptor)
{
    SnapshotMutationPlan *pending = mod_manager ? mod_manager->current : NULL;
    int64_t query_start = snapshot_mutation_query_start;
    int64_t expr_start = snapshot_mutation_expr_start;
    int64_t deadline = driver->attempt_deadline_us;
    uint32_t last_wait = driver->last_wait_result;
    bool cancelled = driver->cancel_requested;
    BinradarReplayScope scope;
    binradar_replay_enter(binradar_manager, &scope);
    if (snapshot_replay_case_execute(driver, cpu_env, mutation, descriptor))
        return true; /* Disposable child keeps its replay-only configuration. */
    if (mod_manager != NULL) mod_manager->current = pending;
    snapshot_mutation_query_start = query_start;
    snapshot_mutation_expr_start = expr_start;
    driver->attempt_deadline_us = deadline;
    driver->last_wait_result = last_wait;
    driver->cancel_requested = cancelled;
    driver->replay_case = false;
    binradar_replay_leave(binradar_manager, &scope, true);
    provenance_clear_pending_fault();
    memset(&shared_trace_data->exit_info, 0, sizeof(shared_trace_data->exit_info));
    return false;
}

/* VALIDATE shares CASE framing but never publishes a selector or forks. */
static void snapshot_replay_validate(BinradarForkserverDriver *driver)
{
    uint32_t mutation = 0;
    char *descriptor = NULL;
    if (!binradar_forkserver_replay_case_request(driver, &mutation,
                                                &descriptor)) {
        exit_with_status(2);
    }
    BinradarReplayScope scope;
    binradar_replay_enter(binradar_manager, &scope);
    bool valid = mutation == 0 &&
        binradar_replay_descriptor(binradar_manager, descriptor);
    binradar_replay_leave(binradar_manager, &scope, false);
    g_free(descriptor);
    if (!binradar_forkserver_send_ack(driver, valid ? 0 : 1)) {
        exit_with_status(7);
    }
}

static void snapshot_replay_serve(BinradarForkserverDriver *driver,
                                  CPUArchState *cpu_env)
{
    for (;;) {
        uint32_t command = 0;
        if (!binradar_forkserver_next_command(driver, &command)) {
            log_msg("[forkserver] [exit] replay parent dead or invalid command\n");
            exit_with_status(2);
        }
        if (command == BINRADAR_REPLAY_SHUTDOWN) {
            log_msg("[forkserver] [shutdown] [state ready]\n");
            if (!binradar_forkserver_send_ack(driver, 0)) exit_with_status(7);
            exit_with_status(0);
        }
        if (command == BINRADAR_REPLAY_LIST) {
            uint32_t *ids = NULL;
            uint32_t count = snapshot_replay_plan_ids(&ids);
            bool sent = binradar_forkserver_send_replay_list(driver, ids, count);
            g_free(ids);
            if (!sent) exit_with_status(7);
            continue;
        }
        if (command == BINRADAR_REPLAY_INVENTORY) {
            snapshot_replay_inventory(driver);
            continue;
        }
        if (command == BINRADAR_REPLAY_VALIDATE) {
            snapshot_replay_validate(driver);
            continue;
        }
        if (command == BINRADAR_REPLAY_CASE) {
            uint32_t mutation = 0;
            char *descriptor = NULL;
            bool child;
            if (!binradar_forkserver_replay_case_request(
                    driver, &mutation, &descriptor)) {
                log_msg("[forkserver] [exit] invalid replay case request\n");
                exit_with_status(2);
            }
            child = snapshot_replay_case(driver, cpu_env, mutation, descriptor);
            g_free(descriptor);
            if (child) return;
            continue;
        }
        log_msg("[forkserver] [exit] generation command in ready state\n");
        exit_with_status(2);
    }
}

/* The parent is suspended inside an insn_start helper. The queued exclusive
 * flush is inherited by each fork, but must only run outside cpu_exec, never
 * while a return into the old JIT buffer is possible. */
static void snapshot_resume_child(CPUState *cpu)
{
    if (snapshot_restart_entrypoint) {
        cpu->exception_index = EXCP_INTERRUPT;
        cpu_loop_exit(cpu);
    }
}

void snapshot_forkserver(CPUState *cpu, CPUArchState *cpu_env,
                         const ArgumentInfo *arg_info, size_t num_arg_regs,
                         uintptr_t retaddr) {
    log_msg("[snapshot] [forkserver] [called %d]\n", forkserver_installed);
    if (forkserver_installed) return;
    forkserver_installed = true;
    rcu_disable_atfork();
    if (snapshot_is_binradar()) snapshot_elf_protect_runtime(cpu_env);
    snapshot_save();
    BinradarForkserverDriver driver;
    if (!binradar_forkserver_driver_init(
            &driver, binradar_forkserver_ctrl_r,
            binradar_forkserver_stat_w)) {
        log_msg("[snapshot] [forkserver] [error] invalid control fds\n");
        exit_with_status(1);
    }

    bool binradar_mode = binradar_manager != NULL;
    bool generation_finished = false;
    bool generation_baseline_ready = false;
    uint32_t generation_remaining = 0;
    if (driver.replay_mode) {
        if (!binradar_mode || !binradar_manager->replay_mode) exit_with_status(1);
        snapshot_replay_audit();
    }
    afl_forksrv_pid = getpid();
    if (!binradar_forkserver_handshake(&driver)) {
        log_msg("[snapshot] [forkserver] [error] protocol-%s handshake\n",
                driver.replay_mode ? "replay" : "v6");
        exit_with_status(1);
    }
    log_msg("[forkserver] [start] [protocol %s]\n",
            driver.replay_mode ? "replay" : "6");

    while (driver.replay_mode || !generation_finished) {
        if (driver.replay_mode) {
            uint32_t command;
            if (!binradar_forkserver_next_command(&driver, &command)) {
                log_msg("[forkserver] [exit] parent dead or invalid command\n");
                exit_with_status(2);
            }
            if (command == BINRADAR_REPLAY_SHUTDOWN) {
                log_msg("[forkserver] [shutdown] [state generating]\n");
                binradar_forkserver_send_ack(&driver, 0);
                exit_with_status(0);
            }
            if (command == BINRADAR_REPLAY_LIST) {
                uint32_t *ids = NULL;
                uint32_t count = snapshot_replay_plan_ids(&ids);
                bool ok = binradar_forkserver_send_replay_list(&driver, ids, count);
                g_free(ids);
                if (!ok) exit_with_status(7);
                continue;
            }
            if (command == BINRADAR_REPLAY_INVENTORY) {
                snapshot_replay_inventory(&driver);
                continue;
            }
            if (command == BINRADAR_REPLAY_VALIDATE) {
                snapshot_replay_validate(&driver);
                continue;
            }
            if (command == BINRADAR_REPLAY_CASE) {
                uint32_t mutation = 0;
                char *descriptor = NULL;
                if (!binradar_forkserver_replay_case_request(
                        &driver, &mutation, &descriptor))
                    exit_with_status(2);
                bool child = snapshot_replay_case(&driver, cpu_env, mutation, descriptor);
                g_free(descriptor);
                if (child) {
                    snapshot_resume_child(cpu);
                    return;
                }
                continue;
            }
            if (command == BINRADAR_REPLAY_FINISH) {
                /* A missing baseline leaves zero retained mutations; the
                 * snapshot parent is still alive and serves explicit zero
                 * coverage instead of exiting as if generation succeeded. */
                if (!generation_baseline_ready) {
                    log_msg("[forkserver] [finish] [baseline-unavailable] "
                            "[retained 0]\n");
                }
                log_msg("[forkserver] [finish] [retained %u] [remaining %u]\n",
                        snapshot_replay_plans != NULL
                            ? snapshot_replay_plans->len : 0,
                        generation_remaining);
                {
                    uint32_t *ids = NULL;
                    uint32_t count = snapshot_replay_plan_ids(&ids);
                    if (count == 0)
                        log_msg("[replay] [coverage] [retained 0] "
                                "[status unavailable] [reason no-retained-mutations]\n");
                    bool sent = binradar_forkserver_send_ack(&driver, 0) &&
                        binradar_forkserver_send_replay_list(&driver, ids, count);
                    g_free(ids);
                    if (!sent) exit_with_status(7);
                }
                /* Generation is over; the snapshot parent now serves replay
                 * requests until an explicit shutdown. */
                snapshot_replay_serve(&driver, cpu_env);
                /* Only a disposable replay child returns here. */
                snapshot_resume_child(cpu);
                return;
            }
            if (command != BINRADAR_REPLAY_GENERATE || generation_finished) {
                log_msg("[forkserver] [exit] unsupported replay command\n");
                exit_with_status(2);
            }
            binradar_forkserver_begin_attempt(&driver);
        } else {
            uint32_t was_killed;
            if (!binradar_forkserver_next(&driver, &was_killed)) {
                log_msg("[forkserver] [exit] parent (fuzzolic) dead or exit\n");
                exit_with_status(2);
            }
        }
        const uint32_t attempt = driver.attempt;
        uint32_t representative_runs = 0;
        uint32_t remaining_plans = 0;
        SnapshotCollectionStatus collection_status = {0};
        /* Attempt classification.  A committed sweep is the only result that
         * publishes evidence; every other result discards the attempt. */
        BinradarForkserverAttemptResult attempt_result =
            BINRADAR_FORKSERVER_ATTEMPT_COMPLETED;
        int host_signal = 0;
        bool attempt_discarded = false;
        /* Set when any child of this attempt was killed by the child or
         * aggregate deadline.  Counted once per attempt, not once per child. */
        bool deadline_kill = false;
        bool attempt_committed = false;
        bool replay_reusable = !snapshot_replay_boundary_unsupported;
        SnapshotPlanAttemptDiagnostic attempt_diagnostic = {
            .patch0_witness_state = SNAPSHOT_MUTATION_READ_WITNESS_UNKNOWN,
        };
        bool *uncovered = NULL;
        bool *executed = NULL;
        SnapshotExitInfo baseline_exit = {0};
        bool baseline_exit_valid = false;
        uint32_t symbolic_advisor_child_uses = 0;
        uint32_t attempt_advisor_id = 0;
        uint32_t attempt_advisor_source = 0;
        uint64_t attempt_advisor_family = 0;

        if (mod_manager != NULL && mod_manager->current != NULL) {
            const SnapshotMutationPlan *plan = mod_manager->current;
            attempt_advisor_id = plan->advisor_id;
            if (plan->source_valid) {
                attempt_advisor_source = plan->source_ordinal;
            }
            attempt_advisor_family = plan->family_id;
            attempt_diagnostic.plan_present = true;
            attempt_diagnostic.advisor_id = plan->advisor_id;
            attempt_diagnostic.family_valid = plan->family_valid;
            attempt_diagnostic.family_id = plan->family_id;
            attempt_diagnostic.write_count = plan->num_mods;
            attempt_diagnostic.source_valid = plan->source_valid;
            if (plan->source_valid) {
                attempt_diagnostic.source_epoch = plan->source_epoch;
                attempt_diagnostic.source_ordinal = plan->source_ordinal;
                attempt_diagnostic.source_kind = plan->source_kind;
                attempt_diagnostic.seed_semantics = plan->seed_semantics;
                attempt_diagnostic.source_retained = plan->source_retained;
                attempt_diagnostic.read_witness_applicable =
                    plan->read_witness_applicable;
                attempt_diagnostic.read_witness_valid =
                    plan->read_witness.valid;
            }
        }
        if (binradar_mode && attempt > 1) {
            uncovered = g_new0(bool, binradar_manager->patch_max_id + 1u);
            executed = g_new0(bool, binradar_manager->patch_max_id + 1u);
            for (uint32_t i = 0; i < binradar_manager->patch_cnt; i++) {
                uint32_t patch = (uint32_t)binradar_cache_patch_id_at(
                    binradar_manager, i + 1u);
                uncovered[patch] = true;
            }
        }

        uint32_t selected_patch = 0;
        for (;;) {
            uint32_t child_status = 0;
            if (binradar_mode) {
                binradar_cache_reset_child(binradar_manager);
                if (!binradar_cache_publish_selector(binradar_manager,
                                                selected_patch, attempt)) {
                    log_msg("[binradar] [cache-fatal] "
                            "[reason selector-publication]\n");
                    exit_with_status(5);
                }
                if (shared_trace_data != NULL) {
                    shared_trace_data->symbolic_advisor_plan_applied = 0;
                    memset(&shared_trace_data->exit_info, 0,
                           sizeof(shared_trace_data->exit_info));
                }
                log_msg("[binradar] [shm] [patch-id %u] [iter %u]\n",
                        selected_patch, attempt);
            }

            /* Each representative must start from a baseline-owned shared
             * finding slot.  The child clears it again after patch
             * application (below), but a child that dies before reaching
             * that point - most importantly a mutation child killed by the
             * child/attempt timeout - would otherwise leave the previous
             * representative's finding in the MAP_SHARED slot for
             * report_shared_prov_finding() to salvage as this
             * representative's.  Clearing here, before fork(), makes the
             * baseline state unambiguous regardless of how the child ends. */
            provenance_clear_pending_fault();
            fflush(NULL);
            trace_mem_flush();
            log_msg_flush();
            bool collect_osprey = osprey_collect_enabled && g_osprey_ctx &&
                g_osprey_shared_run;
            if (collect_osprey) {
                osprey_shared_run_prepare(g_osprey_ctx, g_osprey_shared_run,
                                          attempt);
            }
            snapshot_prepare_mutation_epoch();
            if (driver.replay_mode) {
                /* Inherited open-file descriptions share offsets across fork.
                 * Restore before every child, including the generation baseline.
                 * A failed audit does not discard useful diagnostic plans, but
                 * their observations must never become reusable results. */
                if (!snapshot_replay_restore_inputs()) replay_reusable = false;
                __atomic_store_n(snapshot_replay_external, 0u, __ATOMIC_RELEASE);
                snapshot_replay_active = true;
                snapshot_replay_syscall_reported = false;
            }
            if (!snapshot_brobs_drain()) {
                replay_reusable = false;
                if (binradar_manager) binradar_manager->capture_status = BRCACHE_CAPTURE_INVALID;
            }
            pid_t child_pid = fork();
            if (child_pid < 0) exit_with_status(4);
            if (child_pid == 0) {
                /* Mark child ownership before mutation application: a
                 * validation failure exits from snapshot_modify_memory(), and
                 * must not tear down the parent's staged feedback pairs. */
                afl_fork_child = 1;
#ifdef SNAPSHOT_DEBUG
                snapshot_install_crash_handler();
#endif
                snapshot_modify_memory(cpu_env);
                provenance_clear_pending_fault();
                if (collect_osprey)
                    osprey_child_use_shared_run(g_osprey_ctx, g_osprey_shared_run);
                binradar_forkserver_child_close(&driver);
                snapshot_resume_child(cpu);
                return;
            }

            representative_runs++;
            int wait_rc = binradar_forkserver_wait_child(
                &driver, child_pid, binradar_manager, &child_status,
                report_shared_prov_finding, NULL);
            if (!snapshot_brobs_drain()) {
                replay_reusable = false;
                if (binradar_manager) binradar_manager->capture_status = BRCACHE_CAPTURE_INVALID;
            }
            if (driver.replay_mode) {
                snapshot_replay_active = false;
                if (!snapshot_replay_paths_valid() ||
                    __atomic_load_n(snapshot_replay_external, __ATOMIC_ACQUIRE) != 0) {
                    replay_reusable = false;
                }
            }
            if (wait_rc < 0) exit_with_status(6);
            trace_mem_flush();
            if (driver.cancel_requested) {
                /* Finish at the normal command boundary.  The common discard
                 * owner below drops partial capture and advances exactly once. */
                attempt_result = BINRADAR_FORKSERVER_ATTEMPT_TIMEOUT;
                attempt_discarded = true;
                log_msg("[binradar] [attempt-discarded] [iter %u] "
                        "[reason cancelled] [patch %u]\n", attempt,
                        selected_patch);
                break;
            }
            if (shared_trace_data != NULL &&
                shared_trace_data->symbolic_advisor_plan_applied) {
                symbolic_advisor_child_uses++;
            }

            if (snapshot_host_failure(wait_rc, child_status)) {
                host_signal = WTERMSIG(child_status);
            }
            SnapshotExitInfo *exit_info = snapshot_exit_info_ptr();
            bool exit_valid = exit_info != NULL &&
                __atomic_load_n(&exit_info->valid, __ATOMIC_ACQUIRE) != 0;
            if (!binradar_mode && wait_rc == 0 && exit_valid &&
                exit_info->collection_stop_reason !=
                    SYMBOLIC_COLLECTION_COMPLETE) {
                int64_t query_cursor = exit_info->query_cursor;
                int64_t expr_cursor = exit_info->expr_cursor;
                uint32_t reason = exit_info->collection_stop_reason;
                if (!WIFEXITED(child_status) ||
                    WEXITSTATUS(child_status) != 0 ||
                    (reason != SYMBOLIC_COLLECTION_QUERY_CAPACITY &&
                     reason != SYMBOLIC_COLLECTION_EXPR_CAPACITY) ||
                    query_queue == NULL || pool == NULL ||
                    !snapshot_query_cursor_valid(query_cursor) ||
                    query_cursor < 1 || query_cursor >= EXPR_QUERY_CAPACITY ||
                    (reason == SYMBOLIC_COLLECTION_QUERY_CAPACITY &&
                     query_cursor != EXPR_QUERY_CAPACITY - 1) ||
                    !snapshot_expr_cursor_valid(expr_cursor) ||
                    __atomic_load_n(&query_queue[query_cursor].query,
                                    __ATOMIC_ACQUIRE) != FINAL_QUERY_CAPACITY ||
                    query_queue[query_cursor].args64 != reason ||
                    query_queue[query_cursor].address !=
                        (uint64_t)expr_cursor * sizeof(Expr)) {
                    log_msg("[forkserver] [error invalid-capacity-record]\n");
                    exit_with_status(1);
                }
                /* Preserve the child's committed terminal and pool high water
                 * even without a query-window file (notably DIRECTED mode).
                 * Never initialize mutation analysis from this partial run. */
                snapshot_directed_collection_handoff(exit_info);
                attempt_result = BINRADAR_FORKSERVER_ATTEMPT_CAPACITY;
                attempt_discarded = true;
                log_msg("[binradar] [attempt-discarded] [iter %u] "
                        "[reason capacity] [collection-reason %s] [patch %u]\n",
                        attempt, symbolic_collection_reason_name(reason),
                        selected_patch);
                break;
            }
            if (binradar_mode && selected_patch == 0) {
                bool applied = shared_trace_data != NULL &&
                    __atomic_load_n(&shared_trace_data->mutation_plan_applied,
                                    __ATOMIC_ACQUIRE) != 0;
                if (applied) {
                    attempt_diagnostic.patch0_applied_known = true;
                    attempt_diagnostic.patch0_applied = true;
                } else if (wait_rc == 0 && exit_info != NULL &&
                           exit_info->valid) {
                    attempt_diagnostic.patch0_applied_known = true;
                    attempt_diagnostic.patch0_applied = false;
                }
                if (exit_info != NULL && exit_info->valid) {
                    attempt_diagnostic.patch0_exit = *exit_info;
                    attempt_diagnostic.patch0_exit_record_valid = true;
                }
                if (wait_rc == 0 && exit_info != NULL && exit_info->valid) {
                    PatchedResult *patch0 = binradar_cache_result(
                        binradar_manager, 0);
                    if (patch0 != NULL) {
                        attempt_diagnostic.patch0_site_known = true;
                        attempt_diagnostic.patch0_site =
                            patch0->br_taken != NULL;
                    }
                    attempt_diagnostic.patch0_witness_complete = true;
                }
                if (shared_trace_data != NULL && wait_rc == 0) {
                    attempt_diagnostic.patch0_witness_state =
                        (SnapshotMutationReadWitnessState)__atomic_load_n(
                            &shared_trace_data->mutation_read_witness.state,
                            __ATOMIC_ACQUIRE);
                }
            }
            bool exit_unusable = !snapshot_child_exit_usable(
                exit_info, child_status, binradar_mode);
            if (binradar_mode) {
                snapshot_collection_status_observe(
                    &collection_status, exit_info,
                    wait_rc == 0 && !exit_unusable);
            }
            if (wait_rc > 0 || exit_unusable) {
                if (wait_rc > 0) {
                    /* Salvage preserves deferred-finding diagnostics, not a
                     * naturally completed observation.  Every deadline kill
                     * discards the sweep, even with a normalized crash record:
                     * it cannot authorize evidence, feedback or replay reuse. */
                    deadline_kill = true;
                    attempt_result = BINRADAR_FORKSERVER_ATTEMPT_TIMEOUT;
                    attempt_discarded = true;
                } else {
                    attempt_result =
                        BINRADAR_FORKSERVER_ATTEMPT_UNUSABLE_EXIT;
                    attempt_discarded = true;
                }
                if (attempt_discarded) {
                    log_msg("[binradar] [attempt-discarded] [iter %u] "
                            "[reason %s] [patch %u] [status %#x] "
                            "[signal %d] [exit-code %d]\n",
                            attempt,
                            binradar_forkserver_attempt_result_name(
                                (uint32_t)attempt_result),
                            selected_patch, child_status,
                            WIFSIGNALED(child_status)
                                ? WTERMSIG(child_status) : 0,
                            WIFEXITED(child_status)
                                ? WEXITSTATUS(child_status) : -1);
                    break;
                }
            }
            if (binradar_mode) {
                binradar_cache_record_outcome(
                    binradar_manager, selected_patch,
                    snapshot_exit_info_ptr());
                if (executed != NULL && selected_patch != 0) {
                    executed[selected_patch] = true;
                }
            }
            if (binradar_mode && selected_patch == 0) {
                baseline_exit = *exit_info;
                baseline_exit_valid = true;
            }

            if (wait_rc == 0 && g_osprey_ctx != NULL &&
                g_osprey_shared_run != NULL && g_osprey_ctx->config.enabled &&
                binradar_mode && attempt == 1 && selected_patch == 0) {
                OspreyStatus merged = osprey_parent_merge_sample(
                    g_osprey_ctx, g_osprey_shared_run);
                if (merged != OSPREY_OK && merged != OSPREY_DISABLED) {
                    log_msg("[forkserver] [osprey] [merge-failed] "
                            "[status %d]\n", (int)merged);
                }
            }

            /* A shared GPE selector emits its binding on the first hit only.
             * A clean, completed patch-zero miss supplies no capture at all:
             * keep baseline accounting or discard as NO_OBSERVATION below.
             * Never offer these empty channels to inference or feedback. */
            bool site_miss = binradar_mode && selected_patch == 0 &&
                binradar_manager->cache_family == BRCACHE_FAMILY_GPE &&
                binradar_manager->capture_status == BRCACHE_CAPTURE_OK &&
                !binradar_manager->line_idx && !binradar_manager->cache_bytes->len &&
                !binradar_cache_result(binradar_manager, 0)->br_taken;
            if (binradar_mode && binradar_manager->cache_enabled && !site_miss) {
                PatchedResult *observed = binradar_cache_result(
                    binradar_manager, selected_patch);
                GArray *selected_vector = NULL;
                BinradarCaptureStatus capture = binradar_cache_selected_vector(
                    binradar_manager, selected_patch, observed->br_taken,
                    &selected_vector);
                if (capture != BRCACHE_CAPTURE_OK) {
                    if (binradar_manager->feedback_dir != NULL) {
                        /* A size limit is local to this mutation. Roll back all
                         * representatives through the common discard owner. */
                        if (attempt > 1 && (capture == BRCACHE_CAPTURE_TRUNCATED ||
                                            capture == BRCACHE_CAPTURE_OVERFLOW ||
                                            binradar_manager->cache_family == BRCACHE_FAMILY_GPE)) {
                            attempt_result = BINRADAR_FORKSERVER_ATTEMPT_UNUSABLE_EXIT;
                            attempt_discarded = true;
                            log_msg("[binradar] [attempt-discarded] [iter %u] "
                                    "[reason %s] [patch %u] [bytes %u] [hits %u]\n",
                                    attempt, capture == BRCACHE_CAPTURE_TRUNCATED
                                        ? "capture-truncated" : capture == BRCACHE_CAPTURE_OVERFLOW
                                        ? "capture-overflow" : "capture-invalid",
                                    selected_patch, binradar_manager->cache_bytes->len,
                                    observed->br_taken ? observed->br_taken->len : 0);
                            break;
                        }
                        log_msg("[binradar] [feedback] [error snapshot] "
                                "[iter %u] [patch %u]\n",
                                attempt, selected_patch);
                        exit_with_status(1);
                    }
                    if (binradar_manager->cache_inference_enabled &&
                        binradar_manager->cache_family != BRCACHE_FAMILY_GPE) {
                        binradar_cache_disable(binradar_manager,
                                               "representative-mismatch");
                        binradar_cache_restore_uncovered(
                            binradar_manager, uncovered, executed);
                    }
                } else {
                    const SnapshotMutationPlan *feedback_plan =
                        mod_manager != NULL ? mod_manager->current : NULL;
                    const BinradarMutationFeedbackView mutation_view = {
                        .writes = feedback_plan != NULL
                            ? feedback_plan->mods : NULL,
                        .write_count = feedback_plan != NULL
                            ? feedback_plan->num_mods : 0,
                    };
                    if (!binradar_cache_feedback_write(
                            binradar_manager, attempt, selected_patch,
                            selected_vector, &mutation_view)) {
                        g_array_free(selected_vector, TRUE);
                        exit_with_status(1);
                    }
                    if (binradar_manager->cache_inference_enabled &&
                        (!driver.replay_mode || replay_reusable) &&
                        attempt > 1) {
                        for (uint32_t i = 0;
                             i < binradar_manager->patch_cnt; i++) {
                            uint32_t candidate =
                                (uint32_t)binradar_cache_patch_id_at(
                                    binradar_manager, i + 1u);
                            if (!uncovered[candidate] ||
                                candidate == selected_patch) continue;
                            GArray *candidate_vector = NULL;
                            if (!binradar_cache_vector(
                                    binradar_manager, selected_patch,
                                    candidate, &candidate_vector)) {
                                if (binradar_manager->cache_family == BRCACHE_FAMILY_GPE)
                                    continue;
                                binradar_cache_disable(
                                    binradar_manager,
                                    "candidate-evaluation");
                                binradar_cache_restore_uncovered(
                                    binradar_manager, uncovered, executed);
                                break;
                            }
                            if (binradar_cache_observed_matches(
                                    observed->br_taken, candidate_vector)) {
                                binradar_cache_materialize(
                                    binradar_manager, candidate,
                                    selected_patch, candidate_vector,
                                    snapshot_exit_info_ptr());
                                uncovered[candidate] = false;
                            }
                            g_array_free(candidate_vector, TRUE);
                        }
                    }
                    g_array_free(selected_vector, TRUE);
                }
            }

            if (!binradar_mode) {
                /* Raw cursors delimit the post-entry suffix, including an
                 * empty suffix. A guest signal can leave collection unknown. */
                snapshot_directed_collection_handoff(exit_info);
                break;
            }
            if (attempt == 1) break;
            /* A mutation attempt whose patch-0 sub-run never reached the
             * patch site has no usable baseline: it is an ordinary mutation
             * miss, discarded without fabricating an empty branch vector. */
            if (selected_patch == 0 &&
                binradar_cache_result(binradar_manager, 0)->br_taken == NULL) {
                attempt_result =
                    BINRADAR_FORKSERVER_ATTEMPT_NO_OBSERVATION;
                attempt_discarded = true;
                log_msg("[binradar] [attempt-discarded] [iter %u] "
                        "[reason no-observation] [patch 0]\n", attempt);
                break;
            }
            if (selected_patch != 0) uncovered[selected_patch] = false;
            selected_patch = 0;
            for (uint32_t i = 0; i < binradar_manager->patch_cnt; i++) {
                uint32_t candidate =
                    (uint32_t)binradar_cache_patch_id_at(
                        binradar_manager, i + 1u);
                if (uncovered[candidate]) {
                    selected_patch = candidate;
                    break;
                }
            }
            if (selected_patch == 0) break;
        }

        if (binradar_mode) {
            if (attempt_discarded || !baseline_exit_valid) {
                /* Keep partial captures and every uncommitted candidate
                 * outcome out of FINAL: discard the whole attempt, drop its
                 * staged feedback pairs, and consume its plan once. */
                if (!attempt_discarded) {
                    attempt_result =
                        BINRADAR_FORKSERVER_ATTEMPT_UNUSABLE_EXIT;
                    log_msg("[binradar] [attempt-discarded] [iter %u] "
                            "[reason unusable-exit] [patch 0]\n", attempt);
                }
                binradar_cache_feedback_drop(binradar_manager);
                binradar_cache_clear_iteration(binradar_manager);
                remaining_plans = attempt == 1
                    ? 0 : snapshot_advance_modification_plan();
            } else {
                *snapshot_exit_info_ptr() = baseline_exit;
                if (attempt == 1) {
                    if (g_osprey_ctx != NULL && g_osprey_ctx->config.enabled &&
                        osprey_tx_ok(g_osprey_ctx)) {
                        if (!snapshot_test_install_applied_model()) {
                            osprey_analyze(g_osprey_ctx);
                        }
                    }
                    generation_baseline_ready = true;
                    /* The initial unmutated baseline only has to produce a
                     * sound observation set; it is normal for it not to
                     * reach the patch site, because reaching it is what the
                     * mutations are for. */
                    remaining_plans = analyze_collected_data(
                        arg_info, num_arg_regs);
                    if (!binradar_cache_commit(binradar_manager)) {
                        exit_with_status(1);
                    }
                    /* All baseline readers, including the symbolic advisor
                     * and OSPREY merge, are done. Preserve symbolic_mode for
                     * entry hits, allocator hooks, provenance and witnesses. */
                    if (remaining_plans) {
                        osprey_collect_enabled = 0;
                        symbolic_replay_observation_only();
                        if (binradar_manager->cache_enabled && !binradar_manager->patch_cnt) {
                            if (!cpu_restore_state(cpu, retaddr, true)) {
                                log_msg("[forkserver] [error entrypoint-restore]\n");
                                exit_with_status(1);
                            }
                            snapshot_restart_entrypoint = true;
                            tb_flush(cpu);
                        }
                    }
                } else {
                    if (driver.replay_mode && !snapshot_replay_useful(&attempt_diagnostic)) {
                        log_msg("[replay] [retain-skip] [mutation %u] [reason not-useful]\n",
                                attempt);
                        binradar_cache_feedback_drop(binradar_manager);
                        binradar_cache_clear_iteration(binradar_manager);
                    } else {
                        bool unsupported = driver.replay_mode && !replay_reusable;
                        binradar_manager->current->external_unsupported = unsupported;
                        if (!binradar_cache_commit(binradar_manager)) exit_with_status(1);
                        attempt_committed = true;
                        if (unsupported) {
                            log_msg("[replay] [retain-skip] [mutation %u] "
                                    "[reason unsupported-external-state]\n", attempt);
                        } else if (driver.replay_mode) {
                            snapshot_replay_commit_plan(attempt, &attempt_diagnostic);
                        }
                    }
                    remaining_plans = analyze_collected_data(
                        arg_info, num_arg_regs);
                }
            }
        }
        attempt_diagnostic.committed = attempt_committed;
        if (binradar_mode && attempt > 1) {
            snapshot_plan_attempt_log(attempt, attempt_result,
                                      &attempt_diagnostic);
        }
        if (binradar_mode && attempt_advisor_id ==
                SNAPSHOT_SYMBOLIC_ADVISOR_ID) {
            log_msg("[binradar] [advisor-attempt] [attempt %u] "
                    "[advisor-id %u] [family %llu] [source %u] "
                    "[child-uses %u]\n",
                    attempt, attempt_advisor_id,
                    (unsigned long long)attempt_advisor_family,
                    attempt_advisor_source, symbolic_advisor_child_uses);
        }
        g_free(executed);
        g_free(uncovered);
        generation_remaining = remaining_plans;
        if (binradar_mode) {
            /* One source of truth: the parent-owned retained plan count, which
             * `LIST` also reports. */
            binradar_manager->retained_mutations = snapshot_replay_plans != NULL
                ? snapshot_replay_plans->len : 0;
            driver.retained_mutations = binradar_manager->retained_mutations;
        }

        BinradarForkserverStopReason stop_reason =
            binradar_forkserver_stop_reason(
                &driver, attempt_result, attempt_discarded, deadline_kill,
                host_signal, attempt == 1, remaining_plans);
        /* Only a committed artifact baseline establishes the immutable
         * oracle. Do not override discarded baselines or engine failures.
         * Keep the actual queue size and stay at the FINISH boundary. */
        if (driver.replay_mode && attempt == 1 &&
            stop_reason == BINRADAR_FORKSERVER_STOP_CONTINUE) {
            if (!binradar_manager->poc_fault_valid) {
                stop_reason = BINRADAR_FORKSERVER_STOP_MISSING_ARTIFACT_ORACLE;
            } else if (snapshot_replay_boundary_unsupported) {
                stop_reason = BINRADAR_FORKSERVER_STOP_UNSUPPORTED_BOUNDARY;
            }
        }
        /* A failed DIRECTED child may have written its sidecar before
         * termination. Invalidate it, retaining only real capacity cutoffs. */
        if (binradar_mode || (attempt_discarded &&
                attempt_result != BINRADAR_FORKSERVER_ATTEMPT_CAPACITY)) {
            snapshot_collection_status_publish(&collection_status);
        }
        if (!binradar_forkserver_send_summary(
                &driver, representative_runs, remaining_plans,
                stop_reason)) {
            exit_with_status(7);
        }
        if (stop_reason != BINRADAR_FORKSERVER_STOP_CONTINUE) {
            if (!driver.replay_mode) {
                /* Terminal reply delivered.  This process only ever leaves the
                 * forkserver loop by exiting: returning would resume guest
                 * execution inside the snapshot parent. */
                log_msg("[forkserver] [exiting] [stop %s]\n",
                        binradar_forkserver_stop_reason_name(stop_reason));
                exit_with_status(0);
            }
            /* Resident mode keeps the baseline and retained plans alive; the
             * orchestrator decides when generation is over (FINISH). */
            log_msg("[forkserver] [generation-stop] [stop %s] [remaining %u] "
                    "[retained %u]\n",
                    binradar_forkserver_stop_reason_name(stop_reason),
                    generation_remaining,
                    binradar_manager->retained_mutations);
            generation_finished = true;
        }
    }
}

SnapshotMemRegion *mr_manager_heap_search_pub(target_ulong addr) { return mr_manager_heap_search(addr); }
