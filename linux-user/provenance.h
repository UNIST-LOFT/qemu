/*
 * provenance.h — Runtime pointer-provenance shadow state for heap OOB/UAF.
 *
 * Key design: tags are keyed by guest architectural register number
 * (env->regs[i]) and by guest-memory address (for pointer spills),
 * NOT by TCG temporary index.  This makes tags survive TB boundaries
 * and avoids the stale-tag problem that broke the s_alloc_id approach.
 */
#ifndef PROVENANCE_H
#define PROVENANCE_H

#include "qemu/osdep.h"
#include "cpu.h"
#include "snapshot.h"

/* ---- Types ---- */

typedef enum {
    PROV_PRODUCER_NONE = 0,
    PROV_PRODUCER_MALLOC_RETURN,
    PROV_PRODUCER_CALLOC_RETURN,
    PROV_PRODUCER_REALLOC_RETURN,
    PROV_PRODUCER_MOV,
    PROV_PRODUCER_LEA,
    PROV_PRODUCER_ADD_IMM,
    PROV_PRODUCER_SUB_IMM,
    PROV_PRODUCER_LOAD,
    PROV_PRODUCER_STACK_RELOAD,
    PROV_PRODUCER_CALL_RETURN,
} PtrProducerKind;

typedef enum {
    PROV_OBJ_LIVE  = 0,
    PROV_OBJ_FREED = 1,
} ProvenanceObjState;

typedef enum {
    PROV_OP_NONE = 0,
    PROV_OP_MALLOC,
    PROV_OP_CALLOC,
    PROV_OP_REALLOC,
    PROV_OP_FREE,
} ProvenancePendingKind;

/* Runtime pointer tag attached to a guest GPR or a memory slot. */
typedef struct PtrTag {
    uint64_t        object_id;      /* logical allocation identity         */
    uint32_t        generation;     /* generation to detect reuse at same base */
    int64_t         concrete_offset;/* offset from object->base            */
    target_ulong    concrete_value; /* actual pointer value in the register*/
    target_ulong    producer_pc;    /* PC of the op that created this tag  */
    PtrProducerKind producer_kind;  /* how the tag was produced            */
    bool            valid;          /* false = UNKNOWN (no provenance)     */
} PtrTag;

/* Allocation object metadata.  Lives in a persistent table keyed by
 * {object_id, generation} and a separate live-by-base index. */
typedef struct ProvenanceObject {
    uint64_t              object_id;
    uint32_t              generation;
    target_ulong          base;
    target_ulong          requested_size;
    target_ulong          alloc_pc;
    ProvenanceObjState    state;
} ProvenanceObject;

/* Pending allocator operation (call entry, not yet returned). */
typedef struct {
    bool                   valid;
    bool                   overflowed;    /* calloc: n*size overflowed */
    ProvenancePendingKind  kind;
    target_ulong           call_pc;
    target_ulong           arg_size;       /* malloc/calloc total           */
    target_ulong           arg_ptr;        /* realloc/free old pointer      */
    uint64_t               old_object_id;  /* realloc: old object identity  */
    uint32_t               old_generation; /* realloc: old generation       */
    /* calloc: original concrete operands (Stage 2.5), captured before
     * caller-saved state is cleared; event evidence for F06, never
     * added to ProvenanceObject. */
    target_ulong           calloc_count;
    target_ulong           calloc_element_size;
} ProvenancePending;

typedef struct {
    target_ulong entry;
    target_ulong return_pc;
} ProvenanceSignalFrame;

/* Per-CPU register shadow.  Lazily allocated in a CPUArchState-keyed table;
 * both the table and its lookup cache inherit copy-on-write across fork. */
typedef struct PtrRegShadow {
    PtrTag       gpr[CPU_NB_REGS];
    PtrTag       xmm[CPU_NB_REGS][2];
    target_ulong last_writer_pc[CPU_NB_REGS];
    /* Current instruction PC scratch: set by helper_prov_set_pc before
     * transfer helpers whose argument list is full (LEA), so producer
     * metadata carries the exact guest instruction PC, not a truncated
     * low-16-bits approximation. */
    target_ulong cur_pc;
    target_ulong syscall_pc;
    /* Proven main-image -> external call boundaries. COW-owned, bounded;
     * no stack scanning or guessed instruction lengths. */
    struct {
        target_ulong return_pc;
        target_ulong entry_sp;
    } external_calls[64];
    unsigned external_call_count;
    bool external_call_overflow;
    target_ulong external_overflow_sp;
    /* AFL-style signal attribution is independent of validated access
     * boundaries: shadow return PCs survive guest stack corruption. */
    GArray *signal_frames; /* ProvenanceSignalFrame, COW-owned */
    target_ulong signal_root_pc;
    /* Pending allocator operation for this guest thread (per-CPU, so
     * multithreaded guests keep independent pending ops). */
    ProvenancePending pending;
    /* Effective-address metadata for the in-flight access check.  Set by
     * helper_prov_set_ea BEFORE the guest load/store (translation-time
     * metadata), consumed by helper_prov_check_access AFTER it, so a
     * faulting access never records a finding.
     *
     * The base/index concrete values and tags are SNAPSHOTTED at set_ea
     * time (before the memory op).  A load whose destination overwrites
     * its own EA base/index register (e.g. `mov (%rax), %rax`) must not
     * make the post-access check observe the loaded value/tag instead of
     * the address-producing state (§6).
     *
     * aflags/override are the translator's address-size and segment state
     * for this instruction.  Only aflags == MO_64 with no segment
     * override is eligible for identity propagation; truncating
     * address-size modes and unmodeled segment bases are UNKNOWN. */
    struct ProvEAMeta {
        int32_t      base_reg;   /* -1 if no base register              */
        int32_t      index_reg;  /* -1 if no index register             */
        int32_t      scale;      /* SIB scale: 0=*1 1=*2 2=*4 3=*8      */
        target_long  disp;       /* constant displacement               */
        uint32_t     aflags;     /* TCGMemOp address size               */
        int32_t      override;   /* segment override register, -1 none  */
        target_ulong base_val;   /* pre-access concrete base value      */
        target_ulong index_val;  /* pre-access concrete index value     */
        PtrTag       base_tag;   /* pre-access base register tag        */
        PtrTag       index_tag;  /* pre-access index register tag       */
        bool         valid;      /* set by prov_set_ea, consumed by check */
    } ea_meta;
} PtrRegShadow;

/* Memory shadow entry: maps an aligned 8-byte guest slot to a PtrTag. */
typedef struct PtrMemEntry {
    target_ulong  addr;       /* aligned 8-byte address */
    PtrTag        tag;
} PtrMemEntry;

typedef enum {
    PROV_FINDING_FALLBACK = 0, /* UNKNOWN exact-bounds fallback (obj_id 0) */
    PROV_FINDING_TAGGED,       /* authoritative tagged identity */
} ProvFindingQuality;

typedef enum {
    PROV_FINDING_ORIGIN_ACCESS = 0,
    PROV_FINDING_ORIGIN_SYSCALL_REQUEST = 1,
} ProvFindingOrigin;

/* Main images use their normalized PC. DSO sites use verified image
 * content and image-relative virtual instruction offset, not ASLR PCs. */
typedef struct ProvenanceFaultSite {
    bool valid;
    uint8_t image_id[32];
    uint64_t image_offset;
} ProvenanceFaultSite;

/* Finding payload published across the forkserver child/parent boundary. */
typedef struct {
    ProvFindingQuality quality;
    ProvFindingOrigin origin;
    target_ulong    access_pc;     /* artifact-stable attributed identity */
    target_ulong    actual_pc;     /* instruction / modeled-call location */
    ProvenanceFaultSite site;
    target_ulong    access_addr;
    target_ulong    access_width;
    uint64_t        object_id;
    uint32_t        generation;
    target_ulong    object_base;
    target_ulong    requested_size;
    int64_t         tracked_offset;
    target_ulong    producer_pc;
    PtrProducerKind producer_kind;
    target_ulong    last_writer_pc;   /* shadow last_writer_pc[ea_base_reg] */
    target_ulong    ea_base_reg_val;
    int             ea_base_reg;       /* -1 if unknown */
    bool            is_uaf;
} ProvFindingRecord;

/* One immutable publication slot.  The writer fills the cursors and payload,
 * then release-publishes ready.  A ready slot is never overwritten. */
typedef struct {
    int32_t           ready;
    int64_t           finding_query_idx; /* first unfilled query index */
    int64_t           finding_expr_idx;  /* first free expression index */
    ProvFindingRecord payload;
} ProvPublishedFinding;

/* Pending provenance fault (non-fatal, deferred crash).
 *
 * Separate immutable slots make fallback-to-tagged promotion safe when the
 * timeout parent kills the child between ordinary payload stores and the
 * release publication.  Readers prefer a ready tagged slot; otherwise they
 * consume the previously committed fallback.  They can therefore never see
 * a half-overwritten promotion. */
typedef struct {
    bool                 reported; /* finding line already emitted */
    ProvPublishedFinding fallback;
    ProvPublishedFinding tagged;
} PendingProvenanceFault;

/* ---- Initialization ---- */
void provenance_init(void);
PtrRegShadow *provenance_get_reg_shadow(CPUArchState *env);

/* ---- Allocation object management ---- */
/* Called on successful malloc/calloc return: create LIVE object, return tag. */
PtrTag provenance_create_object(target_ulong base, target_ulong size,
                                target_ulong pc, PtrProducerKind kind);
/* Called on free: mark object FREED.  Returns true if found. */
bool provenance_retire_object(target_ulong base);
/* Look up object by {object_id, generation}.  Returns NULL if absent. */
ProvenanceObject *provenance_lookup_object(uint64_t object_id,
                                           uint32_t generation);
/* Look up live object by base address (for exact-bounds fallback). */
ProvenanceObject *provenance_lookup_live_by_base(target_ulong base);

/* ---- Pending allocator operations ---- */
void provenance_set_pending(CPUArchState *env, ProvenancePendingKind kind,
                            target_ulong call_pc, target_ulong arg_size,
                            target_ulong arg_ptr);
ProvenancePending provenance_get_pending(CPUArchState *env,
                                         target_ulong call_pc);
void provenance_clear_pending(CPUArchState *env);

/* ---- Register tag operations ---- */
/* Invalidate a register's tag (set to UNKNOWN). */
void provenance_invalidate_reg(CPUArchState *env, int reg_idx, target_ulong pc);
/* Invalidate every GPR tag (signal delivery/return, context switches). */
void provenance_invalidate_all_regs(CPUArchState *env);
/* Set a register's tag from an explicit PtrTag. */
void provenance_set_reg_tag(CPUArchState *env, int reg_idx, PtrTag tag);
void provenance_addsub_reg(CPUArchState *env, int dst_idx, int src_idx,
                           int is_sub, target_ulong pc,
                           target_ulong dst_val, target_ulong src_val);
void provenance_addsub_mem(CPUArchState *env, int dst_idx,
                           target_ulong mem_addr, int is_sub, target_ulong pc,
                           target_ulong dst_val, target_ulong mem_val);
/* Get a register's tag (returns valid=false if UNKNOWN). */
PtrTag provenance_get_reg_tag(CPUArchState *env, int reg_idx);
/* Propagate tag from src to dst (full 64-bit mov). */
void provenance_propagate_mov(CPUArchState *env, int dst_idx, int src_idx,
                              target_ulong pc, target_ulong src_val,
                              target_ulong dst_val);
/* Apply lea dst, [base + disp]: tag(dst) = tag(base) with offset += disp. */
void provenance_lea_imm(CPUArchState *env, int dst_idx, int base_idx,
                        int64_t disp, target_ulong pc,
                        target_ulong dst_val, target_ulong base_val);
/* Apply add/sub dst, imm: if dst has valid tag, update offset. */
void provenance_addsub_imm(CPUArchState *env, int reg_idx, int64_t delta,
                           target_ulong pc, target_ulong pre_val,
                           target_ulong post_val);
/* Invalidate all caller-saved registers (ABI clobber at call return). */
void provenance_clobber_caller_saved(CPUArchState *env);

typedef enum {
    PROV_XMM_INVALIDATE_ALL = 0,
    PROV_XMM_INVALIDATE_LANE,
    PROV_XMM_COPY_LANE,
    PROV_XMM_COPY_FULL,
    PROV_XMM_FROM_GPR,
    PROV_XMM_TO_GPR,
    PROV_XMM_LOAD_LANE,
    PROV_XMM_LOAD_FULL,
    PROV_XMM_STORE_LANE,
    PROV_XMM_STORE_FULL,
    PROV_XMM_PUNPCKLQDQ_REG,
    PROV_XMM_PUNPCKLQDQ_MEM,
    PROV_XMM_PUNPCKHQDQ_REG,
    PROV_XMM_PUNPCKHQDQ_MEM,
} ProvenanceXmmOp;

void provenance_xmm_op(CPUArchState *env, uint32_t op_packed,
                       uint32_t src_packed, target_ulong addr_or_val,
                       target_ulong pc);

/* ---- Memory shadow operations ---- */
/* Store a pointer tag at an aligned address. */
void provenance_mem_store_tag(target_ulong addr, PtrTag tag);
/* Load a pointer tag from an aligned address.  Returns valid=false if none. */
PtrTag provenance_mem_load_tag(target_ulong addr);
/* Invalidate overlapping shadow entries (for non-pointer stores). */
void provenance_mem_invalidate(target_ulong addr, target_ulong size);
/* Entry-time sparse payload snapshot: only full aligned pointer slots with
 * matching source bytes are retained.  NULL means no eligible tags.  Restore
 * invalidates the copied destination interval and checks destination bytes,
 * never the old source.  Identity/lifetime metadata is preserved verbatim,
 * including dangling aliases.  Discard also accepts NULL. */
typedef struct ProvenanceCopySnapshot ProvenanceCopySnapshot;
ProvenanceCopySnapshot *provenance_copy_snapshot(target_ulong src,
                                                 target_ulong size);
void provenance_copy_restore(const ProvenanceCopySnapshot *copy,
                              target_ulong dst);
void provenance_copy_discard(ProvenanceCopySnapshot *copy);
/* Relocate aligned pointer tags across a completed byte copy, including
 * overlapping memmove.  Small copies use inline snapshot storage. */
void provenance_mem_copy(target_ulong src, target_ulong dst, target_ulong size);

/* ---- Access checking ---- */
#define BINRADAR_MEMCHECK_POLICY "coverage-v9"

/* File-backed runtime mappings (libc/loader) use logical summaries rather
 * than application-object checks on implementation overfetch/metadata. */
void provenance_memcheck_mapping(target_ulong addr, target_ulong size, int fd,
                                 uint64_t file_offset);
bool provenance_memcheck_site(target_ulong pc, ProvenanceFaultSite *site);
bool provenance_memcheck_callee_site(target_ulong pc, ProvenanceFaultSite *site);
void provenance_memcheck_unmap(target_ulong addr, target_ulong size);
void provenance_memcheck_protect(target_ulong addr, target_ulong size, int prot);
/* Raw instruction eligibility: main/application DSO code, plus exact E9
 * copies of verified main instructions. Inserted E9 code stays excluded. */
bool provenance_memcheck_pc_eligible(target_ulong pc);
/* Verified immutable libc/loader code, independent of memcheck enablement. */
bool provenance_runtime_pc(target_ulong pc);
/* Only executable mappings of the pinned guest sanitizer may acknowledge it. */
bool provenance_qasan_runtime_pc(target_ulong pc);
/* Main ELF entry is configured by the loader; the runtime helper resets
 * only when that instruction executes, independently of snapshot entry. */
extern target_ulong provenance_main_entry;
void provenance_signal_start(CPUArchState *env);
/* Genuine signals use AFL-style shadow frames even for a data/unmapped PC.
 * Exact E9 originals normalize first; raw guest_pc remains diagnostic. */
bool provenance_signal_reference_pc(CPUArchState *env, target_ulong pc,
                                    target_ulong *reference_pc);
/* Deferred access: main instruction, or validated main return for a DSO
 * instruction. With no main boundary, retain the verified DSO instruction;
 * proved E9 instruction copies normalize first, unknown helpers fail.
 * Caller attribution requires memcheck; identity normalization does not.
 * Resolve while the fault-time call stack is live. */
bool provenance_memcheck_reference_pc(CPUArchState *env, target_ulong pc,
                                      target_ulong *reference_pc);
void provenance_memcheck_call(CPUArchState *env, target_ulong callee_pc,
                              target_ulong entry_sp);
void provenance_memcheck_ret(CPUArchState *env, target_ulong pc,
                             target_ulong post_sp);
void provenance_check_syscall_read(CPUArchState *env, target_ulong addr,
                                   target_ulong size, int reg);
void provenance_check_syscall_read_tagged(CPUArchState *env, target_ulong addr,
                                          target_ulong size, PtrTag tag);
/* Metadata-only validation of the original nonzero payload request. */
void provenance_check_syscall_request(CPUArchState *env, target_ulong addr,
                                      target_ulong size, int reg);
void provenance_check_syscall_request_tagged(CPUArchState *env, target_ulong addr,
                                             target_ulong size, PtrTag tag);

/* Check an access using a borrowed tag (not retained). Returns MemcheckResult.
 * A NULL or invalid tag is UNKNOWN: exact-bounds on live objects only.
 * Records a non-fatal PendingProvenanceFault on OOB/UAF; inconsistent
 * identity/value still invalidates the named GPR's authoritative tag. */
MemcheckResult provenance_check_access(CPUArchState *env, target_ulong addr,
                                       target_ulong size, target_ulong pc,
                                       const PtrTag *ea_tag, int ea_base_reg,
                                       target_ulong ea_base_reg_val);

/* Tagged half of a fused successful access. The caller must have completed
 * UNKNOWN checking for the SAME PC/address/full width immediately beforehand,
 * with no guest operation or object-lifetime change between the checks. This
 * still checks identity/value/lifetime and invalidates inconsistent GPR tags;
 * it does not repeat UNKNOWN fallback. No state is retained across accesses. */
void provenance_check_tagged_access(CPUArchState *env, target_ulong addr,
                                    target_ulong size, target_ulong pc,
                                    const PtrTag *ea_tag, int ea_base_reg,
                                    target_ulong ea_base_reg_val);

/* C API for libc-model bodies: check an access whose pointer lives in a
 * named register (no EA scratch involved). */
void provenance_model_check_access(CPUArchState *env, target_ulong addr,
                                   target_ulong size, target_ulong pc,
                                   int reg);

/* Engine-owned addressability evidence uses existing fallback memory findings,
 * never a fabricated pointer tag or a concrete engine instruction identity. */
void provenance_record_shadow_finding(CPUArchState *env, target_ulong pc,
    target_ulong addr, target_ulong size, target_ulong base,
    target_ulong requested_size, target_ulong alloc_pc, bool freed);

/* ---- Pending fault ---- */
/* Point the per-run pending fault at the shared-memory slot (called from
 * snapshot_init after the shared mmap exists). */
void provenance_set_shared_fault_ptr(PendingProvenanceFault *ptr);
/* Snapshot the preferred committed finding into `out`; acquire semantics.
 * A ready tagged publication wins over the committed fallback. */
bool provenance_snapshot_pending_finding(ProvPublishedFinding *out);
/* Reset the per-run pending fault (child side, before each iteration). */
void provenance_clear_pending_fault(void);
/* Returns true if a pending provenance fault should be exposed as a crash. */
bool provenance_finalize_fault(CPUArchState *env);
/* Emit the structured finding line exactly once (dual-record policy). */
bool provenance_report_pending_finding(void);
/* Returns a human-readable reason string for the pending fault. */
const char *provenance_fault_reason(void);

/* ---- snapshot_modify_memory hooks ---- */
void provenance_on_modify_reg(CPUArchState *env, int reg_idx);
void provenance_on_modify_mem(target_ulong addr, target_ulong size);

/* ---- Debug logging ---- */
extern int provenance_debug;

void provenance_log_tag(const char *ctx, int reg_idx, PtrTag tag);

#endif /* PROVENANCE_H */
