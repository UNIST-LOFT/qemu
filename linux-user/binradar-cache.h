#ifndef BINRADAR_CACHE_H
#define BINRADAR_CACHE_H

#include "snapshot-mutation.h"
#include "snapshot-observation.h"
#include "sbsv.h"
#include "binradar-gpe.h"

#define BRCACHE_SNAPSHOT_MAGIC 0x48435242u
#define BRCACHE_SNAPSHOT_VERSION 4u
#define BRCACHE_FLAG_TRUNCATED 1u
#define BRCACHE_FLAG_CWE805 2u
#define BRCACHE_FLAG_INVALID 4u
#define BRCACHE_FLAG_HAS_OBS 8u
#define BRCACHE_MAX_OBSERVATIONS 64u
#define BRCACHE_MAX_CAPTURE_BYTES (64u * 1024u * 1024u)
#define BRCACHE_MAX_MANIFEST_BYTES (64u * 1024u * 1024u)
#define BRCACHE_MAX_MANIFEST_LINE 4224u /* includes LF */
#define BRCACHE_MAX_MANIFEST_PREDICATES (1u << 20)
#define BRCACHE_MAX_DESCRIPTOR 4095u
#define BRCACHE_MAX_EXPR_DEPTH 256u
/* Reserved baseline, once-parsed request, and representative re-evaluation.
 * Replay widens the manifest's own predicate table to this minimum. */
#define BINRADAR_REPLAY_SLOT_COUNT 3u

typedef struct PatchedResult {
    uint32_t patch_id;
    uint32_t representative;
    GArray *br_taken;
    bool is_crash;
    bool finding_stopped;
    bool fault_reference_valid;
    SnapshotFaultReferenceSource fault_reference_source;
    uint64_t fault_loc;
    ProvenanceFaultSite fault_site;
    int32_t fault_signal;
    ProvenanceFaultSite fault_callee_site;
} PatchedResult;

typedef struct BinradarResult {
    uint32_t iter;
    bool external_unsupported;
    PatchedResult *patch_results;
} BinradarResult;

typedef enum BinradarCacheFamily {
    BRCACHE_FAMILY_NONE,
    BRCACHE_FAMILY_GENERIC,
    BRCACHE_FAMILY_CWE805,
    BRCACHE_FAMILY_GPE,
} BinradarCacheFamily;

typedef enum BinradarCaptureStatus {
    BRCACHE_CAPTURE_OK = 0,
    BRCACHE_CAPTURE_INVALID,
    BRCACHE_CAPTURE_OVERFLOW,  /* parent byte limit */
    BRCACHE_CAPTURE_TRUNCATED, /* terminal guest hit/byte limit marker */
} BinradarCaptureStatus;

typedef enum BinradarExprOp {
    BRCACHE_EXPR_LITERAL,
    BRCACHE_EXPR_VARIABLE,
    BRCACHE_EXPR_OBSERVATION,
    BRCACHE_EXPR_VALID,
    BRCACHE_EXPR_NOT,
    BRCACHE_EXPR_EQ,
    BRCACHE_EXPR_NE,
    BRCACHE_EXPR_GT,
    BRCACHE_EXPR_GE,
    BRCACHE_EXPR_LT,
    BRCACHE_EXPR_LE,
    BRCACHE_EXPR_ADD,
    BRCACHE_EXPR_SUB,
    BRCACHE_EXPR_MUL,
    BRCACHE_EXPR_DIV,
    BRCACHE_EXPR_REM,
    BRCACHE_EXPR_AND,
    BRCACHE_EXPR_OR,
    BRCACHE_EXPR_XOR,
    BRCACHE_EXPR_SHL,
    BRCACHE_EXPR_SHR,
    BRCACHE_EXPR_LOGICAL_AND,
    BRCACHE_EXPR_LOGICAL_OR,
    BRCACHE_EXPR_POINTER,
    BRCACHE_EXPR_SIZE,
    BRCACHE_EXPR_COMPARE,
    BRCACHE_EXPR_INVALID,
} BinradarExprOp;

typedef struct BinradarExprNode {
    BinradarExprOp op;
    uint32_t left;
    uint32_t right;
    uint16_t variable;
    bool inclusive;
    char comparison;
    union {
        int64_t literal;
        uint64_t unsigned_literal;
    };
    uint8_t cell_kind;
    uint8_t scale;
    uint16_t cell_index;
} BinradarExprNode;

typedef enum BinradarCacheCellKind {
    BRCACHE_CELL_REGISTER,
    BRCACHE_CELL_OBSERVATION,
    BRCACHE_CELL_STACK8,
    BRCACHE_CELL_STACK16,
    BRCACHE_CELL_STACK32,
    BRCACHE_CELL_STACK64,
    BRCACHE_CELL_LITERAL,
} BinradarCacheCellKind;

typedef struct BinradarCachePredicate {
    char *descriptor;
    GArray *expr_nodes;
    uint32_t expr_root;
    uint32_t stack_bytes;
    BrGpeProgram *gpe_program;
    GBytes *gpe_descriptor;
} BinradarCachePredicate;

typedef struct BinradarPatchSelector {
    uint32_t patch_id;
    uint32_t iteration;
    uint32_t descriptor_length;
    uint32_t descriptor_capacity;
    char descriptor[];
} BinradarPatchSelector;

/* Payload: v3 dense or v4 count/indexed clamps if flagged, registers, stack,
 * padded statuses, u64 values. V4 clamp entries are packed u32/u64/u64. */
typedef struct BinradarSnapshotHeader {
    uint32_t magic;
    uint32_t version;
    uint32_t patch_id;
    uint32_t branch;
    uint64_t stack_size;
    uint64_t flags;
    uint32_t obs_count;
    uint32_t obs_plan_crc32;
} BinradarSnapshotHeader;

_Static_assert(sizeof(BinradarSnapshotHeader) == 40,
               "cached snapshot header layout changed");
_Static_assert(offsetof(BinradarPatchSelector, descriptor) == 16,
               "cached selector prefix changed");

typedef struct BinradarManager {
    uint32_t patch_cnt;
    int patch_fd_r;
    uint32_t *cur_patch_id;
    uint32_t *cur_iter;
    sbsv_parser *patch_result_parser;
    BinradarResult *current;
    FILE *evidence_file;
    size_t line_idx;
    char line_buf[4096];
    uint32_t *patch_list;
    uint32_t patch_max_id;
    bool cache_enabled;
    bool cache_inference_enabled;
    BinradarCacheFamily cache_family;
    BrGpePlan gpe_plan;
    uint8_t gpe_binding[BRGPE_BINDING_SIZE];
    uint32_t gpe_capture_iteration;
    BinradarCachePredicate *cache_predicates;
    uint32_t cache_predicate_count;
    uint32_t cache_stack_size;
    uint32_t observation_count;
    uint32_t observation_crc32;
    char observation_sha256[65];
    int cache_fd_r;
    GByteArray *cache_bytes;
    BinradarCaptureStatus capture_status; /* transport only, reset per child */
    BinradarPatchSelector *selector;
    size_t selector_size;
    char *feedback_dir;
    /* One validated capture remains in memory through the retention decision.
     * Multi-representative verification may privately spill earlier pairs. */
    struct BinradarPendingFeedback *feedback_pending;
    char *feedback_staging_dir;
    GPtrArray *feedback_staged_pairs;
    bool replay_mode;
    /* Private scratch tables, borrowed only while a resident command runs. */
    BinradarCachePredicate *replay_predicates;
    BinradarResult *replay_current;
    /* Resident replay retains complete admitted plans and their immutable
     * captures for the life of the parent, never for one request only. */
    GPtrArray *replay_records;
    /* Mutation id -> ordered borrowed representatives; replay_records owns them. */
    GHashTable *replay_by_mutation;
    GHashTable *replay_exact;
    uint32_t replay_serial;
    uint32_t retained_mutations;
    bool poc_fault_valid;
    bool poc_finding_stopped;
    SnapshotFaultReferenceSource poc_fault_source;
    target_ulong poc_fault_addr;
    ProvenanceFaultSite poc_fault_site;
    int32_t poc_fault_signal;
    ProvenanceFaultSite poc_fault_callee_site;
} BinradarManager;

bool binradar_matches_poc(const BinradarManager *manager,
                          const SnapshotExitInfo *info);

/* Borrowed only for one synchronous feedback commit. */
typedef struct BinradarMutationFeedbackView {
    const SnapshotMutationWrite *writes;
    uint32_t write_count;
} BinradarMutationFeedbackView;

/* Resident replay case outcomes.  These are the wire enum table shared with
 * binradar/binradar_replay.py; callers never see a fabricated success. */
typedef enum BinradarReplayOutcome {
    BINRADAR_REPLAY_OUTCOME_NORMAL = 0,
    BINRADAR_REPLAY_OUTCOME_TARGET_CRASH = 1,
    BINRADAR_REPLAY_OUTCOME_OTHER_CRASH = 2,
    BINRADAR_REPLAY_OUTCOME_UNAVAILABLE = 3,
    BINRADAR_REPLAY_OUTCOME_IGNORED = 4,
} BinradarReplayOutcome;

typedef enum BinradarReplayReason {
    BINRADAR_REPLAY_REASON_NONE = 0,
    BINRADAR_REPLAY_REASON_UNKNOWN_MUTATION = 1,
    BINRADAR_REPLAY_REASON_INVALID_DESCRIPTOR = 2,
    BINRADAR_REPLAY_REASON_UNSUPPORTED_EXTERNAL_STATE = 3,
    BINRADAR_REPLAY_REASON_CANCELLED = 4,
    BINRADAR_REPLAY_REASON_TIMEOUT = 5,
    BINRADAR_REPLAY_REASON_INCOMPLETE_OBSERVATION = 6,
    BINRADAR_REPLAY_REASON_PREDICATE_TRAP = 7,
} BinradarReplayReason;

typedef enum BinradarReplaySource {
    BINRADAR_REPLAY_SOURCE_EXECUTED = 0,
    BINRADAR_REPLAY_SOURCE_CACHE = 1,
} BinradarReplaySource;

typedef struct BinradarReplayResult {
    BinradarReplaySource source;
    BinradarReplayOutcome outcome;
    BinradarReplayReason reason;
    /* Positive GPE activity survives a gap, never granting outcome reuse. */
    bool prefix_fired;
    bool finding_stopped;
    /* Owned absolute capture path, or NULL when nothing was retained. */
    char *capture;
    /* Borrowed immutable representative identity; never relabel on reuse. */
    const char *descriptor;
    const char *reuse;
    uint32_t selected;
    char sha256[65];
} BinradarReplayResult;

/* Resident commands borrow tiny replay tables, never generation's manifest or
 * iteration. Enter/leave only at complete generation/command boundaries. */
typedef struct BinradarReplayScope {
    BinradarCachePredicate *predicates;
    uint32_t predicate_count;
    BinradarResult *current;
    uint32_t patch_max_id;
    uint32_t capture_iteration;
    uint32_t selector_iteration;
    uint32_t selector_length;
} BinradarReplayScope;

void binradar_replay_enter(BinradarManager *manager, BinradarReplayScope *scope);
void binradar_replay_leave(BinradarManager *manager,
                           const BinradarReplayScope *scope, bool restore_selector);
bool binradar_replay_descriptor(BinradarManager *manager, const char *descriptor);
/* Look up the current validated slot-1 request from binradar_replay_descriptor.
 * A miss leaves that same request available for selector publication. */
bool binradar_replay_lookup(BinradarManager *manager, uint32_t mutation,
                            BinradarReplayResult *result);
/* Authenticate one real child's complete capture before outcome admission.
 * Returns true for a classified result: either a reusable observation or an
 * unavailable predicate-trap with no retained capture. NULL outcome permits
 * trap authentication only, never reuse (e.g. timeout/external-state failure).
 * False means no classified result; the caller preserves its fallback reason. */
bool binradar_replay_admit(BinradarManager *manager, uint32_t mutation,
                           uint32_t selected, const char *descriptor,
                           const SnapshotExitInfo *outcome,
                           BinradarReplayResult *result);
/* Validate a committed generation patch-zero capture, registering it as a
 * representative only when reusable and the immutable oracle is available.
 * A valid but ineligible capture still returns true. Eligible captures are
 * linked into the private replay directory. The digest identifies the bytes at
 * admission; reuse checks framing, original length and vectors, not a new hash. */
bool binradar_replay_register_capture(BinradarManager *manager,
                                     uint32_t mutation, const char *path,
                                     BinradarReplayOutcome outcome,
                                     bool finding_stopped, bool reusable);
const char *binradar_replay_outcome_name(BinradarReplayOutcome outcome);
const char *binradar_replay_reason_name(BinradarReplayReason reason);
void binradar_replay_release(BinradarManager *manager);
BinradarResult *binradar_cache_new_iteration(BinradarManager *manager);
int binradar_cache_patch_id(BinradarManager *manager, int new_patch_id);
int binradar_cache_iteration(BinradarManager *manager, int new_iteration);
int binradar_cache_patch_id_at(const BinradarManager *manager, uint32_t index);
/* Required-result lookup: missing iteration state or an out-of-range patch
 * terminates the parent with EXIT_FAILURE. Never discard invalid patch rows
 * as if their branch observations were absent. */
PatchedResult *binradar_cache_result(BinradarManager *manager,
                                     uint32_t patch_id);
void binradar_cache_disable(BinradarManager *manager, const char *reason);
bool binradar_cache_publish_selector(BinradarManager *manager,
                                     uint32_t patch_id, uint32_t iteration);
void binradar_cache_clear_iteration(BinradarManager *manager);
void binradar_cache_restore_uncovered(BinradarManager *manager,
                                      bool *uncovered, const bool *executed);
void binradar_cache_record_outcome(BinradarManager *manager,
                                   uint32_t patch_id,
                                   const SnapshotExitInfo *outcome);
void binradar_cache_materialize(BinradarManager *manager, uint32_t patch_id,
                                uint32_t representative,
                                const GArray *branches,
                                const SnapshotExitInfo *outcome);
bool binradar_cache_commit(BinradarManager *manager);
/* Publish or drop the feedback pairs staged for the current attempt.  A
 * discarded attempt calls the drop path so its pairs never look committed.
 * Publication returns false after rolling back any files already installed.
 * feedback_write takes a reference to the validated capture and serializes
 * borrowed mutation/branch data before returning. The capture remains readable
 * for inference; reset_child detaches before another child can overwrite it. */
bool binradar_cache_feedback_publish(BinradarManager *manager);
void binradar_cache_feedback_drop(BinradarManager *manager);
void binradar_cache_feedback_release(BinradarManager *manager);
bool binradar_cache_feedback_write(
    BinradarManager *manager, uint32_t iteration, uint32_t patch_id,
    const GArray *branches, const BinradarMutationFeedbackView *mutation);
/* Generation/CASE suppress only diagnostic copies; parsing and vectors stay complete. */
void binradar_cache_drain_patch(BinradarManager *manager, bool log_results);
void binradar_cache_drain_capture(BinradarManager *manager);
void binradar_cache_reset_child(BinradarManager *manager);
bool binradar_cache_load_filter(BinradarManager *manager, const char *path);
bool binradar_cache_load_manifest(BinradarManager *manager, const char *path);
/* Only a complete, independently reproduced text vector is returned. */
BinradarCaptureStatus binradar_cache_selected_vector(
    BinradarManager *manager, uint32_t selected_patch,
    const GArray *observed, GArray **vector_out);
bool binradar_cache_vector(BinradarManager *manager,
                           uint32_t selected_patch,
                           uint32_t evaluated_patch, GArray **vector_out);
bool binradar_cache_vectors_equal(const GArray *left, const GArray *right);
bool binradar_cache_observed_matches(const GArray *observed,
                                     const GArray *other);

uint16_t br_evidence_read_u16(const uint8_t *p);
uint32_t br_evidence_read_u32(const uint8_t *p);
uint32_t br_evidence_frame_crc(uint16_t type, uint16_t flags,
                               const uint8_t *payload, size_t len);
bool br_evidence_write_header(FILE *fp, uint16_t kind);

#define BR_EVIDENCE_HEADER_SIZE 16u
#define BR_EVIDENCE_FRAME_HEADER_SIZE 8u
#define BR_EVIDENCE_MAGIC "BRDATAB1"
/* FILTER and VERIFIER retain v1. BINRADAR v5 keeps v4 source/site layout
 * and authenticates oracle-only termination with FINDING_STOP. */
#define BR_EVIDENCE_VERSION 1u
#define BR_EVIDENCE_VERSION_BINRADAR 6u
#define BR_EVIDENCE_KIND_FILTER 1u
#define BR_EVIDENCE_KIND_BINRADAR 3u
#define BR_EVIDENCE_RECORD_FILTER 1u
#define BR_EVIDENCE_RECORD_BINRADAR_ITERATION 4u
/* CRC-covered proof: every representative completed without a deadline kill. */
#define BR_EVIDENCE_ITERATION_TIMEOUT_EXCLUDED 1u
/* Generation audit refused replay. Keep the pair for diagnostics only. */
#define BR_EVIDENCE_ITERATION_EXTERNAL_UNSUPPORTED 2u
#define BR_EVIDENCE_MAX_FRAME (256u * 1024u * 1024u)
#define BR_EVIDENCE_GROUP_BRANCH_NULL 1u
#define BR_EVIDENCE_GROUP_FAULT_SITE 2u
#define BR_EVIDENCE_GROUP_FINDING_STOP 4u
#define BR_EVIDENCE_GROUP_CALLEE_SITE (1u << 3)
#define BR_EVIDENCE_OUTCOME_NORMAL 1u
#define BR_EVIDENCE_OUTCOME_CRASH 2u

#endif /* BINRADAR_CACHE_H */
