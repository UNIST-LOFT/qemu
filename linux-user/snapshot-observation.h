#ifndef BINRADAR_SNAPSHOT_OBSERVATION_H
#define BINRADAR_SNAPSHOT_OBSERVATION_H

#include "snapshot-mutation.h"
#include "provenance.h"

#define SNAPSHOT_EXIT_DESC_LEN 256

typedef enum SnapshotFaultReferenceSource {
    /* Explicit signal, access and request sources can accompany valid=true. */
    SNAPSHOT_FAULT_REFERENCE_UNAVAILABLE = 0,
    SNAPSHOT_FAULT_REFERENCE_GUEST_SIGNAL = 1,
    SNAPSHOT_FAULT_REFERENCE_PROVENANCE_ACCESS = 2,
    SNAPSHOT_FAULT_REFERENCE_SYSCALL_REQUEST = 3,
} SnapshotFaultReferenceSource;

typedef struct SnapshotExitInfo {
    uint32_t valid;
    uint32_t crashed;
    /* Complete oracle rejection, not observed guest process completion. */
    uint32_t finding_stopped;
    /* Symbolic completeness is independent of the real BINRADAR guest
     * outcome. Non-BINRADAR capacity records instead mark an early cutoff. */
    uint32_t collection_stop_reason;
    int32_t target_signal;
    int32_t host_signal;
    int32_t si_code;
    int32_t exit_code;
    target_ulong guest_pc;
    target_ulong guest_cs_base;
    /* Normalized guest instruction identity used by probe/cache/evidence. */
    target_ulong fault_addr;
    ProvenanceFaultSite fault_site;
    int32_t fault_signal;
    ProvenanceFaultSite fault_callee_site;
    uint32_t fault_reference_valid;
    SnapshotFaultReferenceSource fault_reference_source;
    /* Data addresses are diagnostic, never compared to the oracle PC. */
    target_ulong guest_fault_addr;
    uintptr_t host_fault_addr;
    uint64_t guest_last_translation_block;
    int64_t query_cursor;
    int64_t expr_cursor;
    char description[SNAPSHOT_EXIT_DESC_LEN];
} SnapshotExitInfo;

typedef struct PrimitiveAccess {
    int size;
    uintptr_t addr;
    uintptr_t pc;
    uint64_t access_id;
    uint64_t run_epoch;
    Expr *expr;
    OspreyRuntimeChunkRef cell;
    uint8_t observed_read_bytes[sizeof(target_ulong)];
    uint8_t observed_read_valid;
    uint8_t root_extension;
    int64_t expr_index;
    int64_t query_index;
} PrimitiveAccess;

typedef struct PointerAccess {
    uintptr_t addr;
    uintptr_t target;
    uintptr_t pc;
    uint64_t access_id;
    uint64_t run_epoch;
    Expr *expr;
    OspreyRuntimeChunkRef cell;
    OspreyRuntimeAddressRef target_ref;
    uint8_t observed_read_bytes[sizeof(target_ulong)];
    uint8_t observed_read_valid;
    uint8_t root_extension;
    int64_t expr_index;
    int64_t query_index;
} PointerAccess;

typedef enum SnapshotMutationReadWitnessState {
    SNAPSHOT_MUTATION_READ_WITNESS_UNKNOWN = 0,
    SNAPSHOT_MUTATION_READ_WITNESS_MATCHED_VALUE = 1,
    SNAPSHOT_MUTATION_READ_WITNESS_DIFFERENT_VALUE = 2,
    SNAPSHOT_MUTATION_READ_WITNESS_AMBIGUOUS = 3,
    SNAPSHOT_MUTATION_READ_WITNESS_WRITING = 4,
} SnapshotMutationReadWitnessState;

typedef struct SnapshotMutationReadWitnessObservation {
    uint32_t state;
} SnapshotMutationReadWitnessObservation;

typedef struct SharedTraceData {
    uint64_t run_epoch;
    uint32_t symbolic_advisor_plan_applied;
    uint32_t mutation_plan_applied;
    SnapshotMutationReadWitnessObservation mutation_read_witness;
    uint32_t prim_idx;
    uint32_t ptr_idx;
    /* Successful snapshot_read_access events, including untainted loads;
     * reset before each representative and copied into retained records. */
    uint64_t prim_access_cnt;
    uint64_t ptr_access_cnt;
    uint32_t prim_overflow;
    uint32_t ptr_overflow;
    SnapshotExitInfo exit_info;
    PendingProvenanceFault prov_pending_fault;
    PrimitiveAccess primitives[MAX_PRIMITIVE_ACCESS];
    PointerAccess pointers[MAX_POINTER_ACCESS];
} SharedTraceData;

/* Parent-only immutable copy.  The child-writable mapping is never exposed to
 * mutation planning through this interface. */
typedef struct SnapshotObservationView {
    uint64_t run_epoch;
    uint32_t raw_primitive_count;
    uint32_t raw_pointer_count;
    uint32_t primitive_count;
    uint32_t pointer_count;
    bool counts_valid;
    uint32_t primitive_overflow;
    uint32_t pointer_overflow;
    SnapshotExitInfo exit_info;
    PrimitiveAccess *primitives;
    PointerAccess *pointers;
} SnapshotObservationView;

const char *snapshot_fault_reference_source_name(
    SnapshotFaultReferenceSource source);
SnapshotFaultReferenceSource snapshot_fault_reference_source_for_finding(
    const ProvFindingRecord *finding);
void snapshot_exit_info_set_fault_reference(
    SnapshotExitInfo *info, SnapshotFaultReferenceSource source,
    target_ulong address, const ProvenanceFaultSite *site, int32_t signal,
    const ProvenanceFaultSite *callee);

typedef struct SnapshotFaultIdentity {
    bool valid;
    SnapshotFaultReferenceSource source;
    uint64_t address;
    const ProvenanceFaultSite *site;
    int32_t signal;
    const ProvenanceFaultSite *callee;
} SnapshotFaultIdentity;

bool snapshot_fault_reference_equal(SnapshotFaultIdentity left,
                                    SnapshotFaultIdentity right);
/* Writes "none" or the lowercase SHA-256 identity, including terminator. */
void snapshot_fault_site_image_text(const ProvenanceFaultSite *site,
                                    char text[65]);

SharedTraceData *snapshot_observation_create_shared(void);
void snapshot_observation_destroy_shared(SharedTraceData *shared);
bool snapshot_observation_capture(const SharedTraceData *shared,
                                  SnapshotObservationView *view);
void snapshot_observation_view_clear(SnapshotObservationView *view);

#endif /* BINRADAR_SNAPSHOT_OBSERVATION_H */
