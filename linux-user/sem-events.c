/*
 * Shared semantic-event layer (Stage 2.2).  See sem-events.h.
 *
 * Dispatch rules:
 *  - Every helper_* fan-out gates each consumer on its own active flag
 *    (binradar_memcheck_enabled for provenance, osprey_collect_enabled
 *    for OSPREY).  The translator-side gen_sem_* wrappers additionally
 *    gate on sem_events_active() so nothing is emitted when both
 *    consumers are off.
 *  - F01 policy (aflag == MO_64 && override < 0, main-image insn PC) is
 *    OSPREY consumer policy: helper_sem_set_ea records the mode, and
 *    helper_sem_mem_access's OSPREY branch applies the gate.  Provenance
 *    applies its own aflags/override rule inside helper_sem_check_access
 *    semantics (helper_prov_set_ea/check_access moved here verbatim).
 *  - Overwrite events (sem_mem_overwrite / sem_reg_overwrite /
 *    sem_context_replace) are fail-closed: UNKNOWN-class input performs
 *    conservative invalidation and never records an OSPREY fact.
 */

#include "qemu/osdep.h"

#include "sem-events.h"
#include "provenance.h"
#include "observation-analysis.h"
#include "osprey.h"
#include "snapshot.h"
#include "tcg/symbolic/symbolic-instrumentation.h"

/* Helper entry points (DEF_HELPER in target/i386/helper.h).  This TU
 * cannot include exec/helper-proto.h (target-specific); declare the
 * prototypes manually to satisfy -Werror=missing-prototypes. */
void helper_sem_reg_invalidate(CPUArchState *env, uint32_t reg_idx,
                               target_ulong pc);
void helper_sem_reg_materialize_address(CPUArchState *env, uint32_t dst_idx,
                                        target_ulong value,
                                        target_ulong pc);
void helper_sem_reg_copy(CPUArchState *env, uint32_t dst_idx,
                         uint32_t src_idx, target_ulong src_val,
                         target_ulong dst_val, target_ulong pc);
void helper_sem_reg_lea(CPUArchState *env, uint32_t dst_idx,
                        uint32_t base_idx, target_ulong disp,
                        target_ulong dst_val, target_ulong base_val);
void helper_sem_reg_lea_dyn(CPUArchState *env, uint32_t dst_idx,
                            uint32_t base_idx, target_ulong delta,
                            target_ulong dst_val, target_ulong base_val);
void helper_sem_reg_addsub_imm(CPUArchState *env, uint32_t reg_idx,
                               target_ulong delta, target_ulong pre_val,
                               target_ulong post_val, target_ulong pc);
void helper_sem_reg_addsub_reg(CPUArchState *env, uint32_t dst_idx,
                               uint32_t src_idx, target_ulong pc,
                               target_ulong dst_val, target_ulong src_val);
void helper_sem_reg_addsub_mem(CPUArchState *env, uint32_t dst_idx,
                               target_ulong mem_addr, target_ulong pc,
                               target_ulong dst_val, target_ulong mem_val);
void helper_sem_xmm_op(CPUArchState *env, uint32_t op_packed,
                       uint32_t src_packed, target_ulong addr_or_val,
                       target_ulong pc);
void helper_sem_reg_xchg(CPUArchState *env, uint32_t dst_idx,
                         uint32_t src_idx, target_ulong dst_val,
                         target_ulong src_val, target_ulong pc);
void helper_sem_clobber_caller_saved(CPUArchState *env);
void helper_sem_set_pc(CPUArchState *env, target_ulong pc);
void helper_sem_syscall_pc(CPUArchState *env, target_ulong pc);
void helper_sem_set_ea(CPUArchState *env, uint32_t base_reg,
                       uint32_t index_reg, uint32_t scale,
                       target_ulong disp, uint32_t mode);
void helper_sem_set_ea_vals(CPUArchState *env, target_ulong base_val,
                            target_ulong index_val);
void helper_sem_set_ea_mode(CPUArchState *env, uint32_t mode);
void helper_sem_mem_access(CPUArchState *env, target_ulong addr,
                           target_ulong size, target_ulong pc,
                           uint32_t flags, uint32_t cls);
void helper_sem_mem_overwrite(CPUArchState *env, target_ulong addr,
                              target_ulong size, uint32_t cls);
void helper_sem_mem_unsupported(CPUArchState *env, target_ulong pc,
                                uint32_t reason);
void helper_sem_on_load(CPUArchState *env, uint32_t dst_idx,
                        target_ulong addr, target_ulong size,
                        target_ulong pc, uint32_t cls);
void helper_sem_on_store(CPUArchState *env, uint32_t src_idx,
                         target_ulong addr, target_ulong size,
                         target_ulong src_val, uint32_t cls);
void helper_sem_signal_start(CPUArchState *env);
void helper_sem_call(CPUArchState *env, target_ulong callee_pc,
                     target_ulong entry_sp);
void helper_sem_ret(CPUArchState *env, target_ulong pc, target_ulong sp);
void helper_sem_rsp_update(CPUArchState *env, target_ulong new_sp,
                           target_ulong pc);

/* ------------------------------------------------------------------ */
/* Manifest                                                            */
/* ------------------------------------------------------------------ */

const char *const sem_op_class_name[SEM_OP_CLASS_COUNT] = {
    [SEM_OP_INTEGER]      = "SEM_OP_INTEGER",
    [SEM_OP_SIMD]         = "SEM_OP_SIMD",
    [SEM_OP_X87_HELPER]   = "SEM_OP_X87_HELPER",
    [SEM_OP_ATOMIC_RMW]   = "SEM_OP_ATOMIC_RMW",
    [SEM_OP_PAIRED]       = "SEM_OP_PAIRED",
    [SEM_OP_LIBC_MODEL]   = "SEM_OP_LIBC_MODEL",
    [SEM_OP_SYSCALL]      = "SEM_OP_SYSCALL",
    [SEM_OP_MAPPING]      = "SEM_OP_MAPPING",
    [SEM_OP_SIGNAL]       = "SEM_OP_SIGNAL",
    [SEM_OP_SNAPSHOT]     = "SEM_OP_SNAPSHOT",
    [SEM_OP_MPX]          = "SEM_OP_MPX",
    [SEM_OP_UNKNOWN]      = "SEM_OP_UNKNOWN",
};

const bool sem_op_class_valid[SEM_OP_CLASS_COUNT] = {
    [SEM_OP_INTEGER]    = true,
    [SEM_OP_SIMD]       = true,
    [SEM_OP_X87_HELPER] = true,
    [SEM_OP_ATOMIC_RMW] = true,
    [SEM_OP_PAIRED]     = true,
    [SEM_OP_LIBC_MODEL] = true,
    [SEM_OP_SYSCALL]    = true,
    [SEM_OP_MAPPING]    = true,
    [SEM_OP_SIGNAL]     = true,
    [SEM_OP_SNAPSHOT]   = true,
    [SEM_OP_MPX]        = true,
    [SEM_OP_UNKNOWN]    = false, /* fail-closed: never producer-labeled */
};

static const uint32_t widths_1[] = { 1 };
static const uint32_t widths_1_2_4_8[] = { 1, 2, 4, 8 };
static const uint32_t widths_1_2_4[] = { 1, 2, 4 };
static const uint32_t widths_2_4_8[] = { 2, 4, 8 };
static const uint32_t widths_6_10[] = { 6, 10 };
static const uint32_t widths_4_8[] = { 4, 8 };
static const uint32_t widths_8[] = { 8 };
static const uint32_t widths_16[] = { 16 };
static const uint32_t widths_10[] = { 10 };
static const uint32_t widths_14_28[] = { 14, 28 };
static const uint32_t widths_94_108[] = { 94, 108 };
static const uint32_t widths_8_16[] = { 8, 16 };
static const uint32_t widths_4_8_12_24[] = { 4, 8, 12, 24 };
static const uint32_t widths_4_6_8_10_16_128_256[] = {
    4, 6, 8, 10, 16, 128, 256
};
static const uint32_t widths_4_6_8_10_16_24_64_128_256[] = {
    4, 6, 8, 10, 16, 24, 64, 128, 256
};

#define PRODUCER(_name, _class, _policy, _widths, _supported, _coverage) \
    { (_name), (_class), (_policy), (_widths), G_N_ELEMENTS(_widths), \
      (_supported), (_coverage) }
#define UNSUPPORTED(_name, _coverage) \
    { (_name), SEM_OP_INTEGER, SEM_INTERVAL_UNSUPPORTED, NULL, 0, false, \
      (_coverage) }
#define DYNAMIC_PRODUCER(_name, _class, _coverage) \
    { (_name), (_class), SEM_INTERVAL_DYNAMIC, NULL, 0, true, (_coverage) }

const SemProducerSpec sem_producer_table[] = {
    PRODUCER("integer.modrm", SEM_OP_INTEGER, SEM_INTERVAL_EXACT_WIDTH,
             widths_1_2_4_8, true,
             "gen_ldst_modrm@SEM_INTERVAL_EXACT_WIDTH"),
    PRODUCER("integer.moffs", SEM_OP_INTEGER, SEM_INTERVAL_EXACT_WIDTH,
             widths_1_2_4_8, true,
             "gen_op_ld_v_moffs@SEM_INTERVAL_EXACT_WIDTH,gen_op_st_v_moffs@SEM_INTERVAL_EXACT_WIDTH"),
    PRODUCER("integer.string", SEM_OP_INTEGER, SEM_INTERVAL_EXACT_WIDTH,
             widths_1_2_4_8, true,
             "gen_movs@SEM_INTERVAL_EXACT_WIDTH,gen_stos@SEM_INTERVAL_EXACT_WIDTH,gen_lods@SEM_INTERVAL_EXACT_WIDTH,gen_scas@SEM_INTERVAL_EXACT_WIDTH,gen_cmps@SEM_INTERVAL_EXACT_WIDTH"),
    PRODUCER("integer.ins-outs", SEM_OP_INTEGER, SEM_INTERVAL_EXACT_WIDTH,
             widths_1_2_4, true,
             "gen_ins@SEM_INTERVAL_EXACT_WIDTH,gen_outs@SEM_INTERVAL_EXACT_WIDTH"),
    PRODUCER("integer.stack", SEM_OP_INTEGER, SEM_INTERVAL_EXACT_WIDTH,
             widths_2_4_8, true,
             "gen_push_v@SEM_INTERVAL_EXACT_WIDTH,gen_pop_T0@SEM_INTERVAL_EXACT_WIDTH,gen_leave@SEM_INTERVAL_EXACT_WIDTH"),
    PRODUCER("integer.enter", SEM_OP_INTEGER, SEM_INTERVAL_MULTIPART,
             widths_2_4_8, true, "gen_enter@SEM_INTERVAL_MULTIPART"),
    PRODUCER("integer.descriptor", SEM_OP_INTEGER, SEM_INTERVAL_MULTIPART,
             widths_6_10, true,
             "gen_sem_descriptor_access_f01@SEM_INTERVAL_MULTIPART"),
    PRODUCER("atomic.lock-rmw", SEM_OP_ATOMIC_RMW, SEM_INTERVAL_EXACT_WIDTH,
             widths_1_2_4_8, true, "gen_op@SEM_INTERVAL_EXACT_WIDTH"),
    PRODUCER("atomic.xchg", SEM_OP_ATOMIC_RMW, SEM_INTERVAL_EXACT_WIDTH,
             widths_1_2_4_8, true,
             "gen_sem_mem_xchg_f01@SEM_INTERVAL_EXACT_WIDTH"),
    PRODUCER("paired.cmpxchg8b", SEM_OP_PAIRED, SEM_INTERVAL_PAIRED,
             widths_8, true,
             "gen_helper_cmpxchg8b@SEM_INTERVAL_PAIRED,gen_helper_cmpxchg8b_unlocked@SEM_INTERVAL_PAIRED"),
    PRODUCER("paired.cmpxchg16b", SEM_OP_PAIRED, SEM_INTERVAL_PAIRED,
             widths_16, true,
             "gen_helper_cmpxchg16b@SEM_INTERVAL_PAIRED,gen_helper_cmpxchg16b_unlocked@SEM_INTERVAL_PAIRED"),
    PRODUCER("simd.scalar", SEM_OP_SIMD, SEM_INTERVAL_EXACT_WIDTH,
             widths_2_4_8, true,
             "gen_ldst_modrm_simd@SEM_INTERVAL_EXACT_WIDTH,gen_ldq_env_A0@SEM_INTERVAL_EXACT_WIDTH,gen_stq_env_A0@SEM_INTERVAL_EXACT_WIDTH"),
    PRODUCER("simd.vector", SEM_OP_SIMD, SEM_INTERVAL_PAIRED,
             widths_16, true,
             "gen_ldo_env_A0@SEM_INTERVAL_PAIRED,gen_sto_env_A0@SEM_INTERVAL_PAIRED"),
    PRODUCER("simd.special", SEM_OP_SIMD, SEM_INTERVAL_EXACT_WIDTH,
             widths_1_2_4_8, true,
             "gen_sem_qemu_ld_tl@SEM_INTERVAL_EXACT_WIDTH,gen_sem_qemu_ld_i32@SEM_INTERVAL_EXACT_WIDTH,gen_sem_qemu_ld_i64@SEM_INTERVAL_EXACT_WIDTH,gen_sem_qemu_st_tl@SEM_INTERVAL_EXACT_WIDTH,gen_sem_qemu_st_i32@SEM_INTERVAL_EXACT_WIDTH,gen_sem_qemu_st_i64@SEM_INTERVAL_EXACT_WIDTH"),
    PRODUCER("x87.scalar", SEM_OP_X87_HELPER, SEM_INTERVAL_EXACT_WIDTH,
             widths_2_4_8, true,
             "gen_helper_fldl_ST0@SEM_INTERVAL_EXACT_WIDTH,gen_helper_fstl_ST0@SEM_INTERVAL_EXACT_WIDTH"),
    PRODUCER("x87.raw", SEM_OP_X87_HELPER, SEM_INTERVAL_RAW,
             widths_10, true,
             "gen_helper_fldt_ST0@SEM_INTERVAL_RAW,gen_helper_fstt_ST0@SEM_INTERVAL_RAW,gen_helper_fbld_ST0@SEM_INTERVAL_RAW,gen_helper_fbst_ST0@SEM_INTERVAL_RAW"),
    PRODUCER("x87.environment", SEM_OP_X87_HELPER, SEM_INTERVAL_RAW,
             widths_14_28, true,
             "gen_helper_fstenv@SEM_INTERVAL_RAW,gen_helper_fldenv@SEM_INTERVAL_RAW"),
    PRODUCER("x87.saved-state", SEM_OP_X87_HELPER, SEM_INTERVAL_RAW,
             widths_94_108, true,
             "gen_helper_fsave@SEM_INTERVAL_RAW,gen_helper_frstor@SEM_INTERVAL_RAW"),
    UNSUPPORTED("x87.legacy-width-x86_64",
                 "target=x86_64:14/94-byte forms require an i386 user target"),
    UNSUPPORTED("bound.legacy-x86_64",
                 "target=x86_64:BOUND requires an i386 user target"),
    PRODUCER("mpx.bndmov", SEM_OP_MPX, SEM_INTERVAL_PAIRED,
             widths_8_16, true,
             "gen_sem_mpx_bndmov_access@SEM_INTERVAL_PAIRED"),
    PRODUCER("mpx.bndx-helper", SEM_OP_MPX, SEM_INTERVAL_MULTIPART,
             widths_4_8_12_24, true,
             "gen_helper_bndldx32@SEM_INTERVAL_MULTIPART,gen_helper_bndldx64@SEM_INTERVAL_MULTIPART,gen_helper_bndstx32@SEM_INTERVAL_MULTIPART,gen_helper_bndstx64@SEM_INTERVAL_MULTIPART"),
    PRODUCER("xsave.fxsave", SEM_OP_PAIRED, SEM_INTERVAL_SPARSE,
             widths_4_6_8_10_16_128_256, true,
             "gen_helper_fxsave@SEM_INTERVAL_SPARSE,gen_helper_fxrstor@SEM_INTERVAL_SPARSE"),
    PRODUCER("xsave.xsave", SEM_OP_PAIRED, SEM_INTERVAL_SPARSE,
             widths_4_6_8_10_16_24_64_128_256, true,
             "gen_helper_xsave@SEM_INTERVAL_SPARSE,gen_helper_xsaveopt@SEM_INTERVAL_SPARSE,gen_helper_xrstor@SEM_INTERVAL_SPARSE"),
    DYNAMIC_PRODUCER("model.output", SEM_OP_LIBC_MODEL,
                     "file=symbolic.c,sem_mem_copy,sem_mem_overwrite"),
    DYNAMIC_PRODUCER("syscall.output", SEM_OP_SYSCALL,
                     "file=syscall.c,file=snapshot.c,sem_mem_overwrite"),
    DYNAMIC_PRODUCER("mapping.output", SEM_OP_MAPPING,
                     "file=snapshot.c,sem_mem_overwrite"),
    DYNAMIC_PRODUCER("signal.frame", SEM_OP_SIGNAL,
                     "file=signal.c,sem_mem_overwrite,sem_context_replace"),
    DYNAMIC_PRODUCER("snapshot.write", SEM_OP_SNAPSHOT,
                     "file=snapshot.c,sem_mem_overwrite"),
    PRODUCER("simd.maskmov", SEM_OP_SIMD, SEM_INTERVAL_SPARSE,
             widths_1, true,
             "gen_helper_maskmov_mmx@SEM_INTERVAL_SPARSE,gen_helper_maskmov_xmm@SEM_INTERVAL_SPARSE"),
    UNSUPPORTED("control.far", "gen_helper_lcall_real,gen_helper_lcall_protected,gen_helper_ljmp_protected,gen_helper_lret_protected:protected far-control/task-state helpers are unsupported in user F01"),
    UNSUPPORTED("control.iret", "gen_helper_iret_real,gen_helper_iret_protected:IRET helper has dynamic privilege/task-state accesses"),
    UNSUPPORTED("control.seg-load", "gen_helper_load_seg:descriptor-table segment loads are dynamic"),
    UNSUPPORTED("control.lldt", "gen_helper_lldt:descriptor-table LDT loads are dynamic"),
    UNSUPPORTED("control.ltr", "gen_helper_ltr:descriptor-table TR loads/stores are dynamic"),
    UNSUPPORTED("control.seg-query", "gen_helper_lar,gen_helper_lsl,gen_helper_verr,gen_helper_verw:descriptor-table queries are dynamic"),
    UNSUPPORTED("control.io-bitmap", "gen_helper_check_iob,gen_helper_check_iow,gen_helper_check_iol:I/O bitmap accesses are dynamic"),
    UNSUPPORTED("control.seg-helper",
                 "file=seg_helper.c:all cpu_ld*/cpu_st* accesses are privilege/task-state dependent"),
    PRODUCER("bound.legacy", SEM_OP_INTEGER, SEM_INTERVAL_EXACT_WIDTH,
             widths_4_8, true,
             "gen_helper_boundw@SEM_INTERVAL_EXACT_WIDTH,gen_helper_boundl@SEM_INTERVAL_EXACT_WIDTH"),
    { NULL, 0, 0, NULL, 0, false, NULL },
};

#undef UNSUPPORTED
#undef DYNAMIC_PRODUCER
#undef PRODUCER

static bool sem_op_class_is_valid(SemOpClass cls);

/* Keep helper-side interval metadata fail-closed.  Translator wrappers carry
 * the producer family and policy in packed event flags, and helper publishers
 * receive the same family explicitly.  Runtime validation selects one
 * manifest row, so a class-wide width union cannot authorize another family;
 * the source inventory independently binds each annotated coverage token to
 * that same row. */
static const SemProducerSpec *sem_producer_for_id(SemProducerId producer)
{
    if ((unsigned int)producer >= SEM_PRODUCER_COUNT) {
        return NULL;
    }
    if (sem_producer_table[(unsigned int)producer].producer == NULL) {
        return NULL;
    }
    return &sem_producer_table[(unsigned int)producer];
}

static bool sem_interval_policy_declared(SemProducerId producer,
                                          SemOpClass cls,
                                          SemIntervalPolicy policy,
                                          target_ulong size)
{
    const SemProducerSpec *spec = sem_producer_for_id(producer);

    if (spec == NULL || !spec->supported ||
        !sem_op_class_is_valid(cls) || size == 0 ||
        spec->op_class != cls || spec->interval_policy != policy) {
        return false;
    }
    if (policy == SEM_INTERVAL_DYNAMIC) {
        return true;
    }
    for (uint32_t i = 0; i < spec->interval_width_count; i++) {
        if (spec->interval_widths[i] == size) {
            return true;
        }
    }
    return false;
}

const SemHelperClass sem_helper_class_table[] = {
    { "sem_reg_invalidate",  SEM_OP_INTEGER },
    { "sem_reg_materialize_address", SEM_OP_INTEGER },
    { "sem_reg_copy",        SEM_OP_INTEGER },
    { "sem_reg_lea",         SEM_OP_INTEGER },
    { "sem_reg_lea_dyn",     SEM_OP_INTEGER },
    { "sem_reg_addsub_imm",  SEM_OP_INTEGER },
    { "sem_reg_addsub_reg",  SEM_OP_INTEGER },
    { "sem_reg_addsub_mem",  SEM_OP_INTEGER },
    { "sem_xmm_op",          SEM_OP_SIMD },
    { "sem_reg_xchg",        SEM_OP_INTEGER },
    { "sem_clobber_caller_saved", SEM_OP_INTEGER },
    { "sem_set_pc",          SEM_OP_INTEGER },
    { "sem_syscall_pc",      SEM_OP_INTEGER },
    { "sem_set_ea",          SEM_OP_INTEGER },
    { "sem_set_ea_vals",     SEM_OP_INTEGER },
    { "sem_set_ea_mode",     SEM_OP_INTEGER },
    { "sem_mem_access",         SEM_OP_INTEGER },
    { "sem_mem_overwrite",      SEM_OP_INTEGER },
    { "sem_mem_unsupported",    SEM_OP_INTEGER },
    { "sem_on_load",         SEM_OP_INTEGER },
    { "sem_on_store",        SEM_OP_INTEGER },
    { "sem_call",            SEM_OP_INTEGER },
    { "sem_ret",             SEM_OP_INTEGER },
    { "sem_rsp_update",      SEM_OP_INTEGER },
    { NULL, 0 },
};

const char *const sem_emittable_helpers[] = {
    "sem_reg_invalidate",
    "sem_reg_materialize_address",
    "sem_reg_copy",
    "sem_reg_lea",
    "sem_reg_lea_dyn",
    "sem_reg_addsub_imm",
    "sem_reg_addsub_reg",
    "sem_reg_addsub_mem",
    "sem_xmm_op",
    "sem_reg_xchg",
    "sem_clobber_caller_saved",
    "sem_set_pc",
    "sem_syscall_pc",
    "sem_set_ea",
    "sem_set_ea_vals",
    "sem_set_ea_mode",
    "sem_mem_access",
    "sem_mem_overwrite",
    "sem_mem_unsupported",
    "sem_on_load",
    "sem_on_store",
    "sem_call",
    "sem_ret",
    "sem_rsp_update",
    NULL,
};

bool sem_allocator_body;
static target_ulong *allocator_stack_low;

void sem_allocator_scope(CPUArchState *env, target_ulong *stack_low)
{
    bool active = stack_low != NULL;
    allocator_stack_low = stack_low;
    if (active == sem_allocator_body) return;
    sem_allocator_body = active;
    if (binradar_memcheck_enabled) {
        provenance_get_reg_shadow(env)->ea_meta.valid = false;
    }
    if (osprey_collect_enabled) {
        osprey_helper_intervals_reset(env);
        osprey_sem_transfer_clear(env);
        osprey_sem_ea_clear(env, true);
    }
}

bool sem_events_active(void) {
    return binradar_memcheck_enabled != 0 || osprey_collect_enabled != 0;
}

static bool sem_op_class_is_valid(SemOpClass cls) {
    return (unsigned int)cls < SEM_OP_CLASS_COUNT &&
           sem_op_class_valid[(unsigned int)cls];
}

/* Store attempts and successful architectural effects have deliberately
 * different consumer boundaries.  Provenance invalidates before a helper
 * store; OSPREY commits only after the complete guest operation succeeds. */
static void sem_memory_attempt_invalidate(target_ulong addr,
                                          target_ulong size)
{
    if (binradar_memcheck_enabled) provenance_on_modify_mem(addr, size);
}

static void sem_memory_success_commit(CPUArchState *env, target_ulong addr,
                                      target_ulong size)
{
    if (osprey_collect_enabled && env != NULL) {
        osprey_on_mem_overwrite(env, addr, size);
    }
}

/* ------------------------------------------------------------------ */
/* Overwrite events (C API)                                           */
/* ------------------------------------------------------------------ */

void sem_mem_overwrite(CPUArchState *env, target_ulong addr,
                       target_ulong size, SemOpClass cls) {
    if (!sem_events_active()) {
        return;
    }
    bool valid_class = sem_op_class_is_valid(cls);
    observation_analysis_overwrite(env, addr, size, cls);
    /* Invalid classes still invalidate active consumer state, but can
     * never authorize an OSPREY fact or a more precise transfer. */
    sem_memory_attempt_invalidate(addr, size);
    /* OSPREY consumer (Stage 2.4): exact sparse overlap invalidation
     * of the address shadow whenever OSPREY collection is enabled,
     * regardless of class validity.  No fact or replacement is allowed
     * for an invalid class. */
    sem_memory_success_commit(env, addr, size);
    (void)valid_class;
}

void sem_mem_allocator_reset(CPUArchState *env, target_ulong addr,
                             target_ulong size) {
    if (!sem_events_active()) return;
    sem_memory_attempt_invalidate(addr, size);
    sem_memory_success_commit(env, addr, size);
}

void sem_mem_helper_write_attempt(CPUArchState *env, target_ulong addr,
                                  target_ulong size, SemOpClass cls) {
    if (sem_allocator_body) return;
    if (!sem_events_active()) {
        return;
    }
    /* Helper bodies call this immediately before a constituent host
     * store.  Preserve provenance's accepted partial-commit behavior,
     * but do not touch OSPREY until the helper publishes its complete
     * post-success interval set. */
    sem_memory_attempt_invalidate(addr, size);
    (void)env;
    (void)cls;
}

/* Combined modeled byte-copy event (memcpy/memmove/strcpy family).
 * Consumer order is fixed: provenance keeps its conservative
 * destination invalidation; OSPREY snapshots eligible source tags
 * before destination invalidation, records exact modeled F03, then
 * relocates sound ADDRESS tags and publishes F04 for relocated
 * pointer cells.  Invalid class or invalid/wrapping intervals still
 * invalidate the destination conservatively but publish nothing. */
void sem_mem_copy(CPUArchState *env, target_ulong src, target_ulong dst,
                  target_ulong size, SemOpClass cls) {
    if (!sem_events_active()) {
        return;
    }
    bool valid_class = sem_op_class_is_valid(cls);
    if (valid_class) observation_analysis_copy(env, src, dst, size);
    else observation_analysis_unknown("unknown-copy-semantics", NULL, 0,
                                      0, 0, true, true, true);
    if (binradar_memcheck_enabled) {
        if (valid_class) {
            provenance_mem_copy(src, dst, size);
        } else {
            provenance_mem_invalidate(dst, size);
        }
    }
    if (osprey_collect_enabled && env != NULL) {
        if (valid_class) {
            osprey_on_mem_copy(env, src, dst, size);
        } else {
            /* The class cannot authorize F03/F04 or ADDRESS
             * relocation.  The successful write still invalidates the
             * exact destination interval conservatively. */
            osprey_on_mem_overwrite(env, dst, size);
        }
    }
}

struct SemCopySnapshot {
    ProvenanceCopySnapshot *provenance;
    OspreyCopySnapshot *osprey;
};

SemCopySnapshot *sem_copy_snapshot(CPUArchState *env, target_ulong src,
                                   target_ulong size)
{
    ProvenanceCopySnapshot *provenance = binradar_memcheck_enabled ?
        provenance_copy_snapshot(src, size) : NULL;
    OspreyCopySnapshot *osprey = osprey_collect_enabled ?
        osprey_copy_snapshot(env, src, size) : NULL;
    if (provenance == NULL && osprey == NULL) return NULL;
    SemCopySnapshot *copy = g_new(SemCopySnapshot, 1);
    copy->provenance = provenance;
    copy->osprey = osprey;
    return copy;
}

void sem_copy_restore(CPUArchState *env, SemCopySnapshot *copy, target_ulong dst)
{
    if (copy == NULL) return;
    provenance_copy_restore(copy->provenance, dst);
    if (copy->osprey != NULL) osprey_copy_restore(env, copy->osprey, dst);
}

void sem_copy_restore_in_place(CPUArchState *env, SemCopySnapshot *copy,
                               target_ulong dst)
{
    if (copy == NULL) return;
    /* In-place realloc leaves unchanged prefix bytes and pointer shadow in
     * place (and every provenance load checks concrete_value == actual_val);
     * only OSPREY needs F03/F04 relocation against the new container identity. */
    if (copy->osprey != NULL) osprey_copy_restore(env, copy->osprey, dst);
}

void sem_copy_discard(SemCopySnapshot *copy)
{
    if (copy == NULL) return;
    provenance_copy_discard(copy->provenance);
    osprey_copy_discard(copy->osprey);
    g_free(copy);
}

void sem_reg_overwrite(CPUArchState *env, int reg_idx, SemOpClass cls) {
    bool valid_class = sem_op_class_is_valid(cls);
    if (env == NULL || reg_idx < 0 || reg_idx >= CPU_NB_REGS) {
        return;
    }
    if (binradar_memcheck_enabled) {
        provenance_on_modify_reg(env, reg_idx);
    }
    if (osprey_collect_enabled) {
        osprey_on_reg_invalidate(env, (uint32_t)reg_idx);
    }
    (void)valid_class;
}

void sem_mark_unsupported_execution(void) {
    /* Unsupported semantic classification is not an actual guest-memory
     * write. Successful helper stores publish their concrete spans. */
    observation_analysis_unknown("unsupported-semantic-producer", NULL, 0,
                                 0, 0, true, false, false);
    if (osprey_collect_enabled) {
        osprey_mark_unsupported_execution();
    }
}

void sem_context_replace(CPUArchState *env) {
    observation_analysis_unsupported("unsupported-signal-context-replacement");
    if (env == NULL) {
        return;
    }
    if (binradar_memcheck_enabled) {
        provenance_invalidate_all_regs(env);
    }
    if (osprey_collect_enabled) {
        osprey_helper_intervals_reset(env);
        /* A fault can leave pre-access EA metadata unconsumed.  A signal
         * or restored context is a hard boundary; no later access may
         * reuse that record. */
        osprey_sem_transfer_clear(env);
        osprey_sem_ea_clear(env, true);
        for (int i = 0; i < CPU_NB_REGS; i++) {
            osprey_on_reg_invalidate(env, (uint32_t)i);
        }
    }
}

void sem_clobber_caller_saved(CPUArchState *env) {
    observation_analysis_clobber();
    static const int caller_saved[] = {
        R_EAX, R_ECX, R_EDX, R_ESI, R_EDI,
#ifdef TARGET_X86_64
        R_R8, R_R9, R_R10, R_R11,
#endif
    };
    if (env == NULL) {
        return;
    }
    if (binradar_memcheck_enabled) {
        provenance_clobber_caller_saved(env);
    }
    if (osprey_collect_enabled) {
        for (size_t i = 0; i < G_N_ELEMENTS(caller_saved); i++) {
            osprey_on_reg_invalidate(env, (uint32_t)caller_saved[i]);
        }
    }
}

/* ------------------------------------------------------------------ */
/* TCG helpers — provenance consumer                                  */
/* ------------------------------------------------------------------ */

static void sem_prov_invalidate_reg(CPUArchState *env, uint32_t reg_idx,
                                    target_ulong pc) {
    provenance_invalidate_reg(env, reg_idx, pc);
}

static void sem_prov_reg_copy(CPUArchState *env, uint32_t dst_idx,
                              uint32_t src_idx, target_ulong src_val,
                              target_ulong dst_val, target_ulong pc) {
    provenance_propagate_mov(env, dst_idx, src_idx, pc, src_val, dst_val);
}

static void sem_prov_reg_lea(CPUArchState *env, uint32_t dst_idx,
                             uint32_t base_idx, int64_t disp,
                             target_ulong dst_val, target_ulong base_val) {
    PtrRegShadow *shadow = provenance_get_reg_shadow(env);
    target_ulong pc = shadow->cur_pc;
    provenance_lea_imm(env, dst_idx, base_idx, disp, pc, dst_val, base_val);
}

static void sem_prov_reg_addsub_imm(CPUArchState *env, uint32_t reg_idx,
                                    int64_t delta, target_ulong pre_val,
                                    target_ulong post_val,
                                    target_ulong pc) {
    provenance_addsub_imm(env, reg_idx, delta, pc, pre_val, post_val);
}

static void sem_prov_reg_addsub_reg(CPUArchState *env, uint32_t dst_idx,
                                    uint32_t src_idx, target_ulong pc,
                                    target_ulong dst_val,
                                    target_ulong src_val) {
    int is_sub = (dst_idx >> 16) & 1;
    provenance_addsub_reg(env, dst_idx & 0xffff, src_idx, is_sub, pc,
                          dst_val, src_val);
}

static void sem_prov_reg_addsub_mem(CPUArchState *env, uint32_t dst_idx,
                                    target_ulong mem_addr, target_ulong pc,
                                    target_ulong dst_val,
                                    target_ulong mem_val) {
    int is_sub = (dst_idx >> 16) & 1;
    provenance_addsub_mem(env, dst_idx & 0xffff, mem_addr, is_sub, pc,
                          dst_val, mem_val);
}

static void sem_prov_reg_xchg(CPUArchState *env, uint32_t dst_idx,
                              uint32_t src_idx) {
    PtrRegShadow *shadow = provenance_get_reg_shadow(env);
    if (dst_idx >= CPU_NB_REGS || src_idx >= CPU_NB_REGS) return;
    PtrTag tmp = shadow->gpr[dst_idx];
    shadow->gpr[dst_idx] = shadow->gpr[src_idx];
    shadow->gpr[src_idx] = tmp;
    target_ulong tmp_pc = shadow->last_writer_pc[dst_idx];
    shadow->last_writer_pc[dst_idx] = shadow->last_writer_pc[src_idx];
    shadow->last_writer_pc[src_idx] = tmp_pc;
}

static void sem_prov_on_load(CPUArchState *env, uint32_t dst_idx,
                             target_ulong addr, target_ulong size,
                             target_ulong pc) {
    if (size == sizeof(target_ulong)) {
        PtrTag mem_tag = provenance_mem_load_tag(addr);
        if (mem_tag.valid) {
            target_ulong actual_val = 0;
            void *h = g2h(addr);
            memcpy(&actual_val, h, sizeof(target_ulong));
            if (mem_tag.concrete_value == actual_val) {
                mem_tag.producer_pc = pc;
                mem_tag.producer_kind = PROV_PRODUCER_LOAD;
                provenance_set_reg_tag(env, dst_idx, mem_tag);
                return;
            }
            /* Value mismatch: the slot's bytes no longer match the saved
             * tag.  Remove the stale entry so a later coincidental byte
             * match cannot resurrect it (§5). */
            if (provenance_debug) {
                log_msg("[prov] [consistency] mem value mismatch [tag %lx] [mem %lx] [addr %lx] [pc %lx]\n",
                        mem_tag.concrete_value, actual_val, addr, pc);
            }
            provenance_mem_invalidate(addr, sizeof(target_ulong));
        }
    }
    provenance_invalidate_reg(env, dst_idx, pc);
}

static void sem_prov_on_store(CPUArchState *env, uint32_t src_idx,
                              target_ulong addr, target_ulong size) {
    if (size == sizeof(target_ulong) &&
        (addr & (sizeof(target_ulong) - 1)) == 0) {
        PtrTag tag = provenance_get_reg_tag(env, src_idx);
        if (tag.valid) {
            target_ulong stored_val = env->regs[src_idx];
            if (tag.concrete_value == stored_val) {
                provenance_mem_store_tag(addr, tag);
                return;
            }
        }
        provenance_mem_invalidate(addr, size);
    } else {
        provenance_mem_invalidate(addr, size);
    }
}

/* Pre-access EA snapshots, consumed only after a successful guest access. */
static void sem_prov_set_ea(CPUArchState *env, uint32_t base_reg,
                            uint32_t index_reg, uint32_t scale,
                            target_ulong disp, uint32_t mode) {
    PtrRegShadow *shadow = provenance_get_reg_shadow(env);
    shadow->ea_meta.base_reg = (int32_t)base_reg;
    shadow->ea_meta.index_reg = (int32_t)index_reg;
    shadow->ea_meta.scale = (int32_t)scale;
    shadow->ea_meta.disp = (target_long)disp;
    shadow->ea_meta.aflags = mode & 0xff;
    shadow->ea_meta.override = (int32_t)((mode >> 8) & 0x7fffffff) - 1;
    /* Snapshot the pre-access concrete values and tags.  The check runs
     * AFTER the guest load/store; a load whose destination overwrites its
     * own EA base/index register must not make the check observe the
     * loaded value/tag instead of the address-producing state (§6).
     * For an absent register only tag validity is meaningful; do not clear
     * the unused tag payload on every access. */
    if (base_reg < CPU_NB_REGS) {
        shadow->ea_meta.base_val = env->regs[base_reg];
        shadow->ea_meta.base_tag = shadow->gpr[base_reg];
    } else {
        shadow->ea_meta.base_val = 0;
        shadow->ea_meta.base_tag.valid = false;
    }
    if (index_reg < CPU_NB_REGS) {
        shadow->ea_meta.index_val = env->regs[index_reg];
        shadow->ea_meta.index_tag = shadow->gpr[index_reg];
    } else {
        shadow->ea_meta.index_val = 0;
        shadow->ea_meta.index_tag.valid = false;
    }
    shadow->ea_meta.valid = true;
}

static void sem_prov_check_access(CPUArchState *env, target_ulong addr,
                                  target_ulong size, target_ulong pc,
                                  bool raw_first) {
    if (!binradar_memcheck_enabled) return;
    PtrRegShadow *shadow = provenance_get_reg_shadow(env);
    struct ProvEAMeta *ea = &shadow->ea_meta;
    bool have_ea = ea->valid;
    /* Consume before scope rejection or any checker call. The synchronous
     * check borrows this private pre-access snapshot, not the current GPRs;
     * even a self-overwriting load keeps its address-producing state. */
    ea->valid = false;
    if (!provenance_memcheck_pc_eligible(pc)) return;
    if (raw_first) {
        /* Fused only when the TCG pass proved no observable work between
         * the successful raw access and this event. Preserve UNKNOWN-first
         * publication and its original cursors, even if a tag is in bounds. */
        provenance_check_access(env, addr, size, pc, NULL, -1, 0);
    }
    if (!have_ea || ea->aflags != MO_64 || ea->override >= 0) {
        if (!raw_first) {
            provenance_check_access(env, addr, size, pc, NULL, -1, 0);
        }
        return;
    }

    PtrTag *tag = NULL;
    int ea_src_reg = -1;
    target_ulong ea_src_val = 0;
    int64_t offset;
    if (ea->base_reg >= 0 && ea->base_reg < CPU_NB_REGS &&
        ea->base_tag.valid) {
        if (ea->index_reg >= 0 && ea->index_tag.valid) {
            /* Two tagged inputs have no sound merge rule (§6). */
            if (!raw_first) {
                provenance_check_access(env, addr, size, pc, NULL, -1, 0);
            }
            return;
        }
        ea_src_reg = ea->base_reg;
        ea_src_val = ea->base_val;
        if (ea->index_reg < 0) {
            /* Expected x86 addresses wrap; tracked offsets must not. */
            target_ulong expect = ea->base_val + (target_ulong)ea->disp;
            if (expect == addr &&
                !__builtin_add_overflow(ea->base_tag.concrete_offset,
                                        (int64_t)ea->disp, &offset)) {
                tag = &ea->base_tag;
            }
        } else {
            /* An untagged runtime index propagates only after exact EA
             * reconstruction, never from numeric proximity (§6). */
            target_ulong expect = ea->base_val +
                (ea->index_val << ea->scale) + (target_ulong)ea->disp;
            int64_t delta;
            if (expect == addr &&
                !__builtin_sub_overflow((int64_t)addr,
                                        (int64_t)ea->base_val, &delta) &&
                !__builtin_add_overflow(ea->base_tag.concrete_offset,
                                        delta, &offset)) {
                tag = &ea->base_tag;
            }
        }
    } else if (ea->index_reg >= 0 && ea->index_reg < CPU_NB_REGS &&
               ea->index_tag.valid && ea->scale == 0) {
        /* An index-only identity requires scale one and exact reconstruction.
         * A nonzero untagged base therefore cannot silently disappear. */
        ea_src_reg = ea->index_reg;
        ea_src_val = ea->index_val;
        target_ulong expect = ea->index_val + (target_ulong)ea->disp;
        if (expect == addr &&
            !__builtin_add_overflow(ea->index_tag.concrete_offset,
                                    (int64_t)ea->disp, &offset)) {
            tag = &ea->index_tag;
        }
    }
    if (tag != NULL) {
        /* Only the consumed EA snapshot is folded, never its source GPR. */
        tag->concrete_offset = offset;
    }
    /* NULL is UNKNOWN, including unsupported forms or failed arithmetic.
     * A fused event already performed that check; only tag-specific work
     * remains. This is synchronous sharing, never a cached access verdict. */
    if (raw_first) {
        if (tag != NULL) {
            provenance_check_tagged_access(env, addr, size, pc, tag,
                                           ea_src_reg, ea_src_val);
        }
    } else {
        provenance_check_access(env, addr, size, pc, tag,
                                ea_src_reg, ea_src_val);
    }
}

/* ------------------------------------------------------------------ */
/* TCG helpers — OSPREY consumer                                      */
/* ------------------------------------------------------------------ */

/* F01 gate: facts are recorded only for accesses whose instruction runs
 * in a 64-bit address mode without segment override.  The mode is part
 * of the EA event payload; when set_ea was not emitted (no EA
 * decomposition, e.g. push/pop), the access event still carries the
 * current instruction's mode so F01 recording can be gated. */
static inline bool osprey_mode_ok(uint32_t mode) {
    uint32_t aflags = mode & 0xff;
    int32_t override = (int32_t)((mode >> 8) & 0x7fffffff) - 1;
    return aflags == MO_64 && override < 0;
}

void helper_sem_set_ea(CPUArchState *env, uint32_t base_reg,
                       uint32_t index_reg, uint32_t scale,
                       target_ulong disp, uint32_t mode) {
    if (sem_allocator_body) return;
    if (binradar_memcheck_enabled) {
        /* Reads env->regs for the snapshots exactly like the old
         * helper_prov_set_ea (behavior preserved verbatim). */
        sem_prov_set_ea(env, base_reg, index_reg, scale, disp, mode);
    }
    if (osprey_collect_enabled) {
        /* Register numbers stay explicit: signed -1/-2 sentinels are
         * preserved by the OSPREY owner rather than packed into bytes.
         * Concrete values and origin snapshots arrive in the next helper. */
        osprey_sem_ea_begin(env, base_reg, index_reg, scale, disp, mode,
                            osprey_mode_ok(mode));
    }
}

void helper_sem_set_ea_mode(CPUArchState *env, uint32_t mode) {
    if (sem_allocator_body) return;
    if (!osprey_collect_enabled) {
        return;
    }
    osprey_sem_ea_set_mode(env, mode, osprey_mode_ok(mode));
}

void helper_sem_set_ea_vals(CPUArchState *env, target_ulong base_val,
                            target_ulong index_val) {
    if (sem_allocator_body) return;
    if (!osprey_collect_enabled) {
        return;
    }
    /* OSPREY snapshots base/index origins now because the access may kill
     * either architectural register before the success event consumes EA. */
    osprey_sem_ea_set_values(env, base_val, index_val);
}

void sem_mem_access(CPUArchState *env, target_ulong addr,
                    target_ulong size, target_ulong pc, uint32_t flags,
                    SemOpClass cls, SemIntervalPolicy policy,
                    SemProducerId producer) {
    if (sem_allocator_body) {
        /* Allocator opacity suppresses the semantic consumer, not the raw
         * coverage owned by this fused event. Keep its independent gate. */
        if ((flags & SEM_MEM_F_RAW_FIRST) && binradar_memcheck_enabled &&
            provenance_memcheck_pc_eligible(pc)) {
            provenance_check_access(env, addr, size, pc, NULL, -1, 0);
        }
        return;
    }
    /* The provenance access check runs only at sites that emitted it
     * historically (check bit set): those are exactly the EA-decomposed
     * sites.  F01-only sites (SIMD/x87/atomic/paired) must not add new
     * provenance findings.  The check is independently gated: it runs
     * even when OSPREY is disabled. */
    if ((flags & SEM_MEM_F_PROVENANCE_CHECK) &&
        binradar_memcheck_enabled) {
        sem_prov_check_access(env, addr, size, pc,
                              (flags & SEM_MEM_F_RAW_FIRST) != 0);
    }
    if (!osprey_collect_enabled) {
        return;
    }
    bool valid_class = sem_op_class_is_valid(cls);
    bool valid_policy = sem_interval_policy_declared(producer, cls, policy,
                                                     size);
    uint32_t is_store = flags & SEM_MEM_F_STORE;
    /* Any memory event is a later semantic boundary than a LEA scratch;
     * it must not leave an unconsumed producer PC for another instruction. */
    osprey_sem_transfer_clear(env);
    if (flags & SEM_MEM_F_NO_EA) {
        /* Plain producer events have no EA decomposition.  Discard a
         * fault-left record before recording the successful interval. */
        osprey_helper_intervals_reset(env);
        osprey_sem_ea_clear(env, false);
    }
    if (!valid_class || (flags & SEM_MEM_F_OSPREY_SKIP_F01)) {
        osprey_helper_intervals_reset(env);
        osprey_sem_ea_clear(env, true);
        if (!valid_class) {
            /* A successfully dispatched access with no declared class makes
             * F01 incomplete.  Suppression alone would accept a known-bad
             * sample, so reject the transaction after clearing state. */
            sem_mark_unsupported_execution();
        }
        return;
    }
    if (!valid_policy) {
        osprey_helper_intervals_reset(env);
        osprey_sem_ea_clear(env, true);
        sem_mark_unsupported_execution();
        return;
    }
    /* F01 gate: the current instruction must be mode-eligible.  The EA
     * record (if any) was stored by helper_sem_set_ea with its own mode;
     * when no set_ea ran (push/pop), ea_mode carries the instruction's
     * mode so F01 is still gated correctly.  The mode is consumed here:
     * a stale record can never gate a later instruction's access. */
    uint32_t mode = osprey_sem_ea_take_mode(env);
    if (!osprey_mode_ok(mode)) {
        osprey_sem_ea_clear(env, true);
        return;
    }
    /* Successful interval: consume the OSPREY EA snapshot once inside
     * osprey_on_mem_access_class and record F01 (+ F02 when the
     * decomposition proves a sole origin). */
    osprey_on_mem_access_class(env, addr, (uint64_t)size, (uint64_t)pc,
                               is_store, (uint32_t)cls);
}

void helper_sem_mem_access(CPUArchState *env, target_ulong addr,
                           target_ulong size, target_ulong pc,
                           uint32_t flags, uint32_t cls) {
    SemIntervalPolicy policy = (SemIntervalPolicy)(
        (flags & SEM_MEM_POLICY_MASK) >> SEM_MEM_POLICY_SHIFT);
    SemProducerId producer = (SemProducerId)(
        (flags & SEM_MEM_PRODUCER_MASK) >> SEM_MEM_PRODUCER_SHIFT);
    flags &= ~(SEM_MEM_POLICY_MASK | SEM_MEM_PRODUCER_MASK);
    sem_mem_access(env, addr, size, pc, flags, (SemOpClass)cls, policy,
                   producer);
}

void helper_sem_mem_overwrite(CPUArchState *env, target_ulong addr,
                              target_ulong size, uint32_t cls) {
    if (sem_allocator_body) return;
    sem_mem_overwrite(env, addr, size, (SemOpClass)cls);
    if (!sem_op_class_is_valid((SemOpClass)cls)) {
        if (binradar_memcheck_enabled) {
            provenance_get_reg_shadow(env)->ea_meta.valid = false;
        }
        if (osprey_collect_enabled) {
            osprey_sem_ea_clear(env, true);
        }
    }
}

void helper_sem_mem_unsupported(CPUArchState *env, target_ulong pc,
                                uint32_t reason) {
    if (sem_allocator_body) return;
    (void)pc;
    (void)reason;
    if (binradar_memcheck_enabled) {
        provenance_get_reg_shadow(env)->ea_meta.valid = false;
    }
    if (osprey_collect_enabled) {
        osprey_helper_intervals_reset(env);
        osprey_sem_transfer_clear(env);
        osprey_sem_ea_clear(env, true);
    }
    /* Dispatch independently: observation capture normally disables OSPREY,
     * but must still record this producer's unknown effects.  OSPREY retains
     * its ordinary incomplete-sample policy in the shared fanout. */
    sem_mark_unsupported_execution();
}

void sem_mem_helper_access(CPUArchState *env, target_ulong addr,
                           target_ulong size, target_ulong pc,
                           bool is_store, SemOpClass cls,
                           SemIntervalPolicy policy,
                           SemProducerId producer) {
    sem_mem_helper_access_part(env, addr, size, pc, is_store, cls, policy,
                               producer, true);
}

void sem_mem_helper_access_part(CPUArchState *env, target_ulong addr,
                                target_ulong size, target_ulong pc,
                                bool is_store, SemOpClass cls,
                                SemIntervalPolicy policy,
                                SemProducerId producer, bool final_part) {
    if (sem_allocator_body) return;
    bool valid_class = sem_op_class_is_valid(cls);
    bool valid_policy = sem_interval_policy_declared(producer, cls, policy,
                                                     size);
    /* This is the successful-helper boundary, unlike write_attempt. Even
     * an unclassified producer has an actual bounded committed interval. */
    if (observation_analysis_enabled && is_store)
        observation_analysis_store(addr, size);
    /* Helper-backed operations publish after the helper succeeds.  If the
     * translator supplied provenance EA metadata, consume it for the first
     * ordered interval even when OSPREY is disabled.  Later parts have no
     * independent EA decomposition and must not trigger a spurious fallback
     * check. */
    if (binradar_memcheck_enabled) {
        PtrRegShadow *shadow = provenance_get_reg_shadow(env);
        if (shadow->ea_meta.valid) {
            sem_prov_check_access(env, addr, size, pc, false);
        }
    }
    if (!osprey_collect_enabled) {
        return;
    }
    uint32_t mode = osprey_sem_ea_peek_mode(env);
    /* Current callers publish constituent intervals only after the
     * complete helper returned successfully.  Commit OSPREY shadow
     * invalidation here, never at the pre-store write-attempt boundary. */
    if (is_store) {
        sem_memory_success_commit(env, addr, size);
    }
    /* Helper-backed producers publish only after their complete operation
     * succeeds.  Clear decomposed EA fields after each part, but retain the
     * instruction mode until the final ordered interval. */
    osprey_sem_ea_clear(env, false);
    if (!valid_class || !osprey_mode_ok(mode)) {
        osprey_helper_intervals_reset(env);
        osprey_sem_ea_clear(env, true);
        if (!valid_class) {
            sem_mark_unsupported_execution();
        }
        return;
    }
    if (!valid_policy) {
        osprey_helper_intervals_reset(env);
        osprey_sem_ea_clear(env, true);
        sem_mark_unsupported_execution();
        return;
    }
    OspreyHelperIntervalResult stage = osprey_helper_interval_stage(
        env, addr, size, pc, is_store, (uint32_t)cls, (uint32_t)policy,
        (uint32_t)producer);
    if (stage != OSPREY_HELPER_INTERVAL_OK) {
        /* A mixed family or full pending set must not publish a partial fact
         * sequence as a supported sample. */
        osprey_helper_intervals_reset(env);
        osprey_sem_ea_clear(env, true);
        sem_mark_unsupported_execution();
        return;
    }
    if (final_part) osprey_helper_intervals_commit(env);
}

void sem_mem_maskmov(CPUArchState *env, target_ulong addr,
                     uint32_t selected_mask, uint32_t width,
                     target_ulong pc, SemOpClass cls,
                     SemIntervalPolicy policy, SemProducerId producer) {
    if (sem_allocator_body) return;
    bool valid_class = sem_op_class_is_valid(cls);
    bool valid_policy = sem_interval_policy_declared(producer, cls, policy, 1);
    if (observation_analysis_enabled) {
        if (!valid_class || !valid_policy || (width != 8 && width != 16)) {
            observation_analysis_unknown("unsupported-sparse-store-semantics",
                                         NULL, 0, addr, width, false, false, false);
        } else {
            for (uint32_t i = 0; i < width; i++) {
                if (selected_mask & (1u << i)) observation_analysis_store(addr + i, 1);
            }
        }
    }
    if (binradar_memcheck_enabled && (width == 8 || width == 16)) {
        for (uint32_t i = 0; i < width; i++) {
            if (selected_mask & (1u << i)) {
                provenance_mem_invalidate(addr + i, 1);
            }
        }
    }
    if (!osprey_collect_enabled) {
        return;
    }
    uint32_t mode = osprey_sem_ea_peek_mode(env);
    bool valid_width = width == 8 || width == 16;
    /* The helper reached this boundary only after every selected byte
     * store succeeded.  Commit sparse OSPREY invalidation now; the
     * pre-store attempt events were provenance-only. */
    if (valid_width) {
        for (uint32_t i = 0; i < width; i++) {
            if (selected_mask & (1u << i)) {
                osprey_on_mem_overwrite(env, addr + i, 1);
            }
        }
    }
    /* MASKMOV has no decomposed EA transfer.  Consume all pending state
     * before publishing selected-byte intervals. */
    osprey_helper_intervals_reset(env);
    osprey_sem_ea_clear(env, true);
    if (!valid_class || !valid_policy || !valid_width ||
        !osprey_mode_ok(mode)) {
        if (!valid_class || !valid_policy || !valid_width) {
            sem_mark_unsupported_execution();
        }
        return;
    }
    for (uint32_t i = 0; i < width; i++) {
        if (selected_mask & (1u << i)) {
            osprey_on_mem_access_class(env, addr + i, 1, pc, true,
                                       (uint32_t)cls);
        }
    }
}

void helper_sem_on_load(CPUArchState *env, uint32_t dst_idx,
                        target_ulong addr, target_ulong size,
                        target_ulong pc, uint32_t cls) {
    if (sem_allocator_body) return;
    if (!sem_op_class_is_valid((SemOpClass)cls)) {
        if (binradar_memcheck_enabled) {
            sem_prov_on_load(env, dst_idx, addr, size, pc);
        }
        if (osprey_collect_enabled && dst_idx < CPU_NB_REGS) {
            osprey_on_reg_invalidate(env, dst_idx);
        }
        if (osprey_collect_enabled) {
            osprey_sem_ea_clear(env, true);
        }
        return;
    }
    if (binradar_memcheck_enabled) {
        sem_prov_on_load(env, dst_idx, addr, size, pc);
    }
    if (!osprey_collect_enabled) {
        return;
    }
    /* Stage 2.4 combined load: the C hook reads the post-load
     * architectural GPR value from env->regs[dst_idx] itself, builds
     * the VALUE channel from the exact canonical source chunk, and
     * restores the ADDRESS channel from the aligned shadow slot. */
    osprey_on_mem_load(env, dst_idx, addr, size, pc);
}

void helper_sem_on_store(CPUArchState *env, uint32_t src_idx,
                         target_ulong addr, target_ulong size,
                         target_ulong src_val, uint32_t cls) {
    if (sem_allocator_body) return;
    /* OSPREY: the translator rode the pending raw transfer-PC scratch
     * (same protocol as the two-helper LEA sequence) so the store hook
     * can gate F03/F04/slot publication on the main-image producer
     * gate.  Consume it here: a stale PC must never leak to a later
     * instruction, and an out-of-image store (libc internals) must
     * still invalidate overlap but publish nothing. */
    target_ulong transfer_pc = osprey_collect_enabled
        ? osprey_sem_transfer_take(env) : 0;
    if (!sem_op_class_is_valid((SemOpClass)cls)) {
        if (binradar_memcheck_enabled) {
            provenance_mem_invalidate(addr, size);
        }
        if (osprey_collect_enabled) {
            /* Unknown stores cannot transfer an origin.  Route an
             * impossible source index through the normal store path so
             * the OSPREY memory shadow invalidates overlap instead of
             * retaining stale metadata. */
            osprey_on_mem_store(env, CPU_NB_REGS, addr, size, src_val,
                                transfer_pc);
            osprey_sem_ea_clear(env, true);
        }
        return;
    }
    if (binradar_memcheck_enabled) {
        sem_prov_on_store(env, src_idx, addr, size);
    }
    if (!osprey_collect_enabled) {
        return;
    }
    osprey_on_mem_store(env, src_idx, addr, size, src_val, transfer_pc);
}

void helper_sem_reg_invalidate(CPUArchState *env, uint32_t reg_idx,
                               target_ulong pc) {
    if (sem_allocator_body) return;
    if (binradar_memcheck_enabled) {
        sem_prov_invalidate_reg(env, reg_idx, pc);
    }
    if (osprey_collect_enabled) {
        osprey_on_reg_invalidate(env, reg_idx);
    }
}

void helper_sem_reg_materialize_address(CPUArchState *env, uint32_t dst_idx,
                                        target_ulong value,
                                        target_ulong pc) {
    if (sem_allocator_body) return;
    /* Provenance branch is a deliberate no-op: the default register-write
     * invalidation already occurred, and an immediate-loaded value is not
     * provenance evidence. */
    if (osprey_collect_enabled) {
        osprey_on_reg_materialize_address(env, dst_idx, value, pc);
    }
}

void helper_sem_reg_copy(CPUArchState *env, uint32_t dst_idx,
                         uint32_t src_idx, target_ulong src_val,
                         target_ulong dst_val, target_ulong pc) {
    if (sem_allocator_body) return;
    if (binradar_memcheck_enabled) {
        sem_prov_reg_copy(env, dst_idx, src_idx, src_val, dst_val, pc);
    }
    if (osprey_collect_enabled) {
        osprey_on_reg_copy(env, dst_idx, src_idx, src_val, dst_val, pc);
    }
}

void helper_sem_reg_lea(CPUArchState *env, uint32_t dst_idx,
                        uint32_t base_idx, target_ulong disp,
                        target_ulong dst_val, target_ulong base_val) {
    if (sem_allocator_body) return;
    if (binradar_memcheck_enabled) {
        sem_prov_reg_lea(env, dst_idx, base_idx, (int64_t)disp,
                         dst_val, base_val);
    }
    if (osprey_collect_enabled) {
        /* Consume the pending raw transfer PC recorded by
         * helper_sem_set_pc immediately before this helper; a stranded
         * producer PC must never be consumed by a later instruction. */
        target_ulong transfer_pc = osprey_sem_transfer_take(env);
        osprey_on_reg_lea(env, dst_idx, base_idx, (int64_t)disp,
                          dst_val, base_val, transfer_pc);
    }
}

void helper_sem_reg_lea_dyn(CPUArchState *env, uint32_t dst_idx,
                            uint32_t base_idx, target_ulong delta,
                            target_ulong dst_val, target_ulong base_val) {
    if (sem_allocator_body) return;
    if (binradar_memcheck_enabled) {
        sem_prov_reg_lea(env, dst_idx, base_idx, (int64_t)delta,
                         dst_val, base_val);
    }
    /* Indexed/dynamic LEA remains a destination kill in Stage 2.3: no
     * constant origin can be inferred from a scaled/indexed LEA whose
     * index origin/scale are not present in this transfer event. */
    if (osprey_collect_enabled) {
        osprey_sem_transfer_clear(env);
        osprey_on_reg_invalidate(env, dst_idx);
    }
}

void helper_sem_reg_addsub_imm(CPUArchState *env, uint32_t reg_idx,
                               target_ulong delta, target_ulong pre_val,
                               target_ulong post_val, target_ulong pc) {
    if (sem_allocator_body) return;
    if (binradar_memcheck_enabled) {
        sem_prov_reg_addsub_imm(env, reg_idx, (int64_t)delta, pre_val,
                                post_val, pc);
    }
    if (osprey_collect_enabled) {
        osprey_on_reg_addsub_imm(env, reg_idx, (int64_t)delta, pre_val,
                                 post_val, pc);
    }
}

void helper_sem_reg_addsub_reg(CPUArchState *env, uint32_t dst_idx,
                               uint32_t src_idx, target_ulong pc,
                               target_ulong dst_val, target_ulong src_val) {
    if (sem_allocator_body) return;
    if (binradar_memcheck_enabled) {
        sem_prov_reg_addsub_reg(env, dst_idx, src_idx, pc, dst_val,
                                src_val);
    }
    if (osprey_collect_enabled) {
        int is_sub = (dst_idx >> 16) & 1;
        osprey_on_reg_addsub_reg(env, dst_idx & 0xffffu, src_idx,
                                 is_sub != 0, dst_val, src_val, pc);
    }
}

void helper_sem_reg_addsub_mem(CPUArchState *env, uint32_t dst_idx,
                               target_ulong mem_addr, target_ulong pc,
                               target_ulong dst_val, target_ulong mem_val) {
    if (sem_allocator_body) return;
    if (binradar_memcheck_enabled) {
        sem_prov_reg_addsub_mem(env, dst_idx, mem_addr, pc, dst_val,
                                mem_val);
    }
    if (osprey_collect_enabled) {
        osprey_on_reg_invalidate(env, dst_idx & 0xffffu);
    }
}

void helper_sem_xmm_op(CPUArchState *env, uint32_t op_packed,
                       uint32_t src_packed, target_ulong addr_or_val,
                       target_ulong pc) {
    if (sem_allocator_body) return;
    if (binradar_memcheck_enabled) {
        provenance_xmm_op(env, op_packed, src_packed, addr_or_val, pc);
    }
}

void helper_sem_reg_xchg(CPUArchState *env, uint32_t dst_idx,
                         uint32_t src_idx, target_ulong dst_val,
                         target_ulong src_val, target_ulong pc) {
    if (sem_allocator_body) return;
    if (binradar_memcheck_enabled) {
        sem_prov_reg_xchg(env, dst_idx, src_idx);
    }
    if (osprey_collect_enabled) {
        osprey_on_reg_xchg(env, dst_idx, src_idx, dst_val, src_val, pc);
    }
}

void helper_sem_syscall_pc(CPUArchState *env, target_ulong pc) {
    if (binradar_memcheck_enabled) {
        provenance_get_reg_shadow(env)->syscall_pc = pc;
    }
}

void helper_sem_set_pc(CPUArchState *env, target_ulong pc) {
    if (sem_allocator_body) return;
    /* Provenance scratch PC for lea_imm, plus OSPREY's pending raw
     * transfer PC for the two-helper LEA sequence, under independent
     * consumer gates. */
    if (binradar_memcheck_enabled) {
        PtrRegShadow *shadow = provenance_get_reg_shadow(env);
        shadow->cur_pc = pc;
    }
    if (osprey_collect_enabled) {
        osprey_sem_transfer_set(env, pc);
    }
}

void helper_sem_signal_start(CPUArchState *env) {
    provenance_signal_start(env);
}

void helper_sem_call(CPUArchState *env, target_ulong callee_pc,
                     target_ulong entry_sp) {
    provenance_memcheck_call(env, callee_pc, entry_sp);
    if (osprey_collect_enabled) {
        osprey_on_call(env, callee_pc, entry_sp);
    }
}

void helper_sem_ret(CPUArchState *env, target_ulong pc, target_ulong sp) {
    provenance_memcheck_ret(env, pc, sp);
    if (osprey_collect_enabled) {
        osprey_on_ret(env, pc, sp);
    }
}

void helper_sem_rsp_update(CPUArchState *env, target_ulong new_sp,
                           target_ulong pc) {
    if (allocator_stack_low != NULL && new_sp < *allocator_stack_low) {
        *allocator_stack_low = new_sp;
    }
    if (osprey_collect_enabled) {
        osprey_on_rsp_update(env, new_sp, pc);
    }
}

void helper_sem_clobber_caller_saved(CPUArchState *env) {
    if (sem_allocator_body) return;
    sem_clobber_caller_saved(env);
}
