#ifndef BINRADAR_OBSERVATION_ANALYSIS_H
#define BINRADAR_OBSERVATION_ANALYSIS_H

#include "qemu.h"

struct TCGContext;
extern bool observation_analysis_enabled;
void observation_analysis_init(void);
/* Successfully mapped main-ELF PT_LOAD bytes, including read-only literals. */
void observation_analysis_image_range(target_ulong base, target_ulong size);
void observation_analysis_image(target_ulong bias, target_ulong code,
                                target_ulong code_end, target_ulong data,
                                target_ulong data_end);
void observation_analysis_instrument(struct TCGContext *s);
void observation_analysis_alloc(target_ulong base, target_ulong size,
                                target_ulong pc, uint64_t id, uint32_t gen,
                                int producer);
void observation_analysis_free(target_ulong base);
void observation_analysis_clobber(void);
void observation_analysis_model(bool active, bool supported);
/* A complete byte summary owns nested copy/fill summaries and DSO body
 * writes. Register-only/stdio models leave this enabled; main-image callbacks,
 * lifetime and allocation effects remain active. */
void observation_analysis_model_effects(bool enabled);
/* Called only for an exactly resolved __libc_start_main invocation. The
 * collector authenticates forwarded argc/argv against loader metadata. */
void observation_analysis_main_entry(target_ulong main_pc, target_ulong argc,
                                     target_ulong argv);
void observation_analysis_unknown(const char *reason, const unsigned *regs,
                                  unsigned nregs, target_ulong addr,
                                  target_ulong size, bool all_regs,
                                  bool all_mem, bool lifetime);
typedef struct ObservationArgs {
    unsigned ids[3], epoch;
    uint64_t initialized[3];
} ObservationArgs;
void observation_analysis_save_args(CPUArchState *env, ObservationArgs *args);
const unsigned *observation_analysis_args(ObservationArgs *args);
void observation_analysis_release_args(ObservationArgs *args);
void observation_analysis_active_args(ObservationArgs *args);
/* Synchronous model preflight uses current saved operands, even when its
 * provenance record attributes the access to a main-image return address. */
void observation_analysis_model_access(unsigned address_mask, unsigned size_mask);
/* Checked before provenance reserves its sticky publication slot. */
bool observation_analysis_accept_finding(target_ulong pc);
/* Binding kind for a known-zero padding overwrite (no value operands). */
#define OBSERVATION_ANALYSIS_ZERO_FILL (-1)
void observation_analysis_bind_args(const unsigned args[3], int kind,
                                    target_ulong old_base);
void observation_analysis_result(const unsigned args[3], unsigned mask,
                                 target_ulong a, target_ulong an,
                                 target_ulong b, target_ulong bn);
/* A real file-position/status result, not an invented kernel byte interval. */
void observation_analysis_io_result(void);
/* Preserve ordered entry dependencies when a model can overwrite its input. */
void observation_analysis_save_result(ObservationArgs *saved,
                                      const unsigned args[3], unsigned mask,
                                      target_ulong a, target_ulong an,
                                      target_ulong b, target_ulong bn);
void observation_analysis_result_store(const unsigned args[3], unsigned mask,
                                       target_ulong a, target_ulong an,
                                       target_ulong b, target_ulong bn,
                                       target_ulong dst, target_ulong size);
/* Paired, nested stdio frames observe actual buffer loads before refill and
 * successful destination stores; only actual kernel outputs are sys_read. */
void observation_analysis_stdio_begin(target_ulong read_base,
                                      target_ulong read_size,
                                      target_ulong dst, target_ulong capacity);
void observation_analysis_stdio_end(const unsigned args[3], unsigned mask,
                                    bool result_reads);
void observation_analysis_overwrite(CPUArchState *env, target_ulong addr,
                                    target_ulong size, int cls);
void observation_analysis_copy(CPUArchState *env, target_ulong src,
                               target_ulong dst, target_ulong size);
void observation_analysis_store(target_ulong addr, target_ulong size);
void observation_analysis_unsupported(const char *reason);
void observation_analysis_signal(CPUArchState *env, int sig,
                                 target_ulong addr);
void observation_analysis_finish(CPUArchState *env);
void observation_analysis_finding(void);
/* Mode 2 only: finish an admitted exact-target window at a safe boundary. */
void observation_analysis_finding_boundary(CPUArchState *env);
void observation_analysis_syscall_return(void);
void observation_analysis_read(CPUArchState *env, target_ulong addr,
                               target_ulong size);
#endif
