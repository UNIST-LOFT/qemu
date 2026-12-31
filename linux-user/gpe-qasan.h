#ifndef BINRADAR_GPE_QASAN_H
#define BINRADAR_GPE_QASAN_H

#include "cpu.h"

/* Opt-in guest libqasan protocol; shadow and metadata are host-private/COW. */
bool gpe_qasan_enabled(void);
bool gpe_qasan_runtime_ready(void);
target_long gpe_qasan_action(CPUArchState *env, target_ulong action,
                             target_ulong a, target_ulong n, target_ulong value,
                             target_ulong pc);
target_long gpe_qasan_query(target_ulong operation, uint64_t addr, uint64_t n);
void gpe_qasan_check(CPUArchState *env, target_ulong addr, target_ulong n,
                     target_ulong pc, bool automatic);

#endif
