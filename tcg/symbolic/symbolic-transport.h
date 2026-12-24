#ifndef SYMBOLIC_TRANSPORT_H
#define SYMBOLIC_TRANSPORT_H

#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "symbolic-struct.h"
#include "config.h"

typedef struct SymbolicTransport {
    Expr *expression_pool;
    Query *query_queue;
    uint8_t *branch_bitmap;
    bool external_solver;
    bool shared_baseline;
} SymbolicTransport;

/* A local forkserver must publish its first child's records to the parent.
 * Other local traces, including the optional coverage bitmap, are private.
 * Failed initialization releases partial mappings and preserves errno; SysV
 * segment lifetime remains owned by the launcher. */
bool symbolic_transport_open(SymbolicTransport *transport,
                             const SymbolicConfig *config, bool forkserver);
/* After consuming the baseline, discard local shared contents at their exact
 * virtual addresses. Later forks inherit fresh COW storage. No effect on
 * standalone/local private or solver-owned mappings. On failure terminate:
 * a partially retired transport cannot be used. */
bool symbolic_transport_retire_baseline(SymbolicTransport *transport);
/* Local transports do not wait. External readiness is acquire-loaded until
 * timeout_ms elapses (zero polls once); failure preserves errno, including
 * ETIMEDOUT when the peer never publishes SHM_READY. */
bool symbolic_transport_wait_ready(const SymbolicTransport *transport,
                                   unsigned timeout_ms);

#endif /* SYMBOLIC_TRANSPORT_H */
