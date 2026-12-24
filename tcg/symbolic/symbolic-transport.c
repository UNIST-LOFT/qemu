#include "symbolic-transport.h"

#include <errno.h>
#include <sys/ipc.h>
#include <sys/mman.h>
#include <sys/shm.h>
#include <time.h>

#define EXPR_BYTES (sizeof(Expr) * EXPR_POOL_CAPACITY)
#define QUERY_BYTES (sizeof(Query) * EXPR_QUERY_CAPACITY)

static void *symbolic_transport_local_mapping(void *replace, size_t size,
                                              bool shared)
{
    int flags = (shared ? MAP_SHARED : MAP_PRIVATE) | MAP_ANONYMOUS;
    if (replace != NULL) flags |= MAP_FIXED;
    void *mapping = mmap(replace, size, PROT_READ | PROT_WRITE, flags, -1, 0);
    return mapping == MAP_FAILED ? NULL : mapping;
}

static void *symbolic_transport_attach(key_t key, size_t size, const void *addr)
{
    /* IPC_CREAT permits either side to arrive first. A failed allocation
     * is not a readiness notification; preserve its errno for the caller. */
    int id = shmget(key, size, 0666 | IPC_CREAT);
    if (id < 0) return NULL;
    void *mapping = shmat(id, addr, 0);
    return mapping == (void *)-1 ? NULL : mapping;
}

bool symbolic_transport_open(SymbolicTransport *transport,
                             const SymbolicConfig *config, bool forkserver)
{
    if (transport == NULL || config == NULL) {
        errno = EINVAL;
        return false;
    }
    memset(transport, 0, sizeof(*transport));
    transport->external_solver = !config->no_external_solver;
    if (!transport->external_solver) {
        transport->shared_baseline = forkserver;
        transport->expression_pool = symbolic_transport_local_mapping(
            NULL, EXPR_BYTES, forkserver);
        if (!transport->expression_pool) goto fail;
        transport->query_queue = symbolic_transport_local_mapping(
            NULL, QUERY_BYTES, forkserver);
        if (!transport->query_queue) goto fail;
#if BRANCH_COVERAGE == FUZZOLIC
        transport->branch_bitmap = symbolic_transport_local_mapping(
            NULL, BRANCH_BITMAP_SIZE, false);
#endif
    } else {
        transport->expression_pool = symbolic_transport_attach(
            (key_t)config->expr_pool_shm_key, EXPR_BYTES, EXPR_POOL_ADDR);
        if (!transport->expression_pool) goto fail;
        transport->query_queue = symbolic_transport_attach(
            (key_t)config->query_shm_key, QUERY_BYTES, NULL);
        if (!transport->query_queue) goto fail;
#if BRANCH_COVERAGE == FUZZOLIC
        transport->branch_bitmap = symbolic_transport_attach(
            (key_t)config->bitmap_shm_key, BRANCH_BITMAP_SIZE, NULL);
#endif
    }
#if BRANCH_COVERAGE == FUZZOLIC
    if (!transport->branch_bitmap) goto fail;
#endif
    return true;

fail: {
        int saved_errno = errno;
        void *mappings[] = {transport->expression_pool, transport->query_queue,
                            transport->branch_bitmap};
        const size_t sizes[] = {EXPR_BYTES, QUERY_BYTES, BRANCH_BITMAP_SIZE};
        for (size_t i = 0; i < sizeof(mappings) / sizeof(mappings[0]); ++i) {
            if (!mappings[i]) continue;
            if (transport->external_solver) shmdt(mappings[i]);
            else munmap(mappings[i], sizes[i]);
        }
        memset(transport, 0, sizeof(*transport));
        errno = saved_errno;
        return false;
    }
}

bool symbolic_transport_retire_baseline(SymbolicTransport *transport)
{
    if (!transport->shared_baseline) return true;
    /* Replace only these two owned, page-aligned anonymous mappings. No
     * copying or clearing of up to 280 MiB: the frozen plan owns its data. */
    if (!symbolic_transport_local_mapping(transport->expression_pool,
                                          EXPR_BYTES, false) ||
        !symbolic_transport_local_mapping(transport->query_queue,
                                          QUERY_BYTES, false)) {
        return false;
    }
    transport->shared_baseline = false;
    return true;
}

bool symbolic_transport_wait_ready(const SymbolicTransport *transport,
                                   unsigned timeout_ms)
{
    if (!transport || !transport->query_queue) {
        errno = EINVAL;
        return false;
    }
    if (!transport->external_solver) return true;
    struct timespec start, now;
    if (clock_gettime(CLOCK_MONOTONIC, &start) < 0) return false;
    const struct timespec pause = {.tv_nsec = 1000000};
    while (__atomic_load_n(&transport->query_queue[0].query,
                           __ATOMIC_ACQUIRE) != (void *)SHM_READY) {
        if (clock_gettime(CLOCK_MONOTONIC, &now) < 0) return false;
        int64_t elapsed = (now.tv_sec - start.tv_sec) * INT64_C(1000000000) +
                          now.tv_nsec - start.tv_nsec;
        if (elapsed >= (int64_t)timeout_ms * 1000000) {
            errno = ETIMEDOUT;
            return false;
        }
        if (nanosleep(&pause, NULL) < 0 && errno != EINTR) return false;
    }
    return true;
}
