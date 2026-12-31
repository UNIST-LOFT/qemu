/*
 * OSPREY Stage 7.1, 7.3, and 7.4 focused tests: baseline access identity,
 * immutable mutation-plan ownership, and typed pointer application.
 *
 * Three layers:
 *
 *  - Locator capture matrix (drives the OSPREY runtime catalogs
 *    directly through the public hooks and checks
 *    osprey_capture_address_ref/osprey_capture_chunk_ref identity
 *    contracts: global/heap/stack cell locators, recursive stack
 *    activations, two live same-site heaps, numeric heap-base reuse
 *    across provenance generations, pointer target locator, NULL
 *    target, stale/freed rejection, and the interval rejection
 *    matrix).  Order-sensitive identity cases run under two actual
 *    insertion orders and check the distinctness rules that would fail
 *    if identity were reduced to raw address, canonical region alone,
 *    or site alone.
 *
 *  - Record-level groups: this translation unit includes
 *    linux-user/snapshot.c, which makes the child-side record writers
 *    and the parent-side analyze_collected_data() reachable (their
 *    state is static in snapshot.c).  snapshot.c also provides
 *    log_msg/trace_mem/is_valid_address/mr_manager_heap_search_pub, so
 *    the stage3_test_support.c stubs are NOT linked here (duplicate
 *    strong definitions).  The record groups cover: record replacement
 *    at one raw cell with a different width, pointer-over-primitive
 *    replacement with moved-array back-reference repair, exact-at-cap
 *    records and first-over-cap sticky flag handling, and parent
 *    sort/traversal using only the validated count.
 *
 *  - Owned-plan groups: exact legacy generic descriptors, resolver-backed
 *    NULL/fresh and non-NULL/NULL/OOB batches, typed-unavailable fallback,
 *    independent exact-size payloads, checked OOB arithmetic, allocation
 *    rollback, target-first child application, FIFO transitions, GLib queue-
 *    link allocator pairing, and total manager teardown.
 *
 * Build: see tests/osprey/Makefile (targets unit-stage7-mutation and
 * unit-stage7-mutation-asan).
 */

#include "qemu/osdep.h"
#include "osprey.h"
#include "osprey-internal.h"
#include "snapshot.h"
#include "provenance.h"
#include "sem-events.h"
#include "qemu/thread.h"
#include "tcg/symbolic/symbolic-struct.h"
#include "stage7_mutation_reference.h"

#include <glib/gstdio.h>
#include <stdio.h>
#include <unistd.h>
#include <sys/wait.h>

/* snapshot.c is compiled in for record/forkserver integration statics.  The
 * mutation owner itself is linked from snapshot-mutation.c as a separate
 * translation unit by the focused Makefile. */
#include "../../linux-user/snapshot.c"

/* The symbolic boundary advisor is compiled into this TU for the same reason:
 * its configuration and engine state are static, and the focused runner needs
 * to drive modes and budgets directly instead of exporting production setters.
 * The tracer build compiles the same source as its own translation unit
 * (linux-user/Makefile.objs), which is what proves the link boundary. */
#include "../../linux-user/snapshot-mutation-symbolic.c"

/* ------------------------------------------------------------------ */
/* Linker environment (externs snapshot.c and the OSPREY objects read) */
/* ------------------------------------------------------------------ */

unsigned long guest_base = 0;
unsigned long reserved_va = 0;
int symbolic_mode = 0;
uint64_t symbolic_start_code = 0;
uint64_t symbolic_end_code = 0;
Expr *pool = NULL;
Expr *next_free_expr = NULL;
Query *query_queue = NULL;
Query *next_query = NULL;
__thread CPUState *thread_cpu = NULL;
__thread CPUState *current_cpu = NULL;
abi_ulong mmap_next_start = 0;
target_ulong target_brk = 0;
uint64_t last_translation_block = 0;
static SymbolicCollectionStopReason test_collection_reason;
static SnapshotCollectionStatus test_published_collection;
SymbolicCollectionStopReason symbolic_get_collection_stop_reason(void)
{
    return test_collection_reason;
}
void symbolic_finish_observation(void)
{
    /* This host-only runner owns no symbolic execution stream. */
    g_assert(symbolic_mode == 0);
}
void symbolic_replay_observation_only(void)
{
    test_collection_reason = SYMBOLIC_COLLECTION_REPLAY_OBSERVATION;
}
void symbolic_publish_collection_status(SymbolicCollectionStopReason reason,
                                        int64_t query_cursor,
                                        int64_t expr_cursor)
{
    test_published_collection = (SnapshotCollectionStatus) {
        .known = true, .reason = reason,
        .query_cursor = query_cursor, .expr_cursor = expr_cursor,
    };
}

/* Host-environment stubs for snapshot.o's integration points.  The
 * record-level groups exercise the access-record paths only, not page
 * management or forkserver transport. */
void memcheck_init(void) {}
static abi_long test_mmap_result = -1;
static abi_ulong test_mmap_length;
static uint32_t test_mmap_calls;
abi_long target_mmap(abi_ulong start, abi_ulong len, int prot, int flags,
                     int fd, abi_ulong offset) {
    (void)start; (void)prot; (void)flags; (void)fd; (void)offset;
    test_mmap_calls++;
    test_mmap_length = len;
    return test_mmap_result;
}
int page_get_flags(target_ulong address) { (void)address; return 0; }
int page_check_range(target_ulong address, target_ulong length, int flags) {
    (void)address; (void)flags;
    return length == 0 ? 0 : -1;
}
int walk_memory_regions(void *priv, walk_memory_regions_fn fn) {
    (void)priv; (void)fn;
    return 0;
}
void rcu_disable_atfork(void) {}

/* No-op mutex stubs: the unit runner is single-threaded. */
void qemu_mutex_init(QemuMutex *m) { memset(m, 0, sizeof(*m)); }
void qemu_mutex_destroy(QemuMutex *m) { (void)m; }
void qemu_mutex_lock_impl(QemuMutex *m, const char *f, const int l) {
    (void)m; (void)f; (void)l;
}
void qemu_mutex_unlock_impl(QemuMutex *m, const char *f, const int l) {
    (void)m; (void)f; (void)l;
}
QemuMutexLockFunc qemu_mutex_lock_func = qemu_mutex_lock_impl;
QemuMutexTrylockFunc qemu_mutex_trylock_func = NULL;

/* ------------------------------------------------------------------ */
/* Test scaffolding                                                    */
/* ------------------------------------------------------------------ */

static unsigned failures;
static unsigned checks;

#define CHECK(_condition, _message) do {                                  \
    checks++;                                                              \
    if (!(_condition)) {                                                   \
        fprintf(stderr, "FAIL: %s (line %d)\n", (_message), __LINE__); \
        failures++;                                                        \
    }                                                                      \
} while (0)

/* Reinitialize the runtime catalogs so identity cases start from a
 * known state. */
static void reset_runtime(void)
{
    osprey_free_runtime_regions();
    provenance_init();
    osprey_set_image_bounds(0x400000, 0x401000);
    osprey_register_image_global(NULL, 0x402000, 0x1000); /* .data */
    osprey_register_image_global(NULL, 0x403000, 0x800);  /* .bss */
}

/* Register a live heap instance the same way the allocator hook does:
 * provenance object first, then osprey_on_alloc_success. */
static PtrTag make_heap(CPUArchState *env, target_ulong base,
                        target_ulong size, target_ulong site_pc)
{
    PtrTag t = provenance_create_object(base, size, site_pc,
                                        PROV_PRODUCER_MALLOC_RETURN);
    OspreyAllocatorObservation obs = {
        .kind = OSPREY_ALLOCATOR_MALLOC,
        .site_pc = site_pc,
        .requested_size = size,
    };
    osprey_on_alloc_success(env, &obs, base, t.object_id, t.generation);
    return t;
}

static void free_heap(CPUArchState *env, const PtrTag *t, target_ulong site_pc)
{
    osprey_on_free_identity(env, t->object_id, t->generation, site_pc);
    CHECK(provenance_retire_object(t->concrete_value),
          "provenance object retired by base");
}

/* ------------------------------------------------------------------ */
/* Capture matrix                                                      */
/* ------------------------------------------------------------------ */

/* Group 1: global, heap, and stack cell locators (both orders). */
static void test_cell_locators(void)
{
    reset_runtime();
    CPUArchState *env = g_malloc0(sizeof(CPUArchState));

    /* Global: merged instance 0, image-relative offset. */
    OspreyRuntimeAddressRef gref;
    CHECK(osprey_capture_address_ref(env, 0x402008, &gref),
          "global capture");
    CHECK(gref.valid == 1 && gref.instance_id == 0 &&
          gref.prov_object_id == 0 && gref.prov_generation == 0,
          "global locator identity");
    CHECK(gref.address.region.kind == OSPREY_REGION_GLOBAL &&
          gref.address.offset == 0x2008 && gref.raw == 0x402008,
          "global canonical roundtrip");

    /* Heap: distinct instance + provenance pair. */
    PtrTag t = make_heap(env, 0x5000, 64, 0x400200);
    OspreyRuntimeAddressRef href;
    CHECK(osprey_capture_address_ref(env, 0x5010, &href),
          "heap capture");
    CHECK(href.valid == 1 && href.instance_id != 0,
          "heap instance id nonzero");
    CHECK(href.prov_object_id == t.object_id &&
          href.prov_generation == t.generation,
          "heap provenance pair");
    CHECK(href.address.region.kind == OSPREY_REGION_HEAP_SITE &&
          href.address.offset == 0x10 && href.raw == 0x5010,
          "heap canonical roundtrip");
    CHECK(href.address.region.site_offset == 0x200,
          "heap site normalized");

    /* Stack: two nested precise frames; the innermost wins with signed
     * offsets relative to its own entry SP. */
    osprey_on_call(env, 0x400300, 0x7ff000); /* outer frame */
    osprey_on_call(env, 0x400400, 0x7fef00); /* callee frame */
    osprey_on_rsp_update(env, 0x7feeec, 0x400410); /* callee grows */
    OspreyRuntimeAddressRef sref;
    CHECK(osprey_capture_address_ref(env, 0x7feeec, &sref),
          "stack capture");
    CHECK(sref.valid == 1 && sref.instance_id != 0,
          "stack instance id nonzero");
    CHECK(sref.address.region.kind == OSPREY_REGION_STACK_FUNCTION,
          "stack region kind");
    CHECK(sref.address.region.site_offset == 0x400,
          "callee site normalized");
    CHECK(sref.address.offset == (int64_t)0x7feeec - (int64_t)0x7fef00,
          "stack signed offset vs entry SP");

    /* Caller-frame address resolves to the outer frame, not the
     * callee: distinct instance id under the same canonical region
     * kind.  The caller address sits inside the caller's red-zone
     * window but above the callee entry SP, so the innermost-first
     * scan skips the callee. */
    OspreyRuntimeAddressRef cref;
    CHECK(osprey_capture_address_ref(env, 0x7fefb0, &cref),
          "caller-frame capture");
    CHECK(cref.valid == 1 && cref.instance_id != sref.instance_id,
          "caller and callee frames distinct instances");
    CHECK(cref.address.region.site_offset == 0x300,
          "caller site normalized");
    CHECK(cref.address.offset == (int64_t)0x7fefb0 - (int64_t)0x7ff000,
          "caller signed offset vs entry SP");

    /* Every captured locator round-trips raw<->canonical through the
     * instance anchor. */
    CHECK((target_ulong)((int64_t)(target_ulong)gref.raw -
                         gref.address.offset) == 0x402008 - 0x2008,
          "global anchor reconstructs raw");
    CHECK((target_ulong)((int64_t)href.raw - href.address.offset) == 0x5000,
          "heap anchor reconstructs raw");
    CHECK((target_ulong)((int64_t)sref.raw - sref.address.offset) ==
              0x7fef00,
          "stack anchor reconstructs raw");

    free_heap(env, &t, 0x400400);
    g_free(env);
}

/* Group 2: recursive same-site activations must never collapse. */
static void test_recursive_frames(void)
{
    reset_runtime();
    CPUArchState *env = g_malloc0(sizeof(CPUArchState));

    osprey_on_call(env, 0x400300, 0x7ff000);
    OspreyRuntimeAddressRef r1;
    CHECK(osprey_capture_address_ref(env, 0x7feff8, &r1),
          "outer recursive frame capture");

    /* Recursion: same callee PC, lower entry SP. */
    osprey_on_call(env, 0x400300, 0x7fef00);
    osprey_on_rsp_update(env, 0x7feef0, 0x400310);
    OspreyRuntimeAddressRef r2;
    CHECK(osprey_capture_address_ref(env, 0x7feef8, &r2),
          "inner recursive frame capture");

    CHECK(r1.valid == 1 && r2.valid == 1, "both recursive frames");
    CHECK(r1.instance_id != r2.instance_id,
          "recursive activations distinct instance ids");
    CHECK(r1.address.region.kind == r2.address.region.kind &&
          r1.address.region.site_offset == r2.address.region.site_offset,
          "same canonical region (site)");
    CHECK(r1.address.offset == r2.address.offset,
          "same entry-relative offset");
    /* Region+offset alone cannot distinguish the two: the locator must
     * carry instance_id. */
    CHECK(r1.raw != r2.raw, "recursive raw addresses differ");

    g_free(env);
}

/* Group 3: two live same-site heap allocations. */
static void test_two_live_heaps(int order)
{
    reset_runtime();
    CPUArchState *env = g_malloc0(sizeof(CPUArchState));

    PtrTag t1, t2;
    if (order == 0) {
        t1 = make_heap(env, 0x6000, 32, 0x400200);
        t2 = make_heap(env, 0x7000, 32, 0x400200);
    } else {
        t2 = make_heap(env, 0x7000, 32, 0x400200);
        t1 = make_heap(env, 0x6000, 32, 0x400200);
    }

    OspreyRuntimeAddressRef a1, a2;
    if (order == 0) {
        CHECK(osprey_capture_address_ref(env, 0x6008, &a1),
              "heap 1 capture (order 0)");
        CHECK(osprey_capture_address_ref(env, 0x7008, &a2),
              "heap 2 capture (order 0)");
    } else {
        CHECK(osprey_capture_address_ref(env, 0x7008, &a2),
              "heap 2 capture (order 1)");
        CHECK(osprey_capture_address_ref(env, 0x6008, &a1),
              "heap 1 capture (order 1)");
    }

    CHECK(a1.valid == 1 && a2.valid == 1, "both live heaps resolve");
    CHECK(a1.instance_id != a2.instance_id,
          "same-site live heaps distinct instance ids");
    CHECK(a1.address.region.kind == a2.address.region.kind &&
          a1.address.region.site_offset == a2.address.region.site_offset,
          "same site, so region identity collides");
    CHECK(a1.prov_object_id == t1.object_id &&
          a2.prov_object_id == t2.object_id,
          "provenance pair separates them");
    CHECK(a1.raw != a2.raw, "raw addresses differ");

    free_heap(env, &t1, 0x400400);
    free_heap(env, &t2, 0x400400);
    g_free(env);
}

/* Group 4: numeric heap-base reuse across provenance generations. */
static void test_base_reuse(void)
{
    reset_runtime();
    CPUArchState *env = g_malloc0(sizeof(CPUArchState));

    PtrTag old = make_heap(env, 0x8000, 16, 0x400200);
    OspreyRuntimeAddressRef ref_old;
    CHECK(osprey_capture_address_ref(env, 0x8008, &ref_old),
          "old generation capture");
    uint64_t old_instance = ref_old.instance_id;
    CHECK(ref_old.prov_object_id == old.object_id, "old prov pair");

    free_heap(env, &old, 0x400400);
    PtrTag cur = make_heap(env, 0x8000, 64, 0x400200);
    OspreyRuntimeAddressRef ref_new;
    CHECK(osprey_capture_address_ref(env, 0x8008, &ref_new),
          "new generation capture");

    CHECK(ref_new.instance_id != old_instance,
          "reused base gets a fresh instance id");
    CHECK(ref_new.prov_object_id != old.object_id,
          "reused base gets a fresh provenance object");
    CHECK(ref_new.address.region.site_offset ==
              ref_old.address.region.site_offset,
          "same allocation site");

    free_heap(env, &cur, 0x400400);
    g_free(env);
}

/* A pair that remains LIVE in the object table is still stale when the
 * authoritative live-by-base index names a newer allocation. */
static void test_live_base_authority(void)
{
    reset_runtime();
    CPUArchState *env = g_malloc0(sizeof(CPUArchState));
    PtrTag old = make_heap(env, 0x8800, 32, 0x400200);
    PtrTag newer = provenance_create_object(0x8800, 32, 0x400200,
                                             PROV_PRODUCER_MALLOC_RETURN);

    OspreyRuntimeAddressRef ref;
    CHECK(!osprey_capture_address_ref(env, 0x8808, &ref),
          "superseded live-by-base identity rejected");
    CHECK(ref.valid == 0, "superseded capture clears output");

    osprey_on_free_identity(env, old.object_id, old.generation, 0x400400);
    CHECK(provenance_retire_object(newer.concrete_value),
          "new authoritative provenance object retired");
    ProvenanceObject *old_object = provenance_lookup_object(
        old.object_id, old.generation);
    CHECK(old_object != NULL, "historical provenance object retained");
    if (old_object != NULL) {
        old_object->state = PROV_OBJ_FREED;
    }
    g_free(env);
}

/* Group 5 + 6: pointer target locator semantics. */
static void test_pointer_target_locator(int order)
{
    reset_runtime();
    CPUArchState *env = g_malloc0(sizeof(CPUArchState));

    PtrTag t;
    /* Exercise both catalog insertion orders: the cell lives on the
     * stack and the target is the heap object. */
    if (order == 0) {
        t = make_heap(env, 0x9000, 64, 0x400200);
        osprey_on_call(env, 0x400300, 0x7ff000);
    } else {
        osprey_on_call(env, 0x400300, 0x7ff000);
        t = make_heap(env, 0x9000, 64, 0x400200);
    }

    OspreyRuntimeChunkRef cell;
    CHECK(osprey_capture_chunk_ref(env, 0x7feff8,
                                   (target_ulong)sizeof(target_ulong),
                                   &cell),
          order ? "pointer cell chunk (order 1)"
                : "pointer cell chunk (order 0)");
    CHECK(cell.start.valid == 1 && cell.size == sizeof(target_ulong),
          "cell locator width");

    /* Non-NULL target: address locator from the live target instance. */
    OspreyRuntimeAddressRef tref;
    CHECK(osprey_capture_address_ref(env, 0x9020, &tref),
          "target capture");
    CHECK(tref.prov_object_id == t.object_id && tref.instance_id != 0,
          "target locator from live instance");
    CHECK(tref.raw == 0x9020, "target raw address");

    /* NULL target: capture of 0 must fail (no fabricated locator). */
    OspreyRuntimeAddressRef nref;
    CHECK(!osprey_capture_address_ref(env, 0, &nref),
          "NULL target not capturable");
    CHECK(nref.valid == 0, "failed capture leaves zeroed locator");

    free_heap(env, &t, 0x400400);
    g_free(env);
}

/* Group 7: stale/freed heap target rejection. */
static void test_stale_target(void)
{
    reset_runtime();
    CPUArchState *env = g_malloc0(sizeof(CPUArchState));

    PtrTag t = make_heap(env, 0xa000, 32, 0x400200);
    free_heap(env, &t, 0x400400);

    OspreyRuntimeAddressRef ref;
    CHECK(!osprey_capture_address_ref(env, 0xa008, &ref),
          "freed heap rejected");
    CHECK(ref.valid == 0, "freed capture leaves zeroed locator");

    g_free(env);
}

/* Disabled capture is still a failed capture and must clear caller-owned
 * output so a reused record cannot retain a stale valid locator. */
static void test_disabled_capture_clears_output(void)
{
    OspreyRuntimeAddressRef address;
    OspreyRuntimeChunkRef chunk;
    memset(&address, 0xa5, sizeof(address));
    memset(&chunk, 0xa5, sizeof(chunk));

    osprey_collect_enabled = 0;
    CHECK(!osprey_capture_address_ref(NULL, 0x402008, &address),
          "disabled address capture rejected");
    CHECK(!osprey_capture_chunk_ref(NULL, 0x402008, 8, &chunk),
          "disabled chunk capture rejected");
    osprey_collect_enabled = 1;

    OspreyRuntimeAddressRef zero_address;
    OspreyRuntimeChunkRef zero_chunk;
    memset(&zero_address, 0, sizeof(zero_address));
    memset(&zero_chunk, 0, sizeof(zero_chunk));
    CHECK(memcmp(&address, &zero_address, sizeof(address)) == 0,
          "disabled address capture clears output");
    CHECK(memcmp(&chunk, &zero_chunk, sizeof(chunk)) == 0,
          "disabled chunk capture clears output");
}

/* Group 8: interval rejection matrix. */
static void test_interval_rejection(void)
{
    reset_runtime();
    CPUArchState *env = g_malloc0(sizeof(CPUArchState));
    PtrTag t = make_heap(env, 0xb000, 32, 0x400200);

    OspreyRuntimeChunkRef chunk;

    /* Zero width. */
    CHECK(!osprey_capture_chunk_ref(env, 0xb000, 0, &chunk),
          "zero width rejected");

    /* End overflow. */
    CHECK(!osprey_capture_chunk_ref(env, (target_ulong)-1, 2, &chunk),
          "end overflow rejected");

    /* Full-object interval valid; half-open end boundary. */
    CHECK(osprey_capture_chunk_ref(env, 0xb000, 32, &chunk),
          "full-object interval valid");
    CHECK(chunk.start.address.offset == 0 && chunk.size == 32,
          "full-object locator fields");
    CHECK(!osprey_capture_chunk_ref(env, 0xb018, 9, &chunk),
          "interval ending past object rejected");
    CHECK(!osprey_capture_chunk_ref(env, 0xb020, 1, &chunk),
          "one-past-end byte rejected");

    /* One-byte crossing into an unmapped neighbor: same as
     * one-past-end for a single byte. */
    CHECK(!osprey_capture_chunk_ref(env, 0xb020, 1, &chunk),
          "crossing out of instance rejected");

    free_heap(env, &t, 0x400400);
    g_free(env);
}

/* Cross-instance interval: both endpoints valid but different
 * instances -> rejected (identity reduction check). */
static void test_interval_cross_instance(int order)
{
    reset_runtime();
    CPUArchState *env = g_malloc0(sizeof(CPUArchState));

    /* Two adjacent heaps; an interval spanning both must be rejected. */
    PtrTag t1, t2;
    if (order == 0) {
        t1 = make_heap(env, 0xc000, 8, 0x400200);
        t2 = make_heap(env, 0xc008, 8, 0x400200);
    } else {
        t2 = make_heap(env, 0xc008, 8, 0x400200);
        t1 = make_heap(env, 0xc000, 8, 0x400200);
    }

    OspreyRuntimeChunkRef chunk;
    CHECK(!osprey_capture_chunk_ref(env, 0xc000, 16, &chunk),
          order ? "cross-instance interval rejected (order 1)"
                : "cross-instance interval rejected (order 0)");

    /* Reduction-to-site check: the two heaps share the site; if the
     * chunk locator carried only region identity it would accept this
     * span.  Individual endpoints remain distinct instances. */
    OspreyRuntimeAddressRef r1, r2;
    bool resolved = order == 0
        ? osprey_capture_address_ref(env, 0xc000, &r1) &&
          osprey_capture_address_ref(env, 0xc008, &r2)
        : osprey_capture_address_ref(env, 0xc008, &r2) &&
          osprey_capture_address_ref(env, 0xc000, &r1);
    CHECK(resolved, "adjacent heaps individually resolvable");
    CHECK(r1.instance_id != r2.instance_id, "adjacent heaps distinct");

    free_heap(env, &t1, 0x400400);
    free_heap(env, &t2, 0x400400);
    g_free(env);
}

static void test_capture_matrix(void)
{
    test_disabled_capture_clears_output();
    test_live_base_authority();
    test_cell_locators();
    test_recursive_frames();
    test_base_reuse();
    test_stale_target();
    test_interval_rejection();
    for (int order = 0; order < 2; order++) {
        test_two_live_heaps(order);
        test_pointer_target_locator(order);
        test_interval_cross_instance(order);
    }
}

/* ------------------------------------------------------------------ */
/* Record-level groups (snapshot.c compiled in)                        */
/* ------------------------------------------------------------------ */

/* Simulated guest memory: the parent's analysis path dereferences
 * record addresses through g2h(), and the pointer path validates
 * targets against g_snapshot.pages.  One host allocation backs the
 * low guest addresses used by the record tests; record addresses must
 * stay inside [TEST_GUEST_BASE, TEST_GUEST_BASE + TEST_GUEST_SPAN). */
#define TEST_GUEST_SPAN (2u * 1024u * 1024u)
#define TEST_GUEST_BASE 0x10000000u
static void *test_guest_mem = NULL;

static void setup_guest_memory(void)
{
    test_guest_mem = g_malloc0(TEST_GUEST_SPAN);
    guest_base = (unsigned long)test_guest_mem - TEST_GUEST_BASE;
    /* Register the pages as snapshot-writable so is_valid_address(x,
     * true) accepts pointer targets. */
    for (target_ulong page = 0; page < TEST_GUEST_SPAN;
         page += SNAPSHOT_PAGE_SIZE) {
        SnapshotPageInfo *info = g_malloc0(sizeof(SnapshotPageInfo));
        info->addr = TEST_GUEST_BASE + page;
        info->perms = PAGE_READ | PAGE_WRITE;
        info->data = (void *)((unsigned long)test_guest_mem + page);
        g_hash_table_insert(g_snapshot.pages,
                            GSIZE_TO_POINTER(TEST_GUEST_BASE + page), info);
    }
}

static void teardown_guest_memory(void)
{
    guest_base = 0;
    if (test_guest_mem != NULL) {
        g_free(test_guest_mem);
        test_guest_mem = NULL;
    }
    if (g_snapshot.pages != NULL) {
        /* The pages table has a NULL value destroy: free the infos. */
        GHashTableIter it;
        gpointer key, value;
        g_hash_table_iter_init(&it, g_snapshot.pages);
        while (g_hash_table_iter_next(&it, &key, &value)) {
            g_free(value);
        }
        g_hash_table_remove_all(g_snapshot.pages);
    }
}

/* Drive snapshot_read_access the way the symbolic helpers do: a
 * SnapshotMemAccess with the loaded value copied into .target. */
static SnapshotReadToken record_access(CPUArchState *env, uintptr_t addr,
                                       target_ulong value, int size,
                                       bool symbolic)
{
    SnapshotMemAccess ma;
    memset(&ma, 0, sizeof(ma));
    ma.addr = addr;
    ma.size = (uintptr_t)size;
    ma.symbolic_value = symbolic;
    ma.observed_valid = true;
    ma.successful_load = true;
    ma.pc = 0x400100;
    memcpy(ma.target, &value, sizeof(target_ulong));
    return snapshot_read_access(env, &ma);
}

/* Reset the child-side record state (statics of snapshot.c are directly
 * reachable in this translation unit). */
static void reset_shared_records(void)
{
    snapshot_mutation_read_witness_disarm();
    if (shared_trace_data != NULL) {
        memset(shared_trace_data, 0, sizeof(SharedTraceData));
    }
    /* There is no ordered_map_destroy in snapshot.c; free the entries
     * (the table owns them) and the containers. */
    if (g_read_access_pointers != NULL) {
        g_hash_table_destroy(g_read_access_pointers->table);
        g_queue_free(g_read_access_pointers->queue);
        g_free(g_read_access_pointers);
        g_read_access_pointers = NULL;
    }
    if (g_read_access_tainted_primitives != NULL) {
        g_hash_table_destroy(g_read_access_tainted_primitives->table);
        g_queue_free(g_read_access_tainted_primitives->queue);
        g_free(g_read_access_tainted_primitives);
        g_read_access_tainted_primitives = NULL;
    }
    snapshot_modification_manager_reset(false);
}

/* Group 9: record replacement at one raw cell with a different width.
 * The heap catalog lives inside the simulated guest span so both the
 * capture path and the parent's g2h() dereference resolve. */
static void test_record_width_replacement(void)
{
    reset_runtime();
    CPUArchState *env = g_malloc0(sizeof(CPUArchState));
    PtrTag t = make_heap(env, TEST_GUEST_BASE + 0x5000, 64, 0x400200);
    reset_shared_records();

    uintptr_t cell = TEST_GUEST_BASE + 0x5010;
    record_access(env, cell, 0, 8, true);
    CHECK(shared_trace_data->prim_idx == 1, "8-byte primitive recorded");
    CHECK(shared_trace_data->primitives[0].cell.start.valid == 1 &&
          shared_trace_data->primitives[0].cell.size == 8,
          "8-byte cell locator captured");
    CHECK(shared_trace_data->primitives[0].cell.start.address.offset == 0x10,
          "cell canonical offset");

    /* Same raw cell, 4-byte symbolic access: replacement updates both
     * width and locator consistently. */
    record_access(env, cell, 0, 4, true);
    CHECK(shared_trace_data->prim_idx == 1, "one record retained");
    CHECK(shared_trace_data->primitives[0].size == 4, "width replaced");
    CHECK(shared_trace_data->primitives[0].cell.size == 4,
          "locator width replaced consistently");

    /* Stale-locator check: retire the heap identity, then re-record at
     * the same cell.  The new record must carry NO stale locator. */
    free_heap(env, &t, 0x400400);
    record_access(env, cell, 0, 8, true);
    CHECK(shared_trace_data->primitives[0].cell.start.valid == 0,
          "stale identity leaves zeroed locator");

    reset_shared_records();
    g_free(env);
}

/* Group 10: pointer over primitive at one cell, then a later primitive
 * write at the same cell exercises the swap-removal path and the
 * moved-array back-reference repair.  The pointer writer itself does
 * NOT remove primitive records; the removal happens when a subsequent
 * primitive access finds a pointer entry at the aligned cell. */
static void test_pointer_over_primitive(void)
{
    reset_runtime();
    CPUArchState *env = g_malloc0(sizeof(CPUArchState));
    PtrTag target_heap = make_heap(env, TEST_GUEST_BASE + 0x6000, 64,
                                   0x400200);
    /* A second heap hosts the pointer cell so the cell locator has a
     * live instance of its own (distinct from the target instance). */
    PtrTag cell_heap = make_heap(env, TEST_GUEST_BASE + 0x6800, 64,
                                 0x400300);
    reset_shared_records();

    uintptr_t cell = TEST_GUEST_BASE + 0x6820;
    target_ulong target = TEST_GUEST_BASE + 0x6020;

    /* 1. Primitive at a cell. */
    record_access(env, cell, 0, 8, true);
    CHECK(shared_trace_data->prim_idx == 1, "primitive first");

    /* 2. Pointer access at the same cell: records a pointer.  The
     * primitive record stays until the next primitive write finds the
     * pointer entry (removal happens on the primitive path). */
    record_access(env, cell, target, 8, false);
    CHECK(shared_trace_data->ptr_idx == 1, "pointer recorded");
    CHECK(shared_trace_data->pointers[0].cell.start.valid == 1 &&
              shared_trace_data->pointers[0].cell.start.prov_object_id ==
                  cell_heap.object_id,
          "pointer cell locator from cell instance");
    CHECK(shared_trace_data->pointers[0].target_ref.valid == 1 &&
          shared_trace_data->pointers[0].target_ref.prov_object_id ==
              target_heap.object_id,
          "target locator identity");
    CHECK(shared_trace_data->pointers[0].target_ref.raw == target,
          "target locator raw");
    CHECK(shared_trace_data->pointers[0].cell.start.instance_id !=
              shared_trace_data->pointers[0].target_ref.instance_id,
          "cell and target instances distinct");

    /* 3. Add five primitives at distinct cells (fills the array and
     * sets up the swap-removal move). */
    for (uintptr_t a = 0; a < 40; a += 8) {
        record_access(env, TEST_GUEST_BASE + 0x7100 + a, 0, 8, true);
    }
    CHECK(shared_trace_data->prim_idx == 6,
          "primitives recorded (stale one not yet removed)");

    /* 4. Primitive write at the pointer cell: the pointer entry
     * suppresses it and removes the stale primitive via swap-removal
     * (moves the last primitive into its slot, repairs the moved
     * back-reference). */
    record_access(env, cell, 0, 8, true);
    CHECK(shared_trace_data->prim_idx == 5,
          "primitive at pointer cell removed by swap-removal");

    /* All pointer records keep consistent locators after the moves. */
    for (uint32_t i = 0; i < shared_trace_data->ptr_idx; i++) {
        PointerAccess *p = &shared_trace_data->pointers[i];
        if (p->cell.start.valid) {
            CHECK(p->cell.size == 8, "pointer locator width");
            CHECK(p->target_ref.valid == 1 &&
                      p->target_ref.prov_object_id ==
                          target_heap.object_id,
                  "pointer target locator");
        }
    }
    /* No primitive record retained at the pointer cell. */
    for (uint32_t i = 0; i < shared_trace_data->prim_idx; i++) {
        PrimitiveAccess *p = &shared_trace_data->primitives[i];
        CHECK(p->addr != cell, "no stale primitive at pointer cell");
    }

    free_heap(env, &target_heap, 0x400400);
    free_heap(env, &cell_heap, 0x400400);
    reset_shared_records();
    g_free(env);
}

/* Group 11: exact-at-cap records, LRU recycling, and the defensive
 * over-cap path.  The defensive branch calls exit_with_status(1), so
 * it runs in a forked child; the sticky flag lives in MAP_SHARED
 * memory and survives into the parent. */
static void test_at_cap_sticky(void)
{
    reset_runtime();
    CPUArchState *env = g_malloc0(sizeof(CPUArchState));
    reset_shared_records();

    /* Fill exactly to capacity. */
    for (int i = 0; i < MAX_PRIMITIVE_ACCESS; i++) {
        record_access(env, (uintptr_t)(TEST_GUEST_BASE + 0x8000 +
                                       8 * (uintptr_t)i), 0, 8, true);
    }
    CHECK(shared_trace_data->prim_idx == MAX_PRIMITIVE_ACCESS,
          "exactly at cap");
    CHECK(shared_trace_data->prim_overflow == 0, "no overflow at cap");

    /* One more distinct cell: LRU recycles the oldest shared_index, so
     * the counter stays at cap and nothing overflows. */
    record_access(env, (uintptr_t)(TEST_GUEST_BASE + 0x8000 - 8), 0, 8,
                  true);
    CHECK(shared_trace_data->prim_idx == MAX_PRIMITIVE_ACCESS,
          "index bounded after LRU recycling");
    CHECK(shared_trace_data->prim_overflow == 0,
          "LRU recycling does not set the sticky flag");

    /* Start a fresh record set for the defensive path: an ordered-map
     * entry whose shared_index points past the array (== MAX) trips
     * the writer's out-of-range branch, which sets the sticky flag and
     * exits.  Run it in a forked child while the queue is BELOW cap:
     * an LRU pop at cap would overwrite the injected shared_index
     * before the writer sees it. */
    reset_shared_records();
    CHECK(g_read_access_tainted_primitives == NULL,
          "record set cleared before defensive-path fork");
    pid_t pid = fork();
    CHECK(pid >= 0, "fork for defensive path");
    if (pid == 0) {
        if (g_read_access_tainted_primitives == NULL) {
            g_read_access_tainted_primitives =
                ordered_map_init(MAX_PRIMITIVE_ACCESS);
        }
        OrderedMapEntry *entry = g_new(OrderedMapEntry, 1);
        memset(entry, 0, sizeof(*entry));
        entry->key = TEST_GUEST_BASE + 0x9000;
        entry->shared_index = MAX_PRIMITIVE_ACCESS; /* out of range */
        g_hash_table_insert(g_read_access_tainted_primitives->table,
                            GSIZE_TO_POINTER(entry->key), entry);
        g_queue_push_tail(g_read_access_tainted_primitives->queue, entry);
        entry->node = g_read_access_tainted_primitives->queue->tail;
        record_access(env, entry->key, 0, 8, true);
        _exit(0); /* not reached: exit_with_status(1) fires first */
    }
    int wstatus = 0;
    CHECK(waitpid(pid, &wstatus, 0) == pid, "child reaped");
    CHECK(WIFEXITED(wstatus) && WEXITSTATUS(wstatus) == 1,
          "defensive path exits without a signal");
    CHECK(shared_trace_data->prim_overflow == 1,
          "defensive path sets sticky flag");

    /* A corrupted UINT32_MAX count must not become a negative signed
     * index and write before the fixed array. */
    reset_shared_records();
    pid = fork();
    CHECK(pid >= 0, "fork for extreme count");
    if (pid == 0) {
        shared_trace_data->prim_idx = UINT32_MAX;
        record_access(env, TEST_GUEST_BASE + 0x9010, 0, 8, true);
        _exit(0);
    }
    wstatus = 0;
    CHECK(waitpid(pid, &wstatus, 0) == pid, "extreme-count child reaped");
    CHECK(WIFEXITED(wstatus) && WEXITSTATUS(wstatus) == 1,
          "extreme count exits without out-of-bounds write");
    CHECK(shared_trace_data->prim_idx == UINT32_MAX,
          "writer does not advance corrupt count");
    CHECK(shared_trace_data->prim_overflow == 1,
          "extreme count sets sticky flag");

    reset_shared_records();
    pid = fork();
    CHECK(pid >= 0, "fork for extreme pointer count");
    if (pid == 0) {
        shared_trace_data->ptr_idx = UINT32_MAX;
        record_access(env, TEST_GUEST_BASE + 0x9018,
                      TEST_GUEST_BASE + 0x100, 8, false);
        _exit(0);
    }
    wstatus = 0;
    CHECK(waitpid(pid, &wstatus, 0) == pid,
          "extreme-pointer-count child reaped");
    CHECK(WIFEXITED(wstatus) && WEXITSTATUS(wstatus) == 1,
          "extreme pointer count exits without out-of-bounds write");
    CHECK(shared_trace_data->ptr_idx == UINT32_MAX,
          "pointer writer does not advance corrupt count");
    CHECK(shared_trace_data->ptr_overflow == 1,
          "extreme pointer count sets sticky flag");

    /* Removal from a corrupt empty record set must not underflow the
     * published count. */
    reset_shared_records();
    g_read_access_tainted_primitives =
        ordered_map_init(MAX_PRIMITIVE_ACCESS);
    OrderedMapEntry *entry = ordered_map_insert(
        g_read_access_tainted_primitives, TEST_GUEST_BASE + 0x9020, NULL);
    entry->shared_index = 0;
    remove_read_access_primitive(entry->key);
    CHECK(shared_trace_data->prim_idx == 0,
          "corrupt removal does not underflow count");
    CHECK(shared_trace_data->prim_overflow == 1,
          "corrupt removal sets sticky flag");

    reset_shared_records();
    g_free(env);
}

/* Group 10: read-event tokens.  Identity is epoch/lane/slot/access id, never
 * raw address, so replacement, lane change, or slot movement invalidates an
 * older token and finalization must abstain rather than attach symbolic
 * metadata to the wrong record. */
static void test_read_token_identity(void)
{
    reset_runtime();
    CPUArchState *env = g_malloc0(sizeof(CPUArchState));
    reset_shared_records();

    uintptr_t a = TEST_GUEST_BASE + 0xa000;
    uintptr_t b = TEST_GUEST_BASE + 0xa100;
    uint64_t epoch = ++shared_trace_data->run_epoch;

    target_ulong value = 0x0000000011223344ULL;
    SnapshotReadToken t1 = record_access(env, a, value, 4, true);
    CHECK(t1.valid == 1 && t1.lane == SNAPSHOT_READ_LANE_PRIMITIVE &&
          t1.slot == 0 && t1.run_epoch == epoch,
          "primitive read returns a valid event token");
    CHECK(shared_trace_data->primitives[0].observed_read_valid == 1 &&
          memcmp(shared_trace_data->primitives[0].observed_read_bytes,
                 &value, 4) == 0,
          "record captures the exact child bytes at that width");
    CHECK(shared_trace_data->primitives[0].expr_index == -1 &&
          shared_trace_data->primitives[0].query_index == -1,
          "record starts without finalized symbolic indexes");

    CHECK(snapshot_finalize_read_token(t1, 40, 3, SNAPSHOT_ROOT_ZEXT),
          "finalizing the live token attaches its scalar metadata");
    CHECK(shared_trace_data->primitives[0].expr_index == 40 &&
          shared_trace_data->primitives[0].query_index == 3 &&
          shared_trace_data->primitives[0].root_extension ==
              SNAPSHOT_ROOT_ZEXT,
          "finalized indexes and extension are observable");

    /* Replacement at the same address changes the access id: the old token
     * no longer names the record and must not overwrite it. */
    SnapshotReadToken t2 = record_access(env, a, 0x55, 4, true);
    CHECK(t2.access_id != t1.access_id,
          "replacement issues a fresh access id");
    CHECK(shared_trace_data->primitives[0].expr_index == -1 &&
          shared_trace_data->primitives[0].query_index == -1 &&
          shared_trace_data->primitives[0].observed_read_valid == 1 &&
          shared_trace_data->primitives[0].observed_read_bytes[0] == 0x55,
          "replacement resets symbolic metadata and keeps new bytes");
    CHECK(!snapshot_finalize_read_token(t1, 41, 4, SNAPSHOT_ROOT_ZEXT),
          "stale token is rejected after replacement");
    CHECK(shared_trace_data->primitives[0].expr_index == -1,
          "stale finalization leaves the live record untouched");

    /* Width change is the same record identity only when the access id
     * matches; recording a different width reissues it. */
    SnapshotReadToken t3 = record_access(env, a, 0x77, 8, true);
    CHECK(!snapshot_finalize_read_token(t2, 42, 5, SNAPSHOT_ROOT_IDENTITY),
          "token is rejected after a width change");
    CHECK(snapshot_finalize_read_token(t3, 42, 5, SNAPSHOT_ROOT_IDENTITY),
          "current token finalizes after the width change");
    CHECK(shared_trace_data->primitives[0].size == 8 &&
          shared_trace_data->primitives[0].root_extension ==
              SNAPSHOT_ROOT_IDENTITY,
          "identity extension matches the machine-width load");

    /* Epoch change invalidates every token from the previous run. */
    shared_trace_data->run_epoch = epoch + 1;
    CHECK(!snapshot_finalize_read_token(t3, 43, 6, SNAPSHOT_ROOT_IDENTITY),
          "token is rejected across an epoch change");
    shared_trace_data->run_epoch = epoch;

    /* A non-retained read (not symbolic, non-pointer value) yields an
     * invalid token that can never finalize. */
    SnapshotReadToken none = record_access(env, b, 0x1234, 4, false);
    CHECK(none.valid == 0, "unretained read returns an invalid token");
    CHECK(!snapshot_finalize_read_token(none, 44, 7, SNAPSHOT_ROOT_ZEXT),
          "invalid token never finalizes");

    /* Out-of-range indexes are rejected before any record is touched. */
    SnapshotReadToken t4 = record_access(env, b, 0x9999, 4, true);
    CHECK(!snapshot_finalize_read_token(t4, -1, 7, SNAPSHOT_ROOT_ZEXT) &&
          !snapshot_finalize_read_token(t4, 44, -1, SNAPSHOT_ROOT_ZEXT) &&
          !snapshot_finalize_read_token(t4, 44, 7,
                                        (SnapshotRootExtension)7),
          "negative indexes and unknown extensions are rejected");
    CHECK(shared_trace_data->primitives[1].expr_index == -1,
          "rejected finalization leaves the record unchanged");

    /* Pointer-lane reads carry their own lane and finalize into their own
     * record; lane eligibility for symbolic advice is enforced later, by the
     * baseline copy, not here. */
    target_ulong ptr_target = TEST_GUEST_BASE + 0x10;
    SnapshotReadToken tp = record_access(env, b, ptr_target, 8, true);
    CHECK(tp.valid == 1 && tp.lane == SNAPSHOT_READ_LANE_POINTER,
          "pointer-valued read returns a pointer-lane token");
    CHECK(snapshot_finalize_read_token(tp, 50, 8, SNAPSHOT_ROOT_IDENTITY) &&
          shared_trace_data->pointers[tp.slot].expr_index == 50 &&
          shared_trace_data->pointers[tp.slot].query_index == 8 &&
          shared_trace_data->pointers[tp.slot].observed_read_valid == 1,
          "pointer-lane token finalizes into its own record");
    /* A primitive token must never be applied to the pointer lane: the lanes
     * are distinct record arrays and a mismatched lane abstains. */
    SnapshotReadToken crossed = t4;
    crossed.slot = tp.slot;
    CHECK(!snapshot_finalize_read_token(crossed, 51, 9,
                                        SNAPSHOT_ROOT_IDENTITY),
          "a primitive token cannot finalize against the pointer lane");

    g_free(env);
}

/* The B1 witness is a scalar exact-event diagnostic.  It reads only the
 * concrete bytes supplied by a successful load event and is independent of
 * whether the symbolic shadow survived to that load. */
static void test_mutation_read_witness_identity(void)
{
    CPUArchState *env = g_malloc0(sizeof(*env));
    SnapshotMutationBaseline baseline = {0};
    SnapshotMutationBaselineEntry entry = {0};
    SnapshotMutationPlan plan = {0};
    SnapshotMutationWrite write = {0};
    const uintptr_t cell = TEST_GUEST_BASE + 0xa200;
    const uintptr_t other = TEST_GUEST_BASE + 0xa208;
    const uint64_t baseline_epoch = 77;
    const uint32_t expected_value = 0x1000;

    reset_shared_records();
    baseline.run_epoch = baseline_epoch;
    baseline.entry_count = 1;
    baseline.entries = &entry;
    entry.token.run_epoch = baseline_epoch;
    entry.token.source_ordinal = 0;
    entry.lane = SNAPSHOT_MUTATION_LANE_PRIMITIVE;
    entry.source_kind = SNAPSHOT_MUTATION_SOURCE_PRIMITIVE;
    entry.access_id = 0;
    entry.pc = 0x400100;
    entry.addr = cell;
    entry.size = sizeof(expected_value);
    entry.observed_read_valid = true;
    entry.observed_read_bytes[0] = 1;
    write.kind = SNAPSHOT_MUTATION_BYTES;
    write.addr = cell;
    write.size = sizeof(expected_value);
    memcpy(write.value, &expected_value, sizeof(expected_value));
    plan.advisor_id = 1;
    plan.num_mods = 1;
    plan.mods = &write;
    snapshot_mutation_baseline = &baseline;
    shared_trace_data->run_epoch = 100;
    snapshot_mutation_plan_set_source(
        &plan, &baseline, entry.token,
        SNAPSHOT_MUTATION_SEED_OBSERVED_READ, true, 42);
    snapshot_mutation_read_witness_arm(&plan);

    /* A concrete retained load (symbolic_value=false) still proves exactly
     * the candidate bytes; witness matching cannot depend on taint. */
    SnapshotReadToken token = record_access(env, cell, expected_value, 4,
                                            false);
    CHECK(token.valid == 0 &&
          __atomic_load_n(&shared_trace_data->mutation_read_witness.state,
                          __ATOMIC_ACQUIRE) ==
              SNAPSHOT_MUTATION_READ_WITNESS_MATCHED_VALUE,
          "successful untainted load witnesses exact planned value");
    CHECK(shared_trace_data->prim_idx == 0,
          "witness does not retain a new symbolic read record");
    uint8_t duplicate_bytes[sizeof(expected_value)];
    memcpy(duplicate_bytes, &expected_value, sizeof(duplicate_bytes));
    snapshot_mutation_read_witness_observe(
        SNAPSHOT_MUTATION_LANE_PRIMITIVE, 0, entry.pc, (target_ulong)cell,
        sizeof(expected_value), 100, duplicate_bytes);
    CHECK(__atomic_load_n(&shared_trace_data->mutation_read_witness.state,
                          __ATOMIC_ACQUIRE) ==
              SNAPSHOT_MUTATION_READ_WITNESS_AMBIGUOUS,
          "duplicate exact event identity is ambiguous rather than positive");

    snapshot_mutation_baseline = NULL;
    reset_shared_records();
    snapshot_mutation_baseline = &baseline;
    shared_trace_data->run_epoch = 101;
    snapshot_mutation_read_witness_arm(&plan);
    (void)record_access(env, cell, 7, 4, false);
    CHECK(__atomic_load_n(&shared_trace_data->mutation_read_witness.state,
                          __ATOMIC_ACQUIRE) ==
              SNAPSHOT_MUTATION_READ_WITNESS_DIFFERENT_VALUE,
          "overwritten bytes report different-value rather than use");

    /* A same-PC event before the target read shifts its lane counter.  The
     * second same-PC access must not match by PC/address alone. */
    snapshot_mutation_baseline = NULL;
    reset_shared_records();
    snapshot_mutation_baseline = &baseline;
    shared_trace_data->run_epoch = 102;
    snapshot_mutation_read_witness_arm(&plan);
    (void)record_access(env, other, expected_value, 4, false);
    (void)record_access(env, cell, expected_value, 4, false);
    CHECK(shared_trace_data->prim_access_cnt == 2 &&
          __atomic_load_n(&shared_trace_data->mutation_read_witness.state,
                          __ATOMIC_ACQUIRE) ==
              SNAPSHOT_MUTATION_READ_WITNESS_UNKNOWN,
          "repeated PC with shifted event ID remains unknown");

    /* A descriptor from a stale frozen epoch cannot arm, and a live child
     * event from a different representative epoch cannot match an armed one. */
    snapshot_mutation_baseline = NULL;
    reset_shared_records();
    snapshot_mutation_baseline = &baseline;
    shared_trace_data->run_epoch = 103;
    SnapshotMutationReadWitnessDescriptor saved_witness = plan.read_witness;
    plan.read_witness.baseline_epoch = baseline_epoch - 1;
    snapshot_mutation_read_witness_arm(&plan);
    (void)record_access(env, cell, expected_value, 4, false);
    CHECK(!snapshot_child_read_witness_armed &&
          __atomic_load_n(&shared_trace_data->mutation_read_witness.state,
                          __ATOMIC_ACQUIRE) ==
              SNAPSHOT_MUTATION_READ_WITNESS_UNKNOWN,
          "stale baseline epoch cannot arm a witness");
    plan.read_witness = saved_witness;

    snapshot_mutation_baseline = NULL;
    reset_shared_records();
    snapshot_mutation_baseline = &baseline;
    shared_trace_data->run_epoch = 104;
    snapshot_mutation_read_witness_arm(&plan);
    shared_trace_data->run_epoch++;
    (void)record_access(env, cell, expected_value, 4, false);
    CHECK(__atomic_load_n(&shared_trace_data->mutation_read_witness.state,
                          __ATOMIC_ACQUIRE) ==
              SNAPSHOT_MUTATION_READ_WITNESS_UNKNOWN,
          "stale representative epoch cannot match an event");

    /* A new representative clears shared and child-local witness state and
     * restarts its lane event counters and record cursors: cumulative
     * cursors would exhaust the fixed lane arrays across a long sweep and
     * kill later children in the over-cap guard. */
    snapshot_mutation_baseline = NULL;
    reset_shared_records();
    snapshot_mutation_baseline = &baseline;
    shared_trace_data->run_epoch = 105;
    snapshot_mutation_read_witness_arm(&plan);
    (void)record_access(env, cell, expected_value, 4, false);
    shared_trace_data->prim_idx = 7;
    shared_trace_data->ptr_idx = 3;
    snapshot_prepare_mutation_epoch();
    CHECK(!snapshot_child_read_witness_armed &&
          shared_trace_data->prim_access_cnt == 0 &&
          shared_trace_data->prim_idx == 0 &&
          shared_trace_data->ptr_idx == 0 &&
          __atomic_load_n(&shared_trace_data->mutation_read_witness.state,
                          __ATOMIC_ACQUIRE) ==
              SNAPSHOT_MUTATION_READ_WITNESS_UNKNOWN,
          "representative reset clears witness and access counters");
    (void)record_access(env, cell, expected_value, 4, false);
    CHECK(__atomic_load_n(&shared_trace_data->mutation_read_witness.state,
                          __ATOMIC_ACQUIRE) ==
              SNAPSHOT_MUTATION_READ_WITNESS_UNKNOWN,
          "previous representative witness is not reused");

    snapshot_mutation_read_witness_disarm();
    snapshot_mutation_baseline = NULL;
    g_free(env);
}

/* A valid bounded record whose locator is unavailable must retain the
 * existing generic mutation descriptors and order. */
static void test_generic_without_locator(void)
{
    reset_runtime();
    CPUArchState *env = g_malloc0(sizeof(CPUArchState));
    reset_shared_records();

    uintptr_t cell = TEST_GUEST_BASE + 0x9800;
    osprey_collect_enabled = 0;
    record_access(env, cell, 0, 8, true);
    osprey_collect_enabled = 1;
    CHECK(shared_trace_data->prim_idx == 1,
          "generic-only record retained");
    CHECK(shared_trace_data->primitives[0].cell.start.valid == 0,
          "generic-only record has no locator");
    shared_trace_data->exit_info.valid = 1;

    ArgumentInfo arg_info[1] = {{0, "rax", 0, NULL}};
    int remaining = analyze_collected_data(arg_info, 0);
    CHECK(mod_manager != NULL && mod_manager->current != NULL,
          "generic-only record selects a candidate");
    if (mod_manager != NULL && mod_manager->current != NULL) {
        SnapshotMutationWrite *candidate = &mod_manager->current->mods[0];
        CHECK(candidate->addr == cell && candidate->size == 8 &&
              candidate->kind == SNAPSHOT_MUTATION_BYTES,
              "generic-only descriptor unchanged");
        CHECK(g_queue_get_length(mod_manager->modifications) == 1 &&
              remaining == 2,
              "generic-only candidate order/count unchanged");
    }

    reset_shared_records();
    g_free(env);
}

/* Group 12: parent sort/traversal uses only a validated count.  An
 * over-cap count does not identify an initialized prefix, so the parent
 * must reject that array entirely rather than sort or synthesize generic
 * candidates from zeroed/unpublished slots. */
static void test_parent_count_clamp(void)
{
    pid_t pid = fork();
    if (pid == 0) {
        _exit(snapshot_mutation_baseline_build(NULL, NULL, 0) == NULL ? 0 : 2);
    }
    int status = 0;
    CHECK(pid > 0 && waitpid(pid, &status, 0) == pid &&
              WIFEXITED(status) && WEXITSTATUS(status) == 0,
          "missing observation view is rejected without a crash");
    reset_runtime();
    CPUArchState *env = g_malloc0(sizeof(CPUArchState));
    reset_shared_records();

    uintptr_t base = TEST_GUEST_BASE + 0xa000;
    record_access(env, base, 0, 8, true);
    record_access(env, base + 8, 0, 8, true);
    record_access(env, base + 0x10, 0, 8, true);
    CHECK(shared_trace_data->prim_idx == 3, "three records");

    /* Simulate a corrupted counter plus the sticky overflow flag.  The
     * three real records are no longer distinguishable from an invented
     * prefix, so the parent must consume none of this array. */
    shared_trace_data->prim_idx = MAX_PRIMITIVE_ACCESS + 7;
    shared_trace_data->prim_overflow = 1;
    shared_trace_data->exit_info.valid = 1;

    ArgumentInfo arg_info[1] = {{0, "rax", 0, NULL}};
    int remaining = analyze_collected_data(arg_info, 0);

    CHECK(mod_manager == NULL && mutation_analysis_started,
          "empty corrupt input destroys the exhausted manager");
    CHECK(remaining == 0, "corrupt count reports no remaining work");
    CHECK(g_read_access_tainted_primitives_all == NULL ||
              g_hash_table_size(g_read_access_tainted_primitives_all) == 0,
          "corrupt count traverses no primitive records");

    reset_shared_records();
    g_free(env);
}

/* ------------------------------------------------------------------ */
/* Stage 7.3 owned-plan groups                                         */
/* ------------------------------------------------------------------ */

static void free_plan_queue(GQueue *queue)
{
    if (queue != NULL) {
        g_queue_free_full(queue, (GDestroyNotify)snapshot_mutation_free);
    }
}

typedef struct MutationTypedFixture {
    OspreyContext *ctx;
    OspreyContext *previous_ctx;
    OspreyMutationModel model;
    OspreyMutationEntry entry;
    OspreyRuntimeChunkRef cell;
    OspreyRuntimeAddressRef target;
    OspreyRegionId global_region;
    OspreyRegionId target_region;
} MutationTypedFixture;

static OspreyRegionId mutation_region(OspreyRegionKind kind, uint64_t site)
{
    OspreyRegionId region;
    memset(&region, 0, sizeof(region));
    region.kind = kind;
    region.site_offset = site;
    return region;
}

static OspreyAddress mutation_address(OspreyRegionId region, int64_t offset)
{
    OspreyAddress address;
    memset(&address, 0, sizeof(address));
    address.region = region;
    address.offset = offset;
    return address;
}

static OspreyChunk mutation_chunk(OspreyRegionId region, int64_t offset,
                                  uint64_t size)
{
    OspreyChunk chunk;
    memset(&chunk, 0, sizeof(chunk));
    chunk.address = mutation_address(region, offset);
    chunk.size = size;
    return chunk;
}

static void mutation_append_instance(OspreyContext *ctx,
                                     OspreyRegionId region,
                                     uint64_t instance_id,
                                     uint64_t raw_base, uint64_t raw_min,
                                     uint64_t raw_max, uint64_t object_id,
                                     uint32_t generation)
{
    OspreyRegionInstance instance;
    memset(&instance, 0, sizeof(instance));
    instance.region = region;
    instance.instance_id = instance_id;
    instance.raw_base = raw_base;
    instance.raw_min = raw_min;
    instance.raw_max = raw_max;
    instance.prov_object_id = object_id;
    instance.prov_generation = generation;
    instance.sample_support = 1;
    g_array_append_val(ctx->region_instances, instance);
}

static void mutation_typed_fixture_init(MutationTypedFixture *fixture,
                                        uint64_t extent)
{
    OspreyConfig config;
    memset(&config, 0, sizeof(config));
    config.enabled = true;
    config.analysis_mode = OSPREY_ANALYSIS_MODE_MUTATION;
    config.shared_bytes = 1u << 20;
    config.max_facts = 1024;
    config.max_chunks_per_region = 128;
    config.max_candidates_per_kind_region = 4096;
    config.max_variables = 1024;
    config.max_factors = 4096;
    config.max_exact_clique_vars = 20;
    config.max_exact_table_bytes = 1u << 20;
    config.max_bp_table_bytes = 1u << 20;
    config.report_threshold = 0.6;

    memset(fixture, 0, sizeof(*fixture));
    fixture->previous_ctx = g_osprey_ctx;
    fixture->ctx = osprey_new(&config);
    fixture->global_region = mutation_region(OSPREY_REGION_GLOBAL, 0);
    fixture->target_region = mutation_region(OSPREY_REGION_HEAP_SITE, 0x400);

    mutation_append_instance(fixture->ctx, fixture->global_region, 0,
                             TEST_GUEST_BASE, TEST_GUEST_BASE,
                             TEST_GUEST_BASE + TEST_GUEST_SPAN, 0, 0);
    mutation_append_instance(fixture->ctx, fixture->target_region, 7,
                             TEST_GUEST_BASE + 0x5000,
                             TEST_GUEST_BASE + 0x5000,
                             TEST_GUEST_BASE + 0x6000, 0xabc, 3);

    fixture->entry.cell = mutation_chunk(fixture->global_region, 0xb000,
                                          sizeof(target_ulong));
    fixture->entry.target_base = mutation_address(fixture->target_region, 0);
    fixture->entry.extent = extent;
    fixture->entry.support = 1;
    fixture->entry.ordinal = 0;
    fixture->entry.kind = OSPREY_MUTATION_AGGREGATE_STRUCT;

    fixture->model.version = OSPREY_MUTATION_MODEL_VERSION;
    fixture->model.entry_count = 1;
    fixture->model.publication_valid = 1;
    fixture->model.entries = &fixture->entry;

    fixture->cell.start.address = fixture->entry.cell.address;
    fixture->cell.start.raw = TEST_GUEST_BASE + 0xb000;
    fixture->cell.start.instance_id = 0;
    fixture->cell.start.valid = 1;
    fixture->cell.size = sizeof(target_ulong);

    fixture->target.address = fixture->entry.target_base;
    fixture->target.raw = TEST_GUEST_BASE + 0x5000;
    fixture->target.instance_id = 7;
    fixture->target.prov_object_id = 0xabc;
    fixture->target.prov_generation = 3;
    fixture->target.valid = 1;

    fixture->ctx->mutation_model = &fixture->model;
    fixture->ctx->mutation_model_ready = true;
    fixture->ctx->mutation_runtime_ready = false;
    fixture->ctx->tx_status = OSPREY_OK;
    fixture->ctx->tx_model_ready = true;
    g_osprey_ctx = fixture->ctx;
    CHECK(osprey_runtime_index_build(fixture->ctx),
          "typed mutation runtime index builds");
    CHECK(osprey_runtime_mutation_prepare(fixture->ctx),
          "typed mutation compact publication validates");
}

static void mutation_typed_fixture_free(MutationTypedFixture *fixture)
{
    if (fixture->ctx == NULL) return;
    fixture->ctx->mutation_model = NULL;
    fixture->ctx->mutation_model_ready = false;
    fixture->ctx->mutation_runtime_ready = false;
    fixture->ctx->tx_model_ready = false;
    osprey_free(fixture->ctx);
    fixture->ctx = NULL;
    g_osprey_ctx = fixture->previous_ctx;
    osprey_ctx_ref_set(fixture->previous_ctx);
    fixture->previous_ctx = NULL;
}

static void test_owned_generic_plan_parity(void)
{
    static const uint32_t widths[] = {1, 2, 3, 4, 8};
    for (size_t wi = 0; wi < G_N_ELEMENTS(widths); wi++) {
        MutationCandidate source;
        memset(&source, 0x5a, sizeof(source));
        source.addr = wi == 0 ? 3 : TEST_GUEST_BASE + 0xa800 + wi * 8;
        source.size = widths[wi];
        source.kind = 0;
        source.expr = (Expr *)(uintptr_t)0x1234;
        MutationCandidate before = source;
        GQueue *queue = g_queue_new();

        snapshot_mutation_test_set_alloc_fail_after(-1);
        bool queued = add_modification_primitive(queue, &source);
        CHECK(queued, "generic plan batch queued");
        CHECK(memcmp(&source, &before, sizeof(source)) == 0,
              "generic planning leaves source unchanged");
        CHECK(g_queue_get_length(queue) == (widths[wi] == 3 ? 1 : 3),
              "generic plan count matches legacy order");

        uint32_t ordinal = 0;
        for (GList *node = queue->head; node != NULL; node = node->next) {
            SnapshotMutationPlan *modification = node->data;
            CHECK(modification->num_mods == 1,
                  "generic queue entries have one owned write");
            SnapshotMutationWrite *write = &modification->mods[0];
            CHECK(write->kind == SNAPSHOT_MUTATION_BYTES &&
                  write->addr == source.addr && write->size == source.size &&
                  write->expr_index == -1 && write->query_index == -1 &&
                  write->target.bytes == NULL &&
                  write->target.extent == 0,
                  "generic plan descriptor is private and inactive-target clean");
            if (source.size == 3) {
                uint8_t expected[sizeof(source.value)];
                memcpy(expected, source.value, sizeof(expected));
                flip_bits(expected, source.size);
                CHECK(memcmp(write->value, expected, sizeof(expected)) == 0,
                      "default-width plan preserves bit-flip bytes");
            } else if (ordinal == 0) {
                uint8_t expected[sizeof(source.value)];
                memcpy(expected, source.value, sizeof(expected));
                memset(expected, 0, source.size);
                CHECK(memcmp(write->value, expected, sizeof(expected)) == 0,
                      "zero plan bytes match source width");
            } else if (ordinal == 1) {
                uint8_t expected[sizeof(source.value)];
                memcpy(expected, source.value, sizeof(expected));
                memset(expected, 0, source.size);
                expected[0] = 1;
                CHECK(memcmp(write->value, expected, sizeof(expected)) == 0,
                      "one plan bytes match source width");
            } else {
                uint8_t expected[sizeof(source.value)];
                memcpy(expected, source.value, sizeof(expected));
                /* Preserve the legacy descriptors, not the intended
                 * algorithm: the old one-byte path flipped a zeroed
                 * working value, and the old two-byte path flipped the
                 * value after replacing it with one. */
                if (source.size == 1) {
                    expected[0] = 0;
                } else if (source.size == 2) {
                    expected[0] = 1;
                    expected[1] = 0;
                }
                flip_bits(expected, source.size);
                CHECK(memcmp(write->value, expected, sizeof(expected)) == 0,
                      "bit-flip plan preserves legacy descriptor");
            }
            ordinal++;
        }
        free_plan_queue(queue);
    }
}

static void test_owned_generic_boundary_parity(void)
{
    static const struct {
        uint32_t size;
        uint64_t original;
        uint32_t count;
        uint64_t expected[3];
    } cases[] = {
        {1, 0, 2, {1, UINT8_MAX}},
        {1, 1, 2, {0, UINT8_MAX}},
        {2, 0, 2, {1, UINT16_MAX - 1}},
        {2, 1, 2, {0, UINT16_MAX - 1}},
        {3, 0x030201, 1, {0xfcfdfe}},
        {4, 0, 2, {1, UINT32_MAX}},
        {4, 1, 2, {0, UINT32_MAX - 1}},
        {8, 0, 2, {1, UINT64_MAX}},
        {8, 1, 2, {0, UINT64_MAX - 1}},
    };

    for (size_t ci = 0; ci < G_N_ELEMENTS(cases); ci++) {
        MutationCandidate source = {0};
        source.addr = TEST_GUEST_BASE + 0xaa00 + ci * 8;
        source.size = cases[ci].size;
        source.expr = (Expr *)(uintptr_t)(0x2000 + ci);
        memcpy(source.value, &cases[ci].original, source.size);
        MutationCandidate before = source;
        GQueue *queue = g_queue_new();

        CHECK(add_modification_primitive(queue, &source),
              "boundary generic batch queued");
        CHECK(memcmp(&source, &before, sizeof(source)) == 0,
              "boundary generic source remains immutable");
        CHECK(g_queue_get_length(queue) == cases[ci].count,
              "boundary generic plan count matches legacy");

        uint32_t ordinal = 0;
        for (GList *node = queue->head; node != NULL; node = node->next) {
            SnapshotMutationPlan *modification = node->data;
            uint8_t expected[sizeof(target_ulong)] = {0};
            memcpy(expected, &cases[ci].expected[ordinal], source.size);
            CHECK(modification->num_mods == 1 &&
                  modification->mods[0].kind == SNAPSHOT_MUTATION_BYTES &&
                  modification->mods[0].size == source.size &&
                  memcmp(modification->mods[0].value, expected,
                         source.size) == 0,
                  "boundary generic descriptor matches legacy oracle");
            ordinal++;
        }
        free_plan_queue(queue);
    }
}

static void test_owned_untyped_pointer_parity(void)
{
    MutationCandidate source = {0};
    source.addr = TEST_GUEST_BASE + 0xaac0;
    source.size = sizeof(target_ulong);
    source.kind = 1;
    source.expr = (Expr *)(uintptr_t)0x4567;
    target_ulong original = TEST_GUEST_BASE + 0x100;
    memcpy(source.value, &original, sizeof(original));
    MutationCandidate before = source;
    GQueue *queue = g_queue_new();

    CHECK(add_untyped_pointer_candidate(queue, &source),
          "untyped pointer plan queued");
    CHECK(memcmp(&source, &before, sizeof(source)) == 0,
          "untyped pointer source remains immutable");
    CHECK(g_queue_get_length(queue) == 1,
          "untyped pointer keeps one legacy null plan");
    if (!g_queue_is_empty(queue)) {
        SnapshotMutationPlan *modification = g_queue_peek_head(queue);
        target_ulong value = UINT64_MAX;
        memcpy(&value, modification->mods[0].value, sizeof(value));
        CHECK(modification->num_mods == 1 &&
              modification->mods[0].kind == SNAPSHOT_MUTATION_POINTER_NULL &&
              modification->mods[0].addr == source.addr &&
              modification->mods[0].size == sizeof(target_ulong) &&
              modification->mods[0].expr_index == -1 &&
              modification->mods[0].query_index == -1 && value == 0 &&
              modification->mods[0].target.bytes == NULL &&
              modification->mods[0].target.extent == 0,
              "untyped pointer descriptor preserves null fallback");
    }
    free_plan_queue(queue);

    queue = g_queue_new();
    snapshot_mutation_test_set_alloc_fail_after(0);
    CHECK(!add_untyped_pointer_candidate(queue, &source),
          "untyped pointer allocation failure is reported");
    snapshot_mutation_test_set_alloc_fail_after(-1);
    CHECK(g_queue_is_empty(queue) &&
          memcmp(&source, &before, sizeof(source)) == 0,
          "untyped pointer failure leaves queue and source unchanged");
    free_plan_queue(queue);
}

static void test_owned_fresh_payloads(void)
{
    MutationCandidate source;
    memset(&source, 0, sizeof(source));
    source.addr = TEST_GUEST_BASE + 0xab00;
    source.size = sizeof(target_ulong);
    source.kind = 1;
    source.expr = (Expr *)(uintptr_t)0x5678;
    uint8_t zero[sizeof(target_ulong)] = {0};
    uint8_t ones[sizeof(target_ulong)];
    memset(ones, 1, sizeof(ones));
    SnapshotMutationPlan *batch[2] = {
        snapshot_mutation_new(&source, SNAPSHOT_MUTATION_POINTER_FRESH,
                              zero, source.size, sizeof(zero), zero),
        snapshot_mutation_new(&source, SNAPSHOT_MUTATION_POINTER_FRESH,
                              zero, source.size, sizeof(ones), ones),
    };
    GQueue *queue = g_queue_new();
    CHECK(batch[0] != NULL && batch[1] != NULL,
          "fresh plans allocate independently");
    CHECK(snapshot_mutation_enqueue_batch(queue, batch, 2),
          "fresh plan batch enqueues atomically");
    if (g_queue_get_length(queue) == 2) {
        SnapshotMutationPlan *first = g_queue_peek_nth(queue, 0);
        SnapshotMutationPlan *second = g_queue_peek_nth(queue, 1);
        CHECK(first->mods[0].target.bytes != second->mods[0].target.bytes,
              "fresh target payloads do not alias");
        CHECK(memcmp(first->mods[0].target.bytes, zero, sizeof(zero)) == 0 &&
              memcmp(second->mods[0].target.bytes, ones, sizeof(ones)) == 0,
              "fresh target payloads retain independent fills");
        CHECK(first->mods[0].value[0] == 0 &&
              second->mods[0].value[0] == 0,
              "fresh cell bytes remain immutable placeholders");
    }
    free_plan_queue(queue);
}

static bool bytes_equal_value(const uint8_t *bytes, uint64_t size,
                              uint8_t value)
{
    for (uint64_t i = 0; i < size; i++) {
        if (bytes[i] != value) return false;
    }
    return true;
}

static void test_typed_pointer_plans_and_fallback(void)
{
    MutationTypedFixture fixture;
    mutation_typed_fixture_init(&fixture, 13);

    MutationCandidate source;
    memset(&source, 0, sizeof(source));
    source.addr = fixture.cell.start.raw;
    source.size = sizeof(target_ulong);
    source.expr = (Expr *)(uintptr_t)0x7654;
    MutationCandidate before = source;

    static const uint8_t fills[] = {0x00, 0x01, 0xff};
    for (uint32_t source_kind = SNAPSHOT_POINTER_FROM_PRIMITIVE;
         source_kind <= SNAPSHOT_POINTER_FROM_ACCESS; source_kind++) {
        GQueue *queue = g_queue_new();
        CHECK(add_pointer_typed_candidate(
                  queue, &source, &fixture.cell, NULL, true,
                  (SnapshotPointerSource)source_kind),
              "NULL typed pointer batch queues");
        CHECK(g_queue_get_length(queue) == 3,
              "NULL typed pointer has exactly three variants");
        for (uint32_t i = 0; i < G_N_ELEMENTS(fills); i++) {
            SnapshotMutationPlan *modification = g_queue_peek_nth(queue, i);
            SnapshotMutationWrite *write = &modification->mods[0];
            CHECK(write->kind == SNAPSHOT_MUTATION_POINTER_FRESH &&
                  write->size == sizeof(target_ulong) &&
                  write->target.extent == 13 &&
                  write->target.bytes != NULL &&
                  bytes_equal_value(write->target.bytes, 13, fills[i]),
                  "NULL typed pointer owns the exact fill variant");
            CHECK(memcmp(write->value, source.value,
                         sizeof(write->value)) == 0,
                  "fresh pointer cell retains an immutable placeholder");
            if (i != 0) {
                SnapshotMutationPlan *previous = g_queue_peek_nth(queue, i - 1);
                CHECK(write->target.bytes != previous->mods[0].target.bytes,
                      "fresh pointer payloads are independently owned");
            }
        }
        CHECK(memcmp(&source, &before, sizeof(source)) == 0,
              "NULL typed planning leaves its source immutable");
        free_plan_queue(queue);
    }

    static const uint64_t other_extents[] = {
        1, sizeof(target_ulong), SNAPSHOT_PAGE_SIZE,
    };
    for (uint32_t i = 0; i < G_N_ELEMENTS(other_extents); i++) {
        fixture.entry.extent = other_extents[i];
        GQueue *queue = g_queue_new();
        CHECK(add_pointer_typed_candidate(
                  queue, &source, &fixture.cell, NULL, true,
                  SNAPSHOT_POINTER_FROM_ACCESS),
              "fresh extent boundary batch queues");
        CHECK(g_queue_get_length(queue) == 3,
              "fresh extent boundary retains three variants");
        for (uint32_t variant = 0; variant < G_N_ELEMENTS(fills); variant++) {
            SnapshotMutationPlan *modification = g_queue_peek_nth(queue, variant);
            CHECK(modification->mods[0].target.extent == other_extents[i] &&
                  bytes_equal_value(modification->mods[0].target.bytes,
                                    other_extents[i], fills[variant]),
                  "fresh extent boundary owns complete fill bytes");
        }
        free_plan_queue(queue);
    }
    fixture.entry.extent = 13;

    target_ulong concrete = fixture.target.raw;
    memcpy(source.value, &concrete, sizeof(concrete));
    before = source;
    GQueue *queue = g_queue_new();
    CHECK(add_pointer_typed_candidate(
              queue, &source, &fixture.cell, &fixture.target, true,
              SNAPSHOT_POINTER_FROM_ACCESS),
          "non-NULL typed pointer batch queues");
    CHECK(g_queue_get_length(queue) == 2,
          "non-NULL typed pointer has exactly NULL and OOB variants");
    if (g_queue_get_length(queue) == 2) {
        SnapshotMutationPlan *null_mod = g_queue_peek_nth(queue, 0);
        SnapshotMutationPlan *oob_mod = g_queue_peek_nth(queue, 1);
        target_ulong null_value = UINT64_MAX;
        target_ulong oob_value = 0;
        memcpy(&null_value, null_mod->mods[0].value, sizeof(null_value));
        memcpy(&oob_value, oob_mod->mods[0].value, sizeof(oob_value));
        CHECK(null_mod->mods[0].kind == SNAPSHOT_MUTATION_POINTER_NULL &&
              null_value == 0 && null_mod->mods[0].target.bytes == NULL,
              "non-NULL typed NULL descriptor is exact");
        CHECK(oob_mod->mods[0].kind == SNAPSHOT_MUTATION_POINTER_OOB &&
              oob_value == concrete + 13 + 0x10 &&
              oob_mod->mods[0].target.bytes == NULL,
              "non-NULL typed OOB descriptor uses checked target end");
    }
    CHECK(memcmp(&source, &before, sizeof(source)) == 0,
          "non-NULL typed planning leaves its source immutable");
    free_plan_queue(queue);

    memset(source.value, 0, sizeof(source.value));
    queue = g_queue_new();
    CHECK(add_pointer_typed_candidate(
              queue, &source, &fixture.cell, NULL, false,
              SNAPSHOT_POINTER_FROM_PRIMITIVE),
          "untrusted primitive record falls back generically");
    CHECK(g_queue_get_length(queue) == 2 &&
          ((SnapshotMutationPlan *)g_queue_peek_head(queue))->mods[0].kind ==
              SNAPSHOT_MUTATION_BYTES,
          "sticky record failure disables typed primitive planning");
    free_plan_queue(queue);

    queue = g_queue_new();
    CHECK(add_pointer_typed_candidate(
              queue, &source, &fixture.cell, NULL, false,
              SNAPSHOT_POINTER_FROM_ACCESS),
          "untrusted pointer record falls back generically");
    CHECK(g_queue_get_length(queue) == 1 &&
          ((SnapshotMutationPlan *)g_queue_peek_head(queue))->mods[0].kind ==
              SNAPSHOT_MUTATION_POINTER_NULL,
          "sticky record failure preserves untyped pointer behavior");
    free_plan_queue(queue);

    MutationCandidate mismatched = source;
    mismatched.addr++;
    queue = g_queue_new();
    CHECK(add_pointer_typed_candidate(
              queue, &mismatched, &fixture.cell, NULL, true,
              SNAPSHOT_POINTER_FROM_ACCESS),
          "mismatched cell locator falls back generically");
    CHECK(g_queue_get_length(queue) == 1 &&
          ((SnapshotMutationPlan *)g_queue_peek_head(queue))->mods[0].kind ==
              SNAPSHOT_MUTATION_POINTER_NULL,
          "typed planning binds the locator to the mutation address");
    free_plan_queue(queue);

    fixture.entry.extent = 0;
    queue = g_queue_new();
    CHECK(add_pointer_typed_candidate(
              queue, &source, &fixture.cell, NULL, true,
              SNAPSHOT_POINTER_FROM_ACCESS),
          "zero-size target falls back generically");
    CHECK(g_queue_get_length(queue) == 1 &&
          ((SnapshotMutationPlan *)g_queue_peek_head(queue))->mods[0].kind ==
              SNAPSHOT_MUTATION_POINTER_NULL,
          "zero-size target preserves one untyped pointer plan");
    free_plan_queue(queue);

    fixture.entry.extent = SNAPSHOT_PAGE_SIZE + 1;
    queue = g_queue_new();
    CHECK(add_pointer_typed_candidate(
              queue, &source, &fixture.cell, NULL, true,
              SNAPSHOT_POINTER_FROM_ACCESS),
          "oversized target falls back generically");
    CHECK(g_queue_get_length(queue) == 1 &&
          ((SnapshotMutationPlan *)g_queue_peek_head(queue))->mods[0].kind ==
              SNAPSHOT_MUTATION_POINTER_NULL,
          "fresh target cap preserves one untyped pointer plan");
    free_plan_queue(queue);

    mutation_append_instance(fixture.ctx, fixture.target_region, 8,
                             UINT64_MAX - 31, UINT64_MAX - 31, UINT64_MAX,
                             0xdef, 4);
    CHECK(osprey_runtime_index_build(fixture.ctx),
          "near-limit target instance enters the runtime index");
    fixture.target.raw = UINT64_MAX - 31;
    fixture.target.instance_id = 8;
    fixture.target.prov_object_id = 0xdef;
    fixture.target.prov_generation = 4;
    fixture.entry.extent = 16;
    concrete = (target_ulong)fixture.target.raw;
    memcpy(source.value, &concrete, sizeof(concrete));
    queue = g_queue_new();
    CHECK(add_pointer_typed_candidate(
              queue, &source, &fixture.cell, &fixture.target, true,
              SNAPSHOT_POINTER_FROM_ACCESS),
          "OOB delta overflow falls back generically");
    CHECK(g_queue_get_length(queue) == 1 &&
          ((SnapshotMutationPlan *)g_queue_peek_head(queue))->mods[0].kind ==
              SNAPSHOT_MUTATION_POINTER_NULL,
          "OOB overflow publishes no partial typed prefix");
    free_plan_queue(queue);

    memset(source.value, 0, sizeof(source.value));
    fixture.entry.extent = 13;
    bool saw_success = false;
    for (int64_t fail_after = 0; fail_after < 32; fail_after++) {
        queue = g_queue_new();
        snapshot_mutation_test_set_alloc_fail_after(-1);
        SnapshotMutationPlan *sentinel = snapshot_mutation_new(
            &source, SNAPSHOT_MUTATION_BYTES, source.value, source.size,
            0, NULL);
        CHECK(sentinel != NULL &&
              snapshot_mutation_enqueue_one(queue, sentinel),
              "typed allocation sweep sentinel queues");
        snapshot_mutation_test_set_alloc_fail_after(fail_after);
        bool queued = add_pointer_typed_candidate(
            queue, &source, &fixture.cell, NULL, true,
            SNAPSHOT_POINTER_FROM_ACCESS);
        snapshot_mutation_test_set_alloc_fail_after(-1);
        if (queued) {
            CHECK(g_queue_get_length(queue) == 4,
                  "typed allocation sweep publishes the complete batch");
            saw_success = true;
            free_plan_queue(queue);
            break;
        }
        CHECK(g_queue_get_length(queue) == 1,
              "typed allocation failure publishes no partial batch");
        free_plan_queue(queue);
    }
    CHECK(saw_success, "typed allocation sweep reaches complete success");

    mutation_typed_fixture_free(&fixture);
}

static bool reference_variant_matches_write(
    const Stage7ReferenceVariant *expected,
    const SnapshotMutationWrite *actual)
{
    if (expected == NULL || actual == NULL ||
        (uint32_t)actual->kind != (uint32_t)expected->kind ||
        actual->addr != expected->addr || actual->size != expected->size ||
        actual->expr_index != expected->expr_index ||
        memcmp(actual->value, expected->value, sizeof(actual->value)) != 0 ||
        actual->target.extent != expected->target_extent ||
        actual->target.resolved_raw != expected->resolved_target_raw ||
        actual->target.resolved_end != expected->resolved_target_end) {
        return false;
    }
    if (expected->kind == STAGE7_REFERENCE_POINTER_FRESH) {
        return actual->target.bytes != NULL &&
               expected->target_bytes != NULL &&
               memcmp(actual->target.bytes, expected->target_bytes,
                      (size_t)expected->target_extent) == 0;
    }
    return actual->target.bytes == NULL;
}

static void test_reference_plan_matrix(void)
{
    MutationTypedFixture fixture;
    Stage7ReferenceCandidate reference_candidate;
    MutationCandidate source;
    target_ulong concrete;

    mutation_typed_fixture_init(&fixture, 13);
    memset(&source, 0, sizeof(source));
    source.addr = fixture.cell.start.raw;
    source.size = sizeof(target_ulong);
    source.expr = (Expr *)(uintptr_t)0x7654;
    memset(&reference_candidate, 0, sizeof(reference_candidate));
    reference_candidate.addr = source.addr;
    reference_candidate.size = source.size;
    reference_candidate.expr_index = -1;

#define CHECK_PLAN(_label, _allowed, _source_kind, _target) do {             \
        Stage7ReferencePlan expected = {0};                                  \
        GQueue *actual_queue = g_queue_new();                                \
        reference_candidate.addr = source.addr;                              \
        reference_candidate.size = source.size;                              \
        memcpy(reference_candidate.value, source.value,                    \
               sizeof(reference_candidate.value));                           \
        bool reference_ok = stage7_reference_plan_build(                     \
            fixture.ctx, &fixture.model, &reference_candidate,               \
            &fixture.cell, (_target), (_allowed),                              \
            (Stage7ReferencePointerSource)(_source_kind),                    \
            SNAPSHOT_PAGE_SIZE, 0x10, &expected);                              \
        bool production_ok = add_pointer_typed_candidate(                    \
            actual_queue, &source, &fixture.cell, (_target), (_allowed),       \
            (_source_kind));                                                   \
        CHECK(reference_ok && production_ok, _label " plan builds");          \
        if (reference_ok && production_ok) {                                   \
            CHECK(g_queue_get_length(actual_queue) == expected.count,          \
                  _label " variant count matches reference");                \
            if (g_queue_get_length(actual_queue) == expected.count) {          \
                for (uint32_t vi = 0; vi < expected.count; vi++) {             \
                    SnapshotMutationPlan *m = g_queue_peek_nth(actual_queue, vi);     \
                    CHECK(m != NULL && m->num_mods == 1 &&                     \
                          reference_variant_matches_write(                    \
                              &expected.variants[vi], &m->mods[0]),            \
                          _label " variant matches reference");              \
                }                                                               \
            }                                                                   \
        }                                                                       \
        stage7_reference_plan_clear(&expected);                                \
        free_plan_queue(actual_queue);                                          \
    } while (0)

    /* NULL pointer from both record families must produce the same three
     * independent fresh plans and exact full-target payloads. */
    memset(source.value, 0, sizeof(source.value));
    CHECK_PLAN("null primitive", true, SNAPSHOT_POINTER_FROM_PRIMITIVE,
               NULL);
    CHECK_PLAN("null pointer-access", true, SNAPSHOT_POINTER_FROM_ACCESS,
               NULL);

    /* A concrete target must produce NULL then checked OOB in the same
     * order, with the resolved baseline interval retained for observation. */
    concrete = fixture.target.raw;
    memcpy(source.value, &concrete, sizeof(concrete));
    CHECK_PLAN("non-null pointer-access", true, SNAPSHOT_POINTER_FROM_ACCESS,
               &fixture.target);

    /* The parent-wide sticky gate and every identity mismatch are per-access
     * generic fallbacks, never partial typed prefixes. */
    memset(source.value, 0, sizeof(source.value));
    CHECK_PLAN("sticky primitive fallback", false,
               SNAPSHOT_POINTER_FROM_PRIMITIVE, NULL);
    CHECK_PLAN("sticky pointer fallback", false,
               SNAPSHOT_POINTER_FROM_ACCESS, NULL);
    MutationCandidate saved_source = source;
    source.addr++;
    CHECK_PLAN("cell-address mismatch fallback", true,
               SNAPSHOT_POINTER_FROM_ACCESS, NULL);
    source = saved_source;

    OspreyRuntimeAddressRef stale = fixture.target;
    stale.prov_generation++;
    concrete = fixture.target.raw;
    memcpy(source.value, &concrete, sizeof(concrete));
    CHECK_PLAN("stale target fallback", true, SNAPSHOT_POINTER_FROM_ACCESS,
               &stale);
    OspreyRuntimeAddressRef wrong_region = fixture.target;
    wrong_region.address.region = fixture.global_region;
    CHECK_PLAN("canonical target mismatch fallback", true,
               SNAPSHOT_POINTER_FROM_ACCESS, &wrong_region);
    CHECK_PLAN("missing target locator fallback", true,
               SNAPSHOT_POINTER_FROM_ACCESS, NULL);

    /* Fresh-target size boundaries are compared at the exact cap and one
     * byte above it; changing the model cannot alter the source candidate. */
    memset(source.value, 0, sizeof(source.value));
    fixture.entry.extent = SNAPSHOT_PAGE_SIZE;
    CHECK_PLAN("fresh exact-cap", true, SNAPSHOT_POINTER_FROM_PRIMITIVE,
               NULL);
    fixture.entry.extent = SNAPSHOT_PAGE_SIZE + 1;
    CHECK_PLAN("fresh over-cap fallback", true,
               SNAPSHOT_POINTER_FROM_PRIMITIVE, NULL);
    fixture.entry.extent = 0;
    CHECK_PLAN("fresh zero-size fallback", true,
               SNAPSHOT_POINTER_FROM_PRIMITIVE, NULL);
    fixture.entry.extent = 13;

#undef CHECK_PLAN
    mutation_typed_fixture_free(&fixture);
}

static void test_fresh_pointer_application(void)
{
    CPUArchState *env = g_malloc0(sizeof(*env));
    MutationCandidate source;
    uint8_t payload[13];
    memset(&source, 0, sizeof(source));
    memset(payload, 0x5a, sizeof(payload));
    source.addr = TEST_GUEST_BASE + 0xb100;
    source.size = sizeof(target_ulong);
    source.expr = (Expr *)(uintptr_t)0x9876;
    target_ulong target = TEST_GUEST_BASE + 0xc000;
    memset(g2h(source.addr), 0xcc, sizeof(target_ulong));
    memset(g2h(target), 0xa5, sizeof(payload) + 1);

    SnapshotMutationPlan *plan = snapshot_mutation_new(
        &source, SNAPSHOT_MUTATION_POINTER_FRESH, source.value, source.size,
        sizeof(payload), payload);
    CHECK(plan != NULL, "fresh application plan allocates");
    if (plan != NULL) {
        uint8_t value_before[sizeof(plan->mods[0].value)];
        uint8_t payload_before[sizeof(payload)];
        memcpy(value_before, plan->mods[0].value, sizeof(value_before));
        memcpy(payload_before, plan->mods[0].target.bytes,
               sizeof(payload_before));
        test_mmap_result = (abi_long)target;
        test_mmap_length = 0;
        test_mmap_calls = 0;
        mod_manager = g_new0(ModificationManager, 1);
        mod_manager->modifications = g_queue_new();
        mod_manager->current = plan;
        mutation_analysis_started = true;
        snapshot_modify_memory(env);

        target_ulong applied = 0;
        memcpy(&applied, g2h(source.addr), sizeof(applied));
        CHECK(test_mmap_calls == 1 && test_mmap_length == sizeof(payload),
              "fresh mapping requests the exact decoded extent");
        CHECK(bytes_equal_value(g2h(target), sizeof(payload), 0x5a) &&
              ((uint8_t *)g2h(target))[sizeof(payload)] == 0xa5,
              "fresh application initializes exactly the owned extent");
        CHECK(applied == target,
              "fresh application publishes the mapped pointer cell");
        CHECK(memcmp(plan->mods[0].value, value_before,
                     sizeof(value_before)) == 0 &&
              memcmp(plan->mods[0].target.bytes, payload_before,
                     sizeof(payload_before)) == 0,
              "fresh application leaves the parent plan immutable");
        snapshot_modification_manager_reset(false);
    }

    void *shared = mmap(NULL, SNAPSHOT_PAGE_SIZE,
                        PROT_READ | PROT_WRITE,
                        MAP_SHARED | MAP_ANONYMOUS, -1, 0);
    CHECK(shared != MAP_FAILED, "shared failure probe maps");
    if (shared != MAP_FAILED) {
        unsigned long saved_guest_base = guest_base;
        target_ulong cell = TEST_GUEST_BASE + 0x100;
        guest_base = (unsigned long)shared - TEST_GUEST_BASE;
        target_ulong sentinel = 0x1122334455667788ULL;
        memcpy(g2h(cell), &sentinel, sizeof(sentinel));
        source.addr = cell;
        plan = snapshot_mutation_new(
            &source, SNAPSHOT_MUTATION_POINTER_FRESH, source.value,
            source.size, sizeof(payload), payload);
        CHECK(plan != NULL, "fresh failure plan allocates");
        if (plan != NULL) {
            mod_manager = g_new0(ModificationManager, 1);
            mod_manager->modifications = g_queue_new();
            mod_manager->current = plan;
            mutation_analysis_started = true;
            test_mmap_result = -1;
            pid_t pid = fork();
            if (pid == 0) {
                if (g_osprey_ctx != NULL) {
                    osprey_free(g_osprey_ctx);
                    g_osprey_ctx = NULL;
                }
                snapshot_modify_memory(env);
                _exit(0);
            }
            int status = 0;
            CHECK(pid > 0 && waitpid(pid, &status, 0) == pid &&
                  WIFEXITED(status) && WEXITSTATUS(status) == 1,
                  "fresh mapping failure terminates the child");
            target_ulong after = 0;
            memcpy(&after, g2h(cell), sizeof(after));
            CHECK(after == sentinel,
                  "fresh mapping failure leaves the pointer cell unchanged");
            snapshot_modification_manager_reset(false);
        }
        guest_base = saved_guest_base;
        munmap(shared, SNAPSHOT_PAGE_SIZE);
    }
    test_mmap_result = -1;
    g_free(env);
}

static void test_atomic_plan_enqueue_failures(void)
{
    bool saw_success = false;
    MutationCandidate source;
    memset(&source, 0x5a, sizeof(source));
    source.addr = TEST_GUEST_BASE + 0xac00;
    source.size = sizeof(target_ulong);
    source.expr = (Expr *)(uintptr_t)0x9abc;

    for (int64_t fail_after = 0; fail_after < 64; fail_after++) {
        GQueue *queue = g_queue_new();
        snapshot_mutation_test_set_alloc_fail_after(-1);
        SnapshotMutationPlan *sentinel = snapshot_mutation_new(
            &source, SNAPSHOT_MUTATION_BYTES, source.value, source.size,
            0, NULL);
        CHECK(sentinel != NULL, "sentinel plan allocates");
        CHECK(snapshot_mutation_enqueue_one(queue, sentinel),
              "sentinel plan enqueues");
        MutationCandidate before = source;

        snapshot_mutation_test_set_alloc_fail_after(fail_after);
        bool queued = add_modification_primitive(queue, &source);
        snapshot_mutation_test_set_alloc_fail_after(-1);
        if (queued) {
            CHECK(g_queue_get_length(queue) == 4,
                  "successful batch appends all plans");
            CHECK(memcmp(&source, &before, sizeof(source)) == 0,
                  "successful batch leaves source unchanged");
            saw_success = true;
            free_plan_queue(queue);
            break;
        }
        CHECK(g_queue_get_length(queue) == 1,
              "failed batch leaves queue byte-count unchanged");
        CHECK(memcmp(&source, &before, sizeof(source)) == 0,
              "failed batch leaves source unchanged");
        free_plan_queue(queue);
    }
    CHECK(saw_success, "allocation-failure sweep reaches queue success");
}

static void test_nested_payload_failures(void)
{
    bool saw_success = false;
    MutationCandidate source;
    memset(&source, 0, sizeof(source));
    source.addr = TEST_GUEST_BASE + 0xac80;
    source.size = sizeof(target_ulong);
    uint8_t zero[sizeof(target_ulong)] = {0};
    uint8_t ones[sizeof(target_ulong)];
    memset(ones, 1, sizeof(ones));

    for (int64_t fail_after = 0; fail_after < 32; fail_after++) {
        GQueue *queue = g_queue_new();
        snapshot_mutation_test_set_alloc_fail_after(-1);
        SnapshotMutationPlan *sentinel = snapshot_mutation_new(
            &source, SNAPSHOT_MUTATION_BYTES, source.value, source.size,
            0, NULL);
        CHECK(sentinel != NULL, "nested-failure sentinel allocates");
        CHECK(snapshot_mutation_enqueue_one(queue, sentinel),
              "nested-failure sentinel enqueues");

        SnapshotMutationPlan *batch[2] = {NULL, NULL};
        snapshot_mutation_test_set_alloc_fail_after(fail_after);
        batch[0] = snapshot_mutation_new(
            &source, SNAPSHOT_MUTATION_POINTER_FRESH, zero, source.size,
            sizeof(zero), zero);
        batch[1] = snapshot_mutation_new(
            &source, SNAPSHOT_MUTATION_POINTER_FRESH, zero, source.size,
            sizeof(ones), ones);
        bool queued = false;
        if (batch[0] != NULL && batch[1] != NULL) {
            queued = snapshot_mutation_enqueue_batch(queue, batch, 2);
        } else {
            snapshot_mutation_free_batch(batch, 2);
        }
        snapshot_mutation_test_set_alloc_fail_after(-1);

        if (queued) {
            CHECK(g_queue_get_length(queue) == 3,
                  "nested-failure success appends both plans");
            saw_success = true;
            free_plan_queue(queue);
            break;
        }
        CHECK(g_queue_get_length(queue) == 1,
              "nested-failure batch leaves queue unchanged");
        free_plan_queue(queue);
    }
    CHECK(saw_success, "nested allocation-failure sweep reaches success");
}

static void test_owned_plan_validation(void)
{
    MutationCandidate source = {0};
    source.addr = CPU_NB_REGS;
    source.size = sizeof(target_ulong);
    CHECK(snapshot_mutation_new(&source, SNAPSHOT_MUTATION_BYTES,
                                source.value, source.size, 0, NULL) == NULL,
          "invalid register selector is rejected");

    source.addr = TEST_GUEST_BASE + 0xacc0;
    CHECK(snapshot_mutation_new(&source, (SnapshotMutationKind)-1,
                                source.value, source.size, 0, NULL) == NULL,
          "invalid mutation kind is rejected");
    CHECK(snapshot_mutation_new(&source, SNAPSHOT_MUTATION_POINTER_NULL,
                                source.value, 4, 0, NULL) == NULL,
          "non-native pointer width is rejected");
}

static void test_mutation_coordinator_contract(void)
{
    SnapshotMutationBaseline baseline = {0};
    SnapshotMutationBaselineEntry entries[4] = {0};
    SnapshotMutationCoordinator coordinator = {0};
    SnapshotMutationProposalSink sink = {0};
    SnapshotMutationProposalWrite writes[2] = {0};
    SnapshotMutationProposalVariant variant = {0};
    SnapshotMutationProposalFamily family = {0};
    GQueue *queue = g_queue_new();

    baseline.run_epoch = 7;
    baseline.entry_count = G_N_ELEMENTS(entries);
    baseline.entries = entries;
    for (uint32_t i = 0; i < G_N_ELEMENTS(entries); i++) {
        entries[i].token.run_epoch = baseline.run_epoch;
        entries[i].token.source_ordinal = i;
        entries[i].lane = i == 0 ? SNAPSHOT_MUTATION_LANE_PRIMITIVE
                                 : SNAPSHOT_MUTATION_LANE_ARGUMENT;
        entries[i].source_kind = i == 0
            ? SNAPSHOT_MUTATION_SOURCE_PRIMITIVE
            : SNAPSHOT_MUTATION_SOURCE_ARGUMENT_PRIMITIVE;
        entries[i].eligible = true;
        entries[i].typed_eligible = true;
        entries[i].size = i == 0 ? 1 : sizeof(target_ulong);
        entries[i].addr = i == 0 ? TEST_GUEST_BASE + 0xd000 : R_EAX;
        entries[i].planner_bytes[0] = (uint8_t)(0x10 + i);
    }
    entries[0].observed_read_valid = true;
    entries[0].access_id = 19;
    entries[0].pc = 0x400200;
    entries[0].observed_read_bytes[0] = 0x10;
    entries[3].addr = TEST_GUEST_BASE + 0xd000;
    entries[3].size = 2;

    coordinator.baseline = &baseline;
    coordinator.families = g_ptr_array_new_with_free_func(
        snapshot_mutation_proposal_family_free);
    coordinator.staged = g_ptr_array_new_with_free_func(
        (GDestroyNotify)snapshot_mutation_free);
    sink.coordinator = &coordinator;
    sink.advisor_id = 7;
    sink.advisor_priority = 2;

    writes[0].destination = entries[0].token;
    writes[0].kind = SNAPSHOT_MUTATION_BYTES;
    writes[0].size = 1;
    writes[0].value[0] = 0x22;
    writes[1].destination = entries[1].token;
    writes[1].kind = SNAPSHOT_MUTATION_BYTES;
    writes[1].size = sizeof(target_ulong);
    writes[1].value[0] = 0x44;
    variant.variant_id = 4;
    variant.write_count = G_N_ELEMENTS(writes);
    variant.writes = writes;
    family.advisor_id = sink.advisor_id;
    family.advisor_priority = sink.advisor_priority;
    family.family_id = 100;
    family.primary_seed = entries[0].token;
    family.seed_semantics = SNAPSHOT_MUTATION_SEED_SNAPSHOT_STATE;
    family.variant_count = 1;
    family.variants = &variant;

    CHECK(snapshot_mutation_sink_submit(&sink, &family),
          "coordinator accepts a complete family");
    CHECK(snapshot_mutation_sink_submit(&sink, &family) &&
              coordinator.families->len == 1,
          "coordinator deduplicates same-advisor descriptor");

    writes[0].value[0] = entries[0].planner_bytes[0];
    CHECK(!snapshot_mutation_proposal_validate(&coordinator, &family),
          "coordinator rejects an unchanged primary");
    writes[0].value[0] = 0x22;
    family.primary_seed.run_epoch++;
    CHECK(!snapshot_mutation_proposal_validate(&coordinator, &family),
          "coordinator rejects a stale source epoch");
    family.primary_seed.run_epoch = baseline.run_epoch;

    writes[0].kind = SNAPSHOT_MUTATION_POINTER_FRESH;
    writes[0].target_extent = 1;
    writes[0].target_bytes = NULL;
    CHECK(!snapshot_mutation_proposal_validate(&coordinator, &family),
          "coordinator rejects malformed fresh payload");
    writes[0].kind = SNAPSHOT_MUTATION_BYTES;
    writes[0].target_extent = 0;

    SnapshotMutationProposalWrite duplicate_register_writes[2] = {0};
    SnapshotMutationProposalVariant duplicate_register_variant = {0};
    SnapshotMutationProposalFamily duplicate_register_family = family;
    duplicate_register_writes[0].destination = entries[1].token;
    duplicate_register_writes[0].kind = SNAPSHOT_MUTATION_BYTES;
    duplicate_register_writes[0].size = sizeof(target_ulong);
    duplicate_register_writes[0].value[0] = 0x55;
    duplicate_register_writes[1] = duplicate_register_writes[0];
    duplicate_register_writes[1].destination = entries[2].token;
    duplicate_register_writes[1].value[0] = 0x66;
    duplicate_register_variant.variant_id = 1;
    duplicate_register_variant.write_count = 2;
    duplicate_register_variant.writes = duplicate_register_writes;
    duplicate_register_family.family_id = 101;
    duplicate_register_family.primary_seed = entries[1].token;
    duplicate_register_family.variants = &duplicate_register_variant;
    CHECK(!snapshot_mutation_proposal_validate(
              &coordinator, &duplicate_register_family),
          "coordinator rejects duplicate register writes");

    SnapshotMutationProposalWrite overlap_writes[2] = {0};
    SnapshotMutationProposalVariant overlap_variant = {0};
    SnapshotMutationProposalFamily overlap_family = family;
    overlap_writes[0] = writes[0];
    overlap_writes[0].destination = entries[0].token;
    overlap_writes[0].size = 1;
    overlap_writes[0].value[0] = 0x23;
    overlap_writes[1] = writes[0];
    overlap_writes[1].destination = entries[3].token;
    overlap_writes[1].size = 2;
    overlap_writes[1].value[0] = 0x24;
    overlap_variant.variant_id = 2;
    overlap_variant.write_count = 2;
    overlap_variant.writes = overlap_writes;
    overlap_family.family_id = 102;
    overlap_family.variants = &overlap_variant;
    CHECK(!snapshot_mutation_proposal_validate(&coordinator,
                                               &overlap_family),
          "coordinator rejects overlapping memory writes");

    SnapshotMutationProposalFamily *accepted =
        g_ptr_array_index(coordinator.families, 0);
    CHECK(snapshot_mutation_stage_family(&coordinator, accepted),
          "coordinator stages a complete family off-queue");
    CHECK(g_queue_is_empty(queue),
          "coordinator staging does not publish a queue prefix");
    CHECK(snapshot_mutation_coordinator_publish(&coordinator, queue) &&
              g_queue_get_length(queue) == 1,
          "coordinator publishes one owned plan per variant");
    if (g_queue_get_length(queue) == 1) {
        SnapshotMutationPlan *staged = g_queue_peek_head(queue);
        CHECK(staged->num_mods == 2 &&
                  staged->mods[0].addr == entries[0].addr &&
                  staged->mods[0].size == 1 &&
                  staged->mods[0].value[0] == 0x22 &&
                  staged->mods[1].addr == entries[1].addr &&
                  staged->mods[1].size == sizeof(target_ulong) &&
                  staged->mods[1].value[0] == 0x44,
              "staged plan carries the complete ordered write set");
        CHECK(staged->source_valid && staged->source_epoch == baseline.run_epoch &&
                  staged->source_ordinal == 0 &&
                  staged->source_kind == SNAPSHOT_MUTATION_SOURCE_PRIMITIVE &&
                  staged->seed_semantics ==
                      SNAPSHOT_MUTATION_SEED_SNAPSHOT_STATE &&
                  staged->family_valid && staged->family_id == family.family_id &&
                  staged->source_retained,
              "specialized plan owns validated primary source metadata");
        CHECK(staged->read_witness_applicable &&
                  staged->read_witness.valid &&
                  staged->read_witness.baseline_epoch == baseline.run_epoch &&
                  staged->read_witness.lane ==
                      SNAPSHOT_MUTATION_LANE_PRIMITIVE &&
                  staged->read_witness.access_id == entries[0].access_id &&
                  staged->read_witness.pc == entries[0].pc &&
                  staged->read_witness.addr == entries[0].addr &&
                  staged->read_witness.width == 1 &&
                  staged->read_witness.expected_bytes[0] == 0x22,
              "specialized scalar witness owns baseline identity and patch value");
    }
    free_plan_queue(queue);
    queue = g_queue_new();
    CHECK(snapshot_mutation_stage_generic(&coordinator, &entries[3]) &&
              snapshot_mutation_coordinator_publish(&coordinator, queue) &&
              g_queue_get_length(queue) == 3,
          "generic source plans publish as a complete batch");
    if (!g_queue_is_empty(queue)) {
        SnapshotMutationPlan *generic = g_queue_peek_head(queue);
        CHECK(generic->source_valid &&
                  generic->source_epoch == baseline.run_epoch &&
                  generic->source_ordinal == 3 &&
                  generic->source_ordinal != 0 &&
                  generic->source_kind ==
                      SNAPSHOT_MUTATION_SOURCE_ARGUMENT_PRIMITIVE &&
                  generic->seed_semantics ==
                      SNAPSHOT_MUTATION_SEED_SNAPSHOT_STATE &&
                  !generic->family_valid && !generic->source_retained,
              "generic plan does not fabricate source ordinal zero");
    }
    free_plan_queue(queue);
    snapshot_mutation_coordinator_clear(&coordinator);
}

static void test_manager_fifo_and_cleanup(void)
{
    reset_shared_records();
    SnapshotExitInfo exit_info = {0};
    mod_manager_init();
    CHECK(mod_manager != NULL && mutation_analysis_started,
          "manager initialization owns analysis state");

    MutationCandidate source = {0};
    source.addr = TEST_GUEST_BASE + 0xace0;
    source.size = sizeof(target_ulong);
    SnapshotMutationPlan *batch[3] = {NULL, NULL, NULL};
    for (uint32_t i = 0; i < G_N_ELEMENTS(batch); i++) {
        source.value[0] = (uint8_t)(0x11 * (i + 1));
        batch[i] = snapshot_mutation_new(
            &source, SNAPSHOT_MUTATION_BYTES, source.value, source.size,
            0, NULL);
    }
    CHECK(snapshot_mutation_enqueue_batch(mod_manager->modifications,
                                          batch, G_N_ELEMENTS(batch)),
          "manager FIFO batch queued");

    for (uint32_t i = 0; i < 3; i++) {
        int remaining = select_next_modification(&exit_info);
        CHECK(mod_manager != NULL && mod_manager->current != NULL &&
              mod_manager->current->mods[0].value[0] ==
                  (uint8_t)(0x11 * (i + 1)),
              "manager selects plans in FIFO order");
        CHECK(remaining == (int)(3 - i),
              "manager reports current plus queued count");
    }
    CHECK(select_next_modification(&exit_info) == 0,
          "manager reports exhausted queue");
    CHECK(mod_manager == NULL && mutation_analysis_started,
          "exhaustion destroys manager without reopening analysis");
    CHECK(select_next_modification(&exit_info) == 0,
          "exhausted manager remains terminal");
    snapshot_modification_manager_reset(false);

    for (uint32_t iteration = 0; iteration < 32; iteration++) {
        mod_manager_init();
        source.value[0] = (uint8_t)iteration;
        mod_manager->current = snapshot_mutation_new(
            &source, SNAPSHOT_MUTATION_BYTES, source.value, source.size,
            0, NULL);
        SnapshotMutationPlan *queued = snapshot_mutation_new(
            &source, SNAPSHOT_MUTATION_BYTES, source.value, source.size,
            0, NULL);
        CHECK(mod_manager->current != NULL && queued != NULL &&
              snapshot_mutation_enqueue_one(mod_manager->modifications,
                                            queued),
              "manager cleanup cycle owns current and queued plans");
        snapshot_modification_manager_reset(false);
        CHECK(mod_manager == NULL && !mutation_analysis_started,
              "manager cleanup cycle releases all ownership");
    }
}

static SnapshotMutationPlan *make_two_write_plan(
    target_ulong first_addr, uint32_t first_size, uint8_t first_value,
    target_ulong second_addr, uint32_t second_size, uint8_t second_value)
{
    SnapshotMutationPlan *plan = g_malloc0(sizeof(*plan));
    plan->num_mods = 2;
    plan->mods = g_malloc0(2 * sizeof(*plan->mods));
    plan->mods[0].kind = SNAPSHOT_MUTATION_BYTES;
    plan->mods[0].addr = first_addr;
    plan->mods[0].size = first_size;
    plan->mods[0].value[0] = first_value;
    plan->mods[1].kind = SNAPSHOT_MUTATION_BYTES;
    plan->mods[1].addr = second_addr;
    plan->mods[1].size = second_size;
    plan->mods[1].value[0] = second_value;
    return plan;
}

static void test_child_multiwrite_atomicity(void)
{
    CPUArchState *env = g_malloc0(sizeof(*env));
    void *shared = mmap(NULL, SNAPSHOT_PAGE_SIZE,
                        PROT_READ | PROT_WRITE,
                        MAP_SHARED | MAP_ANONYMOUS, -1, 0);
    unsigned long saved_guest_base;
    target_ulong first = TEST_GUEST_BASE + 0x120;
    target_ulong second = TEST_GUEST_BASE + 0x128;
    int status = 0;

    CHECK(shared != MAP_FAILED, "multiwrite fixture maps shared memory");
    if (shared == MAP_FAILED) {
        g_free(env);
        return;
    }
    saved_guest_base = guest_base;
    guest_base = (unsigned long)shared - TEST_GUEST_BASE;
    memset(shared, 0xa5, SNAPSHOT_PAGE_SIZE);

    mod_manager = g_new0(ModificationManager, 1);
    mod_manager->modifications = g_queue_new();
    mod_manager->current = make_two_write_plan(first, 1, 0x11,
                                                second, 2, 0x22);
    mutation_analysis_started = true;
    pid_t pid = fork();
    if (pid == 0) {
        snapshot_modify_memory(env);
        _exit(0);
    }
    CHECK(pid > 0 && waitpid(pid, &status, 0) == pid &&
              WIFEXITED(status) && WEXITSTATUS(status) == 0,
          "valid multiwrite child resumes after complete preflight");
    CHECK(((uint8_t *)shared)[0x120] == 0x11 &&
              ((uint8_t *)shared)[0x128] == 0x22,
          "valid multiwrite publishes every cell");
    snapshot_modification_manager_reset(false);

    memset(shared, 0xa5, SNAPSHOT_PAGE_SIZE);
    mod_manager = g_new0(ModificationManager, 1);
    mod_manager->modifications = g_queue_new();
    mod_manager->current = make_two_write_plan(first, 2, 0x11,
                                                first + 1, 1, 0x22);
    mutation_analysis_started = true;
    status = 0;
    pid = fork();
    if (pid == 0) {
        snapshot_modify_memory(env);
        _exit(0);
    }
    CHECK(pid > 0 && waitpid(pid, &status, 0) == pid &&
              WIFEXITED(status) && WEXITSTATUS(status) == 1,
          "overlapping multiwrite exits before publication");
    CHECK(((uint8_t *)shared)[0x120] == 0xa5 &&
              ((uint8_t *)shared)[0x121] == 0xa5,
          "overlap rejection leaves every cell unchanged");
    snapshot_modification_manager_reset(false);

    guest_base = saved_guest_base;
    munmap(shared, SNAPSHOT_PAGE_SIZE);
    g_free(env);
}

static void test_variant_multiwrite_child_observation(void)
{
    /* One proposal variant with two writes must reach exactly one
     * disposable child that observes both cells together.  A descriptor
     * count alone would not prove the atomicity B0 now guarantees. */
    SnapshotMutationBaseline baseline = {0};
    SnapshotMutationBaselineEntry entries[2] = {0};
    SnapshotMutationCoordinator coordinator = {0};
    SnapshotMutationProposalSink sink = {0};
    SnapshotMutationProposalWrite writes[2] = {0};
    SnapshotMutationProposalVariant variant = {0};
    SnapshotMutationProposalFamily family = {0};
    GQueue *queue = g_queue_new();
    CPUArchState *env = g_malloc0(sizeof(*env));
    void *shared = mmap(NULL, SNAPSHOT_PAGE_SIZE,
                        PROT_READ | PROT_WRITE,
                        MAP_SHARED | MAP_ANONYMOUS, -1, 0);
    unsigned long saved_guest_base = guest_base;
    target_ulong first = TEST_GUEST_BASE + 0x130;
    target_ulong second = TEST_GUEST_BASE + 0x138;
    int status = 0;

    CHECK(shared != MAP_FAILED, "variant fixture maps shared memory");
    if (shared == MAP_FAILED || queue == NULL || env == NULL) {
        g_free(env);
        g_free(queue);
        return;
    }
    guest_base = (unsigned long)shared - TEST_GUEST_BASE;
    memset(shared, 0xa5, SNAPSHOT_PAGE_SIZE);

    baseline.run_epoch = 11;
    baseline.entry_count = G_N_ELEMENTS(entries);
    baseline.entries = entries;
    for (uint32_t i = 0; i < G_N_ELEMENTS(entries); i++) {
        entries[i].token.run_epoch = baseline.run_epoch;
        entries[i].token.source_ordinal = i;
        entries[i].lane = SNAPSHOT_MUTATION_LANE_PRIMITIVE;
        entries[i].source_kind = SNAPSHOT_MUTATION_SOURCE_PRIMITIVE;
        entries[i].eligible = true;
        entries[i].typed_eligible = true;
        entries[i].size = 1;
        entries[i].addr = i == 0 ? first : second;
        entries[i].planner_bytes[0] = 0xa5;
    }
    entries[1].size = 2;

    writes[0].destination = entries[0].token;
    writes[0].kind = SNAPSHOT_MUTATION_BYTES;
    writes[0].size = 1;
    writes[0].value[0] = 0x11;
    writes[1].destination = entries[1].token;
    writes[1].kind = SNAPSHOT_MUTATION_BYTES;
    writes[1].size = 2;
    writes[1].value[0] = 0x22;
    writes[1].value[1] = 0x77;
    variant.variant_id = 3;
    variant.write_count = G_N_ELEMENTS(writes);
    variant.writes = writes;
    family.advisor_id = sink.advisor_id = 2;
    family.advisor_priority = sink.advisor_priority = 1;
    family.family_id = 7;
    family.primary_seed = entries[0].token;
    family.seed_semantics = SNAPSHOT_MUTATION_SEED_SNAPSHOT_STATE;
    family.variant_count = 1;
    family.variants = &variant;

    coordinator.baseline = &baseline;
    coordinator.families = g_ptr_array_new_with_free_func(
        snapshot_mutation_proposal_family_free);
    coordinator.staged = g_ptr_array_new_with_free_func(
        (GDestroyNotify)snapshot_mutation_free);
    sink.coordinator = &coordinator;

    CHECK(snapshot_mutation_sink_submit(&sink, &family),
          "variant multiwrite family is accepted");
    CHECK(snapshot_mutation_stage_family(
              &coordinator, g_ptr_array_index(coordinator.families, 0)) &&
              coordinator.staged->len == 1,
          "one variant stages exactly one plan");
    CHECK(snapshot_mutation_coordinator_publish(&coordinator, queue) &&
              g_queue_get_length(queue) == 1,
          "one variant publishes exactly one queue entry");

    mod_manager = g_new0(ModificationManager, 1);
    mod_manager->modifications = queue;
    mod_manager->current = g_queue_pop_head(queue);
    mutation_analysis_started = true;
    CHECK(mod_manager->current != NULL &&
              mod_manager->current->num_mods == 2,
          "published plan carries both writes");
    pid_t pid = fork();
    if (pid == 0) {
        snapshot_modify_memory(env);
        _exit(0);
    }
    CHECK(pid > 0 && waitpid(pid, &status, 0) == pid &&
              WIFEXITED(status) && WEXITSTATUS(status) == 0,
          "variant multiwrite child resumes after complete preflight");
    CHECK(((uint8_t *)shared)[0x130] == 0x11 &&
              ((uint8_t *)shared)[0x138] == 0x22 &&
              ((uint8_t *)shared)[0x139] == 0x77,
          "variant multiwrite child observes both writes together");

    snapshot_modification_manager_reset(false);
    guest_base = saved_guest_base;
    munmap(shared, SNAPSHOT_PAGE_SIZE);
    g_ptr_array_free(coordinator.families, TRUE);
    g_ptr_array_free(coordinator.staged, TRUE);
    g_free(env);
}

static void test_child_application_does_not_mutate_plan(void)
{
    reset_shared_records();
    CPUArchState *env = g_malloc0(sizeof(CPUArchState));
    MutationCandidate source;
    memset(&source, 0, sizeof(source));
    source.addr = TEST_GUEST_BASE + 0xad00;
    source.size = sizeof(target_ulong);
    source.expr = (Expr *)(uintptr_t)0xdef0;
    target_ulong value = 0x1122334455667788ULL;
    memcpy(source.value, &value, sizeof(value));

    SnapshotMutationPlan *plan = snapshot_mutation_new(
        &source, SNAPSHOT_MUTATION_BYTES, source.value, source.size, 0, NULL);
    CHECK(plan != NULL, "application plan allocates");
    if (plan != NULL) {
        uint8_t before[sizeof(plan->mods[0].value)];
        memcpy(before, plan->mods[0].value, sizeof(before));
        mod_manager = g_new0(ModificationManager, 1);
        mod_manager->modifications = g_queue_new();
        mod_manager->current = plan;
        snapshot_modify_memory(env);
        CHECK(memcmp(plan->mods[0].value, before, sizeof(before)) == 0,
              "child application preserves queued plan bytes");
        target_ulong applied = 0;
        memcpy(&applied, g2h(source.addr), sizeof(applied));
        CHECK(applied == value, "child application writes private value");
        snapshot_modification_manager_reset(false);
    }

    memset(&source, 0, sizeof(source));
    source.addr = R_EAX;
    source.size = sizeof(target_ulong);
    value = 0x8877665544332211ULL;
    memcpy(source.value, &value, sizeof(value));
    plan = snapshot_mutation_new(
        &source, SNAPSHOT_MUTATION_BYTES, source.value, source.size, 0, NULL);
    CHECK(plan != NULL, "register application plan allocates");
    if (plan != NULL) {
        uint8_t before[sizeof(plan->mods[0].value)];
        memcpy(before, plan->mods[0].value, sizeof(before));
        mod_manager = g_new0(ModificationManager, 1);
        mod_manager->modifications = g_queue_new();
        mod_manager->current = plan;
        mutation_analysis_started = true;
        snapshot_modify_memory(env);
        CHECK(env->regs[R_EAX] == value,
              "register destination uses the legacy selector contract");
        CHECK(memcmp(plan->mods[0].value, before, sizeof(before)) == 0,
              "register application preserves queued plan bytes");
        snapshot_modification_manager_reset(false);
    }
    g_free(env);
}

static void test_invalid_patch_result(void)
{
    int fds[2];
    int status = pipe(fds);
    CHECK(status == 0, "create patch-result stream");
    if (status != 0) return;
    const char row[] = "[patch] [id 1] [br 1] [v 1]\n";
    CHECK(write(fds[1], row, sizeof(row) - 1) == sizeof(row) - 1,
          "write out-of-range patch result");
    close(fds[1]);

    pid_t pid = fork();
    if (pid == 0) {
        uint32_t iteration = 1;
        BinradarManager manager = {0};
        manager.cur_iter = &iteration;
        manager.patch_fd_r = fds[0];
        manager.current = binradar_cache_new_iteration(&manager);
        manager.patch_result_parser = sbsv_parser_new(SBSV_PARSER_DEFAULT);
        if (sbsv_parser_add_schema(manager.patch_result_parser,
                "[patch] [id: int] [br: int] [v: int]") != SBSV_OK) {
            _exit(2);
        }
        binradar_cache_drain_patch(&manager, false);
        _exit(0);
    }
    close(fds[0]);
    status = 0;
    CHECK(pid > 0 && waitpid(pid, &status, 0) == pid &&
              WIFEXITED(status) && WEXITSTATUS(status) == 1,
          "out-of-range patch result is fatal rather than silently discarded");
}

/* Deliberately disagreeing live raw/tagged bounds expose ordering: a safe
 * authoritative tag must not erase the earlier UNKNOWN exact-bounds fault.
 * All interval lookup and publication below use the production managers. */
static void test_raw_first_real_regions(void)
{
    const target_ulong base = 0x92000000, pc = 0x400190;
    uint64_t saved_start = symbolic_start_code, saved_end = symbolic_end_code;
    target_ulong saved_entry = binradar_entrypoint;
    int saved_memcheck = binradar_memcheck_enabled;
    int saved_osprey = osprey_collect_enabled;
    Query queries[8] = {0};
    Expr expressions[8] = {0};
    Query *saved_queue = query_queue, *saved_query = next_query;
    Expr *saved_pool = pool, *saved_expr = next_free_expr;
    CPUArchState *env = g_new0(CPUArchState, 1);
    ProvPublishedFinding finding;
    reset_runtime();
    reset_shared_records();
    symbolic_start_code = 0x400000;
    symbolic_end_code = 0x401000;
    binradar_entrypoint = (target_ulong)-1;
    binradar_memcheck_enabled = 1;
    osprey_collect_enabled = 0;
    query_queue = queries;
    pool = expressions;
    provenance_set_shared_fault_ptr(&shared_trace_data->prov_pending_fault);
    snapshot_trace_alloc(base, 16, pc);
    PtrTag tag = provenance_create_object(base, 32, pc,
                                          PROV_PRODUCER_MALLOC_RETURN);
    PtrRegShadow *shadow = provenance_get_reg_shadow(env);
    const target_ulong widths[] = {16, ((target_ulong)1 << 32) + 16};
    for (unsigned pass = 0; pass < 3; ++pass) {
        provenance_clear_pending_fault();
        next_query = queries + 2;
        next_free_expr = expressions + 3;
        shadow->ea_meta = (struct ProvEAMeta){
            .valid = true, .base_reg = R_EDI, .index_reg = -1,
            .disp = 8, .aflags = MO_64, .override = -1,
            .base_val = base, .base_tag = tag,
        };
        target_ulong width = widths[pass == 2];
        if (pass == 1) {
            /* Public allocator scope suppresses semantic checking, not raw. */
            target_ulong stack_low = 0x700000;
            sem_allocator_scope(env, &stack_low);
            sem_mem_access(env, base + 8, width, pc,
                           SEM_MEM_F_RAW_FIRST | SEM_MEM_F_PROVENANCE_CHECK,
                           SEM_OP_INTEGER, SEM_INTERVAL_EXACT_WIDTH,
                           SEM_PRODUCER_INTEGER_MODRM);
            sem_allocator_scope(env, NULL);
        } else {
            sem_mem_access(env, base + 8, width, pc,
                           SEM_MEM_F_RAW_FIRST | SEM_MEM_F_PROVENANCE_CHECK,
                           SEM_OP_INTEGER, SEM_INTERVAL_EXACT_WIDTH,
                           SEM_PRODUCER_INTEGER_MODRM);
        }
        CHECK(provenance_snapshot_pending_finding(&finding) &&
                  finding.payload.quality == (pass == 2
                      ? PROV_FINDING_TAGGED : PROV_FINDING_FALLBACK) &&
                  finding.payload.object_id == (pass == 2 ? tag.object_id : 0) &&
                  finding.payload.access_addr == base + 8 &&
                  finding.payload.access_width == width &&
                  finding.finding_query_idx == 2 && finding.finding_expr_idx == 3,
              "raw-first retains raw OOB before safe tag/opaque consumer or promotes matching wide fault");
        CHECK(shared_trace_data->prov_pending_fault.fallback.ready &&
                  shared_trace_data->prov_pending_fault.fallback.payload.object_id == 0 &&
                  shared_trace_data->prov_pending_fault.fallback.finding_query_idx == 2 &&
                  shared_trace_data->prov_pending_fault.fallback.finding_expr_idx == 3,
              "UNKNOWN publication remains committed beneath tagged promotion");
        CHECK(!shadow->ea_meta.valid, "raw-first consumes EA including opaque scope");
        next_query = queries + 6;
        next_free_expr = expressions + 7;
        /* A later access cannot steal the first event's retained cursors. */
        provenance_check_access(env, base + 8, width, pc, NULL, -1, 0);
        CHECK(provenance_snapshot_pending_finding(&finding) &&
                  finding.finding_query_idx == 2 && finding.finding_expr_idx == 3,
              "repeated same-PC access preserves first finding cursors");
    }
    provenance_clear_pending_fault();
    provenance_retire_object(base);
    snapshot_trace_free(base, pc);
    reset_shared_records();
    symbolic_start_code = saved_start;
    symbolic_end_code = saved_end;
    binradar_entrypoint = saved_entry;
    binradar_memcheck_enabled = saved_memcheck;
    osprey_collect_enabled = saved_osprey;
    query_queue = saved_queue;
    next_query = saved_query;
    pool = saved_pool;
    next_free_expr = saved_expr;
    g_free(env);
}

static void test_request_metadata_real_regions(void)
{
    const target_ulong base = 0x91000000;
    const target_ulong pc = 0x400180;
    const target_ulong wide = ((target_ulong)1 << 32) + 1;
    uint64_t saved_start = symbolic_start_code;
    uint64_t saved_end = symbolic_end_code;
    target_ulong saved_entry = binradar_entrypoint;
    int saved_memcheck = binradar_memcheck_enabled;
    CPUArchState *env = g_new0(CPUArchState, 1);
    ProvPublishedFinding finding = {0};
    reset_runtime();
    reset_shared_records();
    symbolic_start_code = 0x400000;
    symbolic_end_code = 0x401000;
    binradar_entrypoint = (target_ulong)-1;
    binradar_memcheck_enabled = 1;
    provenance_get_reg_shadow(env)->syscall_pc = pc;
    provenance_set_shared_fault_ptr(&shared_trace_data->prov_pending_fault);
    snapshot_trace_alloc(base, 16, pc);
    PtrTag tag = provenance_create_object(base, 16, pc,
                                          PROV_PRODUCER_MALLOC_RETURN);
    tag.concrete_value = base + 8;
    tag.concrete_offset = 8;
    shared_trace_data->prim_access_cnt = 17;
    shared_trace_data->ptr_access_cnt = 19;
    shared_trace_data->prim_idx = 5;
    shared_trace_data->ptr_idx = 7;
    shared_trace_data->mutation_read_witness.state =
        SNAPSHOT_MUTATION_READ_WITNESS_DIFFERENT_VALUE;

    provenance_check_syscall_request_tagged(env, base + 8, wide, (PtrTag){0});
    CHECK(provenance_snapshot_pending_finding(&finding) &&
              finding.payload.quality == PROV_FINDING_FALLBACK &&
              finding.payload.origin == PROV_FINDING_ORIGIN_SYSCALL_REQUEST &&
              finding.payload.object_id == 0 &&
              finding.payload.object_base == base &&
              finding.payload.access_width == wide,
          "UNKNOWN request uses the real live interval without reading payload");
    int64_t first_query = finding.finding_query_idx;
    int64_t first_expr = finding.finding_expr_idx;
    provenance_check_access(env, base + 8, wide, pc, &tag, -1, base + 8);
    CHECK(provenance_snapshot_pending_finding(&finding) &&
              finding.payload.quality == PROV_FINDING_FALLBACK &&
              finding.payload.origin == PROV_FINDING_ORIGIN_SYSCALL_REQUEST,
          "an actual access cannot promote a request fallback");
    provenance_check_syscall_request_tagged(env, base + 8,
                                             wide + ((target_ulong)1 << 32), tag);
    CHECK(provenance_snapshot_pending_finding(&finding) &&
              finding.payload.quality == PROV_FINDING_FALLBACK &&
              finding.payload.access_width == wide,
          "equal low 32 bits do not identify the same requested range");
    provenance_check_syscall_request_tagged(env, base + 8, wide, tag);
    CHECK(provenance_snapshot_pending_finding(&finding) &&
              finding.payload.quality == PROV_FINDING_TAGGED &&
              finding.payload.origin == PROV_FINDING_ORIGIN_SYSCALL_REQUEST &&
              finding.payload.object_id == tag.object_id &&
              finding.payload.access_width == wide &&
              finding.finding_query_idx == first_query &&
              finding.finding_expr_idx == first_expr,
          "matching request promotion keeps complete width and first cursors");
    provenance_clear_pending_fault();
    provenance_check_access(env, base + 8, wide, pc, NULL, -1, 0);
    provenance_check_syscall_request_tagged(env, base + 8, wide, tag);
    CHECK(provenance_snapshot_pending_finding(&finding) &&
              finding.payload.quality == PROV_FINDING_FALLBACK &&
              finding.payload.origin == PROV_FINDING_ORIGIN_ACCESS,
          "a request cannot relabel an earlier actual-access fallback");
    provenance_clear_pending_fault();
    provenance_check_syscall_request_tagged(env, base + 16, 1, (PtrTag){0});
    CHECK(!provenance_snapshot_pending_finding(&finding),
          "UNKNOWN one-past address does not invent an object identity");
    provenance_retire_object(base);
    snapshot_trace_free(base, pc);
    provenance_check_syscall_request_tagged(env, base, 1, (PtrTag){0});
    CHECK(!provenance_snapshot_pending_finding(&finding),
          "UNKNOWN retired numeric address does not become a request UAF");
    CHECK(shared_trace_data->prim_access_cnt == 17 &&
              shared_trace_data->ptr_access_cnt == 19 &&
              shared_trace_data->prim_idx == 5 && shared_trace_data->ptr_idx == 7 &&
              shared_trace_data->mutation_read_witness.state ==
                  SNAPSHOT_MUTATION_READ_WITNESS_DIFFERENT_VALUE,
          "metadata checks preserve load counters and existing witness state");

    reset_shared_records();
    symbolic_start_code = saved_start;
    symbolic_end_code = saved_end;
    binradar_entrypoint = saved_entry;
    binradar_memcheck_enabled = saved_memcheck;
    g_free(env);
}

static void test_cached_request_evidence(void)
{
    uint32_t iteration = 1;
    BinradarManager manager = {0};
    manager.patch_max_id = 1;
    manager.patch_cnt = 1;
    manager.cur_iter = &iteration;
    manager.current = binradar_cache_new_iteration(&manager);
    manager.evidence_file = tmpfile();
    CHECK(manager.evidence_file != NULL, "request evidence opens private stream");
    if (manager.evidence_file == NULL) {
        g_free(manager.current->patch_results);
        g_free(manager.current);
        return;
    }
    CHECK(br_evidence_write_header(manager.evidence_file,
                                  BR_EVIDENCE_KIND_BINRADAR),
          "request evidence writes its versioned header");
    SnapshotExitInfo info = {
        .valid = 1,
        .crashed = 1,
        .fault_reference_valid = 1,
        .fault_reference_source = SNAPSHOT_FAULT_REFERENCE_SYSCALL_REQUEST,
        .finding_stopped = 1,
        .fault_addr = 0x40001234,
        .fault_site = { .valid = true, .image_offset = 0x1234 },
    };
    memset(info.fault_site.image_id, 0xab, sizeof(info.fault_site.image_id));
    info.finding_stopped = 0;
    binradar_cache_record_outcome(&manager, 0, &info);
    CHECK(!binradar_cache_commit(&manager),
          "an access/request crash without controlled completion cannot commit");
    info.finding_stopped = 1;
    info.fault_reference_source = SNAPSHOT_FAULT_REFERENCE_GUEST_SIGNAL;
    binradar_cache_record_outcome(&manager, 0, &info);
    CHECK(!binradar_cache_commit(&manager),
          "a genuine guest signal cannot claim finding-stop authentication");
    info.fault_reference_source = SNAPSHOT_FAULT_REFERENCE_SYSCALL_REQUEST;
    binradar_cache_record_outcome(&manager, 0, &info);
    CHECK(binradar_cache_commit(&manager),
          "a request-source baseline is a usable canonical crash");
    rewind(manager.evidence_file);
    uint8_t encoded[128];
    size_t encoded_size = fread(encoded, 1, sizeof(encoded), manager.evidence_file);
    CHECK(encoded_size == 103 && br_evidence_read_u16(encoded + 8) == 6 &&
              br_evidence_read_u16(encoded + 38) == 3 &&
              encoded[36] == BR_EVIDENCE_OUTCOME_CRASH && encoded[37] == 7 &&
              memcmp(encoded + 56, info.fault_site.image_id, 32) == 0,
          "canonical v6 authenticates a requested DSO finding stop");
    CHECK(fseek(manager.evidence_file, 0, SEEK_END) == 0,
          "request evidence resumes at the committed boundary");
    long committed_end = ftell(manager.evidence_file);

    iteration = 2;
    info.fault_reference_source = SNAPSHOT_FAULT_REFERENCE_PROVENANCE_ACCESS;
    binradar_cache_record_outcome(&manager, 0, &info);
    info.fault_reference_source = SNAPSHOT_FAULT_REFERENCE_SYSCALL_REQUEST;
    binradar_cache_record_outcome(&manager, 1, &info);
    manager.current->patch_results[1].representative = 0;
    CHECK(!binradar_cache_commit(&manager) &&
              ftell(manager.evidence_file) == committed_end,
          "equal sites with differing representative sources cannot commit");
    for (unsigned i = 0; i < 2; i++) {
        manager.current->patch_results[i].fault_reference_source =
            SNAPSHOT_FAULT_REFERENCE_UNAVAILABLE;
    }
    CHECK(!binradar_cache_commit(&manager) &&
              ftell(manager.evidence_file) == committed_end,
          "an unavailable crash source cannot append a partial frame");
    for (unsigned i = 0; i < 2; i++) {
        PatchedResult *result = &manager.current->patch_results[i];
        result->is_crash = false;
        result->fault_reference_valid = false;
        result->fault_site.valid = false;
        result->fault_reference_source = SNAPSHOT_FAULT_REFERENCE_SYSCALL_REQUEST;
    }
    CHECK(!binradar_cache_commit(&manager) &&
              ftell(manager.evidence_file) == committed_end,
          "normal outcomes cannot carry a requested-crash source");
    binradar_cache_clear_iteration(&manager);
    g_free(manager.current->patch_results);
    g_free(manager.current);
    fclose(manager.evidence_file);
}

/* Exercise the production commit -> feedback path, not a hand-installed
 * oracle. A stale original/external reference must lose to selected-artifact
 * attempt 1, and mutated patch zero must never become a new reference. */
static void test_cached_artifact_fault_oracle(void)
{
    for (unsigned scenario = 0; scenario < 3; scenario++) {
        uint32_t iteration = 1;
        BinradarManager manager = {0};
        SnapshotExitInfo baseline = { .valid = 1 };
        const bool crash = scenario != 0;
        GError *error = NULL;
        char *directory = g_dir_make_tmp("binradar-oracle-XXXXXX", &error);
        CHECK(directory != NULL && error == NULL,
              "artifact oracle creates a private feedback directory");
        if (directory == NULL) {
            if (error != NULL) g_error_free(error);
            continue;
        }
        manager.patch_max_id = 1;
        manager.patch_cnt = 1;
        manager.cur_iter = &iteration;
        manager.current = binradar_cache_new_iteration(&manager);
        manager.evidence_file = tmpfile();
        CHECK(manager.evidence_file != NULL,
              "artifact oracle opens a private evidence stream");
        if (manager.evidence_file == NULL) {
            g_free(manager.current->patch_results);
            g_free(manager.current);
            rmdir(directory);
            g_free(directory);
            continue;
        }
        CHECK(br_evidence_write_header(manager.evidence_file,
                                      BR_EVIDENCE_KIND_BINRADAR),
              "artifact oracle writes the canonical evidence header");

        /* Model a differing reference inherited from original PROBE/external
         * configuration, including a DSO identity that must be cleared. */
        manager.poc_fault_valid = true;
        manager.poc_fault_source = SNAPSHOT_FAULT_REFERENCE_PROVENANCE_ACCESS;
        manager.poc_fault_addr = 0x7777;
        manager.poc_fault_site.valid = true;
        manager.poc_fault_site.image_offset = 0x77;
        memset(manager.poc_fault_site.image_id, 0xcc, 32);
        baseline.crashed = crash;
        baseline.finding_stopped = scenario == 2;
        baseline.fault_reference_valid = crash;
        baseline.fault_reference_source = !crash
            ? SNAPSHOT_FAULT_REFERENCE_UNAVAILABLE
            : scenario == 1 ? SNAPSHOT_FAULT_REFERENCE_GUEST_SIGNAL
                            : SNAPSHOT_FAULT_REFERENCE_SYSCALL_REQUEST;
        baseline.fault_addr = scenario == 2 ? 0x40001234 : 0;
        if (scenario == 2) {
            baseline.fault_site.valid = true;
            baseline.fault_site.image_offset = 0x1234;
            memset(baseline.fault_site.image_id, 0xab, 32);
        }
        if (scenario == 1) {
            baseline.fault_signal = TARGET_SIGSEGV;
            baseline.fault_callee_site.valid = true;
            baseline.fault_callee_site.image_offset = 0x100;
            memset(baseline.fault_callee_site.image_id, 0xab, 32);
            SnapshotExitInfo invalid = baseline;
            invalid.fault_reference_source = SNAPSHOT_FAULT_REFERENCE_UNAVAILABLE;
            binradar_cache_record_outcome(&manager, 0, &invalid);
            CHECK(!binradar_cache_commit(&manager) &&
                      manager.poc_fault_valid &&
                      manager.poc_fault_addr == 0x7777 &&
                      manager.poc_fault_source ==
                          SNAPSHOT_FAULT_REFERENCE_PROVENANCE_ACCESS,
                  "rejected baseline does not initialize the artifact oracle");
        }
        binradar_cache_record_outcome(&manager, 0, &baseline);
        CHECK(binradar_cache_commit(&manager),
              "artifact baseline commits without feedback or branch hits");
        CHECK(manager.poc_fault_valid == crash &&
                  manager.poc_finding_stopped == baseline.finding_stopped &&
                  manager.poc_fault_source == baseline.fault_reference_source &&
                  manager.poc_fault_addr == baseline.fault_addr &&
                  manager.poc_fault_site.valid == baseline.fault_site.valid &&
                  manager.poc_fault_site.image_offset ==
                      baseline.fault_site.image_offset &&
                  memcmp(manager.poc_fault_site.image_id,
                         baseline.fault_site.image_id, 32) == 0,
              "committed artifact baseline replaces the external oracle");

        manager.feedback_dir = directory;
        manager.cache_bytes = g_byte_array_new();
        const uint8_t snapshot[] = {'B', 'R', 'C', 'H'};
        g_byte_array_append(manager.cache_bytes, snapshot, sizeof(snapshot));
        GArray *branches = g_array_new(FALSE, FALSE, sizeof(int));
        if (scenario == 1) {
            SnapshotExitInfo other = baseline;
            CHECK(binradar_matches_poc(&manager, &other), "identical callee and signal match");
            other.fault_signal = TARGET_SIGABRT;
            CHECK(!binradar_matches_poc(&manager, &other), "different signals at one caller differ");
            other = baseline;
            other.fault_callee_site.image_offset++;
            CHECK(!binradar_matches_poc(&manager, &other), "distinct DSO functions at one caller differ");
            other.fault_callee_site.valid = false;
            CHECK(!binradar_matches_poc(&manager, &other), "missing callee is not a wildcard");
        }
        for (iteration = 2; iteration <= 3; iteration++) {
            for (uint32_t patch = 0; patch <= 1; patch++) {
                const bool matching = patch == (iteration == 2 ? 1u : 0u);
                SnapshotExitInfo info = baseline;
                info.crashed = 1;
                info.fault_reference_valid = 1;
                if (!crash || !matching) {
                    info.fault_reference_source =
                        SNAPSHOT_FAULT_REFERENCE_PROVENANCE_ACCESS;
                    info.fault_addr = 0x7777;
                    info.fault_signal = 0;
                    info.fault_callee_site = (ProvenanceFaultSite){0};
                    info.fault_site = (ProvenanceFaultSite){0};
                } else if (info.fault_site.valid) {
                    /* DSO identity matches despite a different load address. */
                    info.fault_addr += 0x100000;
                }
                info.finding_stopped = info.fault_reference_source !=
                    SNAPSHOT_FAULT_REFERENCE_GUEST_SIGNAL;
                binradar_cache_record_outcome(&manager, patch, &info);
                CHECK(binradar_cache_feedback_write(
                          &manager, iteration, patch, branches, NULL),
                      "artifact oracle stages patch-zero and representative feedback");
            }
            CHECK(binradar_cache_commit(&manager),
                  "mutated attempt commits and publishes its feedback");
            CHECK(manager.poc_fault_valid == crash &&
                      manager.poc_finding_stopped == baseline.finding_stopped &&
                      manager.poc_fault_source == baseline.fault_reference_source &&
                      manager.poc_fault_addr == baseline.fault_addr &&
                      manager.poc_fault_site.valid == baseline.fault_site.valid &&
                      manager.poc_fault_site.image_offset ==
                          baseline.fault_site.image_offset &&
                      memcmp(manager.poc_fault_site.image_id,
                             baseline.fault_site.image_id, 32) == 0,
                  "later commits cannot replace even an unavailable baseline");
            for (uint32_t patch = 0; patch <= 1; patch++) {
                char *name = g_strdup_printf(
                    "iteration-%08u-patch-%08u.sbsv", iteration, patch);
                char *path = g_build_filename(directory, name, NULL);
                char *metadata = NULL;
                const bool matching = patch == (iteration == 2 ? 1u : 0u);
                CHECK(g_file_get_contents(path, &metadata, NULL, NULL),
                      "committed artifact feedback is consumer-visible");
                if (metadata != NULL) {
                    CHECK(strstr(metadata, crash && matching
                              ? "[same-fault true] [result malicious]"
                              : "[same-fault false] [result ignored]") != NULL,
                          "consumer classification uses only immutable artifact baseline");
                    char *reference = g_strdup_printf(
                        "[poc-fault-addr %lx] [poc-fault-valid %s] "
                        "[poc-fault-source %s]", baseline.fault_addr,
                        crash ? "true" : "false",
                        snapshot_fault_reference_source_name(
                            baseline.fault_reference_source));
                    CHECK(strstr(metadata, reference) != NULL,
                          "feedback preserves baseline source and valid zero address");
                    g_free(reference);
                    char image[65];
                    snapshot_fault_site_image_text(&baseline.fault_site, image);
                    reference = g_strdup_printf(
                        "[poc-fault-image %s] [poc-fault-image-offset %"
                        PRIx64 "]", image, baseline.fault_site.image_offset);
                    CHECK(strstr(metadata, reference) != NULL,
                          "consumer feedback retains baseline DSO identity or none");
                    g_free(reference);
                }
                g_free(metadata);
                unlink(path);
                g_free(path);
                g_free(name);
                name = g_strdup_printf(
                    "iteration-%08u-patch-%08u.brch", iteration, patch);
                path = g_build_filename(directory, name, NULL);
                unlink(path);
                g_free(path);
                g_free(name);
            }
        }
        binradar_cache_feedback_release(&manager);
        g_array_free(branches, TRUE);
        g_byte_array_free(manager.cache_bytes, TRUE);
        g_free(manager.current->patch_results);
        g_free(manager.current);
        fclose(manager.evidence_file);
        rmdir(directory);
        g_free(directory);
    }
}

static void test_patch_zero_feedback_retention(void)
{
    char *directory = g_dir_make_tmp("binradar-retention-XXXXXX", NULL);
    uint32_t iteration = 1;
    BinradarManager manager = {
        .cur_iter = &iteration, .feedback_dir = directory,
        .cache_enabled = true, .replay_mode = true,
        .cache_family = BRCACHE_FAMILY_GENERIC, .evidence_file = tmpfile(),
    };
    CHECK(directory && manager.evidence_file,
          "patch-zero feedback has a private destination and evidence stream");
    if (!directory || !manager.evidence_file) {
        if (directory) rmdir(directory);
        if (manager.evidence_file) fclose(manager.evidence_file);
        g_free(directory);
        return;
    }
    manager.current = binradar_cache_new_iteration(&manager);
    SnapshotExitInfo baseline = {
        .valid = 1, .crashed = 1, .fault_reference_valid = 1,
        .fault_reference_source = SNAPSHOT_FAULT_REFERENCE_GUEST_SIGNAL,
        .fault_signal = TARGET_SIGSEGV,
        .fault_addr = 0x401234,
    };
    binradar_cache_record_outcome(&manager, 0, &baseline);
    CHECK(br_evidence_write_header(manager.evidence_file,
                                   BR_EVIDENCE_KIND_BINRADAR) &&
              binradar_cache_commit(&manager), "baseline is committed first");
    off_t baseline_end = ftello(manager.evidence_file);
    iteration = 2;
    const SnapshotExitInfo normal = { .valid = 1 };
    binradar_cache_record_outcome(&manager, 0, &normal);
    const struct {
        BinradarSnapshotHeader header;
        uint64_t regs[16];
    } capture = {
        .header = {.magic = BRCACHE_SNAPSHOT_MAGIC,
                   .version = BRCACHE_SNAPSHOT_VERSION},
        .regs = {0x401234, 0x4000},
    };
    manager.cache_bytes = g_byte_array_new();
    g_byte_array_append(manager.cache_bytes, (const uint8_t *)&capture, sizeof(capture));
    int branch = 0;
    GArray *observed = g_array_new(FALSE, FALSE, sizeof(int));
    g_array_append_val(observed, branch);
    manager.current->patch_results[0].br_taken = observed;
    GArray *branches = NULL;
    CHECK(binradar_cache_vector(&manager, 0, 0, &branches) &&
              binradar_cache_observed_matches(observed, branches),
          "patch-zero feedback authenticates a complete register-only hit");

    /* A missing directory makes even a temporary disk write observable. */
    CHECK(rmdir(directory) == 0 &&
              binradar_cache_feedback_write(&manager, iteration, 0, branches, NULL) &&
              !g_file_test(directory, G_FILE_TEST_EXISTS),
          "no disk staging before the retention decision");
    binradar_cache_feedback_drop(&manager);
    CHECK(!g_file_test(directory, G_FILE_TEST_EXISTS) &&
              ftello(manager.evidence_file) == baseline_end,
          "discarded capture has neither files nor evidence");
    CHECK(binradar_cache_feedback_write(&manager, iteration, 0, branches, NULL) &&
              !binradar_cache_commit(&manager) &&
              ftello(manager.evidence_file) == baseline_end,
          "retained capture cannot commit when its directory disappeared");
    CHECK(g_mkdir(directory, 0700) == 0, "restore the private destination");
    manager.capture_status = BRCACHE_CAPTURE_OVERFLOW;
    CHECK(!binradar_cache_feedback_write(&manager, iteration, 0, branches, NULL),
          "overflow rejects even a valid-looking prefix");
    manager.capture_status = BRCACHE_CAPTURE_OK;
    char *snapshot = g_build_filename(
        directory, "iteration-00000002-patch-00000000.brch", NULL);
    char *sidecar = g_build_filename(
        directory, "iteration-00000002-patch-00000000.sbsv", NULL);
    CHECK(symlink("absent", sidecar) == 0 &&
              binradar_cache_feedback_write(&manager, iteration, 0, branches, NULL) &&
              !binradar_cache_commit(&manager) &&
              !g_file_test(snapshot, G_FILE_TEST_EXISTS) &&
              g_file_test(sidecar, G_FILE_TEST_IS_SYMLINK) &&
              fseeko(manager.evidence_file, 0, SEEK_END) == 0 &&
              ftello(manager.evidence_file) == baseline_end,
          "second-file collision preserves the destination and rolls back bytes and frame");
    unlink(sidecar);
    SnapshotMutationWrite write = {
        .kind = SNAPSHOT_MUTATION_BYTES, .addr = 0x4000, .size = 1, .value = {0xab},
    };
    const BinradarMutationFeedbackView view = { .writes = &write, .write_count = 1 };
    CHECK(binradar_cache_feedback_write(&manager, iteration, 0, branches, &view),
          "retained capture owns its mutation metadata");
    write.value[0] = 0xcd;
    if (branches) g_array_free(branches, TRUE);
    char *contents = NULL, *metadata = NULL;
    gsize size = 0;
    CHECK(binradar_cache_commit(&manager) &&
              g_file_get_contents(snapshot, &contents, &size, NULL) &&
              size == sizeof(capture) && !memcmp(contents, &capture, size) &&
              g_file_get_contents(sidecar, &metadata, NULL, NULL) &&
              strstr(metadata, "[snapshot-count 1] [branches 0]") &&
              strstr(metadata, "[value ab]") &&
              ftello(manager.evidence_file) > baseline_end,
          "published BRCH and metadata retain the real observation and original write");
    g_free(metadata);
    g_free(contents);
    unlink(snapshot);
    unlink(sidecar);
    g_free(snapshot);
    g_free(sidecar);
    binradar_cache_feedback_release(&manager);
    CHECK(rmdir(directory) == 0, "retention leaves no private staging files");
    g_free(directory);
    binradar_cache_clear_iteration(&manager);
    g_free(manager.current->patch_results);
    g_free(manager.current);
    g_byte_array_unref(manager.cache_bytes);
    fclose(manager.evidence_file);
}

static void test_cached_feedback_writer(void)
{
    GError *error = NULL;
    char *directory = g_dir_make_tmp("binradar-feedback-test-XXXXXX", &error);
    CHECK(directory != NULL && error == NULL,
          "feedback writer creates temporary directory");
    if (directory == NULL) {
        if (error != NULL) g_error_free(error);
        return;
    }

    BinradarManager manager = {0};
    manager.patch_max_id = 3;
    manager.current = binradar_cache_new_iteration(&manager);
    manager.feedback_dir = directory;
    manager.poc_fault_valid = true;
    manager.poc_fault_source = SNAPSHOT_FAULT_REFERENCE_SYSCALL_REQUEST;
    manager.poc_finding_stopped = true;
    manager.poc_fault_addr = 0x1234;
    manager.cache_bytes = g_byte_array_new();
    const uint8_t snapshot[] = {'B', 'R', 'C', 'H'};
    g_byte_array_append(manager.cache_bytes, snapshot, sizeof(snapshot));

    GArray *branches = g_array_new(FALSE, FALSE, sizeof(int));
    int branch = 0;
    g_array_append_val(branches, branch);
    branch = 1;
    g_array_append_val(branches, branch);

    SnapshotMutationWrite writes[2] = {0};
    writes[0].kind = SNAPSHOT_MUTATION_BYTES;
    writes[0].addr = 0x4000;
    writes[0].size = 2;
    writes[0].value[0] = 0xaa;
    writes[0].value[1] = 0xbb;
    writes[1].kind = SNAPSHOT_MUTATION_POINTER_OOB;
    writes[1].addr = 0x4008;
    writes[1].size = sizeof(target_ulong);
    writes[1].value[0] = 0xcc;
    writes[1].value[1] = 0xdd;
    const BinradarMutationFeedbackView mutation = {
        .writes = writes,
        .write_count = G_N_ELEMENTS(writes),
    };

    const char *expected_results[] = {"benign", "ignored", "malicious"};
    const bool crashes[] = {false, true, true};
    const target_ulong faults[] = {0, 0x5678, 0x1234};
    for (uint32_t patch = 1; patch <= 3; patch++) {
        PatchedResult *result = &manager.current->patch_results[patch];
        result->patch_id = patch;
        result->representative = patch;
        result->is_crash = crashes[patch - 1];
        result->finding_stopped = result->is_crash;
        result->fault_reference_valid = result->is_crash;
        result->fault_reference_source = !result->is_crash
            ? SNAPSHOT_FAULT_REFERENCE_UNAVAILABLE
            : patch == 3 ? SNAPSHOT_FAULT_REFERENCE_SYSCALL_REQUEST
                         : SNAPSHOT_FAULT_REFERENCE_PROVENANCE_ACCESS;
        result->fault_loc = faults[patch - 1];
        CHECK(binradar_cache_feedback_write(
                  &manager, 2, patch, branches, &mutation),
              "feedback writer stages representative pair");
        CHECK(binradar_cache_feedback_publish(&manager),
              "staged feedback pair publishes completely");

        char *metadata_name = g_strdup_printf(
            "iteration-00000002-patch-%08u.sbsv", patch);
        char *metadata_path = g_build_filename(directory, metadata_name, NULL);
        char *metadata = NULL;
        gsize metadata_size = 0;
        CHECK(g_file_get_contents(metadata_path, &metadata, &metadata_size,
                                  NULL),
              "feedback metadata is readable");
        if (metadata != NULL) {
            char *classification = g_strdup_printf("[result %s]",
                                                    expected_results[patch - 1]);
            CHECK(strstr(metadata, classification) != NULL,
                  "feedback classification matches POC fault location");
            CHECK(strstr(metadata, "[binradar-feedback] [version 5]") != NULL &&
                  strstr(metadata, patch == 1
                      ? "[finding-stopped false] [poc-finding-stopped true]"
                      : "[finding-stopped true] [poc-finding-stopped true]") != NULL,
                  "feedback retains independent observed and baseline controlled stops");
            CHECK(strstr(metadata, "[branches 0,1]") != NULL &&
                  strstr(metadata, "[mutation-writes 2]") != NULL &&
                  strstr(metadata, "[index 0] [kind bytes]") != NULL &&
                  strstr(metadata, "[value aabb]") != NULL &&
                  strstr(metadata, "[index 1] [kind pointer-oob]") != NULL &&
                  strstr(metadata, "[value ccdd000000000000]") != NULL,
                  "feedback metadata records every ordered plan write");
            if (patch == 3) {
                CHECK(strstr(metadata, "[fault-source syscall-request]") != NULL &&
                      strstr(metadata, "[poc-fault-source syscall-request]") != NULL,
                      "feedback preserves request origin on both references");
                sbsv_parser *parser = sbsv_parser_new(SBSV_PARSER_DEFAULT);
                CHECK(sbsv_parser_add_schema(parser,
                    "[binradar-feedback] [version: int] [iteration: int] "
                    "[patch: int] [snapshot-file: str] "
                    "[snapshot-count: int] [branches: str] [outcome: str] "
                    "[fault-addr: str] [fault-valid: bool] "
                    "[fault-source: str] [poc-fault-addr: str] "
                    "[poc-fault-valid: bool] [poc-fault-source: str] "
                    "[same-fault: bool] [result: str] "
                    "[mutation-writes: int]") == SBSV_OK &&
                    sbsv_parser_add_schema(parser,
                    "[binradar-mutation] [index: int] "
                    "[kind: str] [addr: str] [size: int] [value: str] "
                    "[target-extent: int]") == SBSV_OK &&
                    sbsv_parser_loads(parser, metadata) == SBSV_OK,
                    "feedback metadata is valid SBSV");
                const sbsv_row **rows = NULL;
                size_t row_count = 0;
                CHECK(sbsv_parser_get_rows(parser, "binradar-feedback",
                                           &rows, &row_count) == SBSV_OK &&
                      row_count == 1,
                      "feedback metadata has one run row");
                sbsv_free_row_ref_array(rows);
                rows = NULL;
                row_count = 0;
                CHECK(sbsv_parser_get_rows(parser,
                                           "binradar-mutation",
                                           &rows, &row_count) == SBSV_OK &&
                      row_count == 2,
                      "feedback metadata has one row per plan write");
                sbsv_free_row_ref_array(rows);
                sbsv_parser_free(parser);
            }
            g_free(classification);
        }
        g_free(metadata);
        g_free(metadata_path);
        g_free(metadata_name);
    }

    /* An explicitly valid PC-zero reference must classify as malicious;
     * making the POC reference unavailable must instead ignore the same
     * numeric crash address. */
    {
        PatchedResult *zero = &manager.current->patch_results[3];
        char *zero_name;
        char *zero_path;
        char *zero_snapshot;
        char *zero_metadata = NULL;
        gsize zero_metadata_size = 0;
        zero->is_crash = true;
        zero->fault_reference_valid = true;
        zero->fault_reference_source = SNAPSHOT_FAULT_REFERENCE_GUEST_SIGNAL;
        zero->fault_signal = TARGET_SIGSEGV;
        zero->finding_stopped = false;
        zero->fault_loc = 0;
        manager.poc_fault_valid = true;
        manager.poc_finding_stopped = false;
        manager.poc_fault_source = SNAPSHOT_FAULT_REFERENCE_GUEST_SIGNAL;
        manager.poc_fault_signal = TARGET_SIGSEGV;
        manager.poc_fault_addr = 0;
        CHECK(binradar_cache_feedback_write(
                  &manager, 3, 3, branches, &mutation),
              "feedback writer stages an explicitly valid PC-zero crash");
        CHECK(binradar_cache_feedback_publish(&manager),
              "staged feedback pair publishes completely");
        zero_name = g_strdup("iteration-00000003-patch-00000003.sbsv");
        zero_path = g_build_filename(directory, zero_name, NULL);
        CHECK(g_file_get_contents(zero_path, &zero_metadata,
                                  &zero_metadata_size, NULL) &&
              strstr(zero_metadata, "[result malicious]") != NULL,
              "valid PC-zero reference remains malicious");
        g_free(zero_metadata);
        zero_metadata = NULL;
        zero_snapshot = g_strdup("iteration-00000003-patch-00000003.brch");
        {
            char *snapshot_file = g_build_filename(directory, zero_snapshot,
                                                   NULL);
            unlink(snapshot_file);
            g_free(snapshot_file);
        }
        g_free(zero_snapshot);
        unlink(zero_path);
        g_free(zero_path);
        g_free(zero_name);
        zero->is_crash = true;
        zero->fault_reference_valid = true;
        zero->fault_reference_source = SNAPSHOT_FAULT_REFERENCE_GUEST_SIGNAL;
        zero->fault_signal = TARGET_SIGSEGV;
        zero->finding_stopped = false;
        zero->fault_loc = 0x1234;
        manager.poc_fault_signal = 0;
        manager.poc_fault_valid = true;
        manager.poc_finding_stopped = true;
        manager.poc_fault_source = SNAPSHOT_FAULT_REFERENCE_PROVENANCE_ACCESS;
        manager.poc_fault_addr = 0x1234;
        CHECK(binradar_cache_feedback_write(
                  &manager, 3, 3, branches, &mutation),
              "feedback writer stages mixed-source same-PC crash");
        CHECK(binradar_cache_feedback_publish(&manager),
              "staged mixed-source pair publishes completely");
        zero_name = g_strdup("iteration-00000003-patch-00000003.sbsv");
        zero_path = g_build_filename(directory, zero_name, NULL);
        CHECK(g_file_get_contents(zero_path, &zero_metadata,
                                  &zero_metadata_size, NULL) &&
              strstr(zero_metadata, "[same-fault false]") != NULL &&
              strstr(zero_metadata, "[result ignored]") != NULL &&
              strstr(zero_metadata, "[finding-stopped false] [poc-finding-stopped true]") != NULL,
              "mixed-source same-PC crash is not the baseline fault");
        g_free(zero_metadata);
        zero_metadata = NULL;
        zero_snapshot = g_strdup("iteration-00000003-patch-00000003.brch");
        {
            char *snapshot_file = g_build_filename(directory, zero_snapshot,
                                                   NULL);
            unlink(snapshot_file);
            g_free(snapshot_file);
        }
        g_free(zero_snapshot);
        unlink(zero_path);
        g_free(zero_path);
        g_free(zero_name);
        zero->fault_loc = 0;
        manager.poc_fault_valid = false;
        manager.poc_finding_stopped = false;
        manager.poc_fault_source = SNAPSHOT_FAULT_REFERENCE_UNAVAILABLE;
        CHECK(binradar_cache_feedback_write(
                  &manager, 4, 3, branches, &mutation),
              "feedback writer stages unavailable POC reference");
        CHECK(binradar_cache_feedback_publish(&manager),
              "staged feedback pair publishes completely");
        zero_name = g_strdup("iteration-00000004-patch-00000003.sbsv");
        zero_path = g_build_filename(directory, zero_name, NULL);
        CHECK(g_file_get_contents(zero_path, &zero_metadata,
                                  &zero_metadata_size, NULL) &&
              strstr(zero_metadata, "[result ignored]") != NULL,
              "unavailable POC reference ignores crash feedback");
        g_free(zero_metadata);
        unlink(zero_path);
        zero_snapshot = g_strdup("iteration-00000004-patch-00000003.brch");
        {
            char *snapshot_file = g_build_filename(directory, zero_snapshot,
                                                   NULL);
            unlink(snapshot_file);
            g_free(snapshot_file);
        }
        g_free(zero_snapshot);
        g_free(zero_path);
        g_free(zero_name);
    }

    /* A forkserver child may exit during mutation validation, before guest
     * execution.  Its inherited manager must not remove the parent's staged
     * pair. */
    {
        BinradarManager *saved_manager = binradar_manager;
        char *staged_path = g_build_filename(
            directory, "iteration-00000005-patch-00000001.brch", NULL);
        int status = 0;
        CHECK(binradar_cache_feedback_write(
                  &manager, 5, 1, branches, &mutation),
              "child-cleanup fixture stages a complete pair");
        binradar_cache_reset_child(&manager);
        g_byte_array_append(manager.cache_bytes, (const uint8_t *)"next", 4);
        binradar_manager = &manager;
        pid_t pid = fork();
        if (pid == 0) {
            afl_fork_child = 1;
            exit_with_status(1);
        }
        CHECK(pid > 0 && waitpid(pid, &status, 0) == pid &&
                  WIFEXITED(status) && WEXITSTATUS(status) == 1,
              "forkserver child exits through manager-aware cleanup");
        binradar_manager = saved_manager;
        char *captured = NULL;
        gsize size = 0;
        CHECK(binradar_cache_feedback_publish(&manager) &&
                  g_file_get_contents(staged_path, &captured, &size, NULL) &&
                  size == sizeof(snapshot) && memcmp(captured, snapshot, size) == 0,
              "child cleanup and buffer reuse preserve the parent's staged bytes");
        g_free(captured);
        unlink(staged_path);
        g_free(staged_path);
        char *sidecar = g_build_filename(
            directory, "iteration-00000005-patch-00000001.sbsv", NULL);
        unlink(sidecar);
        g_free(sidecar);
    }

    /* A second-file collision must not leave the first half of a pair in the
     * committed directory.  This exercises rollback after the BRCH link has
     * already succeeded. */
    {
        char *blocked_path = g_build_filename(
            directory, "iteration-00000005-patch-00000001.sbsv", NULL);
        char *rolled_back_path = g_build_filename(
            directory, "iteration-00000005-patch-00000001.brch", NULL);
        CHECK(g_mkdir(blocked_path, 0700) == 0,
              "feedback rollback fixture creates destination collision");
        CHECK(binradar_cache_feedback_write(
                  &manager, 5, 1, branches, &mutation),
              "feedback rollback fixture stages a complete pair");
        CHECK(!binradar_cache_feedback_publish(&manager),
              "feedback publication reports a second-file failure");
        CHECK(!g_file_test(rolled_back_path, G_FILE_TEST_EXISTS),
              "feedback publication rolls back the first installed file");
        CHECK(manager.feedback_staging_dir == NULL,
              "feedback failure removes the attempt staging directory");
        rmdir(blocked_path);
        g_free(rolled_back_path);
        g_free(blocked_path);
    }

    char *snapshot_path = g_build_filename(
        directory, "iteration-00000002-patch-00000003.brch", NULL);
    char *snapshot_data = NULL;
    gsize snapshot_size = 0;
    CHECK(g_file_get_contents(snapshot_path, &snapshot_data, &snapshot_size,
                              NULL) &&
          snapshot_size == sizeof(snapshot) &&
          memcmp(snapshot_data, snapshot, sizeof(snapshot)) == 0,
          "feedback snapshot preserves validated BRCH bytes");
    g_free(snapshot_data);
    g_free(snapshot_path);

    for (uint32_t patch = 1; patch <= 3; patch++) {
        char *stem = g_strdup_printf(
            "iteration-00000002-patch-%08u", patch);
        char *name = g_strconcat(stem, ".brch", NULL);
        char *path = g_build_filename(directory, name, NULL);
        unlink(path);
        g_free(path);
        g_free(name);
        name = g_strconcat(stem, ".sbsv", NULL);
        path = g_build_filename(directory, name, NULL);
        unlink(path);
        g_free(path);
        g_free(name);
        g_free(stem);
    }
    binradar_cache_feedback_release(&manager);
    rmdir(directory);
    g_array_free(branches, TRUE);
    g_byte_array_free(manager.cache_bytes, TRUE);
    g_free(manager.current->patch_results);
    g_free(manager.current);
    g_free(directory);
}

/* ------------------------------------------------------------------ */
/* Entry                                                               */
/* ------------------------------------------------------------------ */

/* ------------------------------------------------------------------ */
/* Symbolic boundary advisor (Package 2)                               */
/* ------------------------------------------------------------------ */

/* Build a frozen arena and baseline that the advisor can traverse.  Nodes are
 * appended in index order and every operand points backwards, exactly like the
 * real pools.  The caller owns arena/query arrays and the baseline entries. */
typedef struct SymbolicFixture {
    Expr arena[64];
    uint32_t arena_len;
    Query queries[16];
    uint32_t query_len;
    SnapshotMutationBaseline baseline;
    SnapshotMutationBaselineEntry entries[8];
    uint32_t entry_count;
} SymbolicFixture;

static void fixture_arena(Expr *node, uint8_t opkind, Expr *op1,
                          bool op1_const, uint64_t op1_value, Expr *op2,
                          bool op2_const, uint64_t op2_value)
{
    memset(node, 0, sizeof(*node));
    node->opkind = opkind;
    node->op1_is_const = op1_const ? 1 : 0;
    node->op2_is_const = op2_const ? 1 : 0;
    node->op1 = op1_const ? (Expr *)(uintptr_t)op1_value : op1;
    node->op2 = op2_const ? (Expr *)(uintptr_t)op2_value : op2;
}

static uint32_t fixture_push(SymbolicFixture *fx, uint8_t opkind, Expr *op1,
                             bool op1_const, uint64_t op1_value, Expr *op2,
                             bool op2_const, uint64_t op2_value)
{
    uint32_t index = fx->arena_len++;
    fixture_arena(&fx->arena[index], opkind, op1, op1_const, op1_value, op2,
                  op2_const, op2_value);
    return index;
}

static uint32_t fixture_leaf(SymbolicFixture *fx)
{
    uint32_t index = fx->arena_len++;
    memset(&fx->arena[index], 0, sizeof(fx->arena[index]));
    fx->arena[index].opkind = IS_SYMBOLIC;
    return index;
}

static void fixture_branch(SymbolicFixture *fx, uint8_t opkind, Expr *op1,
                           bool op1_const, uint64_t op1_value, Expr *op2,
                           bool op2_const, uint64_t op2_value, uint64_t width)
{
    uint32_t index;
    Query *query;
    memset(&fx->queries[fx->query_len], 0, sizeof(fx->queries[0]));
    index = fixture_push(fx, opkind, op1, op1_const, op1_value, op2, op2_const,
                         op2_value);
    fx->arena[index].op3 = (Expr *)(uintptr_t)width;
    query = &fx->queries[fx->query_len++];
    query->query = &fx->arena[index];
}

/* One primitive source at `cell` with `observed` bytes loaded 4 bytes wide. */
static void fixture_source(SymbolicFixture *fx, uintptr_t cell,
                           uint32_t observed, uint32_t root_index,
                           int64_t query_index)
{
    SnapshotMutationBaselineEntry *entry = &fx->entries[fx->entry_count];
    memset(entry, 0, sizeof(*entry));
    entry->token.run_epoch = 11;
    entry->token.source_ordinal = fx->entry_count;
    entry->lane = SNAPSHOT_MUTATION_LANE_PRIMITIVE;
    entry->source_kind = SNAPSHOT_MUTATION_SOURCE_PRIMITIVE;
    entry->eligible = true;
    entry->typed_eligible = true;
    entry->addr = cell;
    entry->size = 4;
    entry->observed_read_valid = true;
    memcpy(entry->observed_read_bytes, &observed, sizeof(observed));
    memcpy(entry->planner_bytes, &observed, sizeof(observed));
    entry->expr_index = root_index;
    entry->query_index = query_index;
    entry->root_extension = SNAPSHOT_ROOT_ZEXT;
    fx->entry_count++;
}

/* Bind a source's load root the way a real child suffix does: an admitted
 * `BINRADAR_CONCRETIZATION` wrapper whose copied address, width, and bytes
 * match the retained record.  The advisor traces a branch back to a memory
 * cell only through this evidence, because the retained per-address record
 * keeps just the last load of that address. */
static void fixture_bind(SymbolicFixture *fx, uint32_t root_index,
                         uintptr_t cell, uint32_t observed)
{
    uint32_t index = fixture_push(fx, BINRADAR_CONCRETIZATION,
                                  &fx->arena[root_index], false, 0, NULL, true,
                                  0);
    Query *query;

    memcpy(&fx->arena[index].op2, &observed, sizeof(observed));
    fx->arena[index].op2_is_const = 1;
    fx->arena[index].op3 = (Expr *)(uintptr_t)4;
    fx->arena[index].op3_is_const = 1;
    query = &fx->queries[fx->query_len++];
    query->query = &fx->arena[index];
    query->address = cell;
}

static void fixture_init(SymbolicFixture *fx)
{
    memset(fx, 0, sizeof(*fx));
    fx->baseline.run_epoch = 11;
    fx->baseline.counts_valid = true;
    fx->baseline.entries = fx->entries;
}

static void fixture_seal(SymbolicFixture *fx, uint64_t expr_entry,
                         uint64_t query_entry)
{
    fx->baseline.entry_count = fx->entry_count;
    fx->baseline.expr_start = (int64_t)expr_entry;
    fx->baseline.expr_end = (int64_t)fx->arena_len;
    fx->baseline.query_start = (int64_t)query_entry;
    fx->baseline.query_end = (int64_t)fx->query_len;
}

/* Run the advisor in boundary mode against the fixture and return accepted
 * families.  Configuration is process-global, so this forces the mode and
 * restores OFF afterwards to keep later groups deterministic. */
static void symbolic_configure(SnapshotSymbolicMode mode)
{
    static bool forced = false;
    if (!forced) {
        snapshot_symbolic_configure();
        forced = true;
    }
    s_symbolic_config.mode = mode;
    s_symbolic_config.valid = true;
}

static uint32_t symbolic_run_fixture(SymbolicFixture *fx,
                                     SnapshotMutationCoordinator *coordinator,
                                     SnapshotMutationProposalSink *sink)
{
    SnapshotSymbolicView view;
    memset(&view, 0, sizeof(view));
    view.expr_base = fx->arena;
    view.query_base = fx->queries;
    view.expr_entry = fx->baseline.expr_start;
    view.expr_exit = fx->baseline.expr_end;
    view.query_entry = fx->baseline.query_start;
    view.query_exit = fx->baseline.query_end;
    view.baseline = &fx->baseline;
    view.run_epoch = fx->baseline.run_epoch;
    sink->coordinator = coordinator;
    sink->advisor_id = SNAPSHOT_SYMBOLIC_ADVISOR_ID;
    sink->advisor_priority = SNAPSHOT_SYMBOLIC_ADVISOR_PRIORITY;
    return snapshot_symbolic_run(&view, sink);
}

static SnapshotMutationCoordinator fixture_coordinator(SymbolicFixture *fx)
{
    SnapshotMutationCoordinator coordinator;
    memset(&coordinator, 0, sizeof(coordinator));
    coordinator.baseline = &fx->baseline;
    coordinator.families = g_ptr_array_new_with_free_func(
        snapshot_mutation_proposal_family_free);
    coordinator.staged = g_ptr_array_new_with_free_func(
        (GDestroyNotify)snapshot_mutation_free);
    return coordinator;
}

/* Canonical textual dump of every staged plan descriptor.  Used to prove that
 * a mode which must not change the queue leaves it byte-identical. */
static GString *dump_staged_plans(const SnapshotMutationCoordinator *coordinator)
{
    GString *out = g_string_new(NULL);

    for (guint i = 0; i < coordinator->staged->len; i++) {
        const SnapshotMutationPlan *plan =
            g_ptr_array_index(coordinator->staged, i);
        g_string_append_printf(out,
                               "plan[%u] mods=%u advisor=%u ordinal=%u "
                               "family=%llu\n",
                               i, plan->num_mods, plan->advisor_id,
                               plan->source_ordinal,
                               (unsigned long long)plan->family_id);
        for (uint32_t m = 0; m < plan->num_mods; m++) {
            const SnapshotMutationWrite *mod = &plan->mods[m];
            g_string_append_printf(out,
                                   "  mod[%u] addr=%llx size=%u kind=%u "
                                   "value=",
                                   m, (unsigned long long)mod->addr,
                                   mod->size, (uint32_t)mod->kind);
            for (size_t b = 0; b < sizeof(mod->value); b++) {
                g_string_append_printf(out, "%02x", mod->value[b]);
            }
            g_string_append_printf(out,
                                   " target-raw=%llx target-end=%llx "
                                   "extent=%llu\n",
                                   (unsigned long long)mod->target.resolved_raw,
                                   (unsigned long long)mod->target.resolved_end,
                                   (unsigned long long)mod->target.extent);
        }
    }
    return out;
}

/* Package 4: the feedback sidecar must describe the plan the boundary advisor
 * actually applied, and the child must have observed the same value.  This
 * links three independently-produced artifacts -- the advisor's family, the
 * owned plan the child applied, and the version-2 sidecar bytes -- instead of
 * asserting each one separately. */
static void test_symbolic_feedback_matches_applied_plan(void)
{
    SymbolicFixture fx;
    SnapshotMutationCoordinator coordinator;
    SnapshotMutationProposalSink sink;
    uintptr_t cell = TEST_GUEST_BASE + 0xe600;
    uint32_t leaf, zext;
    uint32_t proposed = 0;
    GError *error = NULL;
    char *directory;
    BinradarManager manager = {0};
    char *metadata_path = NULL;
    char *metadata = NULL;
    gsize metadata_size = 0;

    reset_runtime();
    fixture_init(&fx);
    leaf = fixture_leaf(&fx);
    zext = fixture_push(&fx, ZEXT, &fx.arena[leaf], false, 0, NULL, true, 32);
    fixture_source(&fx, cell, 0x0010, (int64_t)zext, 0);
    fixture_bind(&fx, zext, cell, 0x0010);
    fixture_branch(&fx, LTU, &fx.arena[zext], false, 0, NULL, true, 0x1000, 8);
    fixture_seal(&fx, 0, 0);

    coordinator = fixture_coordinator(&fx);
    symbolic_configure(SNAPSHOT_SYMBOLIC_BOUNDARY);
    CHECK(symbolic_run_fixture(&fx, &coordinator, &sink) == 1 &&
              coordinator.families->len == 1,
          "advisor proposes one family for the feedback cross-check");
    if (coordinator.families->len != 1) {
        g_ptr_array_free(coordinator.families, TRUE);
        g_ptr_array_free(coordinator.staged, TRUE);
        symbolic_configure(SNAPSHOT_SYMBOLIC_OFF);
        return;
    }
    CHECK(snapshot_mutation_stage_family(
              &coordinator, g_ptr_array_index(coordinator.families, 0)) &&
              coordinator.staged->len ==
                  ((SnapshotMutationProposalFamily *)g_ptr_array_index(
                      coordinator.families, 0))->variant_count,
          "advisor family stages every bounded variant as one owned plan");
    memcpy(&proposed,
           ((SnapshotMutationPlan *)g_ptr_array_index(
                coordinator.staged, 0))->mods[0].value,
           sizeof(proposed));
    CHECK(proposed == 0x1000,
          "applied plan carries the synthesized boundary value");

    /* Feed the owned plan to the production writer as the child's mutation
     * plan, exactly as the forkserver parent does before a mutation child. */
    directory = g_dir_make_tmp("binradar-symbolic-feedback-XXXXXX", &error);
    CHECK(directory != NULL && error == NULL,
          "symbolic feedback fixture creates a temporary directory");
    if (directory != NULL) {
        const uint8_t snapshot[] = {'B', 'R', 'C', 'H'};
        GArray *branches = g_array_new(FALSE, FALSE, sizeof(int));
        int branch = 1;

        manager.patch_max_id = 2;
        manager.current = binradar_cache_new_iteration(&manager);
        manager.feedback_dir = directory;
        manager.poc_fault_valid = true;
        manager.poc_fault_source = SNAPSHOT_FAULT_REFERENCE_GUEST_SIGNAL;
        manager.poc_fault_signal = TARGET_SIGSEGV;
        manager.poc_fault_addr = 0x1234;
        manager.cache_bytes = g_byte_array_new();
        g_byte_array_append(manager.cache_bytes, snapshot, sizeof(snapshot));
        g_array_append_val(branches, branch);
        for (uint32_t patch = 1; patch <= 2; patch++) {
            PatchedResult *result = &manager.current->patch_results[patch];
            result->patch_id = patch;
            result->representative = patch;
            result->is_crash = patch == 2;
            result->fault_signal = result->is_crash ? TARGET_SIGSEGV : 0;
            result->fault_reference_valid = result->is_crash;
            result->fault_reference_source = result->is_crash
                ? SNAPSHOT_FAULT_REFERENCE_GUEST_SIGNAL
                : SNAPSHOT_FAULT_REFERENCE_UNAVAILABLE;
            result->fault_loc = patch == 2 ? 0x1234u : 0u;
        }
        const SnapshotMutationPlan *feedback_plan =
            g_ptr_array_index(coordinator.staged, 0);
        const BinradarMutationFeedbackView mutation = {
            .writes = feedback_plan->mods,
            .write_count = feedback_plan->num_mods,
        };
        CHECK(binradar_cache_feedback_write(
                  &manager, 4, 1, branches, &mutation),
              "feedback writer stages the representative child pair");
        {
            char *staged_pair = g_build_filename(
                directory, "iteration-00000004-patch-00000001.sbsv", NULL);
            CHECK(!g_file_test(staged_pair, G_FILE_TEST_EXISTS),
                  "a staged pair is not yet committed sweep evidence");
            g_free(staged_pair);
        }
        CHECK(binradar_cache_feedback_publish(&manager),
              "staged feedback pair publishes completely");

        metadata_path = g_build_filename(
            directory, "iteration-00000004-patch-00000001.sbsv", NULL);
        CHECK(g_file_get_contents(metadata_path, &metadata, &metadata_size,
                                  NULL),
              "symbolic feedback sidecar is readable");
        if (metadata != NULL) {
            sbsv_parser *parser = sbsv_parser_new(SBSV_PARSER_DEFAULT);
            const sbsv_row **rows = NULL;
            size_t row_count = 0;
            const char *recorded = NULL;
            CHECK(sbsv_parser_add_schema(parser,
                "[binradar-feedback] [version: int] [iteration: int] "
                "[patch: int] [snapshot-file: str] [snapshot-count: int] "
                "[branches: str] [outcome: str] [fault-addr: str] "
                "[fault-valid: bool] [fault-source: str] "
                "[poc-fault-addr: str] [poc-fault-valid: bool] "
                "[poc-fault-source: str] [same-fault: bool] "
                "[result: str] [mutation-writes: int]") == SBSV_OK &&
                sbsv_parser_add_schema(parser,
                "[binradar-mutation] [index: int] [kind: str] [addr: str] "
                "[size: int] [value: str] [target-extent: int]") == SBSV_OK &&
                sbsv_parser_loads(parser, metadata) == SBSV_OK,
                "symbolic feedback sidecar is valid version-2 SBSV");
            CHECK(sbsv_parser_get_rows(parser, "binradar-mutation",
                                       &rows, &row_count) == SBSV_OK &&
                      row_count == 1,
                  "symbolic sidecar records exactly the one applied write");
            if (row_count == 1) {
                for (size_t field = 0;
                     field < sbsv_row_field_count(rows[0]); field++) {
                    if (strcmp(sbsv_field_name(&rows[0]->fields[field]),
                               "value") == 0) {
                        recorded = rows[0]->fields[field].value.data.
                            string_value;
                    }
                }
                CHECK(recorded != NULL &&
                          strcmp(recorded, "00100000") == 0,
                      "sidecar write value is the little-endian plan bytes");
            }
            sbsv_free_row_ref_array(rows);
            rows = NULL;
            row_count = 0;
            CHECK(sbsv_parser_get_rows(parser, "binradar-feedback",
                                       &rows, &row_count) == SBSV_OK &&
                      row_count == 1,
                  "symbolic sidecar has exactly one run row");
            sbsv_free_row_ref_array(rows);
            sbsv_parser_free(parser);
        }
        g_free(metadata);
        metadata = NULL;

        /* Iteration 1 is the baseline: no pair, because no mutation child
         * ran.  The writer must refuse rather than stage a stale plan. */
            CHECK(binradar_cache_feedback_write(
                  &manager, 1, 1, branches, &mutation),
              "iteration 1 is a no-op for the feedback writer");
        {
            char *iter1 = g_build_filename(
                directory, "iteration-00000001-patch-00000001.sbsv", NULL);
            CHECK(!g_file_test(iter1, G_FILE_TEST_EXISTS),
                  "iteration 1 writes no feedback pair");
            g_free(iter1);
        }

        g_array_free(branches, TRUE);
        g_byte_array_free(manager.cache_bytes, TRUE);
        binradar_cache_feedback_release(&manager);
        binradar_cache_clear_iteration(&manager);
        g_free(manager.current->patch_results);
        g_free(manager.current);
        {
            char *pair = g_build_filename(
                directory, "iteration-00000004-patch-00000001.brch", NULL);
            unlink(pair);
            g_free(pair);
            pair = g_build_filename(
                directory, "iteration-00000001-patch-00000001.sbsv", NULL);
            unlink(pair);
            g_free(pair);
            pair = g_build_filename(
                directory, "iteration-00000001-patch-00000001.brch", NULL);
            unlink(pair);
            g_free(pair);
        }
        unlink(metadata_path);
        g_free(metadata_path);
        rmdir(directory);
        g_free(directory);
    }
    g_ptr_array_free(coordinator.families, TRUE);
    g_ptr_array_free(coordinator.staged, TRUE);
    symbolic_configure(SNAPSHOT_SYMBOLIC_OFF);
}

/* The pair claims to describe one real child.  A member materialized from a
 * cached vector has no child of its own, so publication must be impossible for
 * it -- in both places that could produce one. */
static void test_feedback_requires_representative_child(void)
{
    GError *error = NULL;
    char *directory = g_dir_make_tmp("binradar-rep-feedback-XXXXXX", &error);
    BinradarManager manager = {0};
    GArray *branches = g_array_new(FALSE, FALSE, sizeof(int));
    char *pair_path = NULL;
    int branch = 1;

    CHECK(directory != NULL && error == NULL,
          "representative fixture creates a temporary directory");
    if (directory == NULL) {
        g_array_free(branches, TRUE);
        return;
    }
    manager.patch_max_id = 2;
    manager.current = binradar_cache_new_iteration(&manager);
    manager.feedback_dir = directory;
    manager.poc_fault_addr = 0x1234;
    manager.cache_bytes = g_byte_array_new();
    g_array_append_val(branches, branch);
    for (uint32_t patch = 1; patch <= 2; patch++) {
        PatchedResult *result = &manager.current->patch_results[patch];
        result->patch_id = patch;
        result->representative = patch;
        result->is_crash = false;
    }
    /* Materialize patch 2 from patch 1's cached vector exactly as the
     * forkserver parent does: same branch vector, representative = patch 1. */
    manager.current->patch_results[1].br_taken =
        g_array_sized_new(FALSE, FALSE, sizeof(int), branches->len);
    g_array_append_vals(manager.current->patch_results[1].br_taken,
                        branches->data, branches->len);
    const SnapshotExitInfo outcome = {.valid = 1};
    binradar_cache_materialize(&manager, 2, 1, branches, &outcome);
    CHECK(manager.current->patch_results[2].representative == 1,
          "cache hit records the representative that produced its vector");
    CHECK(binradar_cache_vectors_equal(
              manager.current->patch_results[2].br_taken, branches),
          "cache hit carries the representative's observed vector");

    /* The writer refuses a non-representative request outright: a cache hit
     * must never publish a sidecar pretending to be a real child. */
    CHECK(!binradar_cache_feedback_write(
              &manager, 4, 2, branches, NULL),
          "cache-materialized member is rejected by the feedback writer");
    pair_path = g_build_filename(
        directory, "iteration-00000004-patch-00000002.sbsv", NULL);
    CHECK(!g_file_test(pair_path, G_FILE_TEST_EXISTS),
          "cache-materialized member emits no feedback pair");
    g_free(pair_path);

    g_array_free(branches, TRUE);
    g_byte_array_free(manager.cache_bytes, TRUE);
    binradar_cache_feedback_release(&manager);
    binradar_cache_clear_iteration(&manager);
    g_free(manager.current->patch_results);
    g_free(manager.current);
    rmdir(directory);
    g_free(directory);
}

/* Malformed BRCH bytes must not be publishable.  The writer copies whatever
 * the capture holds, so the guard lives in the cache vector: a representative
 * whose captured snapshot cannot reproduce the observed branches disables
 * publication instead of emitting a pair no consumer can trust. */
static void test_feedback_rejects_malformed_brch(void)
{
    BinradarManager manager = {0};
    GArray *vector = NULL;
    const uint8_t truncated[] = {'B', 'R', 'C', 'H'};
    const uint8_t short_header[] = {0x42, 0x52, 0x43, 0x48, 0x01, 0x00};

    manager.cache_family = BRCACHE_FAMILY_GENERIC;
    manager.cache_bytes = g_byte_array_new();
    /* Fewer bytes than one header: the record walk must fail closed. */
    g_byte_array_append(manager.cache_bytes, truncated, sizeof(truncated));
    CHECK(!binradar_cache_vector(&manager, 1, 1, &vector) && vector == NULL,
          "a truncated snapshot stream rejects cache evaluation");
    g_byte_array_set_size(manager.cache_bytes, 0);
    g_byte_array_append(manager.cache_bytes, short_header,
                        sizeof(short_header));
    CHECK(!binradar_cache_vector(&manager, 1, 1, &vector) && vector == NULL,
          "a sub-header snapshot stream rejects cache evaluation");
    /* Both headers below have the complete register-only body. */
    g_byte_array_set_size(manager.cache_bytes, 0);
    BinradarSnapshotHeader header = {
        .magic = 0xdeadbeefu,
        .version = BRCACHE_SNAPSHOT_VERSION,
    };
    uint8_t zero_payload[16 * sizeof(uint64_t)] = {0};
    g_byte_array_append(manager.cache_bytes, (const uint8_t *)&header,
                        sizeof(header));
    g_byte_array_append(manager.cache_bytes, zero_payload, sizeof(zero_payload));
    CHECK(!binradar_cache_vector(&manager, 0, 0, &vector) && vector == NULL,
          "a bad-magic snapshot stream rejects cache evaluation");
    header.magic = BRCACHE_SNAPSHOT_MAGIC;
    header.version = 1u;
    memcpy(manager.cache_bytes->data, &header, sizeof(header));
    CHECK(!binradar_cache_vector(&manager, 0, 0, &vector) && vector == NULL,
          "a complete legacy v1 register-only record rejects cache evaluation");
    g_byte_array_free(manager.cache_bytes, TRUE);
}

static void test_capture_limits(void)
{
    BinradarManager manager = {
        .cache_family = BRCACHE_FAMILY_CWE805, .cache_stack_size = 912,
        .observation_count = 5, .observation_crc32 = 19,
        .cache_bytes = g_byte_array_new(),
    };
    BinradarSnapshotHeader marker = {
        .magic = BRCACHE_SNAPSHOT_MAGIC, .version = BRCACHE_SNAPSHOT_VERSION,
        .flags = BRCACHE_FLAG_CWE805 | BRCACHE_FLAG_HAS_OBS | BRCACHE_FLAG_TRUNCATED,
        .obs_count = 5, .obs_plan_crc32 = 19,
    };
    GArray *observed = g_array_new(FALSE, TRUE, sizeof(int));
    GArray *vector = NULL;
    g_array_set_size(observed, 1);
    g_byte_array_append(manager.cache_bytes, (const uint8_t *)&marker, sizeof(marker));
    CHECK(binradar_cache_selected_vector(&manager, 0, observed, &vector) ==
              BRCACHE_CAPTURE_TRUNCATED && vector == NULL,
          "limit before the first hit is not an empty successful capture");
    CHECK(!binradar_cache_vector(&manager, 0, 0, &vector) && vector == NULL,
          "a limit marker never yields a reusable vector");

    /* Packed v4: one sparse clamp, 16 registers, stack, padded status and values. */
    BinradarSnapshotHeader header = marker;
    header.flags &= ~BRCACHE_FLAG_TRUNCATED;
    header.stack_size = manager.cache_stack_size;
    uint8_t body[4 + 20 + 128 + 912 + 8 + 40] = { [0] = 1, [8] = 1, [16] = 2 };
    g_byte_array_set_size(manager.cache_bytes, 0);
    g_byte_array_append(manager.cache_bytes, (const uint8_t *)&header, sizeof(header));
    g_byte_array_append(manager.cache_bytes, body, sizeof(body));
    guint prefix = manager.cache_bytes->len;
    g_array_set_size(observed, 3);
    for (unsigned i = 0; i < 13; ++i) {
        BinradarSnapshotHeader tail = marker;
        g_byte_array_set_size(manager.cache_bytes, prefix);
        g_array_index(observed, int, 0) = g_array_index(observed, int, 1) = 0;
        switch (i) {
        case 0: break;
        case 1: tail.magic++; break;
        case 2: tail.version = 2; break;
        case 3: tail.patch_id++; break;
        case 4: tail.stack_size = header.stack_size; break;
        case 5: tail.flags |= BRCACHE_FLAG_INVALID; break;
        case 6: tail.flags ^= BRCACHE_FLAG_CWE805; break;
        case 7: tail.obs_count--; break;
        case 8: tail.obs_plan_crc32++; break;
        case 9: g_array_index(observed, int, 0) = 1; break;
        case 10: g_array_index(observed, int, 1) = 1; break;
        case 11: tail.branch = 3; break;
        case 12: break; /* extra byte after the marker */
        }
        g_byte_array_append(manager.cache_bytes, (const uint8_t *)&tail, sizeof(tail));
        if (i == 12) g_byte_array_append(manager.cache_bytes, body, 1);
        CHECK(binradar_cache_selected_vector(&manager, 0, observed, &vector) ==
                  (i == 0 ? BRCACHE_CAPTURE_TRUNCATED : BRCACHE_CAPTURE_INVALID) &&
                  vector == NULL,
              "only an exact terminal marker following a matching prefix is a limit");
    }
    /* A long text stream outlives the binary writer's 8 MiB budget. */
    g_array_set_size(observed, 58112);
    g_byte_array_set_size(manager.cache_bytes, prefix);
    while (manager.cache_bytes->len + prefix <= 8u * 1024u * 1024u) {
        g_byte_array_append(manager.cache_bytes, (const uint8_t *)&header, sizeof(header));
        g_byte_array_append(manager.cache_bytes, body, sizeof(body));
    }
    g_byte_array_append(manager.cache_bytes, (const uint8_t *)&marker, sizeof(marker));
    CHECK(binradar_cache_selected_vector(&manager, 0, observed, &vector) ==
              BRCACHE_CAPTURE_TRUNCATED && vector == NULL,
          "an oversized sparse capture with continuing text never returns a prefix");

    int fds[2];
    CHECK(pipe(fds) == 0, "create capture pipe");
    CHECK(write(fds[1], body, 2) == 2, "queue over-limit bytes");
    close(fds[1]);
    manager.cache_fd_r = fds[0];
    g_byte_array_set_size(manager.cache_bytes, BRCACHE_MAX_CAPTURE_BYTES - 1);
    binradar_cache_drain_capture(&manager);
    CHECK(binradar_cache_selected_vector(&manager, 0, observed, &vector) ==
              BRCACHE_CAPTURE_OVERFLOW && vector == NULL,
          "parent cap rejects the whole capture without parsing a prefix");
    close(fds[0]);
    binradar_cache_drain_capture(&manager);
    CHECK(manager.capture_status == BRCACHE_CAPTURE_INVALID,
          "a channel read error is not a recoverable byte limit");
    binradar_cache_reset_child(&manager);
    CHECK(manager.capture_status == BRCACHE_CAPTURE_OK && manager.cache_bytes->len == 0,
          "next child starts with a fresh capture");
    g_array_free(observed, TRUE);
    g_byte_array_unref(manager.cache_bytes);
}

/* Mirror a real BRCH branch label, rather than only checking parser admission. */
static bool predicate_branch_matches(BinradarManager *manager,
                                      const char *descriptor,
                                      const uint64_t regs[16],
                                      const uint64_t clamps[256][2],
                                      int branch)
{
    BinradarSnapshotHeader header = {
        .magic = BRCACHE_SNAPSHOT_MAGIC,
        .version = manager->cache_family == BRCACHE_FAMILY_CWE805
            ? 3u : BRCACHE_SNAPSHOT_VERSION, /* dense clamps */
        .patch_id = 1,
        .branch = branch,
        .stack_size = manager->cache_stack_size,
        .flags = manager->cache_family == BRCACHE_FAMILY_CWE805
            ? BRCACHE_FLAG_CWE805 : 0,
    };
    uint8_t stack[8] = {0};
    GArray *vector = NULL;
    if (!binradar_replay_descriptor(manager, descriptor)) return false;
    g_byte_array_set_size(manager->cache_bytes, 0);
    g_byte_array_append(manager->cache_bytes, (const uint8_t *)&header,
                        sizeof(header));
    if (header.flags != 0) {
        g_byte_array_append(manager->cache_bytes, (const uint8_t *)clamps,
                            256u * 2u * sizeof(uint64_t));
    }
    g_byte_array_append(manager->cache_bytes, (const uint8_t *)regs,
                        16u * sizeof(uint64_t));
    g_assert(manager->cache_stack_size <= sizeof(stack));
    g_byte_array_append(manager->cache_bytes, stack, manager->cache_stack_size);
    bool ok = binradar_cache_vector(manager, 1, 1, &vector) &&
        vector->len == 1 && g_array_index(vector, int, 0) == branch;
    if (vector != NULL) g_array_free(vector, TRUE);
    return ok;
}

static void test_logical_predicate_native(void)
{
    BinradarManager manager = {
        .replay_mode = true, .cache_family = BRCACHE_FAMILY_GENERIC,
        .cache_stack_size = 0,
    };
    uint64_t regs[16] = {0};
    uint64_t clamps[256][2] = {{0}};
    manager.cache_predicates = g_new0(BinradarCachePredicate,
                                      BINRADAR_REPLAY_SLOT_COUNT);
    manager.selector = g_new0(BinradarPatchSelector, 1);
    manager.cache_bytes = g_byte_array_new();
    const struct { const char *descriptor; int branch; } generic[] = {
        {"Ap0/p1p0", 0}, {"Op7/p1p0", 1},
        {"A/p1p0p0", 2}, {"O/p1p0p1", 2},
        {"&p0/p1p0", 2}, {"|p1/p1p0", 2},
        {"=Op7p0p1", 1}, {"=Ap7n2p1", 1},
        {"+Ap0/p1p0p2", 1}, {"OAp0/p1p0p1", 1},
        {"On9223372036854775808p0", 1},
    };
    for (size_t i = 0; i < G_N_ELEMENTS(generic); i++) {
        CHECK(predicate_branch_matches(&manager, generic[i].descriptor,
                  regs, clamps, generic[i].branch),
              "native generic logical branch agrees with BRCH label");
    }
    CHECK(!predicate_branch_matches(&manager, "Op1p0", regs, clamps, 0),
          "native mirror rejects a wrong recorded logical branch");
    const char *invalid_generic[] = {
        "Ap0", "Op1v16", "Op1c1p0", "p18446744073709551616", "Ap0p1x",
    };
    for (size_t i = 0; i < G_N_ELEMENTS(invalid_generic); i++) {
        CHECK(!binradar_replay_descriptor(&manager, invalid_generic[i]) &&
                  manager.cache_predicates[2].expr_nodes == NULL,
              "generic validation includes skipped operands and clears slot");
    }
    char depth[260];
    memset(depth, '~', 255);
    memcpy(depth + 255, "p0", 3);
    CHECK(binradar_replay_descriptor(&manager, depth),
          "generic root-one depth 256 is accepted");
    memset(depth, '~', 256);
    memcpy(depth + 256, "p0", 3);
    CHECK(!binradar_replay_descriptor(&manager, depth),
          "generic depth 257 is rejected");
    char *long_descriptor = g_malloc0(BRCACHE_MAX_DESCRIPTOR + 2u);
    memset(long_descriptor, '0', BRCACHE_MAX_DESCRIPTOR + 1u);
    long_descriptor[0] = 'p';
    long_descriptor[BRCACHE_MAX_DESCRIPTOR] = '\0';
    CHECK(binradar_replay_descriptor(&manager, long_descriptor),
          "descriptor length 4095 is accepted");
    long_descriptor[BRCACHE_MAX_DESCRIPTOR] = '0';
    CHECK(!binradar_replay_descriptor(&manager, long_descriptor),
          "descriptor length 4096 is rejected");
    g_free(long_descriptor);

    manager.cache_family = BRCACHE_FAMILY_CWE805;
    manager.cache_stack_size = 8;
    regs[0] = 150; regs[1] = 50; regs[2] = UINT64_MAX;
    CHECK(predicate_branch_matches(&manager, "c4p3q1", regs, clamps, 1),
          "empty clamps cannot justify zero inclusive size");
    CHECK(predicate_branch_matches(&manager, "c4p2q2", regs, clamps, 2),
          "visited inclusive scale overflow traps even on an empty clamp");
    clamps[255][0] = 100; clamps[255][1] = 200;
    CHECK(predicate_branch_matches(&manager, "c4p1q2", regs, clamps, 0) &&
          predicate_branch_matches(&manager, "c2p1q2", regs, clamps, 1),
          "only inclusive sizes admit an exact nonempty fit");
    CHECK(predicate_branch_matches(&manager, "c3Ac1p0c2p1q1", regs,
              clamps, 0), "CWE conjunction uses the same safe clamp");
    CHECK(predicate_branch_matches(&manager, "c3Oc1p0c2p2q8", regs,
              clamps, 0), "CWE true LHS skips overflow on the first clamp");
    CHECK(predicate_branch_matches(&manager, "c3Ac1p3c2p2q8", regs,
              clamps, 1), "CWE false pointer skips every overflowing RHS");
    CHECK(predicate_branch_matches(&manager, "c3Oc2p2q8c1p0", regs,
              clamps, 2), "CWE visited overflow stays trapped before safe RHS");
    clamps[255][0] = 0; clamps[255][1] = 10;
    clamps[0][0] = 100; clamps[0][1] = 200;
    CHECK(predicate_branch_matches(&manager, "c3Oc1p0c2p2q8", regs,
              clamps, 2), "reverse clamp traversal cannot cancel prior trap");
    regs[1] = 20;
    CHECK(predicate_branch_matches(&manager, "c3Ac1p0c2p1q1", regs,
              clamps, 0), "later same-clamp conjunction may still succeed");
    clamps[0][1] = 110;
    regs[0] = 105;
    clamps[255][1] = 50;
    CHECK(predicate_branch_matches(&manager, "c3Ac1p0c2p1q1", regs,
              clamps, 1), "separate pointer and size witnesses are not combined");
    clamps[255][0] = 100; clamps[255][1] = 200;
    CHECK(predicate_branch_matches(&manager, "c3AOc1p0c2p2q8c2p2q8", regs,
              clamps, 2), "nested skipped RHS preserves its following sibling");
    const char *invalid_cwe[] = {
        "p0", "c3c1p0", "Ac1p0c1p1", "c3Ac1p0", "c3Oc1p0p0", "c3I0",
        "c3Oc1p0c2p16q1", "c3Oc1p0c2s8i65536q1",
        "c3Oc1p0c1s32i0", "c3Oc1p0c2s64i0q1",
        "c3Oc1p0c2s8i0q3", "c3Oc1p0c1s64i1",
    };
    for (size_t i = 0; i < G_N_ELEMENTS(invalid_cwe); i++) {
        CHECK(!binradar_replay_descriptor(&manager, invalid_cwe[i]),
              "CWE rejects malformed or uncaptured skipped leaf");
    }
    CHECK(binradar_replay_descriptor(&manager, "c3Oc1p0c1s64i0") &&
              manager.cache_predicates[1].stack_bytes == 8,
          "whole-tree extent includes a skipped last byte");
    manager.cache_stack_size = 524288;
    CHECK(binradar_replay_descriptor(&manager, "c1s64i65535") &&
              manager.cache_predicates[1].stack_bytes == 524288,
          "CWE maximum stack index is accepted with full extent");
    manager.cache_stack_size--;
    CHECK(!binradar_replay_descriptor(&manager, "c1s64i65535"),
          "CWE maximum cell must fit its entire width");
    manager.cache_stack_size = 8;
    GString *tree = g_string_new("c3");
    for (unsigned i = 0; i < 255; i++) g_string_append(tree, "Ac1p0");
    g_string_append(tree, "c1p0");
    CHECK(binradar_replay_descriptor(&manager, tree->str),
          "CWE envelope does not count toward depth 256");
    g_string_insert(tree, 2, "Ac1p0");
    CHECK(!binradar_replay_descriptor(&manager, tree->str),
          "CWE depth 257 is rejected");
    g_string_free(tree, TRUE);
    binradar_replay_release(&manager);
    for (unsigned i = 0; i < BINRADAR_REPLAY_SLOT_COUNT; i++) {
        g_free(manager.cache_predicates[i].descriptor);
        if (manager.cache_predicates[i].expr_nodes != NULL) {
            g_array_free(manager.cache_predicates[i].expr_nodes, TRUE);
        }
    }
    g_free(manager.cache_predicates);
    g_free(manager.selector);
    g_byte_array_free(manager.cache_bytes, TRUE);
}

/* Real native evaluator framing and short circuit cases with plan-bound slots. */
static void test_observation_predicate_native(void)
{
    struct {
        BinradarSnapshotHeader header;
        uint64_t regs[16];
        uint8_t status[8];
        uint64_t values[2];
    } record = {0};
    BinradarManager manager = {
        .replay_mode = true, .cache_family = BRCACHE_FAMILY_GENERIC,
        .observation_count = 2, .observation_crc32 = 1234,
    };
    manager.cache_predicates = g_new0(BinradarCachePredicate, BINRADAR_REPLAY_SLOT_COUNT);
    manager.selector = g_new0(BinradarPatchSelector, 1);
    manager.cache_bytes = g_byte_array_new();
    record.header = (BinradarSnapshotHeader){
        .magic = BRCACHE_SNAPSHOT_MAGIC, .version = BRCACHE_SNAPSHOT_VERSION,
        .patch_id = 1, .flags = BRCACHE_FLAG_HAS_OBS,
        .obs_count = 2, .obs_plan_crc32 = 1234,
    };
    const struct { const char *descriptor; int branch; } cases[] = {
        {"=o0p7", 1}, {"AV1o1", 0}, {"OV0o1", 1},
        {"o1", 2}, {"Ao1p0", 2}, {"Ap0o1", 0}, {"V1", 0},
    };
    record.values[0] = 7;
    record.status[1] = 3;
    for (size_t i = 0; i < G_N_ELEMENTS(cases); i++) {
        GArray *vector = NULL;
        record.header.branch = cases[i].branch;
        g_byte_array_set_size(manager.cache_bytes, 0);
        g_byte_array_append(manager.cache_bytes, (uint8_t *)&record, sizeof(record));
        CHECK(binradar_replay_descriptor(&manager, cases[i].descriptor) &&
              binradar_cache_vector(&manager, 1, 1, &vector) &&
              vector->len == 1 && g_array_index(vector, int, 0) == cases[i].branch,
              "native observation evaluates real bound statuses and short circuit order");
        if (vector) g_array_free(vector, TRUE);
    }
    CHECK(!binradar_replay_descriptor(&manager, "Op1o2") &&
          !binradar_replay_descriptor(&manager, "AV0V64"),
          "native bounds checks skipped observation and validity leaves");
    CHECK(!binradar_replay_descriptor(&manager, "I1") &&
          !binradar_replay_descriptor(&manager, "Op1I1") &&
          !binradar_replay_descriptor(&manager, "c3I1"),
          "generic descriptors reject CWE-only invalidity even in a dead operand");
    record.header.branch = 0;
    CHECK(binradar_replay_descriptor(&manager, "Ap0o1"), "native invalid capture descriptor set");
    for (unsigned failure = 0; failure < 8; failure++) {
        typeof(record) bad = record;
        switch (failure) {
        case 0: bad.header.version = 2; break;
        case 1: bad.header.obs_count = 1; break;
        case 2: bad.header.obs_plan_crc32++; break;
        case 3: bad.status[2] = 1; break;
        case 4: bad.status[1] = 5; break;
        case 5: bad.values[1] = 1; break;
        case 6: bad.header.flags = 0; break;
        case 7: bad.header.flags |= 16; break;
        }
        GArray *vector = NULL;
        g_byte_array_set_size(manager.cache_bytes, 0);
        g_byte_array_append(manager.cache_bytes, (uint8_t *)&bad, sizeof(bad));
        CHECK(!binradar_cache_vector(&manager, 1, 1, &vector),
              "native rejects legacy, mismatch, padding, status, value and flag corruption");
    }
    /* Observation pointer and size must be safe in one and the same clamp. */
    manager.cache_family = BRCACHE_FAMILY_CWE805;
    uint64_t clamps[256][2] = {{0}};
    clamps[0][0] = 100; clamps[0][1] = 110;
    clamps[255][0] = 0; clamps[255][1] = 100;
    record.header.version = 3u; /* legacy dense clamp table */
    record.header.flags |= BRCACHE_FLAG_CWE805;
    record.values[0] = 105; record.values[1] = 20; record.status[1] = 0;
    record.regs[3] = 20;
    const struct { const char *descriptor; int branch; uint8_t status; } cwe[] = {
        {"c3Ac1o0c2o1q1", 1, 0}, {"c3Oc1o0c2o1q1", 0, 0},
        {"c3AV1c1o0", 0, 0}, {"c3V1", 0, 0},
        {"c3AV1c5o1Gp3", 0, 0}, {"c5o1>p3", 1, 0},
        {"c5o0<o1", 1, 0}, {"c5o1Lo0", 0, 0},
        {"c5o0!u105", 1, 0}, {"c5o0=u105", 0, 0},
        {"c5o0<u18446744073709551615", 0, 0},
        {"c3AV1c5o1Gp3", 1, 3}, {"c5o1Gp3", 2, 3},
        {"c3Oc5o0=o1V0", 2, 3}, {"c3OV0c5o0=o1", 0, 3},
        {"c3I1", 1, 0}, {"c3I1", 0, 1}, {"c3I1", 0, 2},
        {"c3I1", 0, 3}, {"c3I1", 0, 4},
        {"c3OI1c5o1Gp3", 0, 0}, {"c3OI1c5o1>p3", 1, 0},
        {"c3OI1c5o1Gp3", 0, 3}, {"c3Oc5o1Gp3I1", 2, 3},
    };
    for (size_t i = 0; i < G_N_ELEMENTS(cwe); i++) {
        GArray *vector = NULL;
        record.status[1] = cwe[i].status;
        record.values[1] = cwe[i].status ? 0 : 20;
        record.header.branch = cwe[i].branch;
        g_byte_array_set_size(manager.cache_bytes, 0);
        g_byte_array_append(manager.cache_bytes, (uint8_t *)&record.header, sizeof(record.header));
        g_byte_array_append(manager.cache_bytes, (uint8_t *)clamps, sizeof(clamps));
        g_byte_array_append(manager.cache_bytes, (uint8_t *)record.regs,
                            sizeof(record) - sizeof(record.header));
        CHECK(binradar_replay_descriptor(&manager, cwe[i].descriptor) &&
              binradar_cache_vector(&manager, 1, 1, &vector),
              "native CWE observation and validity retain same-clamp semantics");
        if (vector) g_array_free(vector, TRUE);
    }
    const char *invalid_cwe[] = {
        "c3OV0I2", "c3I64", "c3I", "c3I-1", "c3I4294967296", "c3!V0", "I0",
        "c3Oc1o0c1o2", "c3OV0c5o2Gu0", "c3OV0c5o0Go2", "c3OV0c5o0Gp16",
        "c3OV0c4o2q1", "c3OV0c5o0Gu18446744073709551616", "c5o0Gs8i0",
        "c5o0+o0", "c5p0Gu1", "c4s64i0q1", "c4u0q1", "c4p0q3", "c5o0Gu1q1", "c5o0",
    };
    for (size_t i = 0; i < G_N_ELEMENTS(invalid_cwe); i++) {
        CHECK(!binradar_replay_descriptor(&manager, invalid_cwe[i]),
              "native CWE bounds checks both operands even on skipped leaves");
    }
    for (unsigned i = 0; i < BINRADAR_REPLAY_SLOT_COUNT; i++) {
        g_free(manager.cache_predicates[i].descriptor);
        if (manager.cache_predicates[i].expr_nodes)
            g_array_free(manager.cache_predicates[i].expr_nodes, TRUE);
    }
    g_free(manager.cache_predicates);
    g_free(manager.selector);
    g_byte_array_free(manager.cache_bytes, TRUE);
}

static bool lookup_descriptor(BinradarManager *manager, uint32_t mutation,
                              const char *descriptor, BinradarReplayResult *result)
{
    return binradar_replay_descriptor(manager, descriptor) &&
           binradar_replay_lookup(manager, mutation, result);
}

/* Positive trap evidence needs the complete executed request's channels, but
 * not a process outcome or target oracle. It must never enter reusable state. */
static void test_replay_predicate_trap_admission(void)
{
    struct {
        BinradarSnapshotHeader header;
        uint64_t regs[16];
        uint8_t stack[8];
    } captures[2] = {0};
    BinradarManager manager = {
        .replay_mode = true, .cache_enabled = true,
        .cache_family = BRCACHE_FAMILY_GENERIC, .patch_max_id = 1,
        .cache_stack_size = sizeof(captures[0].stack),
    };
    BinradarReplayResult result = {0};
    SnapshotExitInfo outcome = {0};
    const char *unsafe = "/v0v1";
    const char *guarded = "A!v1p0/v0v1";
    char *directory = g_dir_make_tmp("binradar-replay-trap-XXXXXX", NULL);
    char *saved_replay_dir = g_strdup(getenv("BINRADAR_REPLAY_DIR"));
    CHECK(directory != NULL, "trap replay creates a private directory");
    if (directory == NULL) return;
    g_setenv("BINRADAR_REPLAY_DIR", directory, TRUE);
    manager.cache_bytes = g_byte_array_new();
    manager.cache_predicates = g_new0(BinradarCachePredicate,
                                      BINRADAR_REPLAY_SLOT_COUNT);
    manager.selector_size = offsetof(BinradarPatchSelector, descriptor) +
                            BRCACHE_MAX_DESCRIPTOR + 1u;
    manager.selector = g_malloc0(manager.selector_size);
    manager.selector->descriptor_capacity = BRCACHE_MAX_DESCRIPTOR + 1u;
    manager.cur_patch_id = &manager.selector->patch_id;
    manager.cur_iter = &manager.selector->iteration;
    manager.current = g_new0(BinradarResult, 1);
    manager.current->patch_results = g_new0(PatchedResult, 2);
    GArray *observed = g_array_new(FALSE, FALSE, sizeof(int));
    const int branches[] = {1, 2};
    g_array_append_vals(observed, branches, 2);
    manager.current->patch_results[1].br_taken = observed;
    for (unsigned i = 0; i < 2; i++) {
        captures[i].header = (BinradarSnapshotHeader){
            .magic = BRCACHE_SNAPSHOT_MAGIC,
            .version = BRCACHE_SNAPSHOT_VERSION,
            .patch_id = 1, .branch = branches[i],
            .stack_size = manager.cache_stack_size,
        };
        captures[i].regs[0] = 1;
        captures[i].regs[1] = i == 0 ? 1 : 0;
    }
    memset(captures[1].stack, 0xff, sizeof(captures[1].stack));
    CHECK(binradar_replay_descriptor(&manager, unsafe) &&
              binradar_cache_publish_selector(&manager, 1, 7),
          "trap test publishes its actual executed descriptor");
    g_byte_array_append(manager.cache_bytes, (const uint8_t *)captures,
                        sizeof(captures));
    CHECK(binradar_replay_admit(&manager, 7, 1, unsafe, &outcome, &result) &&
              result.outcome == BINRADAR_REPLAY_OUTCOME_UNAVAILABLE &&
              result.reason == BINRADAR_REPLAY_REASON_PREDICATE_TRAP &&
              result.capture == NULL,
          "mixed normal/trap vector rejects even without exit or oracle");
    CHECK(binradar_replay_admit(&manager, 7, 1, unsafe, NULL, &result) &&
              result.reason == BINRADAR_REPLAY_REASON_PREDICATE_TRAP &&
              result.capture == NULL,
          "audit/deadline fallback cannot hide authenticated positive trap");
    CHECK(manager.replay_records == NULL && manager.replay_exact == NULL &&
              manager.replay_serial == 0,
          "trap classification creates no cache record or capture file");

    for (unsigned failure = 0; failure < 12; failure++) {
        g_byte_array_set_size(manager.cache_bytes, 0);
        g_byte_array_append(manager.cache_bytes, (const uint8_t *)captures,
                            sizeof(captures));
        g_array_index(observed, int, 1) = 2;
        manager.selector->iteration = 7;
        manager.selector->descriptor[0] = '/';
        manager.line_idx = 0;
        manager.capture_status = BRCACHE_CAPTURE_OK;
        const char *descriptor = unsafe;
        BinradarSnapshotHeader header = captures[1].header;
        switch (failure) {
        case 0: g_byte_array_set_size(manager.cache_bytes,
                                     sizeof(captures) - 1u); break;
        case 1: header.flags = BRCACHE_FLAG_TRUNCATED; break;
        case 2: header.patch_id = 0; break;
        case 3: header.branch = 1; break;
        case 4: header.stack_size--; break;
        case 5: header.version = 1; break;
        case 6: g_array_index(observed, int, 1) = 0; break;
        case 7: descriptor = guarded; break;
        case 8: manager.selector->iteration = 8; break;
        case 9: manager.line_idx = 1; break;
        case 10: manager.capture_status = BRCACHE_CAPTURE_OVERFLOW; break;
        case 11: manager.selector->descriptor[0] = '+'; break;
        }
        if (failure >= 1 && failure <= 5) {
            memcpy(manager.cache_bytes->data + sizeof(captures[0]),
                   &header, sizeof(header));
        }
        CHECK(!binradar_replay_admit(&manager, 7, 1, descriptor, NULL,
                                     &result) && result.capture == NULL &&
                  result.reason != BINRADAR_REPLAY_REASON_PREDICATE_TRAP,
              "partial/corrupt/unbound captures never establish a trap");
    }
    manager.line_idx = 0;
    manager.capture_status = BRCACHE_CAPTURE_OK;
    CHECK(binradar_replay_descriptor(&manager, guarded) &&
              binradar_cache_publish_selector(&manager, 1, 7),
          "guard-before-danger is a separately executed complete descriptor");
    captures[1].header.branch = 0;
    g_array_index(observed, int, 1) = 0;
    g_byte_array_set_size(manager.cache_bytes, 0);
    g_byte_array_append(manager.cache_bytes, (const uint8_t *)captures,
                        sizeof(captures));
    CHECK(!binradar_replay_admit(&manager, 7, 1, guarded, NULL, &result),
          "nontrapping timeout/audit observation is not promoted to reuse");
    outcome.valid = 1;
    CHECK(!binradar_replay_admit(&manager, 7, 1, guarded, &outcome, &result),
          "normal guard observation still requires the immutable oracle");
    manager.poc_fault_valid = true;
    CHECK(binradar_replay_admit(&manager, 7, 1, guarded, &outcome, &result) &&
              result.outcome == BINRADAR_REPLAY_OUTCOME_NORMAL &&
              result.reason == BINRADAR_REPLAY_REASON_NONE &&
              result.capture != NULL,
          "guard-before-danger retains ordinary reusable normal behavior");
    char *capture_path = result.capture;
    char *bytes = NULL;
    gsize size = 0;
    CHECK(capture_path != NULL &&
              g_file_get_contents(capture_path, &bytes, &size, NULL) &&
              size == sizeof(captures) && memcmp(bytes, captures, size) == 0,
          "resident replay preserves both generic stack payloads in hit order");
    g_free(bytes);
    CHECK(lookup_descriptor(&manager, 7, guarded, &result) &&
              result.source == BINRADAR_REPLAY_SOURCE_CACHE &&
              g_strcmp0(result.reuse, "exact-descriptor") == 0,
          "guarded descriptor can reuse its own authenticated observation");
    g_free(result.capture);
    CHECK(!binradar_replay_descriptor(&manager, "") &&
              !binradar_replay_lookup(&manager, 7, &result),
          "an invalid CASE cannot reuse the last parsed request");
    CHECK(lookup_descriptor(&manager, 7, "!v1p0", &result) &&
              g_strcmp0(result.reuse, "full-vector-equivalent") == 0,
          "a different register-only predicate matches both ordered branches");
    g_free(result.capture);
    CHECK(!lookup_descriptor(&manager, 7, unsafe, &result),
          "a trapping candidate cannot reuse a guarded representative");
    CHECK(!lookup_descriptor(&manager, 7, "!v1p1", &result),
          "the same branch multiset in a different order is not equivalent");
    /* Both exact and uncached requests must authenticate the final hit.
     * The uncached request agrees with every unmodified representative label. */
    for (unsigned failure = 0; failure < 13; failure++) {
        typeof(captures) bad;
        memcpy(bad, captures, sizeof(bad));
        gsize bad_size = sizeof(bad);
        switch (failure) {
        case 0: bad[1].header.magic = 0; break;
        case 1: bad[1].header.version = 2; break;
        case 2: bad[1].header.patch_id = 0; break;
        case 3: bad[1].header.branch = 2; break;
        case 4: bad[1].header.branch = 3; break;
        case 5: bad[1].header.flags = BRCACHE_FLAG_TRUNCATED; break;
        case 6: bad[1].header.flags = BRCACHE_FLAG_INVALID; break;
        case 7: bad[1].header.obs_count = 1; break;
        case 8: bad[1].header.obs_plan_crc32 = 1; break;
        case 9: bad_size--; break;
        case 10: bad_size = sizeof(bad[0]); break;
        case 11: bad[1].header.branch = 1; break;
        case 12:
            bad[1].regs[0] = UINT64_C(1) << 63;
            bad[1].regs[1] = UINT64_MAX;
            break;
        }
        CHECK(g_file_set_contents(capture_path, (const char *)bad,
                                  bad_size, NULL) &&
                  !lookup_descriptor(&manager, 7, guarded, &result) &&
                  !lookup_descriptor(&manager, 7, "A!v1p0p1", &result),
              "malformed/partial/mislabelled/trapping final hits reject exact and vector reuse");
    }
    captures[1].header.stack_size--;
    CHECK(capture_path != NULL &&
              g_file_set_contents(capture_path, (const char *)captures,
                                  sizeof(captures), NULL) &&
              !lookup_descriptor(&manager, 7, guarded, &result),
          "resident replay rejects a complete file with a wrong stack size");
    captures[1].header.stack_size++;
    CHECK(g_file_set_contents(capture_path, (const char *)captures,
                              sizeof(captures), NULL) &&
              !lookup_descriptor(&manager, 7, "+v0p0", &result),
          "an uncached request matching only the first branch is not reusable");

    /* A different mutation has a matching representative. It must neither
     * supply mutation 7's result nor supply states for its vector comparison. */
    captures[1].regs[0] = 0;
    g_byte_array_set_size(manager.cache_bytes, 0);
    g_byte_array_append(manager.cache_bytes, (const uint8_t *)captures,
                        sizeof(captures));
    CHECK(binradar_replay_descriptor(&manager, "v0") &&
              binradar_cache_publish_selector(&manager, 1, 8) &&
              binradar_replay_admit(&manager, 8, 1, "v0", &outcome, &result),
          "a second mutation admits its own executed representative");
    char *other_capture = result.capture;
    CHECK(!lookup_descriptor(&manager, 7, "+v0p0", &result),
          "a matching capture from another mutation cannot hide a final mismatch");
    CHECK(lookup_descriptor(&manager, 8, "+v0p0", &result) &&
              g_strcmp0(result.capture, other_capture) == 0 &&
              g_strcmp0(result.descriptor, "v0") == 0 &&
              result.selected == 1 &&
              g_strcmp0(result.reuse, "full-vector-equivalent") == 0,
          "an interleaved mutation lookup uses its own representative identity");
    g_free(result.capture);

    g_byte_array_set_size(manager.cache_bytes, 0);
    g_byte_array_append(manager.cache_bytes, (const uint8_t *)captures,
                        sizeof(captures));
    CHECK(binradar_replay_descriptor(&manager, "v0") &&
              binradar_cache_publish_selector(&manager, 1, 7) &&
              binradar_replay_admit(&manager, 7, 1, "v0", &outcome, &result),
          "one mutation can admit another distinct executed representative");
    char *second_capture = result.capture;
    CHECK(lookup_descriptor(&manager, 7, "+v0p0", &result) &&
              g_strcmp0(result.capture, second_capture) == 0 &&
              g_strcmp0(result.descriptor, "v0") == 0 &&
              result.selected == 1 &&
              g_strcmp0(result.reuse, "full-vector-equivalent") == 0,
          "a later representative compares the request over its own complete stream");
    g_free(result.capture);
    CHECK(lookup_descriptor(&manager, 7, "+v0p0", &result) &&
              g_strcmp0(result.capture, second_capture) == 0 &&
              g_strcmp0(result.descriptor, "v0") == 0 &&
              g_strcmp0(result.reuse, "exact-descriptor") == 0,
          "vector-equivalent aliases memoize the actual later representative");
    g_free(result.capture);
    captures[1].header.branch = 1;
    CHECK(g_file_set_contents(second_capture, (const char *)captures,
                              sizeof(captures), NULL) &&
              !lookup_descriptor(&manager, 7, "+v0p0", &result) &&
              !lookup_descriptor(&manager, 7, "Ov0p0", &result),
          "final representative-label corruption rejects exact aliases and vector reuse");
    binradar_replay_release(&manager);
    if (capture_path != NULL) unlink(capture_path);
    if (other_capture != NULL) unlink(other_capture);
    if (second_capture != NULL) unlink(second_capture);
    g_free(capture_path);
    g_free(other_capture);
    g_free(second_capture);
    binradar_cache_clear_iteration(&manager);
    g_free(manager.current->patch_results);
    g_free(manager.current);
    for (unsigned i = 0; i < BINRADAR_REPLAY_SLOT_COUNT; i++) {
        g_free(manager.cache_predicates[i].descriptor);
        if (manager.cache_predicates[i].expr_nodes != NULL)
            g_array_free(manager.cache_predicates[i].expr_nodes, TRUE);
    }
    g_free(manager.cache_predicates);
    g_free(manager.selector);
    g_byte_array_free(manager.cache_bytes, TRUE);
    if (saved_replay_dir != NULL) g_setenv("BINRADAR_REPLAY_DIR", saved_replay_dir, TRUE);
    else g_unsetenv("BINRADAR_REPLAY_DIR");
    g_free(saved_replay_dir);
    rmdir(directory);
    g_free(directory);
}

/* Drive the public replay cache API with immutable CWE captures.  Neutral
 * representatives must not pass through the CWE predicate grammar. */
static void test_replay_cache_neutral_and_eligibility(void)
{
    struct {
        BinradarSnapshotHeader header;
        uint64_t clamps[256][2];
        uint64_t regs[16];
        uint8_t stack[8];
    } captures[2] = {0};
    BinradarManager manager = {0};
    BinradarReplayResult result = {0};
    SnapshotExitInfo crash = {
        .valid = 1, .crashed = 1, .fault_reference_valid = 1,
        .fault_reference_source = SNAPSHOT_FAULT_REFERENCE_GUEST_SIGNAL,
        .fault_signal = TARGET_SIGSEGV,
        .fault_addr = 0x1234,
    };
    char *directory = g_dir_make_tmp("binradar-replay-cache-XXXXXX", NULL);
    char *saved_replay_dir = g_strdup(getenv("BINRADAR_REPLAY_DIR"));
    char *representative_path = NULL;
    char *path;

    CHECK(directory != NULL, "replay cache creates a private capture directory");
    if (directory == NULL) return;
    g_setenv("BINRADAR_REPLAY_DIR", directory, TRUE);
    path = g_build_filename(directory, "neutral.brch", NULL);
    manager.replay_mode = true;
    manager.cache_family = BRCACHE_FAMILY_CWE805;
    manager.cache_stack_size = 8;
    manager.cache_bytes = g_byte_array_new();
    manager.cache_predicates = g_new0(BinradarCachePredicate,
                                      BINRADAR_REPLAY_SLOT_COUNT);
    manager.selector = g_new0(BinradarPatchSelector, 1);
    for (unsigned i = 0; i < 2; i++) {
        captures[i].header = (BinradarSnapshotHeader){
            .magic = BRCACHE_SNAPSHOT_MAGIC,
            .version = 3u, /* legacy dense clamp table */
            .stack_size = 8,
            .flags = BRCACHE_FLAG_CWE805,
        };
        captures[i].clamps[0][0] = 100;
        captures[i].clamps[0][1] = 200;
        captures[i].regs[0] = 150;
        captures[i].regs[1] = 50;
        captures[i].regs[2] = UINT64_MAX;
    }
    CHECK(g_file_set_contents(path, (const char *)captures, sizeof(captures),
                              NULL), "replay cache writes a complete capture");
    CHECK(binradar_replay_register_capture(&manager, 1, path,
              BINRADAR_REPLAY_OUTCOME_OTHER_CRASH, false, true) &&
              manager.retained_mutations == 0 && manager.replay_records == NULL,
          "missing baseline oracle validates but never retains a representative");
    CHECK(!binradar_replay_admit(&manager, 1, 1, "c1p0", &crash, &result) &&
              manager.replay_records == NULL,
          "a real crash without the oracle is not classified as other-crash");
    crash.crashed = 0;
    CHECK(!binradar_replay_admit(&manager, 1, 1, "c1p0", &crash, &result),
          "missing oracle also prevents reusable normal results");
    manager.poc_fault_valid = true;
    CHECK(binradar_replay_register_capture(&manager, 1, path,
              BINRADAR_REPLAY_OUTCOME_TARGET_CRASH, true, false) &&
              manager.retained_mutations == 0 && manager.replay_records == NULL,
          "an externally ineligible capture validates without cache admission");
    captures[1].header.flags |= BRCACHE_FLAG_TRUNCATED;
    CHECK(g_file_set_contents(path, (const char *)captures, sizeof(captures),
                              NULL) &&
              !binradar_replay_register_capture(&manager, 1, path,
                  BINRADAR_REPLAY_OUTCOME_TARGET_CRASH, true, false),
          "validation-only mode still rejects a partial capture");
    captures[1].header.flags = BRCACHE_FLAG_CWE805;
    captures[1].header.branch = 2;
    CHECK(g_file_set_contents(path, (const char *)captures, sizeof(captures),
                              NULL) &&
              !binradar_replay_register_capture(&manager, 1, path,
                  BINRADAR_REPLAY_OUTCOME_TARGET_CRASH, true, false),
          "validation-only mode still rejects a trapped branch");
    captures[1].header.branch = 1;
    CHECK(g_file_set_contents(path, (const char *)captures, sizeof(captures),
                              NULL) &&
              !binradar_replay_register_capture(&manager, 1, path,
                  BINRADAR_REPLAY_OUTCOME_TARGET_CRASH, true, false),
          "validation-only mode rejects a nonneutral patch-zero branch");
    captures[1].header.branch = 0;
    CHECK(g_file_set_contents(path, (const char *)captures, sizeof(captures),
                              NULL) &&
              binradar_replay_register_capture(&manager, 1, path,
                  BINRADAR_REPLAY_OUTCOME_TARGET_CRASH, true, true) &&
              manager.replay_records && manager.replay_records->len == 1 &&
              manager.retained_mutations == 0,
          "an eligible CWE capture registers a representative without publishing a plan");
    CHECK(lookup_descriptor(&manager, 1, "c1p0", &result) &&
              result.source == BINRADAR_REPLAY_SOURCE_CACHE &&
              result.outcome == BINRADAR_REPLAY_OUTCOME_TARGET_CRASH &&
              result.finding_stopped &&
              result.selected == 0 && g_strcmp0(result.descriptor, "p0") == 0 &&
              g_strcmp0(result.reuse, "full-vector-equivalent") == 0 &&
              strlen(result.sha256) == 64 &&
              g_str_has_prefix(result.capture, directory) &&
              g_strcmp0(result.capture, path) != 0,
          "CWE vector hit preserves the owned representative and selector");
    representative_path = g_strdup(result.capture);
    g_free(result.capture);
    result.capture = NULL;
    /* A complete first hit alone still parses, but is not the admitted vector. */
    CHECK(truncate(representative_path, sizeof(captures[0])) == 0 &&
              !lookup_descriptor(&manager, 1, "c1p0", &result) &&
              !lookup_descriptor(&manager, 1, "c3Ac1p0c2p1q1", &result),
          "loss of a whole record invalidates exact and vector replay");
    CHECK(g_file_set_contents(representative_path, (const char *)captures,
                              sizeof(captures), NULL),
          "restore the complete generation capture");
    CHECK(lookup_descriptor(&manager, 1, "c3Ac1p0c2p1q1", &result) &&
              result.source == BINRADAR_REPLAY_SOURCE_CACHE &&
              result.outcome == BINRADAR_REPLAY_OUTCOME_TARGET_CRASH,
          "composite complete-vector parity reuses the real neutral outcome");
    g_free(result.capture);
    result.capture = NULL;
    CHECK(lookup_descriptor(&manager, 1, "c3Ac1p0c2p1q1", &result) &&
              result.selected == 0 && g_strcmp0(result.descriptor, "p0") == 0 &&
              g_strcmp0(result.capture, representative_path) == 0 &&
              g_strcmp0(result.reuse, "exact-descriptor") == 0,
          "composite exact hit retains original representative identity");
    g_free(result.capture);
    result.capture = NULL;
    CHECK(!lookup_descriptor(&manager, 1, "c3Oc1p0c2p2q8", &result),
          "composite visited trap prevents resident outcome reuse");
    CHECK(!lookup_descriptor(&manager, 2, "c3Ac1p0c2p1q1", &result),
          "composite exact cache remains scoped to retained mutation");
    manager.poc_fault_valid = false;
    CHECK(!lookup_descriptor(&manager, 1, "c1p0", &result) &&
              !lookup_descriptor(&manager, 1, "c2p1q1", &result),
          "an unavailable oracle refuses exact and vector classification");
    manager.poc_fault_valid = true;
    CHECK(!lookup_descriptor(&manager, 1, "c2p2q8", &result),
          "a trapping CWE candidate cannot reuse the neutral outcome");
    /* Use an uncached descriptor to make the second record decisive. */
    captures[1].regs[1] = 150;
    CHECK(g_file_set_contents(representative_path, (const char *)captures, sizeof(captures),
                              NULL) &&
              !lookup_descriptor(&manager, 1, "c2p1q1", &result),
          "matching the first branch does not hide a later vector mismatch");
    binradar_replay_release(&manager);
    for (unsigned i = 0; i < BINRADAR_REPLAY_SLOT_COUNT; i++) {
        g_free(manager.cache_predicates[i].descriptor);
        if (manager.cache_predicates[i].expr_nodes != NULL) {
            g_array_free(manager.cache_predicates[i].expr_nodes, TRUE);
        }
    }
    g_free(manager.cache_predicates);
    g_free(manager.selector);
    g_byte_array_free(manager.cache_bytes, TRUE);
    unlink(path);
    g_free(path);
    unlink(representative_path);
    g_free(representative_path);
    rmdir(directory);
    g_free(directory);
    if (saved_replay_dir != NULL) {
        g_setenv("BINRADAR_REPLAY_DIR", saved_replay_dir, TRUE);
    } else {
        g_unsetenv("BINRADAR_REPLAY_DIR");
    }
    g_free(saved_replay_dir);
}

/* The canonical case: a 4-byte symbolic read compared against a constant with
 * an unsigned less-than.  The advisor must propose exactly the constant, as a
 * single 4-byte OBSERVED_READ write, and nothing else. */
static void test_symbolic_boundary_unsigned(void)
{
    SymbolicFixture fx;
    SnapshotMutationCoordinator coordinator;
    SnapshotMutationProposalSink sink;
    uintptr_t cell = TEST_GUEST_BASE + 0xe000;
    uint32_t leaf, zext;
    uint32_t accepted;
    uint32_t value = 0x0010;

    reset_runtime();
    fixture_init(&fx);
    leaf = fixture_leaf(&fx);
    zext = fixture_push(&fx, ZEXT, &fx.arena[leaf], false, 0, NULL, true, 32);
    fixture_source(&fx, cell, value, (int64_t)zext, 0);
    fixture_bind(&fx, zext, cell, value);
    /* if (v < 0x1000) */
    fixture_branch(&fx, LTU, &fx.arena[zext], false, 0, NULL, true, 0x1000, 8);
    fixture_seal(&fx, 0, 0);

    coordinator = fixture_coordinator(&fx);
    symbolic_configure(SNAPSHOT_SYMBOLIC_BOUNDARY);
    accepted = symbolic_run_fixture(&fx, &coordinator, &sink);
    CHECK(accepted == 1 && coordinator.families->len == 1,
          "advisor accepts exactly one boundary family");
    if (coordinator.families->len == 1) {
        const SnapshotMutationProposalFamily *family =
            g_ptr_array_index(coordinator.families, 0);
        const SnapshotMutationProposalWrite *write;
        uint32_t lowered = 0;
        CHECK(family->advisor_id == SNAPSHOT_SYMBOLIC_ADVISOR_ID &&
                  family->advisor_priority ==
                      SNAPSHOT_SYMBOLIC_ADVISOR_PRIORITY,
              "family carries the advisor identity and priority");
        CHECK(family->seed_semantics == SNAPSHOT_MUTATION_SEED_OBSERVED_READ &&
                  family->primary_seed.source_ordinal == 0,
              "family is an observed-read family for the source ordinal");
        CHECK(family->variant_count >= 1 && family->variant_count <= 3 &&
                  family->variants[0].write_count == 1,
              "bounded variants each carry one primary write");
        write = &family->variants[0].writes[0];
        memcpy(&lowered, write->value, sizeof(lowered));
        CHECK(write->kind == SNAPSHOT_MUTATION_BYTES && write->size == 4 &&
                  lowered == 0x1000,
              "proposed value is the comparison constant at the source width");
    }
    g_ptr_array_free(coordinator.families, TRUE);
    g_ptr_array_free(coordinator.staged, TRUE);
    symbolic_configure(SNAPSHOT_SYMBOLIC_OFF);
}

/* The observed value already sits on the false side of the branch: no flip is
 * reachable at this width, so the advisor must abstain instead of proposing a
 * value that changes nothing. */
static void test_symbolic_no_false_side(void)
{
    SymbolicFixture fx;
    SnapshotMutationCoordinator coordinator;
    SnapshotMutationProposalSink sink;
    uintptr_t cell = TEST_GUEST_BASE + 0xe100;
    uint32_t leaf, zext;

    reset_runtime();
    fixture_init(&fx);
    leaf = fixture_leaf(&fx);
    zext = fixture_push(&fx, ZEXT, &fx.arena[leaf], false, 0, NULL, true, 32);
    /* Observed 0x10: ">= 0" is satisfied for every representable value, so no
     * value at this width can make the branch false. */
    fixture_source(&fx, cell, 0x10, (int64_t)zext, 0);
    fixture_bind(&fx, zext, cell, 0x10);
    fixture_branch(&fx, GEU, &fx.arena[zext], false, 0, NULL, true, 0, 8);
    fixture_seal(&fx, 0, 0);

    coordinator = fixture_coordinator(&fx);
    symbolic_configure(SNAPSHOT_SYMBOLIC_BOUNDARY);
    CHECK(symbolic_run_fixture(&fx, &coordinator, &sink) == 0 &&
              coordinator.families->len == 0,
          "advisor abstains when no false value exists at the width");
    g_ptr_array_free(coordinator.families, TRUE);
    g_ptr_array_free(coordinator.staged, TRUE);
    symbolic_configure(SNAPSHOT_SYMBOLIC_OFF);
}

/* Arithmetic and masking chains must invert exactly.  v is read as 4 bytes and
 * the branch is ((v & 0xffff) + 0x100) == 0x1234.  The nearest value on the
 * false side of the equality is 0x1235, so the required operand is 0x1235 and
 * the source bytes are 0x1135. */
static void test_symbolic_transform_chain(void)
{
    SymbolicFixture fx;
    SnapshotMutationCoordinator coordinator;
    SnapshotMutationProposalSink sink;
    uintptr_t cell = TEST_GUEST_BASE + 0xe200;
    uint32_t leaf, zext, and_node, add_node;

    reset_runtime();
    fixture_init(&fx);
    leaf = fixture_leaf(&fx);
    zext = fixture_push(&fx, ZEXT, &fx.arena[leaf], false, 0, NULL, true, 32);
    /* and_node = zext & 0xffff ; add_node = and_node + 0x100 */
    and_node = fixture_push(&fx, AND, &fx.arena[zext], false, 0, NULL, true,
                            0xffff);
    add_node = fixture_push(&fx, ADD, &fx.arena[and_node], false, 0, NULL, true,
                            0x100);
    /* The recorded predicate is the one the baseline satisfied, so the
     * observed bytes must themselves reach the equality: 0x1134 & 0xffff +
     * 0x100 == 0x1234. */
    fixture_source(&fx, cell, 0x1134, (int64_t)zext, 0);
    fixture_bind(&fx, zext, cell, 0x1134);
    fixture_branch(&fx, EQ, &fx.arena[add_node], false, 0, NULL, true, 0x1234,
                   8);
    fixture_seal(&fx, 0, 0);

    coordinator = fixture_coordinator(&fx);
    symbolic_configure(SNAPSHOT_SYMBOLIC_BOUNDARY);
    CHECK(symbolic_run_fixture(&fx, &coordinator, &sink) == 1,
          "advisor accepts an invertible and/add chain");
    if (coordinator.families->len == 1) {
        const SnapshotMutationProposalFamily *family =
            g_ptr_array_index(coordinator.families, 0);
        const SnapshotMutationProposalWrite *write =
            &family->variants[0].writes[0];
        uint32_t lowered = 0;
        memcpy(&lowered, write->value, sizeof(lowered));
        CHECK(lowered == 0x1135,
              "chain inversion recovers the required source bytes");
    }
    g_ptr_array_free(coordinator.families, TRUE);
    g_ptr_array_free(coordinator.staged, TRUE);
    symbolic_configure(SNAPSHOT_SYMBOLIC_OFF);
}

/* A later extension must propagate a label from op1.  The encoded source
 * width lives in op2 and is not itself an expression operand. */
static void test_symbolic_nested_extension(void)
{
    SymbolicFixture fx;
    SnapshotMutationCoordinator coordinator;
    SnapshotMutationProposalSink sink;
    uintptr_t cell = TEST_GUEST_BASE + 0xe280;
    uint32_t leaf, root, nested;

    reset_runtime();
    fixture_init(&fx);
    leaf = fixture_leaf(&fx);
    root = fixture_push(&fx, ZEXT, &fx.arena[leaf], false, 0, NULL, true, 32);
    nested = fixture_push(&fx, ZEXT, &fx.arena[root], false, 0,
                          (Expr *)(uintptr_t)32, false, 0);
    fixture_source(&fx, cell, 0x10, (int64_t)root, 0);
    fixture_bind(&fx, root, cell, 0x10);
    fixture_branch(&fx, LTU, &fx.arena[nested], false, 0, NULL, true, 0x1000,
                   8);
    fixture_seal(&fx, 0, 0);

    coordinator = fixture_coordinator(&fx);
    symbolic_configure(SNAPSHOT_SYMBOLIC_BOUNDARY);
    CHECK(symbolic_run_fixture(&fx, &coordinator, &sink) == 1,
          "label propagates through a non-root extension");
    g_ptr_array_free(coordinator.families, TRUE);
    g_ptr_array_free(coordinator.staged, TRUE);
    symbolic_configure(SNAPSHOT_SYMBOLIC_OFF);
}

/* Forward verification must start from the lowered source, not from the
 * required comparison operand.  For 32-bit arithmetic, 0x101 + 0xffffffff is
 * 0x100.  The 0x101 false-side operand lowers to source 0x102 and must survive
 * verification even though reapplying the transform to operand 0x101 would
 * incorrectly reconstruct the original true value. */
static void test_symbolic_reevaluates_lowered_source(void)
{
    SymbolicFixture fx;
    SnapshotMutationCoordinator coordinator;
    SnapshotMutationProposalSink sink;
    uintptr_t cell = TEST_GUEST_BASE + 0xe2a0;
    uint32_t leaf, root, add_node;
    bool found = false;

    reset_runtime();
    fixture_init(&fx);
    leaf = fixture_leaf(&fx);
    root = fixture_push(&fx, ZEXT, &fx.arena[leaf], false, 0, NULL, true, 32);
    add_node = fixture_push(&fx, ADD, &fx.arena[root], false, 0, NULL, true,
                            0xffffffffu);
    fx.arena[add_node].op3 = (Expr *)(uintptr_t)4;
    fx.arena[add_node].op3_is_const = 1;
    fixture_source(&fx, cell, 0x101, (int64_t)root, 0);
    fixture_bind(&fx, root, cell, 0x101);
    fixture_branch(&fx, EQ, &fx.arena[add_node], false, 0, NULL, true, 0x100,
                   4);
    fixture_seal(&fx, 0, 0);

    coordinator = fixture_coordinator(&fx);
    symbolic_configure(SNAPSHOT_SYMBOLIC_BOUNDARY);
    CHECK(symbolic_run_fixture(&fx, &coordinator, &sink) == 1,
          "modular add candidate survives lowered-source reevaluation");
    if (coordinator.families->len == 1) {
        const SnapshotMutationProposalFamily *family =
            g_ptr_array_index(coordinator.families, 0);
        for (uint32_t i = 0; i < family->variant_count; i++) {
            uint32_t lowered = 0;
            memcpy(&lowered, family->variants[i].writes[0].value,
                   sizeof(lowered));
            if (lowered == 0x102) found = true;
        }
    }
    CHECK(found, "verified family retains the 0x102 lowered source value");
    g_ptr_array_free(coordinator.families, TRUE);
    g_ptr_array_free(coordinator.staged, TRUE);
    symbolic_configure(SNAPSHOT_SYMBOLIC_OFF);
}

/* Repeated dynamic instances of one branch produce repeated query records.
 * They must not consume the three source slots with duplicate child plans. */
static void test_symbolic_candidate_deduplication(void)
{
    SymbolicFixture fx;
    SnapshotMutationCoordinator coordinator;
    SnapshotMutationProposalSink sink;
    uintptr_t cell = TEST_GUEST_BASE + 0xe2c0;
    uint32_t leaf, root;

    reset_runtime();
    fixture_init(&fx);
    leaf = fixture_leaf(&fx);
    root = fixture_push(&fx, ZEXT, &fx.arena[leaf], false, 0, NULL, true, 32);
    fixture_source(&fx, cell, 0x10, (int64_t)root, 0);
    fixture_bind(&fx, root, cell, 0x10);
    for (uint32_t i = 0; i < 3; i++) {
        fixture_branch(&fx, LTU, &fx.arena[root], false, 0, NULL, true,
                       0x1000, 8);
    }
    fixture_seal(&fx, 0, 0);

    coordinator = fixture_coordinator(&fx);
    symbolic_configure(SNAPSHOT_SYMBOLIC_BOUNDARY);
    CHECK(symbolic_run_fixture(&fx, &coordinator, &sink) == 1,
          "repeated branch queries still produce one family");
    if (coordinator.families->len == 1) {
        const SnapshotMutationProposalFamily *family =
            g_ptr_array_index(coordinator.families, 0);
        uint32_t first = 0, second = 0;
        CHECK(family->variant_count == 2,
              "exact and adjacent values occupy two unique slots");
        if (family->variant_count >= 2) {
            memcpy(&first, family->variants[0].writes[0].value,
                   sizeof(first));
            memcpy(&second, family->variants[1].writes[0].value,
                   sizeof(second));
            CHECK(first == 0x1000 && second == 0x1001,
                  "deduplicated variants retain deterministic boundary order");
        }
    }
    g_ptr_array_free(coordinator.families, TRUE);
    g_ptr_array_free(coordinator.staged, TRUE);
    symbolic_configure(SNAPSHOT_SYMBOLIC_OFF);
}

/* A masked operand can only ever hold bits inside its mask.  When the branch
 * boundary lies outside that image the advisor must abstain rather than
 * propose a value the guest can never reach: (v & 0xff) < 0x140 is satisfied
 * by the observed 0x40, but no masked value is >= 0x140. */
static void test_symbolic_mask_no_preimage(void)
{
    SymbolicFixture fx;
    SnapshotMutationCoordinator coordinator;
    SnapshotMutationProposalSink sink;
    uintptr_t cell = TEST_GUEST_BASE + 0xe300;
    uint32_t leaf, zext, and_node;

    reset_runtime();
    fixture_init(&fx);
    leaf = fixture_leaf(&fx);
    zext = fixture_push(&fx, ZEXT, &fx.arena[leaf], false, 0, NULL, true, 32);
    and_node = fixture_push(&fx, AND, &fx.arena[zext], false, 0, NULL, true,
                            0x00ff);
    fixture_source(&fx, cell, 0x0040, (int64_t)zext, 0);
    fixture_bind(&fx, zext, cell, 0x0040);
    fixture_branch(&fx, LTU, &fx.arena[and_node], false, 0, NULL, true, 0x140,
                   8);
    fixture_seal(&fx, 0, 0);

    coordinator = fixture_coordinator(&fx);
    symbolic_configure(SNAPSHOT_SYMBOLIC_BOUNDARY);
    CHECK(symbolic_run_fixture(&fx, &coordinator, &sink) == 0,
          "advisor abstains when the mask target has no preimage");
    g_ptr_array_free(coordinator.families, TRUE);
    g_ptr_array_free(coordinator.staged, TRUE);
    symbolic_configure(SNAPSHOT_SYMBOLIC_OFF);
}

/* When the boundary does have a preimage the advisor must find it: with the
 * same mask, (v & 0xff) < 0x40 is satisfied by 0x40 and the opposite boundary
 * 0x40 is reachable, so the source becomes 0x40. */
static void test_symbolic_mask_preimage_found(void)
{
    SymbolicFixture fx;
    SnapshotMutationCoordinator coordinator;
    SnapshotMutationProposalSink sink;
    uintptr_t cell = TEST_GUEST_BASE + 0xe380;
    uint32_t leaf, zext, and_node;

    reset_runtime();
    fixture_init(&fx);
    leaf = fixture_leaf(&fx);
    zext = fixture_push(&fx, ZEXT, &fx.arena[leaf], false, 0, NULL, true, 32);
    and_node = fixture_push(&fx, AND, &fx.arena[zext], false, 0, NULL, true,
                            0x00ff);
    fixture_source(&fx, cell, 0x0120, (int64_t)zext, 0);
    fixture_bind(&fx, zext, cell, 0x0120);
    fixture_branch(&fx, LTU, &fx.arena[and_node], false, 0, NULL, true, 0x40,
                   8);
    fixture_seal(&fx, 0, 0);

    coordinator = fixture_coordinator(&fx);
    symbolic_configure(SNAPSHOT_SYMBOLIC_BOUNDARY);
    CHECK(symbolic_run_fixture(&fx, &coordinator, &sink) == 1,
          "advisor finds a masked preimage when one exists");
    if (coordinator.families->len == 1) {
        const SnapshotMutationProposalFamily *family =
            g_ptr_array_index(coordinator.families, 0);
        const SnapshotMutationProposalWrite *write =
            &family->variants[0].writes[0];
        uint32_t lowered = 0;
        memcpy(&lowered, write->value, sizeof(lowered));
        CHECK((lowered & 0xff) == 0x40,
              "masked candidate takes the required low bits");
    }
    g_ptr_array_free(coordinator.families, TRUE);
    g_ptr_array_free(coordinator.staged, TRUE);
    symbolic_configure(SNAPSHOT_SYMBOLIC_OFF);
}

/* Shadow mode must do all the analysis and submit nothing. */
static void test_symbolic_shadow_submits_nothing(void)
{
    SymbolicFixture fx;
    SnapshotMutationCoordinator coordinator;
    SnapshotMutationProposalSink sink;
    uintptr_t cell = TEST_GUEST_BASE + 0xe400;
    uint32_t leaf, zext;

    reset_runtime();
    fixture_init(&fx);
    leaf = fixture_leaf(&fx);
    zext = fixture_push(&fx, ZEXT, &fx.arena[leaf], false, 0, NULL, true, 32);
    fixture_source(&fx, cell, 0x0010, (int64_t)zext, 0);
    fixture_bind(&fx, zext, cell, 0x0010);
    fixture_branch(&fx, LTU, &fx.arena[zext], false, 0, NULL, true, 0x1000, 8);
    fixture_seal(&fx, 0, 0);

    coordinator = fixture_coordinator(&fx);
    symbolic_configure(SNAPSHOT_SYMBOLIC_SHADOW);
    CHECK(symbolic_run_fixture(&fx, &coordinator, &sink) == 0 &&
              coordinator.families->len == 0,
          "shadow mode never submits a family");
    g_ptr_array_free(coordinator.families, TRUE);
    g_ptr_array_free(coordinator.staged, TRUE);
    symbolic_configure(SNAPSHOT_SYMBOLIC_OFF);
}

/* Off mode must not even traverse: no families and no state change. */
static void test_symbolic_off_is_inert(void)
{
    SymbolicFixture fx;
    SnapshotMutationCoordinator coordinator;
    SnapshotMutationProposalSink sink;
    uintptr_t cell = TEST_GUEST_BASE + 0xe500;
    uint32_t leaf, zext;

    reset_runtime();
    fixture_init(&fx);
    leaf = fixture_leaf(&fx);
    zext = fixture_push(&fx, ZEXT, &fx.arena[leaf], false, 0, NULL, true, 32);
    fixture_source(&fx, cell, 0x0010, (int64_t)zext, 0);
    fixture_bind(&fx, zext, cell, 0x0010);
    fixture_branch(&fx, LTU, &fx.arena[zext], false, 0, NULL, true, 0x1000, 8);
    fixture_seal(&fx, 0, 0);

    coordinator = fixture_coordinator(&fx);
    symbolic_configure(SNAPSHOT_SYMBOLIC_OFF);
    CHECK(symbolic_run_fixture(&fx, &coordinator, &sink) == 0 &&
              coordinator.families->len == 0,
          "off mode submits nothing");
    g_ptr_array_free(coordinator.families, TRUE);
    g_ptr_array_free(coordinator.staged, TRUE);
}

/* The constant side may be the left operand.  The advisor must mirror the
 * operator before deriving the boundary: 0x1000 > v is v < 0x1000, so the
 * boundary is still exactly 0x1000. */
static void test_symbolic_mirrored_constant(void)
{
    SymbolicFixture fx;
    SnapshotMutationCoordinator coordinator;
    SnapshotMutationProposalSink sink;
    uintptr_t cell = TEST_GUEST_BASE + 0xe600;
    uint32_t leaf, zext;

    reset_runtime();
    fixture_init(&fx);
    leaf = fixture_leaf(&fx);
    zext = fixture_push(&fx, ZEXT, &fx.arena[leaf], false, 0, NULL, true, 32);
    fixture_source(&fx, cell, 0x0010, (int64_t)zext, 0);
    fixture_bind(&fx, zext, cell, 0x0010);
    /* 0x1000 > v  <=>  v < 0x1000 */
    fixture_branch(&fx, GTU, NULL, true, 0x1000, &fx.arena[zext], false, 0, 8);
    fixture_seal(&fx, 0, 0);

    coordinator = fixture_coordinator(&fx);
    symbolic_configure(SNAPSHOT_SYMBOLIC_BOUNDARY);
    CHECK(symbolic_run_fixture(&fx, &coordinator, &sink) == 1,
          "advisor accepts a comparison with the constant on the left");
    if (coordinator.families->len == 1) {
        const SnapshotMutationProposalFamily *family =
            g_ptr_array_index(coordinator.families, 0);
        const SnapshotMutationProposalWrite *write =
            &family->variants[0].writes[0];
        uint32_t lowered = 0;
        memcpy(&lowered, write->value, sizeof(lowered));
        CHECK(lowered == 0x1000,
              "mirrored operator yields the same boundary value");
    }
    g_ptr_array_free(coordinator.families, TRUE);
    g_ptr_array_free(coordinator.staged, TRUE);
    symbolic_configure(SNAPSHOT_SYMBOLIC_OFF);
}

/* A source whose retained read was never finalized (no observed bytes) must be
 * skipped even though its root and a matching branch exist. */
static void test_symbolic_unobserved_source_skipped(void)
{
    SymbolicFixture fx;
    SnapshotMutationCoordinator coordinator;
    SnapshotMutationProposalSink sink;
    uintptr_t cell = TEST_GUEST_BASE + 0xe700;
    uint32_t leaf, zext;

    reset_runtime();
    fixture_init(&fx);
    leaf = fixture_leaf(&fx);
    zext = fixture_push(&fx, ZEXT, &fx.arena[leaf], false, 0, NULL, true, 32);
    fixture_source(&fx, cell, 0x0010, (int64_t)zext, 0);
    fx.entries[0].observed_read_valid = false;
    fixture_branch(&fx, LTU, &fx.arena[zext], false, 0, NULL, true, 0x1000, 8);
    fixture_seal(&fx, 0, 0);

    coordinator = fixture_coordinator(&fx);
    symbolic_configure(SNAPSHOT_SYMBOLIC_BOUNDARY);
    CHECK(symbolic_run_fixture(&fx, &coordinator, &sink) == 0,
          "advisor skips a source without a finalized observation");
    g_ptr_array_free(coordinator.families, TRUE);
    g_ptr_array_free(coordinator.staged, TRUE);
    symbolic_configure(SNAPSHOT_SYMBOLIC_OFF);
}

/* The work budget is a hard bound: a single unit of work cannot admit the
 * forward pass, so the advisor abstains without touching the sink. */
static void test_symbolic_work_budget_abstains(void)
{
    SymbolicFixture fx;
    SnapshotMutationCoordinator coordinator;
    SnapshotMutationProposalSink sink;
    uintptr_t cell = TEST_GUEST_BASE + 0xe800;
    uint32_t leaf, zext;

    reset_runtime();
    fixture_init(&fx);
    leaf = fixture_leaf(&fx);
    zext = fixture_push(&fx, ZEXT, &fx.arena[leaf], false, 0, NULL, true, 32);
    fixture_source(&fx, cell, 0x0010, (int64_t)zext, 0);
    fixture_bind(&fx, zext, cell, 0x0010);
    fixture_branch(&fx, LTU, &fx.arena[zext], false, 0, NULL, true, 0x1000, 8);
    fixture_seal(&fx, 0, 0);

    coordinator = fixture_coordinator(&fx);
    symbolic_configure(SNAPSHOT_SYMBOLIC_BOUNDARY);
    s_symbolic_config.max_work = 1;
    CHECK(symbolic_run_fixture(&fx, &coordinator, &sink) == 0,
          "exhausted work budget abstains locally");
    s_symbolic_config.max_work = SNAPSHOT_SYMBOLIC_DEFAULT_MAX_WORK;

    /* The same fixture with a restored budget still succeeds, proving the
     * abstention was the budget and not a traversal failure. */
    CHECK(symbolic_run_fixture(&fx, &coordinator, &sink) == 1,
          "restored budget admits the same fixture");
    g_ptr_array_free(coordinator.families, TRUE);
    g_ptr_array_free(coordinator.staged, TRUE);
    symbolic_configure(SNAPSHOT_SYMBOLIC_OFF);
}

/* The byte budget is reserved before every advisor-owned allocation.  A limit
 * below the fixed tables must abstain without allocating candidates or
 * publishing a family prefix. */
static void test_symbolic_byte_budget_abstains(void)
{
    SymbolicFixture fx;
    SnapshotMutationCoordinator coordinator;
    SnapshotMutationProposalSink sink;
    uintptr_t cell = TEST_GUEST_BASE + 0xe880;
    uint32_t leaf, root;

    reset_runtime();
    fixture_init(&fx);
    leaf = fixture_leaf(&fx);
    root = fixture_push(&fx, ZEXT, &fx.arena[leaf], false, 0, NULL, true, 32);
    fixture_source(&fx, cell, 0x10, (int64_t)root, 0);
    fixture_bind(&fx, root, cell, 0x10);
    fixture_branch(&fx, LTU, &fx.arena[root], false, 0, NULL, true, 0x1000,
                   8);
    fixture_seal(&fx, 0, 0);

    coordinator = fixture_coordinator(&fx);
    symbolic_configure(SNAPSHOT_SYMBOLIC_BOUNDARY);
    s_symbolic_config.max_bytes = 1;
    CHECK(symbolic_run_fixture(&fx, &coordinator, &sink) == 0 &&
              coordinator.families->len == 0,
          "byte budget exhaustion publishes no family prefix");
    s_symbolic_config.max_bytes = SNAPSHOT_SYMBOLIC_DEFAULT_MAX_BYTES;
    CHECK(symbolic_run_fixture(&fx, &coordinator, &sink) == 1,
          "restored byte budget admits the same fixture");
    g_ptr_array_free(coordinator.families, TRUE);
    g_ptr_array_free(coordinator.staged, TRUE);
    symbolic_configure(SNAPSHOT_SYMBOLIC_OFF);
}

/* A retained primitive record is keyed by address, so a later load of the same
 * bytes replaces the record and its finalized root.  The branch under analysis
 * may consume the *earlier* load's root, which then sits in the frozen prefix
 * and is unreachable from the replacement's root.  The advisor must still bind
 * that earlier root from the child suffix's concretization wrapper for the
 * record, which is the evidence that those bytes flowed through it.  Without
 * this, every real guest whose compared value is reloaded before the branch
 * silently abstains. */
static void test_symbolic_replaced_record_binds_alias(void)
{
    SymbolicFixture fx;
    SnapshotMutationCoordinator coordinator;
    SnapshotMutationProposalSink sink;
    uintptr_t cell = TEST_GUEST_BASE + 0xe900;
    uint32_t leaf, first_root, later_root;

    reset_runtime();
    fixture_init(&fx);
    leaf = fixture_leaf(&fx);
    /* The load the branch consumes. */
    first_root = fixture_push(&fx, ZEXT, &fx.arena[leaf], false, 0, NULL, true,
                              32);
    fixture_source(&fx, cell, 0x0010, (int64_t)first_root, 0);
    fixture_bind(&fx, first_root, cell, 0x0010);
    /* A later load of the same bytes: the record now points at this root, so a
     * naive seed would label only here and never reach the comparison. */
    later_root = fixture_push(&fx, ZEXT, &fx.arena[leaf], false, 0, NULL, true,
                              32);
    fx.entries[0].expr_index = (int64_t)later_root;
    fixture_bind(&fx, later_root, cell, 0x0010);
    fixture_branch(&fx, LTU, &fx.arena[first_root], false, 0, NULL, true,
                   0x1000, 8);
    fixture_seal(&fx, 0, 0);

    coordinator = fixture_coordinator(&fx);
    symbolic_configure(SNAPSHOT_SYMBOLIC_BOUNDARY);
    CHECK(symbolic_run_fixture(&fx, &coordinator, &sink) == 1,
          "advisor binds the earlier load root of a replaced record");
    if (coordinator.families->len == 1) {
        const SnapshotMutationProposalFamily *family =
            g_ptr_array_index(coordinator.families, 0);
        const SnapshotMutationProposalWrite *write =
            &family->variants[0].writes[0];
        uint32_t lowered = 0;
        memcpy(&lowered, write->value, sizeof(lowered));
        CHECK(lowered == 0x1000 && write->size == 4,
              "aliased root still yields the boundary at the record width");
    }
    g_ptr_array_free(coordinator.families, TRUE);
    g_ptr_array_free(coordinator.staged, TRUE);
    symbolic_configure(SNAPSHOT_SYMBOLIC_OFF);
}

/* A wrapper whose copied bytes or address disagree with every retained record
 * proves nothing about that record, so it must not bind a root. */
static void test_symbolic_mismatched_wrapper_not_bound(void)
{
    SymbolicFixture fx;
    SnapshotMutationCoordinator coordinator;
    SnapshotMutationProposalSink sink;
    uintptr_t cell = TEST_GUEST_BASE + 0xea00;
    uint32_t leaf, root;

    reset_runtime();
    fixture_init(&fx);
    leaf = fixture_leaf(&fx);
    root = fixture_push(&fx, ZEXT, &fx.arena[leaf], false, 0, NULL, true, 32);
    fixture_source(&fx, cell, 0x0010, (int64_t)root, 0);
    /* Same width, different bytes: the evidence does not describe this
     * record's value, so nothing may be proposed from it. */
    fixture_bind(&fx, root, cell, 0x0099);
    fixture_branch(&fx, LTU, &fx.arena[root], false, 0, NULL, true, 0x1000, 8);
    fixture_seal(&fx, 0, 0);

    coordinator = fixture_coordinator(&fx);
    symbolic_configure(SNAPSHOT_SYMBOLIC_BOUNDARY);
    CHECK(symbolic_run_fixture(&fx, &coordinator, &sink) == 0 &&
              coordinator.families->len == 0,
          "advisor ignores a wrapper that disagrees with the record bytes");
    g_ptr_array_free(coordinator.families, TRUE);
    g_ptr_array_free(coordinator.staged, TRUE);
    symbolic_configure(SNAPSHOT_SYMBOLIC_OFF);
}

/* ------------------------------------------------------------------ */

static void test_capacity_exit_publication(void)
{
    Query queries[4] = {0};
    Expr expressions[4] = {0};
    Query *saved_queue = query_queue;
    Query *saved_query = next_query;
    Expr *saved_pool = pool;
    Expr *saved_expr = next_free_expr;
    SnapshotExitInfo saved_exit = shared_trace_data->exit_info;
    query_queue = queries;
    next_query = queries + 3;
    pool = expressions;
    next_free_expr = expressions + 2;
    for (uint32_t reason = SYMBOLIC_COLLECTION_QUERY_CAPACITY;
         reason <= SYMBOLIC_COLLECTION_EXPR_CAPACITY; reason++) {
        memset(&shared_trace_data->exit_info, 0,
               sizeof(shared_trace_data->exit_info));
        int status = 0;
        pid_t pid = fork();
        if (pid == 0) {
            /* No current CPU: pre-entry collection must still publish valid
             * scalar cursors, not invent a normal/crash guest observation. */
            thread_cpu = NULL;
            afl_fork_child = 1;
            snapshot_stop_collection((SymbolicCollectionStopReason)reason);
        }
        CHECK(pid > 0 && waitpid(pid, &status, 0) == pid &&
                  WIFEXITED(status) && WEXITSTATUS(status) == 0,
              "capacity child exits cleanly without a guest exit");
        SnapshotExitInfo *info = &shared_trace_data->exit_info;
        CHECK(__atomic_load_n(&info->valid, __ATOMIC_ACQUIRE) == 1 &&
                  info->collection_stop_reason == reason && !info->crashed &&
                  !info->fault_reference_valid,
              "capacity publication is distinct from normal and crash");
        CHECK(info->query_cursor == 3 && info->expr_cursor == 2,
              "capacity publication captures cursors without a CPU");
        CHECK(!snapshot_exit_info_should_update(info, false) &&
                  !snapshot_exit_info_should_update(info, true),
              "guest outcome writers cannot overwrite a capacity marker");
    }
    query_queue = saved_queue;
    next_query = saved_query;
    pool = saved_pool;
    next_free_expr = saved_expr;
    shared_trace_data->exit_info = saved_exit;
}

static void test_first_action_finding_order(void)
{
    int saved_memcheck = binradar_memcheck_enabled;
    binradar_memcheck_enabled = 1;
    uint32_t iteration = 9, patch = 1;
    BinradarResult current = {0};
    BinradarManager manager = {.current = &current, .cache_enabled = true,
        .cur_iter = &iteration, .cur_patch_id = &patch};
    SnapshotExitInfo saved_exit = shared_trace_data->exit_info;
    PendingProvenanceFault *pending = &shared_trace_data->prov_pending_fault;
    provenance_set_shared_fault_ptr(pending);
    for (int before = 0; before <= 1; before++) {
        FILE *stream = tmpfile();
        CHECK(stream != NULL, "create first-action diagnostic stream");
        if (!stream) return;
        provenance_clear_pending_fault();
        memset(&shared_trace_data->exit_info, 0, sizeof(saved_exit));
        pid_t child = fork();
        if (!child) {
            binradar_manager = &manager;
            afl_fork_child = 1;
            use_log = 1;
            log_fd = fileno(stream);
            snapshot_patch_fd = 42;
            snapshot_first_patch_row = false;
            snapshot_note_patch_row(41);
            if (!before) snapshot_note_patch_row(42);
            pending->tagged.payload.access_pc = 0x400180;
            pending->tagged.payload.actual_pc = 0x400180;
            pending->tagged.ready = 1;
            snapshot_note_patch_row(42);
            snapshot_note_patch_row(42);
            snapshot_record_guest_normal_exit(NULL, 128, "exit action");
            _exit(0);
        }
        int status;
        CHECK(child > 0 && waitpid(child, &status, 0) == child &&
              WIFEXITED(status) && !WEXITSTATUS(status), "exit action finalizes normally");
        rewind(stream);
        char line[4096];
        int markers = 0;
        while (fgets(line, sizeof(line), stream)) {
            if (strstr(line, "[pending-before-first-action] [iteration 9] [patch 1] [access_pc 400180]"))
                markers++;
        }
        fclose(stream);
        CHECK(markers == before, "only a finding pending at first action gets one timing diagnostic");
        SnapshotExitInfo *info = &shared_trace_data->exit_info;
        CHECK(info->valid && info->crashed && info->finding_stopped &&
              info->target_signal == 0 && info->host_signal == 0 &&
              info->fault_addr == 0x400180 &&
              info->fault_reference_source == SNAPSHOT_FAULT_REFERENCE_PROVENANCE_ACCESS,
              "exit(128) cannot erase a completed access observation or invent a signal");
    }
    provenance_clear_pending_fault();
    shared_trace_data->exit_info = saved_exit;
    binradar_memcheck_enabled = saved_memcheck;
}

/* Synthetic metadata only: production admission reads no guest payload.
 * Disposable children prove the stop cannot kill the snapshot owner. */
static void test_finding_stop_boundaries(void)
{
    const target_ulong base = 0x93000000, pc = 0x400190;
    int saved_memcheck = binradar_memcheck_enabled;
    uint64_t saved_start = symbolic_start_code, saved_end = symbolic_end_code;
    target_ulong saved_entry = binradar_entrypoint;
    SnapshotExitInfo saved_exit = shared_trace_data->exit_info;
    CPUArchState *env = g_new0(CPUArchState, 1);
    reset_runtime();
    reset_shared_records();
    binradar_memcheck_enabled = 1;
    symbolic_start_code = 0x400000;
    symbolic_end_code = 0x401000;
    binradar_entrypoint = (target_ulong)-1;
    provenance_set_shared_fault_ptr(&shared_trace_data->prov_pending_fault);
    snapshot_trace_alloc(base, 16, pc);
    PtrTag tag = provenance_create_object(base, 16, pc,
                                          PROV_PRODUCER_MALLOC_RETURN);
    tag.concrete_value = base + 8;
    tag.concrete_offset = 8;
    for (unsigned pass = 0; pass < 4; pass++) {
        provenance_clear_pending_fault();
        memset(&shared_trace_data->exit_info, 0, sizeof(saved_exit));
        if (pass != 2) {
            provenance_check_access(env, base + 8, 16, pc, NULL, -1, 0);
        }
        if (pass == 1 || pass == 2) {
            provenance_check_tagged_access(env, base + 8, 16, pc, &tag,
                                            -1, base + 8);
        }
        ProvPublishedFinding preferred;
        CHECK(provenance_snapshot_pending_finding(&preferred) &&
                  preferred.payload.quality == (pass == 1 || pass == 2
                      ? PROV_FINDING_TAGGED : PROV_FINDING_FALLBACK),
              "boundary retains direct tagged, promoted tagged and fallback quality");
        if (pass == 3) {
            /* A real signal was already published before the safe boundary. */
            shared_trace_data->exit_info = (SnapshotExitInfo){
                .valid = 1, .crashed = 1, .target_signal = TARGET_SIGILL,
                .fault_reference_valid = 1,
                .fault_reference_source = SNAPSHOT_FAULT_REFERENCE_GUEST_SIGNAL,
                .fault_addr = pc + 4,
            };
        }
        pid_t child = fork();
        if (child == 0) {
            afl_fork_child = 1;
            snapshot_finding_stop_boundary();
            _exit(47);
        }
        int status = 0;
        CHECK(child > 0 && waitpid(child, &status, 0) == child &&
                  WIFEXITED(status) && WEXITSTATUS(status) == (pass == 3 ? 47 : 0),
              "only an unfinished signal-free child exits at the safe finding boundary");
        SnapshotExitInfo *info = &shared_trace_data->exit_info;
        CHECK(info->valid && info->crashed &&
                  info->finding_stopped == (pass != 3) &&
                  info->target_signal == (pass == 3 ? TARGET_SIGILL : 0) &&
                  info->host_signal == 0 &&
                  info->fault_addr == (pass == 3 ? pc + 4 : pc),
              "complete oracle observation is distinct from a genuine signal outcome");
        CHECK(!snapshot_exit_info_should_update(info, false) &&
                  (pass == 3 || !snapshot_exit_info_should_update(info, true)),
              "normal cleanup and later crash writers cannot erase a finding stop");
    }
    memset(&shared_trace_data->exit_info, 0, sizeof(saved_exit));
    uint32_t status = 0x12345678;
    CHECK(report_shared_prov_finding(NULL, &status) &&
              status == 0x12345678 && !shared_trace_data->exit_info.valid,
          "pending timeout salvage remains diagnostic and does not invent a signal");
    pid_t child = fork();
    if (child == 0) {
        afl_fork_child = 0;
        snapshot_finding_stop_boundary();
        _exit(47);
    }
    int waited = 0;
    CHECK(child > 0 && waitpid(child, &waited, 0) == child &&
              WIFEXITED(waited) && WEXITSTATUS(waited) == 47,
          "the snapshot parent never takes the controlled worker exit");
    provenance_clear_pending_fault();
    memset(&shared_trace_data->exit_info, 0, sizeof(saved_exit));
    child = fork();
    if (child == 0) {
        afl_fork_child = 1;
        snapshot_finding_stop_boundary();
        snapshot_record_guest_normal_exit(NULL, 23, "normal next child");
        _exit(0);
    }
    CHECK(child > 0 && waitpid(child, &waited, 0) == child &&
              WIFEXITED(waited) && !WEXITSTATUS(waited) &&
              shared_trace_data->exit_info.valid &&
              !shared_trace_data->exit_info.crashed &&
              !shared_trace_data->exit_info.finding_stopped &&
              !shared_trace_data->exit_info.fault_reference_valid &&
              shared_trace_data->exit_info.exit_code == 23,
          "the next clean child is normal, with no inherited finding or reference");
    provenance_clear_pending_fault();
    provenance_retire_object(base);
    snapshot_trace_free(base, pc);
    reset_shared_records();
    shared_trace_data->exit_info = saved_exit;
    binradar_memcheck_enabled = saved_memcheck;
    symbolic_start_code = saved_start;
    symbolic_end_code = saved_end;
    binradar_entrypoint = saved_entry;
    g_free(env);
}

static void test_binradar_frozen_guest_outcomes(void)
{
    BinradarManager manager = {0};
    BinradarManager *saved_manager = binradar_manager;
    Query queries[4] = {0};
    Expr expressions[4] = {0};
    Query *saved_queue = query_queue, *saved_query = next_query;
    Expr *saved_pool = pool, *saved_expr = next_free_expr;
    SnapshotExitInfo saved_exit = shared_trace_data->exit_info;
    reset_runtime();
    binradar_manager = &manager;
    query_queue = queries;
    next_query = queries + 3;
    pool = expressions;
    next_free_expr = expressions + 2;
    for (uint32_t reason = SYMBOLIC_COLLECTION_QUERY_CAPACITY;
         reason <= SYMBOLIC_COLLECTION_EXPR_CAPACITY; reason++) {
        memset(&shared_trace_data->exit_info, 0, sizeof(saved_exit));
        test_collection_reason = reason;
        provenance_clear_pending_fault();
        snapshot_record_guest_normal_exit(NULL, 23, "real normal");
        SnapshotExitInfo *info = &shared_trace_data->exit_info;
        CHECK(info->valid && !info->crashed && info->exit_code == 23 &&
                  info->collection_stop_reason == reason &&
                  info->query_cursor == 3 && info->expr_cursor == 2,
              "frozen collection accompanies the actual normal exit");
        snapshot_record_guest_crash_with_reference(
            NULL, TARGET_SIGSEGV, 0, SEGV_ACCERR, 0, "real crash",
            SNAPSHOT_FAULT_REFERENCE_PROVENANCE_ACCESS, 0x400180, NULL);
        CHECK(info->valid && info->crashed &&
                  info->target_signal == TARGET_SIGSEGV &&
                  info->fault_reference_valid && info->fault_addr == 0x400180 &&
                  info->collection_stop_reason == reason,
              "capacity normal record does not suppress a later actual crash");
        snapshot_record_guest_normal_exit(NULL, 0, "cleanup");
        CHECK(info->crashed && info->collection_stop_reason == reason &&
                  g_str_has_prefix(info->description, "real crash (host=0,"),
              "normal cleanup cannot overwrite a frozen actual crash");
    }
    test_collection_reason = SYMBOLIC_COLLECTION_COMPLETE;
    binradar_manager = saved_manager;
    query_queue = saved_queue;
    next_query = saved_query;
    pool = saved_pool;
    next_free_expr = saved_expr;
    shared_trace_data->exit_info = saved_exit;
}

static void test_binradar_window_keeps_snapshot_budget(void)
{
    Query queries[6] = {0};
    Expr expressions[6] = {0};
    Query *saved_queue = query_queue, *saved_query = next_query;
    Expr *saved_pool = pool, *saved_expr = next_free_expr;
    BinradarManager manager = {0};
    BinradarManager *saved_manager = binradar_manager;
    char *saved_window = binradar_query_window_file;
    int saved_dumped = binradar_query_window_dumped;
    char *path = NULL;
    int fd = g_file_open_tmp("binradar-window-XXXXXX", &path, NULL);
    CHECK(fd >= 0, "window regression creates a fixture file");
    if (fd < 0) return;
    close(fd);
    query_queue = queries;
    next_query = queries + 1;
    pool = expressions;
    next_free_expr = expressions + 1;
    binradar_manager = &manager;
    binradar_query_window_file = path;
    binradar_query_window_dumped = 0;
    snapshot_dump_query_window(1, 4);
    int status = 0;
    pid_t pid = fork();
    if (pid == 0) {
        /* A later representative inherits the original snapshot budget,
         * not the previously analyzed child's expression/query high water. */
        _exit(next_query == queries + 1 && next_free_expr == expressions + 1
                  ? 0 : 1);
    }
    CHECK(pid > 0 && waitpid(pid, &status, 0) == pid &&
              WIFEXITED(status) && WEXITSTATUS(status) == 0,
          "later BINRADAR child inherits independent allocation cursors");
    binradar_manager = NULL;
    binradar_query_window_dumped = 0;
    int64_t saved_start = snapshot_mutation_query_start;
    snapshot_mutation_query_start = 1;
    SnapshotExitInfo info = {.valid = 1, .query_cursor = 4, .expr_cursor = 5};
    snapshot_directed_collection_handoff(&info);
    snapshot_mutation_query_start = saved_start;
    CHECK(next_query == queries + 4 && next_free_expr == expressions + 5,
          "DIRECTED still adopts the retained child prefix");
    SnapshotExitInfo finding_stop = {
        .valid = 1, .crashed = 1, .finding_stopped = 1, .exit_code = 0,
    };
    CHECK(snapshot_child_exit_usable(&finding_stop, 0, false),
          "DIRECTED accepts a finding-stop exit without an invented signal");
    finding_stop.finding_stopped = 0;
    CHECK(!snapshot_child_exit_usable(&finding_stop, 0, false),
          "DIRECTED still rejects a crashed exit lacking signal or finding stop");
    binradar_manager = saved_manager;
    binradar_query_window_file = saved_window;
    binradar_query_window_dumped = saved_dumped;
    query_queue = saved_queue;
    next_query = saved_query;
    pool = saved_pool;
    next_free_expr = saved_expr;
    unlink(path);
    g_free(path);
}

static void test_request_collection_aggregation(void)
{
    SnapshotCollectionStatus status = {0};
    SnapshotExitInfo complete = {
        .valid = 1, .query_cursor = 3, .expr_cursor = 2,
    };
    SnapshotExitInfo capacity = complete;
    capacity.collection_stop_reason = SYMBOLIC_COLLECTION_EXPR_CAPACITY;
    capacity.query_cursor = 2;
    capacity.expr_cursor = 4;
    snapshot_collection_status_observe(&status, &complete, true);
    snapshot_collection_status_observe(&status, &capacity, true);
    snapshot_collection_status_observe(&status, &complete, true);
    snapshot_collection_status_observe(&status, NULL, false);
    snapshot_collection_status_publish(&status);
    CHECK(test_published_collection.reason == SYMBOLIC_COLLECTION_EXPR_CAPACITY &&
              test_published_collection.query_cursor == 2 &&
              test_published_collection.expr_cursor == 4,
          "first capacity representative survives complete and unknown children");
    capacity.collection_stop_reason = SYMBOLIC_COLLECTION_QUERY_CAPACITY;
    capacity.query_cursor = EXPR_QUERY_CAPACITY - 1;
    snapshot_collection_status_observe(&status, &capacity, true);
    CHECK(status.reason == SYMBOLIC_COLLECTION_EXPR_CAPACITY &&
              status.query_cursor == 2,
          "later capacity representatives cannot replace the first prefix");

    char *path = NULL;
    int fd = g_file_open_tmp("binradar-collection-XXXXXX", &path, NULL);
    CHECK(fd >= 0, "unknown-status regression creates a sidecar fixture");
    if (fd >= 0) {
        close(fd);
        char *saved_path = g_strdup(getenv("SYMBOLIC_COLLECTION_STATUS_FILE"));
        setenv("SYMBOLIC_COLLECTION_STATUS_FILE", path, 1);
        status = (SnapshotCollectionStatus){0};
        snapshot_collection_status_observe(&status, NULL, false);
        snapshot_collection_status_observe(&status, &complete, true);
        snapshot_collection_status_publish(&status);
        CHECK(access(path, F_OK) != 0 && errno == ENOENT,
              "unknown representative removes a later complete sidecar");
        /* A new request starts independent of the earlier unknown child. */
        status = (SnapshotCollectionStatus){0};
        snapshot_collection_status_observe(&status, &complete, true);
        snapshot_collection_status_publish(&status);
        CHECK(test_published_collection.reason == SYMBOLIC_COLLECTION_COMPLETE,
              "a new entirely complete request publishes complete");
        if (saved_path != NULL) setenv("SYMBOLIC_COLLECTION_STATUS_FILE", saved_path, 1);
        else unsetenv("SYMBOLIC_COLLECTION_STATUS_FILE");
        g_free(saved_path);
    }
    g_free(path);
}

static void test_replay_input_offset_restore(void)
{
    FILE *input = tmpfile();
    CHECK(input != NULL, "create seekable O_RDWR replay input");
    if (!input) return;
    int fd = fileno(input);
    CHECK(write(fd, "abc", 3) == 3 && lseek(fd, 1, SEEK_SET) == 1,
          "prepare a nonzero snapshot input offset");
    snapshot_replay_inputs = g_array_new(FALSE, FALSE, sizeof(SnapshotReplayInput));
    int alias = dup(fd);
    CHECK(alias >= 0, "duplicate input description");
    if (alias >= 0) {
        snapshot_replay_capture_offset(alias);
        snapshot_replay_capture_offset(fd);
        close(alias);
        char byte;
        CHECK(read(fd, &byte, 1) == 1 && byte == 'b' &&
              snapshot_replay_restore_inputs() && !snapshot_replay_boundary_unsupported &&
              read(fd, &byte, 1) == 1 && byte == 'b',
              "failed restore does not block the next input or poison the boundary");
    }
    g_array_free(snapshot_replay_inputs, TRUE);
    snapshot_replay_inputs = NULL;
    fclose(input);
}

/* Exact diagnostic negatives do not imply capture/vector equivalence. */
static void test_replay_failure_memo(void)
{
    snapshot_replay_remember(41, "p1", BINRADAR_REPLAY_REASON_TIMEOUT,
                             BINRADAR_REPLAY_SOURCE_EXECUTED, true);
    SnapshotReplayFailure timeout = snapshot_replay_failure(41, "p1");
    CHECK(timeout.reason == BINRADAR_REPLAY_REASON_TIMEOUT && timeout.prefix_fired,
          "exact timeout remains diagnostic and retains observed firing");
    CHECK(snapshot_replay_failure(42, "p1").reason == BINRADAR_REPLAY_REASON_NONE &&
          snapshot_replay_failure(41, "Op1p0").reason == BINRADAR_REPLAY_REASON_NONE,
          "timeout negatives never cross mutation or equivalent descriptor");
    snapshot_replay_remember(41, "/p1p0", BINRADAR_REPLAY_REASON_PREDICATE_TRAP,
                             BINRADAR_REPLAY_SOURCE_CACHE, false);
    SnapshotReplayFailure trap = snapshot_replay_failure(41, "/p1p0");
    CHECK(trap.reason == BINRADAR_REPLAY_REASON_PREDICATE_TRAP &&
              trap.source == BINRADAR_REPLAY_SOURCE_CACHE && !trap.prefix_fired,
          "positive authenticated trap diagnosis keeps its source without a capture");
    for (unsigned i = 0; i <= SNAPSHOT_REPLAY_FAILURE_LIMIT; i++)
        snapshot_replay_remember(i + 100, "p1", BINRADAR_REPLAY_REASON_TIMEOUT,
                                 BINRADAR_REPLAY_SOURCE_EXECUTED, false);
    CHECK(g_hash_table_size(snapshot_replay_failures) <=
              SNAPSHOT_REPLAY_FAILURE_LIMIT,
          "diagnostic failure memo has a hard bound");
    snapshot_replay_release_plans();
}

static BinradarForkserverStopReason resident_miss(
    BinradarForkserverDriver *driver, uint32_t remaining)
{
    return binradar_forkserver_stop_reason(
        driver, BINRADAR_FORKSERVER_ATTEMPT_NO_OBSERVATION, true,
        false, false, false, remaining);
}

static void test_replay_no_observation_limit(const int cancel[2], const char *key)
{
    BinradarForkserverDriver driver;
    const char *invalid[] = {"", "-1", "+1", " 1", "1 ", "1.5", "1x", "0x10",
                             "2147483648", "18446744073709551616"};
    for (unsigned i = 0; i < G_N_ELEMENTS(invalid); i++) {
        g_setenv(key, invalid[i], TRUE);
        CHECK(!binradar_forkserver_driver_init(&driver, cancel[0], cancel[1]),
              "invalid resident miss limits fail startup");
    }
    g_setenv(key, "2147483647", TRUE);
    CHECK(binradar_forkserver_driver_init(&driver, cancel[0], cancel[1]) &&
          driver.no_observation_limit == 2147483647u,
          "the maximum supported resident miss limit is representable");
    g_unsetenv(key);
    CHECK(binradar_forkserver_driver_init(&driver, cancel[0], cancel[1]),
          "unset resident limit initializes");
    for (unsigned i = 1; i < 64; i++) {
        CHECK(resident_miss(&driver, 66 - i) == BINRADAR_FORKSERVER_STOP_CONTINUE,
              "a short empty resident streak can recover");
    }
    BinradarForkserverDriver last = driver, useful = driver;
    useful.retained_mutations = 1;
    CHECK(resident_miss(&driver, 2) == BINRADAR_FORKSERVER_STOP_NO_OBSERVATION_LIMIT &&
          driver.consecutive_bad_attempts == 0,
          "the default stops at 64 misses without an engine failure");
    CHECK(resident_miss(&last, 0) == BINRADAR_FORKSERVER_STOP_EXHAUSTED,
          "actual exhaustion takes precedence over the cutoff");
    CHECK(resident_miss(&useful, 2) == BINRADAR_FORKSERVER_STOP_CONTINUE,
          "a retained plan exempts productive resident queues");

    g_setenv(key, "65", TRUE);
    CHECK(binradar_forkserver_driver_init(&driver, cancel[0], cancel[1]),
          "higher resident limit initializes");
    g_setenv(key, "0", TRUE); /* Already initialized drivers keep their policy. */
    for (unsigned i = 1; i <= 64; i++) {
        CHECK(resident_miss(&driver, 132 - i) == BINRADAR_FORKSERVER_STOP_CONTINUE,
              "a higher limit allows the first 64 misses");
    }
    BinradarForkserverDriver empty = driver;
    CHECK(resident_miss(&empty, 67) == BINRADAR_FORKSERVER_STOP_NO_OBSERVATION_LIMIT,
          "a configured threshold still stops a wholly empty streak");
    driver.retained_mutations = 1;
    CHECK(binradar_forkserver_stop_reason(
              &driver, BINRADAR_FORKSERVER_ATTEMPT_COMPLETED, false, false,
              false, false, 67) == BINRADAR_FORKSERVER_STOP_CONTINUE &&
          driver.consecutive_empty_misses == 0,
          "mutation 65 can hit, retain evidence and reset the streak");
    for (unsigned i = 66; i > 0; i--) {
        CHECK(resident_miss(&driver, i) == BINRADAR_FORKSERVER_STOP_CONTINUE,
              "later misses cannot cut off a productive resident queue");
    }
    CHECK(binradar_forkserver_driver_init(&driver, cancel[0], cancel[1]),
          "zero is a valid resident limit");
    for (unsigned i = 128; i > 0; i--) {
        CHECK(resident_miss(&driver, i) == BINRADAR_FORKSERVER_STOP_CONTINUE,
              "zero disables the cutoff even on an empty queue");
    }
    CHECK(resident_miss(&driver, 0) == BINRADAR_FORKSERVER_STOP_EXHAUSTED,
          "disabled cutoff still respects exhaustion");
    g_setenv(key, "2", TRUE);
    const BinradarForkserverAttemptResult interruptions[] = {
        BINRADAR_FORKSERVER_ATTEMPT_COMPLETED, BINRADAR_FORKSERVER_ATTEMPT_TIMEOUT,
        BINRADAR_FORKSERVER_ATTEMPT_UNUSABLE_EXIT,
    };
    for (unsigned i = 0; i < G_N_ELEMENTS(interruptions); i++) {
        BinradarForkserverAttemptResult result = interruptions[i];
        CHECK(binradar_forkserver_driver_init(&driver, cancel[0], cancel[1]),
              "short resident limit initializes");
        driver.bad_attempt_limit = 3;
        CHECK(binradar_forkserver_stop_reason(
                  &driver, BINRADAR_FORKSERVER_ATTEMPT_COMPLETED, false, false,
                  false, true, 5) == BINRADAR_FORKSERVER_STOP_CONTINUE &&
              resident_miss(&driver, 4) == BINRADAR_FORKSERVER_STOP_CONTINUE &&
              binradar_forkserver_stop_reason(
                  &driver, result, result != BINRADAR_FORKSERVER_ATTEMPT_COMPLETED,
                  result == BINRADAR_FORKSERVER_ATTEMPT_TIMEOUT, false, false, 3) ==
                  BINRADAR_FORKSERVER_STOP_NO_OBSERVATION_LIMIT,
              "only mutations count, regardless of why none was retained");
    }
    g_unsetenv(key);
}

static void test_replay_child_deadline(void)
{
    const char *names[] = {"BINRADAR_REPLAY_SERVER", "BINRADAR_REPLAY_CANCEL_FD",
        "BINRADAR_REPLAY_CHILD_TIMEOUT", "BINRADAR_FORKSERVER_CHILD_TIMEOUT",
        "BINRADAR_REPLAY_NO_OBSERVATION_LIMIT"};
    char *saved[G_N_ELEMENTS(names)];
    for (unsigned i = 0; i < G_N_ELEMENTS(names); i++)
        saved[i] = g_strdup(getenv(names[i]));
    int cancel[2];
    CHECK(pipe(cancel) == 0, "replay deadline creates cancellation pipe");
    char fd[32];
    g_snprintf(fd, sizeof(fd), "%d", cancel[0]);
    g_setenv(names[0], "1", TRUE);
    g_setenv(names[1], fd, TRUE);
    g_unsetenv(names[2]);
    g_setenv(names[3], "1", TRUE);
    test_replay_no_observation_limit(cancel, names[4]);
    BinradarForkserverDriver driver;
    CHECK(binradar_forkserver_driver_init(&driver, cancel[0], cancel[1]) &&
              driver.replay_child_timeout_ms == 60000,
          "unset replay child cap defaults to sixty seconds");
    const char *invalid[] = {"", "0", "-1", "+1", " 1", "1 ", "1.5",
                             "nan", "2147483648"};
    for (unsigned i = 0; i < G_N_ELEMENTS(invalid); i++) {
        g_setenv(names[2], invalid[i], TRUE);
        CHECK(!binradar_forkserver_driver_init(&driver, cancel[0], cancel[1]),
              "invalid explicit replay child timeout fails configuration");
    }
    g_setenv(names[2], "2", TRUE);
    CHECK(binradar_forkserver_driver_init(&driver, cancel[0], cancel[1]),
          "positive replay timeout initializes");
    driver.replay_child_timeout_ms = 1; /* Tiny internal cap, not public seconds. */
    for (unsigned replay = 0; replay < 2; replay++) {
        driver.replay_case = replay != 0;
        pid_t child = fork();
        CHECK(child >= 0, "deadline test forks a harmless sleeper");
        if (child == 0) { g_usleep(50000); _exit(0); }
        uint32_t status = 0;
        CHECK(binradar_forkserver_wait_child(&driver, child, NULL, &status,
                                             NULL, NULL) == (replay ? 1 : 0),
              "replay cap kills CASE only, not ordinary generation");
    }
    driver.replay_child_timeout_ms = 2000;
    pid_t child = fork();
    CHECK(child >= 0, "minimum-cap test forks a harmless sleeper");
    if (child == 0) { g_usleep(1200000); _exit(0); }
    uint32_t status = 0;
    CHECK(binradar_forkserver_wait_child(&driver, child, NULL, &status,
                                         NULL, NULL) == 1,
          "existing smaller child cap still bounds replay");
    close(cancel[0]);
    close(cancel[1]);
    for (unsigned i = 0; i < G_N_ELEMENTS(names); i++) {
        if (saved[i] != NULL) g_setenv(names[i], saved[i], TRUE);
        else g_unsetenv(names[i]);
        g_free(saved[i]);
    }
}

/* Ordinary no-observation misses must not acquire a failure-limit policy. */
static void test_forkserver_continuation_policy(void)
{
    BinradarForkserverDriver driver = {0};
    /* A completed attempt with queued work keeps going and clears nothing. */
    CHECK(binradar_forkserver_stop_reason(
              &driver, BINRADAR_FORKSERVER_ATTEMPT_COMPLETED, false, false,
              false, false, 7) == BINRADAR_FORKSERVER_STOP_CONTINUE,
          "a committed attempt with queued plans continues");
    CHECK(driver.consecutive_bad_attempts == 0,
          "a committed attempt resets the bad-attempt counter");
    /* Unusable exits advance the counter but keep the sweep alive. */
    CHECK(binradar_forkserver_stop_reason(
              &driver, BINRADAR_FORKSERVER_ATTEMPT_UNUSABLE_EXIT, true, false,
              false, false, 6) == BINRADAR_FORKSERVER_STOP_CONTINUE,
          "one unusable exit does not end the sweep");
    CHECK(driver.consecutive_bad_attempts == 1,
          "an unusable exit advances the bad-attempt counter");
    /* Ordinary no-observation misses neither advance nor reset it, so a long
     * tail of mutation misses cannot stop a healthy queue. */
    driver.no_observation_limit = 1;
    for (uint32_t i = 0; i < 65; i++) {
        CHECK(binradar_forkserver_stop_reason(
                  &driver, BINRADAR_FORKSERVER_ATTEMPT_NO_OBSERVATION, true,
                  false, false, false, 6) == BINRADAR_FORKSERVER_STOP_CONTINUE,
              "a no-observation miss never stops the sweep");
    }
    CHECK(driver.consecutive_bad_attempts == 1,
          "no-observation misses leave the bad-attempt counter alone");
    /* The bounded limit is reached only by genuinely bad attempts. */
    driver.bad_attempt_limit = 3;
    CHECK(binradar_forkserver_stop_reason(
              &driver, BINRADAR_FORKSERVER_ATTEMPT_TIMEOUT, true, true, false,
              false, 5) == BINRADAR_FORKSERVER_STOP_CONTINUE,
          "the second bad attempt is still below the limit");
    CHECK(binradar_forkserver_stop_reason(
              &driver, BINRADAR_FORKSERVER_ATTEMPT_UNUSABLE_EXIT, true, false,
              false, false, 4) == BINRADAR_FORKSERVER_STOP_FAILURE_LIMIT,
          "the consecutive limit stops the sweep");
    /* A discarded baseline is its own terminal reason and reports no queue. */
    BinradarForkserverDriver fresh = {0};
    CHECK(binradar_forkserver_stop_reason(
              &fresh, BINRADAR_FORKSERVER_ATTEMPT_TIMEOUT, true, true, false,
              true, 0) == BINRADAR_FORKSERVER_STOP_BASELINE_UNAVAILABLE,
          "a discarded baseline reports baseline-unavailable");
    CHECK(binradar_forkserver_attempt_result_name(
              BINRADAR_FORKSERVER_ATTEMPT_NO_OBSERVATION) != NULL &&
          strcmp(binradar_forkserver_attempt_result_name(
                     BINRADAR_FORKSERVER_ATTEMPT_NO_OBSERVATION),
                 "no-observation") == 0,
          "attempt-result names are stable for logs");
    CHECK(binradar_forkserver_stop_reason(
              &fresh, BINRADAR_FORKSERVER_ATTEMPT_UNUSABLE_EXIT, true, false,
              SIGABRT, true, 0) == BINRADAR_FORKSERVER_STOP_RESOURCE_FAILURE,
          "a baseline engine abort is fatal");
    BinradarForkserverDriver mutations = {.bad_attempt_limit = 2};
    CHECK(binradar_forkserver_stop_reason(
              &mutations, BINRADAR_FORKSERVER_ATTEMPT_UNUSABLE_EXIT, true,
              false, SIGABRT, false, 3) == BINRADAR_FORKSERVER_STOP_CONTINUE &&
          mutations.consecutive_bad_attempts == 1,
          "an isolated mutation abort consumes one bad attempt");
    CHECK(binradar_forkserver_stop_reason(
              &mutations, BINRADAR_FORKSERVER_ATTEMPT_COMPLETED, false,
              false, 0, false, 2) == BINRADAR_FORKSERVER_STOP_CONTINUE &&
          mutations.consecutive_bad_attempts == 0,
          "a healthy mutation clears the abort streak");
    CHECK(binradar_forkserver_stop_reason(
              &mutations, BINRADAR_FORKSERVER_ATTEMPT_UNUSABLE_EXIT, true,
              false, SIGSEGV, false, 0) == BINRADAR_FORKSERVER_STOP_EXHAUSTED,
          "an isolated final mutation fault respects exhaustion");
    CHECK(binradar_forkserver_stop_reason(
              &mutations, BINRADAR_FORKSERVER_ATTEMPT_UNUSABLE_EXIT, true,
              false, SIGKILL, false, 3) == BINRADAR_FORKSERVER_STOP_RESOURCE_FAILURE,
          "a resource kill remains fatal even at the bad-attempt limit");
    /* Capacity is an explicit incomplete terminal, not a bad baseline or an
     * engine failure, and never advances the consecutive failure counter. */
    fresh.consecutive_bad_attempts = 7;
    CHECK(binradar_forkserver_stop_reason(
              &fresh, BINRADAR_FORKSERVER_ATTEMPT_CAPACITY, true, false,
              false, true, 0) == BINRADAR_FORKSERVER_STOP_CAPACITY,
          "capacity baseline stops without baseline-unavailable");
    CHECK(binradar_forkserver_stop_reason(
              &fresh, BINRADAR_FORKSERVER_ATTEMPT_CAPACITY, true, false,
              false, false, 3) == BINRADAR_FORKSERVER_STOP_CAPACITY,
          "capacity preserves queued work without another sweep");
    CHECK(fresh.consecutive_bad_attempts == 7 &&
              fresh.attempt_result == BINRADAR_FORKSERVER_ATTEMPT_CAPACITY,
          "capacity remains nonfatal and explicitly incomplete");
}

/* ------------------------------------------------------------------ */
/* P4a: stage profile, stop attribution, completed-digest determinism  */
/* ------------------------------------------------------------------ */

/* Build the canonical unsigned fixture: one 4-byte retained read compared
 * against 0x1000 with LTU, observed on the true side. */
static void symbolic_canonical_fixture(SymbolicFixture *fx, uintptr_t cell)
{
    uint32_t leaf, zext;

    fixture_init(fx);
    leaf = fixture_leaf(fx);
    zext = fixture_push(fx, ZEXT, &fx->arena[leaf], false, 0, NULL, true, 32);
    fixture_source(fx, cell, 0x0010, (int64_t)zext, 0);
    fixture_bind(fx, zext, cell, 0x0010);
    fixture_branch(fx, LTU, &fx->arena[zext], false, 0, NULL, true, 0x1000, 8);
    fixture_seal(fx, 0, 0);
}

/* Direct tracer entry points use the same unsigned-decimal language as the
 * orchestrator.  Missing means default; an explicitly empty or signed value is
 * malformed rather than another spelling of a default or positive integer. */
static void test_symbolic_budget_parser_is_strict(void)
{
    const char *name = "BINRADAR_TEST_SYMBOLIC_BUDGET";
    uint64_t value = 99;

    g_unsetenv(name);
    CHECK(parse_u64_env(name, &value) && value == 99,
          "missing symbolic budget preserves the caller default");
    g_setenv(name, "", TRUE);
    CHECK(!parse_u64_env(name, &value),
          "empty symbolic budget is malformed");
    g_setenv(name, "+1", TRUE);
    CHECK(!parse_u64_env(name, &value),
          "positive sign is outside the unsigned-decimal grammar");
    g_setenv(name, " 1", TRUE);
    CHECK(!parse_u64_env(name, &value),
          "budget whitespace is outside the unsigned-decimal grammar");
    g_setenv(name, "18446744073709551615", TRUE);
    CHECK(parse_u64_env(name, &value) && value == UINT64_MAX,
          "maximum uint64 symbolic budget parses exactly");
    g_setenv(name, "18446744073709551616", TRUE);
    CHECK(!parse_u64_env(name, &value),
          "overflowing symbolic budget is malformed");
    g_unsetenv(name);
}

/* A completed analysis publishes an identical descriptor digest and
 * would-submit summary regardless of the wall-clock budget, and each budget
 * cause stays distinguishable.  The fixed arena is what makes the digest
 * comparison meaningful: a fresh subject trace has no such guarantee. */
static void test_symbolic_profile_digest_is_budget_independent(void)
{
    SymbolicFixture fx;
    SnapshotMutationCoordinator coordinator;
    SnapshotMutationProposalSink sink;
    uintptr_t cell = TEST_GUEST_BASE + 0xea00;
    uint64_t baseline_digest[SNAPSHOT_SYMBOLIC_DIGEST_ROUNDS];
    uint32_t baseline_families = 0;
    uint32_t baseline_variants = 0;
    const uint64_t budgets[] = { 100, 500, 1000 };

    coordinator = fixture_coordinator(&fx);
    symbolic_configure(SNAPSHOT_SYMBOLIC_SHADOW);
    for (size_t i = 0; i < G_N_ELEMENTS(budgets); i++) {
        reset_runtime();
        symbolic_canonical_fixture(&fx, cell);
        s_symbolic_config.deadline_ms = budgets[i];
        s_symbolic_config.max_work = SNAPSHOT_SYMBOLIC_DEFAULT_MAX_WORK;
        s_symbolic_config.max_bytes = SNAPSHOT_SYMBOLIC_DEFAULT_MAX_BYTES;
        CHECK(symbolic_run_fixture(&fx, &coordinator, &sink) == 0,
              "shadow mode submits nothing at any budget");
        CHECK(s_symbolic_last_stats.analysis_complete &&
                  s_symbolic_last_stats.digest_complete,
              "shadow analysis completes and publishes a comparable set");
        CHECK(s_symbolic_last_stats.stop_reason ==
                  SNAPSHOT_SYMBOLIC_STOP_NONE,
              "no guard fires at the trial budgets");
        CHECK(s_symbolic_last_stats.would_submit_families >= 1,
              "shadow reports the families boundary mode would submit");
        if (i == 0) {
            memcpy(baseline_digest, s_symbolic_last_stats.digest,
                   sizeof(baseline_digest));
            baseline_families = s_symbolic_last_stats.would_submit_families;
            baseline_variants = s_symbolic_last_stats.would_submit_variants;
            continue;
        }
        CHECK(memcmp(baseline_digest, s_symbolic_last_stats.digest,
                     sizeof(baseline_digest)) == 0,
              "completed digest is identical across trial budgets");
        CHECK(s_symbolic_last_stats.would_submit_families == baseline_families &&
                  s_symbolic_last_stats.would_submit_variants ==
                      baseline_variants,
              "would-submit summary is identical across trial budgets");
    }

    /* Forcing a budget cause must attribute that exact cause at its stage and
     * publish no family.  The deadline guard is forced already-expired so the
     * cause cannot be raced against the wall clock. */
    reset_runtime();
    symbolic_canonical_fixture(&fx, cell);
    s_symbolic_config.deadline_ms = SNAPSHOT_SYMBOLIC_DEFAULT_DEADLINE_MS;
    s_symbolic_config.max_work = 1;
    CHECK(symbolic_run_fixture(&fx, &coordinator, &sink) == 0 &&
              s_symbolic_last_stats.stop_reason == SNAPSHOT_SYMBOLIC_STOP_WORK &&
              s_symbolic_last_stats.stop_stage ==
                  SNAPSHOT_SYMBOLIC_STAGE_SOURCES,
          "forced work exhaustion attributes the work cause to its stage");
    CHECK(!s_symbolic_last_stats.digest_complete &&
              s_symbolic_last_stats.would_submit_families == 0,
          "interrupted analysis has no comparable digest");
    {
        /* The all-zero digest is the documented incomparable marker: it must
         * never be mistaken for a real completed-set identity. */
        bool all_zero = true;
        for (uint32_t lane = 0; lane < SNAPSHOT_SYMBOLIC_DIGEST_ROUNDS; lane++) {
            if (s_symbolic_last_stats.digest[lane] != 0) all_zero = false;
        }
        CHECK(all_zero,
              "interrupted analysis leaves the digest at its incomparable "
              "all-zero marker");
    }

    /* Leave exactly enough bytes for the four top-level fixed arrays.  The
     * index reservation must then stop as a byte budget at the index stage,
     * not masquerade as a host allocation failure. */
    reset_runtime();
    symbolic_canonical_fixture(&fx, cell);
    s_symbolic_config.max_work = SNAPSHOT_SYMBOLIC_DEFAULT_MAX_WORK;
    s_symbolic_config.max_bytes =
        (uint64_t)SNAPSHOT_SYMBOLIC_MAX_SOURCES *
            sizeof(SnapshotSymbolicSource) +
        (uint64_t)SNAPSHOT_SYMBOLIC_SOURCE_TABLE_CAPACITY *
            sizeof(SnapshotSymbolicSourceLookupEntry) +
        (uint64_t)SNAPSHOT_SYMBOLIC_MAX_SOURCES *
            SNAPSHOT_SYMBOLIC_MAX_CANDIDATES_PER_SOURCE *
            sizeof(SnapshotSymbolicCandidate) +
        (uint64_t)SNAPSHOT_SYMBOLIC_MAX_SOURCES * sizeof(uint8_t);
    CHECK(symbolic_run_fixture(&fx, &coordinator, &sink) == 0 &&
              s_symbolic_last_stats.stop_reason ==
                  SNAPSHOT_SYMBOLIC_STOP_BYTES &&
              s_symbolic_last_stats.stop_stage ==
                  SNAPSHOT_SYMBOLIC_STAGE_INDEX,
          "index reservation preserves the byte-budget stop cause");
    CHECK(s_symbolic_last_stats.allocation_failures == 0 &&
              coordinator.families->len == 0,
          "index byte exhaustion is not an allocation failure or prefix");

    reset_runtime();
    symbolic_canonical_fixture(&fx, cell);
    s_symbolic_config.max_work = SNAPSHOT_SYMBOLIC_DEFAULT_MAX_WORK;
    s_symbolic_config.max_bytes = SNAPSHOT_SYMBOLIC_DEFAULT_MAX_BYTES;
    s_symbolic_test_deadline_expired = true;
    CHECK(symbolic_run_fixture(&fx, &coordinator, &sink) == 0 &&
              s_symbolic_last_stats.analysis_complete &&
              memcmp(baseline_digest, s_symbolic_last_stats.digest,
                     sizeof(baseline_digest)) == 0,
          "the default work/byte budgets ignore an expired wall clock");
    reset_runtime();
    symbolic_canonical_fixture(&fx, cell);
    s_symbolic_config.deadline_ms = 1;
    CHECK(symbolic_run_fixture(&fx, &coordinator, &sink) == 0 &&
              s_symbolic_last_stats.stop_reason ==
                  SNAPSHOT_SYMBOLIC_STOP_DEADLINE &&
              s_symbolic_last_stats.stop_stage ==
                  SNAPSHOT_SYMBOLIC_STAGE_SOURCES,
          "forced deadline expiry attributes the deadline cause");
    CHECK(coordinator.families->len == 0,
          "deadline exhaustion publishes no family prefix");
    s_symbolic_test_deadline_expired = false;
    s_symbolic_config.deadline_ms = SNAPSHOT_SYMBOLIC_DEFAULT_DEADLINE_MS;

    /* Restoring every budget must admit the same fixture with the same
     * candidate set, so the abstentions above were the guards. */
    reset_runtime();
    symbolic_canonical_fixture(&fx, cell);
    CHECK(symbolic_run_fixture(&fx, &coordinator, &sink) == 0 &&
              s_symbolic_last_stats.analysis_complete &&
              s_symbolic_last_stats.would_submit_families == baseline_families,
          "restored budgets admit the fixture with the same candidate set");

    g_ptr_array_free(coordinator.families, TRUE);
    g_ptr_array_free(coordinator.staged, TRUE);
    symbolic_configure(SNAPSHOT_SYMBOLIC_OFF);
}

/* Boundary mode publishes a whole family for the same arena shadow mode only
 * summarized, and records no capacity refusal on a completed analysis.  This
 * is what makes the shadow would-submit count an actual proposal count. */
static void test_symbolic_would_submit_matches_boundary(void)
{
    SymbolicFixture fx;
    SnapshotMutationCoordinator coordinator;
    SnapshotMutationProposalSink sink;
    uintptr_t cell = TEST_GUEST_BASE + 0xea80;
    uint32_t would_submit = 0;

    reset_runtime();
    symbolic_canonical_fixture(&fx, cell);
    coordinator = fixture_coordinator(&fx);
    symbolic_configure(SNAPSHOT_SYMBOLIC_SHADOW);
    s_symbolic_config.deadline_ms = SNAPSHOT_SYMBOLIC_DEFAULT_DEADLINE_MS;
    s_symbolic_config.max_work = SNAPSHOT_SYMBOLIC_DEFAULT_MAX_WORK;
    s_symbolic_config.max_bytes = SNAPSHOT_SYMBOLIC_DEFAULT_MAX_BYTES;
    CHECK(symbolic_run_fixture(&fx, &coordinator, &sink) == 0,
          "shadow mode proposes nothing");
    would_submit = s_symbolic_last_stats.would_submit_families;
    CHECK(would_submit >= 1 && s_symbolic_last_stats.label_cap_refusals == 0,
          "completed shadow analysis records a would-submit count");

    reset_runtime();
    symbolic_canonical_fixture(&fx, cell);
    symbolic_configure(SNAPSHOT_SYMBOLIC_BOUNDARY);
    CHECK(symbolic_run_fixture(&fx, &coordinator, &sink) == would_submit,
          "boundary mode submits exactly the shadow would-submit families");
    CHECK(coordinator.families->len == would_submit,
          "boundary coordinator holds one family per would-submit family");
    /* A completed submission is not a stop.  Reporting `submit/<cause>` here
     * would describe a clean run as if it had aborted at the submission
     * stage, and the exact cause field is what a trial is read for. */
    CHECK(s_symbolic_last_stats.stop_reason == SNAPSHOT_SYMBOLIC_STOP_NONE,
          "a completed boundary submission publishes no stop");
    CHECK(s_symbolic_last_stats.budget == 0 &&
              s_symbolic_last_stats.allocation_failures == 0,
          "a completed boundary submission exhausts no resource budget");

    g_ptr_array_free(coordinator.families, TRUE);
    g_ptr_array_free(coordinator.staged, TRUE);
    symbolic_configure(SNAPSHOT_SYMBOLIC_OFF);
}

/* `off` and `shadow` must leave the published queue identical.  Shadow runs
 * the same analysis but submits nothing, so the queue it publishes is exactly
 * the one `off` publishes -- this is the descriptor/order guarantee, checked
 * by dumping every staged plan descriptor rather than by counting plans. */
static void test_symbolic_shadow_leaves_queue_unchanged(void)
{
    SymbolicFixture fx;
    SnapshotMutationCoordinator off_coordinator;
    SnapshotMutationCoordinator shadow_coordinator;
    SnapshotMutationProposalSink sink;
    uintptr_t cell = TEST_GUEST_BASE + 0xec00;
    GString *off_dump;
    GString *shadow_dump;

    /* Two independent coordinators over structurally identical fixtures. */
    reset_runtime();
    symbolic_canonical_fixture(&fx, cell);
    off_coordinator = fixture_coordinator(&fx);
    symbolic_configure(SNAPSHOT_SYMBOLIC_OFF);
    CHECK(symbolic_run_fixture(&fx, &off_coordinator, &sink) == 0,
          "off mode proposes nothing");
    off_dump = dump_staged_plans(&off_coordinator);

    reset_runtime();
    symbolic_canonical_fixture(&fx, cell);
    shadow_coordinator = fixture_coordinator(&fx);
    symbolic_configure(SNAPSHOT_SYMBOLIC_SHADOW);
    s_symbolic_config.deadline_ms = SNAPSHOT_SYMBOLIC_DEFAULT_DEADLINE_MS;
    s_symbolic_config.max_work = SNAPSHOT_SYMBOLIC_DEFAULT_MAX_WORK;
    s_symbolic_config.max_bytes = SNAPSHOT_SYMBOLIC_DEFAULT_MAX_BYTES;
    CHECK(symbolic_run_fixture(&fx, &shadow_coordinator, &sink) == 0 &&
              shadow_coordinator.families->len == 0,
          "shadow mode proposes nothing");
    shadow_dump = dump_staged_plans(&shadow_coordinator);

    CHECK(strcmp(off_dump->str, shadow_dump->str) == 0,
          "off and shadow stage byte-identical plan descriptors in order");

    g_string_free(off_dump, TRUE);
    g_string_free(shadow_dump, TRUE);
    g_ptr_array_free(off_coordinator.families, TRUE);
    g_ptr_array_free(off_coordinator.staged, TRUE);
    g_ptr_array_free(shadow_coordinator.families, TRUE);
    g_ptr_array_free(shadow_coordinator.staged, TRUE);
    symbolic_configure(SNAPSHOT_SYMBOLIC_OFF);
}

/* A submit-stage allocation failure is an advisor environment event, not a
 * sink rejection: the two are counted separately so a quota/validation
 * abstention cannot masquerade as memory pressure (or the reverse). */
/* The scheduling policy is a permutation of the same plan set: it must move
 * witness-capable plans ahead of the rest without changing membership,
 * contents, or source identity, and the default must leave the order alone. */
static bool plan_witness_capable_hint(const SnapshotMutationPlan *plan)
{
    return plan != NULL && plan->source_valid && plan->source_retained &&
           plan->read_witness_applicable && plan->read_witness.valid &&
           plan->seed_semantics == SNAPSHOT_MUTATION_SEED_OBSERVED_READ &&
           plan->source_kind == SNAPSHOT_MUTATION_SOURCE_PRIMITIVE;
}

/* Position-independent descriptor text, so the membership/contents invariant
 * is compared as a multiset rather than by index. */
static GString *dump_plan_multiset(const SnapshotMutationCoordinator *coordinator)
{
    GString *out = g_string_new(NULL);
    GString **lines = g_new0(GString *, coordinator->staged->len);

    for (guint i = 0; i < coordinator->staged->len; i++) {
        const SnapshotMutationPlan *plan =
            g_ptr_array_index(coordinator->staged, i);
        GString *line = g_string_new(NULL);

        g_string_append_printf(line,
                               "mods=%u advisor=%u ordinal=%u kind=%u "
                               "retained=%d witness=%d family=%llu",
                               plan->num_mods, plan->advisor_id,
                               plan->source_ordinal,
                               (uint32_t)plan->source_kind,
                               plan->source_retained ? 1 : 0,
                               plan->read_witness_applicable ? 1 : 0,
                               (unsigned long long)plan->family_id);
        for (uint32_t m = 0; m < plan->num_mods; m++) {
            const SnapshotMutationWrite *mod = &plan->mods[m];
            g_string_append_printf(line, " addr=%llx size=%u value=",
                                   (unsigned long long)mod->addr, mod->size);
            for (size_t b = 0; b < sizeof(mod->value); b++) {
                g_string_append_printf(line, "%02x", mod->value[b]);
            }
        }
        lines[i] = line;
    }
    for (guint i = 0; i + 1 < coordinator->staged->len; i++) {
        for (guint j = i + 1; j < coordinator->staged->len; j++) {
            if (strcmp(lines[i]->str, lines[j]->str) > 0) {
                GString *swap = lines[i];
                lines[i] = lines[j];
                lines[j] = swap;
            }
        }
    }
    for (guint i = 0; i < coordinator->staged->len; i++) {
        g_string_append(out, lines[i]->str);
        g_string_append_c(out, '\n');
        g_string_free(lines[i], TRUE);
    }
    g_free(lines);
    return out;
}

static SnapshotMutationPlan *make_portfolio_plan(
    uint32_t advisor_id, target_ulong addr, uint8_t value)
{
    uint8_t bytes[sizeof(target_ulong)] = {0};
    SnapshotMutationPlan *plan;

    bytes[0] = value;
    plan = snapshot_mutation_new_descriptor(
        addr, 1, -1, -1, SNAPSHOT_MUTATION_BYTES, bytes, 0, NULL);
    if (plan != NULL) plan->advisor_id = advisor_id;
    return plan;
}

static void test_mutation_mixed_portfolio(void)
{
    SnapshotMutationBaseline baseline = {0};
    SnapshotMutationCoordinator coordinator = {0};
    SnapshotMutationPortfolioStats stats = {0};
    SnapshotMutationPlan *plans[8] = {0};
    target_ulong base = TEST_GUEST_BASE + 0xa000;
    bool valid = false;

    CHECK(snapshot_mutation_portfolio_parse(NULL, &valid) ==
              SNAPSHOT_MUTATION_PORTFOLIO_REPLACEMENT && valid,
          "an unset portfolio selects replacement");
    CHECK(snapshot_mutation_portfolio_parse("mixed", &valid) ==
              SNAPSHOT_MUTATION_PORTFOLIO_MIXED && valid,
          "the mixed portfolio parses");
    CHECK(snapshot_mutation_portfolio_parse("Mixed", &valid) ==
              SNAPSHOT_MUTATION_PORTFOLIO_REPLACEMENT && !valid,
          "an invalid portfolio fails closed onto replacement");

    coordinator.baseline = &baseline;
    coordinator.families = g_ptr_array_new_with_free_func(
        snapshot_mutation_proposal_family_free);
    coordinator.staged = g_ptr_array_new_with_free_func(
        (GDestroyNotify)snapshot_mutation_free);
    plans[0] = make_portfolio_plan(1, base + 0x00, 0x11);
    plans[1] = make_portfolio_plan(1, base + 0x08, 0x12);
    plans[2] = make_two_write_plan(base + 0x10, 1, 0x21,
                                   base + 0x18, 1, 0x22);
    plans[2]->advisor_id = 2;
    plans[3] = make_portfolio_plan(2, base + 0x08, 0x12);
    plans[4] = make_portfolio_plan(2, base + 0x20, 0x23);
    plans[5] = make_two_write_plan(base + 0x10, 1, 0x21,
                                   base + 0x18, 1, 0x22);
    plans[5]->advisor_id = 0;
    plans[6] = make_portfolio_plan(0, base + 0x30, 0x31);
    plans[7] = make_portfolio_plan(2, base + 0x28, 0x24);
    for (uint32_t i = 0; i < G_N_ELEMENTS(plans); i++) {
        CHECK(plans[i] != NULL, "portfolio fixture plan allocates");
        if (plans[i] != NULL) g_ptr_array_add(coordinator.staged, plans[i]);
    }

    /* Replacement is the byte/order-compatible default and must not allocate. */
    snapshot_mutation_test_set_alloc_fail_after(0);
    CHECK(snapshot_mutation_coordinator_portfolio(
              &coordinator, SNAPSHOT_MUTATION_PORTFOLIO_REPLACEMENT, &stats) &&
              !stats.allocation_failure && stats.staged_input == 8 &&
              stats.staged_output == 8 &&
              g_ptr_array_index(coordinator.staged, 0) == plans[0] &&
              g_ptr_array_index(coordinator.staged, 7) == plans[7],
          "replacement portfolio is allocation-free and order preserving");
    snapshot_mutation_test_set_alloc_fail_after(-1);

    /* A mixed allocation failure publishes no prefix or partial reorder. */
    snapshot_mutation_test_set_alloc_fail_after(0);
    CHECK(!snapshot_mutation_coordinator_portfolio(
              &coordinator, SNAPSHOT_MUTATION_PORTFOLIO_MIXED, &stats) &&
              stats.allocation_failure && coordinator.staged->len == 8 &&
              g_ptr_array_index(coordinator.staged, 0) == plans[0] &&
              g_ptr_array_index(coordinator.staged, 7) == plans[7],
          "mixed portfolio allocation failure preserves complete input order");
    snapshot_mutation_test_set_alloc_fail_after(-1);

    CHECK(snapshot_mutation_coordinator_portfolio(
              &coordinator, SNAPSHOT_MUTATION_PORTFOLIO_MIXED, &stats),
          "mixed portfolio stages atomically");
    CHECK(stats.staged_input == 8 && stats.staged_output == 6 &&
              stats.osprey_plans == 2 && stats.boundary_plans == 4 &&
              stats.generic_plans == 2 && stats.suppressed_duplicates == 2,
          "mixed portfolio reports every stream and exact duplicate");
    CHECK(coordinator.staged->len == 6 &&
              g_ptr_array_index(coordinator.staged, 0) == plans[0] &&
              g_ptr_array_index(coordinator.staged, 1) == plans[2] &&
              g_ptr_array_index(coordinator.staged, 2) == plans[6] &&
              g_ptr_array_index(coordinator.staged, 3) == plans[1] &&
              g_ptr_array_index(coordinator.staged, 4) == plans[4] &&
              g_ptr_array_index(coordinator.staged, 5) == plans[7],
          "mixed portfolio round-robins canonical unequal streams");
    CHECK(g_ptr_array_index(coordinator.staged, 3) == plans[1],
          "higher-priority OSPREY owns a later cross-stream duplicate");
    CHECK(((SnapshotMutationPlan *)g_ptr_array_index(
               coordinator.staged, 1))->num_mods == 2 &&
              ((SnapshotMutationPlan *)g_ptr_array_index(
               coordinator.staged, 1))->advisor_id == 2,
          "whole multiwrite duplicate keeps deterministic boundary attribution");

    g_ptr_array_free(coordinator.families, TRUE);
    g_ptr_array_free(coordinator.staged, TRUE);

    /* Fresh-pointer descriptor values are placeholders overwritten with the
     * allocated guest address during preflight.  Exact write-set dedup must
     * therefore use destination, payload, and extent rather than those unused
     * bytes. */
    {
        SnapshotMutationCoordinator fresh = {0};
        SnapshotMutationPlan *first;
        SnapshotMutationPlan *second;
        uint8_t first_value[sizeof(target_ulong)] = {0x11};
        uint8_t second_value[sizeof(target_ulong)] = {0x22};
        uint8_t payload[4] = {0xaa, 0xbb, 0xcc, 0xdd};

        fresh.staged = g_ptr_array_new_with_free_func(
            (GDestroyNotify)snapshot_mutation_free);
        first = snapshot_mutation_new_descriptor(
            base + 0x80, sizeof(target_ulong), -1, -1,
            SNAPSHOT_MUTATION_POINTER_FRESH, first_value,
            sizeof(payload), payload);
        second = snapshot_mutation_new_descriptor(
            base + 0x80, sizeof(target_ulong), -1, -1,
            SNAPSHOT_MUTATION_POINTER_FRESH, second_value,
            sizeof(payload), payload);
        CHECK(first != NULL && second != NULL,
              "fresh duplicate fixture allocates");
        if (first != NULL && second != NULL) {
            first->advisor_id = 1;
            second->advisor_id = 2;
            g_ptr_array_add(fresh.staged, first);
            g_ptr_array_add(fresh.staged, second);
            CHECK(snapshot_mutation_coordinator_portfolio(
                      &fresh, SNAPSHOT_MUTATION_PORTFOLIO_MIXED, &stats) &&
                      fresh.staged->len == 1 &&
                      stats.suppressed_duplicates == 1 &&
                      g_ptr_array_index(fresh.staged, 0) == first,
                  "fresh duplicates ignore overwritten descriptor values");
        } else {
            snapshot_mutation_free(first);
            snapshot_mutation_free(second);
        }
        g_ptr_array_free(fresh.staged, TRUE);
    }

    /* Global family insertion order is irrelevant after canonical per-stream
     * ordering: equivalent stream records produce byte-identical output. */
    {
        SnapshotMutationCoordinator first = {0};
        SnapshotMutationCoordinator second = {0};
        const uint32_t advisor_ids[5] = {1, 1, 2, 2, 0};
        const uint32_t second_order[5] = {4, 2, 0, 3, 1};
        GString *first_dump;
        GString *second_dump;

        first.staged = g_ptr_array_new_with_free_func(
            (GDestroyNotify)snapshot_mutation_free);
        second.staged = g_ptr_array_new_with_free_func(
            (GDestroyNotify)snapshot_mutation_free);
        for (uint32_t i = 0; i < G_N_ELEMENTS(advisor_ids); i++) {
            SnapshotMutationPlan *plan = make_portfolio_plan(
                advisor_ids[i], base + 0x100 + i * 8, 0x40 + i);
            CHECK(plan != NULL, "canonical portfolio plan allocates");
            if (plan != NULL) g_ptr_array_add(first.staged, plan);
        }
        for (uint32_t i = 0; i < G_N_ELEMENTS(second_order); i++) {
            uint32_t source = second_order[i];
            SnapshotMutationPlan *plan = make_portfolio_plan(
                advisor_ids[source], base + 0x100 + source * 8,
                0x40 + source);
            CHECK(plan != NULL, "reordered portfolio plan allocates");
            if (plan != NULL) g_ptr_array_add(second.staged, plan);
        }
        CHECK(snapshot_mutation_coordinator_portfolio(
                  &first, SNAPSHOT_MUTATION_PORTFOLIO_MIXED, NULL) &&
                  snapshot_mutation_coordinator_portfolio(
                  &second, SNAPSHOT_MUTATION_PORTFOLIO_MIXED, NULL),
              "equivalent portfolio orders stage");
        first_dump = dump_staged_plans(&first);
        second_dump = dump_staged_plans(&second);
        CHECK(strcmp(first_dump->str, second_dump->str) == 0,
              "equivalent global insertion orders publish identically");
        g_string_free(first_dump, TRUE);
        g_string_free(second_dump, TRUE);
        g_ptr_array_free(first.staged, TRUE);
        g_ptr_array_free(second.staged, TRUE);
    }
}

static void test_mutation_schedule_partition(void)
{
    SnapshotMutationBaseline baseline = {0};
    SnapshotMutationBaselineEntry entries[3] = {0};
    SnapshotMutationCoordinator existing = {0};
    SnapshotMutationCoordinator retained = {0};
    SnapshotMutationScheduleStats stats = {0};
    SnapshotMutationPlan *plans[3] = {NULL, NULL, NULL};
    SnapshotMutationPlan *copies[3] = {NULL, NULL, NULL};
    uint64_t existing_content[SNAPSHOT_MUTATION_SCHEDULE_DIGEST_LANES];
    uint64_t existing_cursors[SNAPSHOT_MUTATION_SCHEDULE_DIGEST_LANES];
    uint64_t ordered_content[SNAPSHOT_MUTATION_SCHEDULE_DIGEST_LANES];
    uint64_t ordered_cursors[SNAPSHOT_MUTATION_SCHEDULE_DIGEST_LANES];
    uint8_t narrow[8] = {0x72};
    bool valid = false;

    baseline.run_epoch = 5;
    baseline.entry_count = G_N_ELEMENTS(entries);
    baseline.entries = entries;
    for (uint32_t i = 0; i < G_N_ELEMENTS(entries); i++) {
        entries[i].token.run_epoch = baseline.run_epoch;
        entries[i].token.source_ordinal = i;
        entries[i].lane = SNAPSHOT_MUTATION_LANE_PRIMITIVE;
        entries[i].source_kind = SNAPSHOT_MUTATION_SOURCE_PRIMITIVE;
        entries[i].eligible = true;
        entries[i].typed_eligible = true;
        entries[i].size = 1;
        entries[i].addr = TEST_GUEST_BASE + 0xa100 + i * 0x10;
        entries[i].observed_read_valid = true;
        entries[i].access_id = 5 + i;
        entries[i].pc = 0x400300 + i;
        entries[i].observed_read_bytes[0] = (uint8_t)(0x30 + i);
        entries[i].planner_bytes[0] = (uint8_t)(0x30 + i);
        entries[i].expr_index = (int64_t)(8 + i);
        entries[i].query_index = (int64_t)(2 + i);
        entries[i].root_extension = SNAPSHOT_ROOT_ZEXT;
    }

    CHECK(snapshot_mutation_schedule_parse(NULL, &valid) ==
              SNAPSHOT_MUTATION_SCHEDULE_EXISTING && valid,
          "an unset schedule value selects the historical order");
    CHECK(snapshot_mutation_schedule_parse("existing", &valid) ==
              SNAPSHOT_MUTATION_SCHEDULE_EXISTING && valid,
          "the explicit existing policy parses");
    CHECK(snapshot_mutation_schedule_parse("retained-first", &valid) ==
              SNAPSHOT_MUTATION_SCHEDULE_RETAINED_FIRST && valid,
          "the retained-first policy parses");
    /* Unknown text fails closed onto the historical order instead of silently
     * selecting an experiment. */
    CHECK(snapshot_mutation_schedule_parse("Retained-First", &valid) ==
              SNAPSHOT_MUTATION_SCHEDULE_EXISTING && !valid,
          "an unrecognized schedule value fails closed and reports invalid");

    existing.baseline = &baseline;
    existing.families = g_ptr_array_new_with_free_func(
        snapshot_mutation_proposal_family_free);
    existing.staged = g_ptr_array_new_with_free_func(
        (GDestroyNotify)snapshot_mutation_free);
    retained = existing;
    retained.families = g_ptr_array_new_with_free_func(
        snapshot_mutation_proposal_family_free);
    retained.staged = g_ptr_array_new_with_free_func(
        (GDestroyNotify)snapshot_mutation_free);

    /* Every source is retained and every plan keeps the exact-width write, so
     * the seed semantics is the only thing separating the classes: a
     * snapshot-state seed is not witness-capable however well it matches. */
    for (uint32_t i = 0; i < G_N_ELEMENTS(plans); i++) {
        bool observed_seed = i == 2;

        plans[i] = snapshot_mutation_new_descriptor(
            entries[i].addr, 1, -1, -1, SNAPSHOT_MUTATION_BYTES,
            narrow, 0, NULL);
        copies[i] = snapshot_mutation_new_descriptor(
            entries[i].addr, 1, -1, -1, SNAPSHOT_MUTATION_BYTES,
            narrow, 0, NULL);
        CHECK(plans[i] != NULL && copies[i] != NULL,
              "schedule fixture allocates both plans");
        snapshot_mutation_plan_set_source(
            plans[i], &baseline, entries[i].token,
            observed_seed ? SNAPSHOT_MUTATION_SEED_OBSERVED_READ
                          : SNAPSHOT_MUTATION_SEED_SNAPSHOT_STATE, false, 0);
        snapshot_mutation_plan_set_source(
            copies[i], &baseline, entries[i].token,
            observed_seed ? SNAPSHOT_MUTATION_SEED_OBSERVED_READ
                          : SNAPSHOT_MUTATION_SEED_SNAPSHOT_STATE, false, 0);
        CHECK(plans[i]->source_retained && plans[i]->read_witness_applicable,
              "every fixture plan is retained and witness-applicable");
        CHECK(plan_witness_capable_hint(plans[i]) == observed_seed,
              "only the observed-read seed is witness-capable");
    }

    for (uint32_t i = 0; i < G_N_ELEMENTS(plans); i++) {
        g_ptr_array_add(existing.staged, plans[i]);
        g_ptr_array_add(retained.staged, copies[i]);
    }

    snapshot_mutation_coordinator_schedule(
        &existing, SNAPSHOT_MUTATION_SCHEDULE_EXISTING, &stats);
    CHECK(stats.staged == 3 && stats.witness_capable == 1 &&
              stats.moved == 0 && !stats.allocation_failure,
          "the existing policy reports both class sizes without reordering");
    CHECK(g_ptr_array_index(existing.staged, 0) == plans[0] &&
              g_ptr_array_index(existing.staged, 2) == plans[2],
          "the existing policy publishes the advisors' own order");
    memcpy(existing_content, stats.plan_content_digest,
           sizeof(existing_content));
    memcpy(existing_cursors, stats.cursor_fingerprint,
           sizeof(existing_cursors));

    /* A required partition is allocation-atomic: failure reports the cause
     * and leaves every staged position unchanged. */
    snapshot_mutation_test_set_alloc_fail_after(0);
    snapshot_mutation_coordinator_schedule(
        &retained, SNAPSHOT_MUTATION_SCHEDULE_RETAINED_FIRST, &stats);
    snapshot_mutation_test_set_alloc_fail_after(-1);
    CHECK(stats.allocation_failure && stats.moved == 0 &&
              g_ptr_array_index(retained.staged, 0) == copies[0] &&
              g_ptr_array_index(retained.staged, 2) == copies[2],
          "schedule allocation failure preserves the complete input order");

    snapshot_mutation_coordinator_schedule(
        &retained, SNAPSHOT_MUTATION_SCHEDULE_RETAINED_FIRST, &stats);
    /* [p0,p1,p2] becomes [p2,p0,p1]: the witness plan moves to the front and
     * every position changes identity, which is what `moved` counts. */
    CHECK(stats.witness_capable == 1 && stats.moved == 3 &&
              !stats.allocation_failure,
          "retained-first moves the witness plan ahead of the other two");
    CHECK(memcmp(existing_content, stats.plan_content_digest,
                 sizeof(existing_content)) == 0,
          "both policies digest the same pre-schedule plan contents");
    CHECK(memcmp(existing_cursors, stats.cursor_fingerprint,
                 sizeof(existing_cursors)) == 0,
          "both policies fingerprint the same pre-schedule cursors");
    CHECK(g_ptr_array_index(retained.staged, 0) == copies[2],
          "the witness-capable plan runs first");
    CHECK(g_ptr_array_index(retained.staged, 1) == copies[0] &&
              g_ptr_array_index(retained.staged, 2) == copies[1],
          "the remaining plans keep their relative order");

    GString *existing_set = dump_plan_multiset(&existing);
    GString *retained_set = dump_plan_multiset(&retained);
    CHECK(strcmp(existing_set->str, retained_set->str) == 0,
          "the policy permutes the same plan set without changing contents");
    g_string_free(existing_set, TRUE);
    g_string_free(retained_set, TRUE);

    /* Re-applying the policy to an array whose witness plan is already first
     * is idempotent and needs no temporary allocation.  Leave the allocator
     * armed to fail so an avoidable allocation would make this check fail. */
    snapshot_mutation_test_set_alloc_fail_after(0);
    snapshot_mutation_coordinator_schedule(
        &retained, SNAPSHOT_MUTATION_SCHEDULE_RETAINED_FIRST, &stats);
    snapshot_mutation_test_set_alloc_fail_after(-1);
    CHECK(stats.moved == 0 && stats.witness_capable == 1 &&
              !stats.allocation_failure &&
              g_ptr_array_index(retained.staged, 0) == copies[2],
          "re-applying the policy is allocation-free and idempotent");
    memcpy(ordered_content, stats.plan_content_digest,
           sizeof(ordered_content));
    memcpy(ordered_cursors, stats.cursor_fingerprint,
           sizeof(ordered_cursors));

    copies[0]->mods[0].expr_index = 313;
    copies[0]->mods[0].query_index = 271;
    snapshot_mutation_coordinator_schedule(
        &retained, SNAPSHOT_MUTATION_SCHEDULE_EXISTING, &stats);
    CHECK(memcmp(ordered_content, stats.plan_content_digest,
                 sizeof(ordered_content)) == 0,
          "symbolic pool cursors do not perturb plan-content identity");
    CHECK(memcmp(ordered_cursors, stats.cursor_fingerprint,
                 sizeof(ordered_cursors)) != 0,
          "symbolic pool cursors perturb the diagnostic fingerprint");
    copies[0]->mods[0].expr_index = -1;
    copies[0]->mods[0].query_index = -1;

    copies[2]->read_witness.access_id++;
    copies[2]->read_witness.pc++;
    snapshot_mutation_coordinator_schedule(
        &retained, SNAPSHOT_MUTATION_SCHEDULE_EXISTING, &stats);
    CHECK(memcmp(ordered_content, stats.plan_content_digest,
                 sizeof(ordered_content)) == 0,
          "witness event positions do not perturb plan-content identity");
    CHECK(memcmp(ordered_cursors, stats.cursor_fingerprint,
                 sizeof(ordered_cursors)) != 0,
          "witness event positions perturb the diagnostic fingerprint");
    copies[2]->read_witness.access_id--;
    copies[2]->read_witness.pc--;

    copies[0]->mods[0].value[0] ^= 1;
    snapshot_mutation_coordinator_schedule(
        &retained, SNAPSHOT_MUTATION_SCHEDULE_EXISTING, &stats);
    CHECK(memcmp(ordered_content, stats.plan_content_digest,
                 sizeof(ordered_content)) != 0,
          "the plan-content digest distinguishes sibling write values");
    CHECK(memcmp(ordered_cursors, stats.cursor_fingerprint,
                 sizeof(ordered_cursors)) == 0,
          "write values do not perturb the diagnostic cursor fingerprint");

    g_ptr_array_free(existing.families, TRUE);
    g_ptr_array_free(existing.staged, TRUE);
    g_ptr_array_free(retained.families, TRUE);
    g_ptr_array_free(retained.staged, TRUE);
}

static void test_symbolic_submit_allocation_is_distinct(void)
{
    SymbolicFixture fx;
    SnapshotMutationCoordinator coordinator;
    SnapshotMutationProposalSink sink;
    uintptr_t cell = TEST_GUEST_BASE + 0xeb80;
    uint32_t analysis_allocations = 6;  /* four fixed tables, keys, labels */

    reset_runtime();
    symbolic_canonical_fixture(&fx, cell);
    coordinator = fixture_coordinator(&fx);
    symbolic_configure(SNAPSHOT_SYMBOLIC_BOUNDARY);
    s_symbolic_config.deadline_ms = SNAPSHOT_SYMBOLIC_DEFAULT_DEADLINE_MS;
    s_symbolic_config.max_work = SNAPSHOT_SYMBOLIC_DEFAULT_MAX_WORK;
    s_symbolic_config.max_bytes = SNAPSHOT_SYMBOLIC_DEFAULT_MAX_BYTES;
    /* The analysis allocations succeed; the first submit-side allocation is
     * the one that fails. */
    s_symbolic_test_alloc_fail_after = analysis_allocations;
    CHECK(symbolic_run_fixture(&fx, &coordinator, &sink) == 0 &&
              coordinator.families->len == 0,
          "submit-stage allocation failure publishes no family");
    CHECK(s_symbolic_last_stats.analysis_complete,
          "submit-stage allocation failure happens after a complete analysis");
    CHECK(s_symbolic_last_stats.allocation_failures >= 1 &&
              s_symbolic_last_stats.submission_rejections == 0,
          "submit-stage allocation failure is not a sink rejection");
    CHECK(s_symbolic_last_stats.stop_reason ==
              SNAPSHOT_SYMBOLIC_STOP_ALLOCATION &&
              s_symbolic_last_stats.stop_stage ==
                  SNAPSHOT_SYMBOLIC_STAGE_SUBMIT,
          "submit allocation failure records its exact stop cause");
    s_symbolic_test_alloc_fail_after = -1;

    reset_runtime();
    symbolic_canonical_fixture(&fx, cell);
    CHECK(symbolic_run_fixture(&fx, &coordinator, &sink) == 1 &&
              coordinator.families->len == 1,
          "restored allocation admits the same family again");

    g_ptr_array_free(coordinator.families, TRUE);
    g_ptr_array_free(coordinator.staged, TRUE);
    symbolic_configure(SNAPSHOT_SYMBOLIC_OFF);
}

/* An allocation failure is an environment event, not an unsupported
 * expression: it must be attributed separately and must publish nothing. */
static void test_symbolic_allocation_failure_cleanup(void)
{
    SymbolicFixture fx;
    SnapshotMutationCoordinator coordinator;
    SnapshotMutationProposalSink sink;
    uintptr_t cell = TEST_GUEST_BASE + 0xeb00;

    /* Every advisor-owned allocation is forced to fail. */
    reset_runtime();
    symbolic_canonical_fixture(&fx, cell);
    coordinator = fixture_coordinator(&fx);
    symbolic_configure(SNAPSHOT_SYMBOLIC_BOUNDARY);
    s_symbolic_config.deadline_ms = SNAPSHOT_SYMBOLIC_DEFAULT_DEADLINE_MS;
    s_symbolic_config.max_work = SNAPSHOT_SYMBOLIC_DEFAULT_MAX_WORK;
    s_symbolic_config.max_bytes = SNAPSHOT_SYMBOLIC_DEFAULT_MAX_BYTES;
    s_symbolic_test_alloc_fail_after = 0;
    CHECK(symbolic_run_fixture(&fx, &coordinator, &sink) == 0 &&
              coordinator.families->len == 0,
          "allocation failure publishes no family");
    CHECK(s_symbolic_last_stats.stop_reason ==
              SNAPSHOT_SYMBOLIC_STOP_ALLOCATION &&
              s_symbolic_last_stats.allocation_failures >= 1,
          "allocation failure is attributed separately from abstention");
    CHECK(s_symbolic_last_stats.unsupported == 0,
          "allocation failure is not counted as unsupported input");
    s_symbolic_test_alloc_fail_after = -1;

    /* The same fixture with allocation restored still succeeds: cleanup left
     * no state behind that blocks a later analysis. */
    reset_runtime();
    symbolic_canonical_fixture(&fx, cell);
    CHECK(symbolic_run_fixture(&fx, &coordinator, &sink) == 1 &&
              coordinator.families->len == 1,
          "allocation failure leaves the advisor reusable");

    g_ptr_array_free(coordinator.families, TRUE);
    g_ptr_array_free(coordinator.staged, TRUE);
    symbolic_configure(SNAPSHOT_SYMBOLIC_OFF);
}

int main(int argc, char **argv)
{
    /* The at-cap matrix records thousands of accesses; diagnostics are
     * not assertions and would obscure the focused result. */
    g_setenv("BINRADAR_TRACE_FILE", "none", TRUE);
    g_setenv("BINRADAR_TRACER_LOG_FILE", "none", TRUE);
    /* Arm the record machinery: forkserver_installed is a non-static
     * global in snapshot.c. */
    forkserver_installed = true;
    snapshot_init();
    CHECK(shared_trace_data != NULL, "shared trace data allocated");
    /* Deterministic OSPREY collection: the record writers gate capture
     * on this flag. */
    osprey_collect_enabled = 1;
    /* Back the guest addresses used by the record-level groups so
     * g2h() dereferences and pointer-target validation resolve. */
    setup_guest_memory();

    if (argc == 2 && strcmp(argv[1], "--replay-cache") == 0) {
        test_logical_predicate_native();
        test_observation_predicate_native();
        test_replay_predicate_trap_admission();
        test_replay_cache_neutral_and_eligibility();
        goto cleanup;
    }

    if (argc == 2 && strcmp(argv[1], "--finding-stop") == 0) {
        test_raw_first_real_regions();
        test_request_metadata_real_regions();
        test_finding_stop_boundaries();
        test_first_action_finding_order();
        test_cached_request_evidence();
        test_cached_artifact_fault_oracle();
        test_cached_feedback_writer();
        test_replay_cache_neutral_and_eligibility();
        goto cleanup;
    }

    test_capture_matrix();

    test_record_width_replacement();
    test_read_token_identity();
    test_mutation_read_witness_identity();
    test_pointer_over_primitive();
    test_at_cap_sticky();
    test_generic_without_locator();
    test_parent_count_clamp();
    test_owned_generic_plan_parity();
    test_owned_generic_boundary_parity();
    test_owned_untyped_pointer_parity();
    test_owned_fresh_payloads();
    test_typed_pointer_plans_and_fallback();
    test_reference_plan_matrix();
    test_fresh_pointer_application();
    test_atomic_plan_enqueue_failures();
    test_nested_payload_failures();
    test_owned_plan_validation();
    test_mutation_coordinator_contract();
    test_manager_fifo_and_cleanup();
    test_child_multiwrite_atomicity();
    test_variant_multiwrite_child_observation();
    test_child_application_does_not_mutate_plan();
    test_capacity_exit_publication();
    test_binradar_frozen_guest_outcomes();
    test_first_action_finding_order();
    test_finding_stop_boundaries();
    test_binradar_window_keeps_snapshot_budget();
    test_request_collection_aggregation();
    test_forkserver_continuation_policy();
    test_replay_input_offset_restore();
    test_replay_failure_memo();
    test_replay_child_deadline();
    test_invalid_patch_result();
    test_raw_first_real_regions();
    test_request_metadata_real_regions();
    test_cached_request_evidence();
    test_cached_artifact_fault_oracle();
    test_patch_zero_feedback_retention();
    test_cached_feedback_writer();
    test_symbolic_feedback_matches_applied_plan();
    test_feedback_requires_representative_child();
    test_feedback_rejects_malformed_brch();
    test_capture_limits();
    test_logical_predicate_native();
    test_observation_predicate_native();
    test_replay_predicate_trap_admission();
    test_replay_cache_neutral_and_eligibility();
    test_symbolic_boundary_unsigned();
    test_symbolic_no_false_side();
    test_symbolic_transform_chain();
    test_symbolic_nested_extension();
    test_symbolic_reevaluates_lowered_source();
    test_symbolic_candidate_deduplication();
    test_symbolic_mask_no_preimage();
    test_symbolic_mask_preimage_found();
    test_symbolic_shadow_submits_nothing();
    test_symbolic_off_is_inert();
    test_symbolic_mirrored_constant();
    test_symbolic_unobserved_source_skipped();
    test_symbolic_work_budget_abstains();
    test_symbolic_byte_budget_abstains();
    test_symbolic_replaced_record_binds_alias();
    test_symbolic_mismatched_wrapper_not_bound();
    test_symbolic_budget_parser_is_strict();
    test_symbolic_profile_digest_is_budget_independent();
    test_symbolic_would_submit_matches_boundary();
    test_symbolic_allocation_failure_cleanup();
    test_symbolic_submit_allocation_is_distinct();
    test_mutation_mixed_portfolio();
    test_mutation_schedule_partition();
    test_symbolic_shadow_leaves_queue_unchanged();

cleanup:
    osprey_free_runtime_regions();
    teardown_guest_memory();
    /* Free queued and current plans through the production destructor. */
    if (mod_manager != NULL) {
        snapshot_modification_manager_reset(false);
    }
    /* The analyze copies (prim_data/ptr_data) live in the original/all
     * hash tables with NULL value destroy.  The 'original' and 'all'
     * tables share the SAME copies, so free through the 'all' tables
     * only. */
    {
        GHashTable *tabs[] = {g_read_access_tainted_primitives_all,
                              g_read_access_pointers_all};
        GHashTable **aliases[] = {
            &g_read_access_tainted_primitives_original,
            &g_read_access_pointers_original};
        for (size_t t = 0; t < sizeof(tabs) / sizeof(tabs[0]); t++) {
            if (tabs[t] == NULL) continue;
            GHashTableIter it;
            gpointer key, value;
            g_hash_table_iter_init(&it, tabs[t]);
            while (g_hash_table_iter_next(&it, &key, &value)) {
                g_free(value);
            }
            g_hash_table_destroy(tabs[t]);
            if (t == 0) g_read_access_tainted_primitives_all = NULL;
            if (t == 1) g_read_access_pointers_all = NULL;
            /* The alias table references freed copies; drop it without
             * touching values. */
            if (*aliases[t] != NULL) {
                g_hash_table_destroy(*aliases[t]);
                *aliases[t] = NULL;
            }
        }
    }
    /* Drop the OSPREY context (frees the catalogs, relations, graph,
     * model, and per-CPU origin shadows) and the snapshot state. */
    if (g_osprey_ctx != NULL) {
        osprey_free(g_osprey_ctx);
        g_osprey_ctx = NULL;
    }
    if (g_snapshot.pages != NULL) {
        g_hash_table_destroy(g_snapshot.pages);
        g_snapshot.pages = NULL;
    }
    if (failures > 0) {
        fprintf(stderr, "stage7-mutation: %u/%u checks failed\n",
                failures, checks);
        return 1;
    }
    printf("stage7-mutation: %u checks passed\n", checks);
    return 0;
}