/* Guest libqasan ABI without the unrelated AFL execution machinery.
 * Sparse pages use the same 1:8 shadow values and poison/unpoison rounding
 * as the concrete engine. No queried application byte is dereferenced.
 */
#include "qemu/osdep.h"
#include "qemu.h"
#include "exec/helper-proto.h"
#include "gpe-qasan.h"
#include "provenance.h"
#include "snapshot.h"

#define SHADOW_PAGE 4096
#define APPLICATION_LIMIT (UINT64_C(1) << 47)

typedef struct QasanAllocation {
    uint64_t start, end;
    target_ulong alloc_pc, free_pc;
    bool freed;
} QasanAllocation;

static GHashTable *shadow_pages;
static GTree *allocations;
static __thread int disabled;
static bool runtime_ready;

bool gpe_qasan_runtime_ready(void)
{
    return runtime_ready;
}

bool gpe_qasan_enabled(void)
{
    static int enabled = -1;
    if (enabled < 0) {
        const char *v = getenv("BINRADAR_GPE_QASAN");
        enabled = v && !strcmp(v, "1");
    }
    return enabled;
}

static bool supported(uint64_t addr, uint64_t n)
{
    return addr < APPLICATION_LIMIT && n <= APPLICATION_LIMIT - addr;
}

static uint8_t *shadow_page(uint64_t index, bool create)
{
    gpointer key = (gpointer)(uintptr_t)(index / SHADOW_PAGE + 1);
    uint8_t *page = shadow_pages ? g_hash_table_lookup(shadow_pages, key) : NULL;
    if (!page && create) {
        if (!shadow_pages) shadow_pages = g_hash_table_new(g_direct_hash, g_direct_equal);
        page = g_malloc0(SHADOW_PAGE);
        g_hash_table_insert(shadow_pages, key, page);
    }
    return page;
}

static void shadow_fill(uint64_t start, uint64_t end, uint8_t value)
{
    while (start < end) {
        size_t offset = start % SHADOW_PAGE;
        size_t count = MIN(end - start, SHADOW_PAGE - offset);
        uint8_t *page = shadow_page(start, value != 0);
        if (page) memset(page + offset, value, count);
        start += count;
    }
}

/* Like the bound runtime's engine: an unaligned poison starts with a
 * prefix-count byte, poisons complete trailing granules and leaves its
 * incomplete final granule alone. Unpoison clears each visited granule. */
static void poison(uint64_t addr, uint64_t n, uint8_t value)
{
    uint64_t end = addr + n;
    if (addr & 7) {
        uint64_t next = (addr | 7) + 1;
        if (end < next) return;
        shadow_fill(addr >> 3, (addr >> 3) + 1, addr & 7);
        addr = next;
    }
    shadow_fill(addr >> 3, end >> 3, value);
}

/* Returns first poisoned byte (not merely the granule's beginning). */
static bool first_poison(uint64_t addr, uint64_t n, uint64_t *bad,
                          uint8_t *kind, bool freed_only)
{
    uint64_t end = addr + n;
    while (addr < end) {
        uint64_t index = addr >> 3;
        size_t offset = index % SHADOW_PAGE;
        size_t count = MIN(((end - 1) >> 3) - index + 1,
                           SHADOW_PAGE - offset);
        uint64_t page_end = MIN(end, (index + count) << 3);
        uint8_t *page = shadow_page(index, false);
        if (!page) {
            addr = page_end;
            continue;
        }
        if (freed_only) {
            const uint8_t *found = memchr(page + offset, 0xfd, count);
            if (found) {
                *bad = MAX(addr, (index + (found - (page + offset))) << 3);
                *kind = 0xfd;
                return true;
            }
            addr = page_end;
            continue;
        }
        while (addr < page_end) {
            uint8_t value = page[offset++];
            uint64_t next = MIN(page_end, (addr | 7) + 1);
            if (value) {
                uint64_t first = value < 8 ?
                    MAX(addr, (addr & ~UINT64_C(7)) + value) : addr;
                if (first < next) {
                    *bad = first;
                    *kind = value;
                    return true;
                }
            }
            addr = next;
        }
    }
    return false;
}

target_long gpe_qasan_query(target_ulong operation, uint64_t addr, uint64_t n)
{
    if (operation == 1) return 1;
    if (operation == 2 && gpe_qasan_enabled()) return 1; /* CAN_REGISTER */
    if (operation != 0) return 3;
    if (!n) return 0;
    if (n - 1 > UINT64_MAX - addr) return 2;
    if (!runtime_ready || !supported(addr, n)) return 3;
    uint64_t bad;
    uint8_t kind;
    return first_poison(addr, n, &bad, &kind, true) ? 1 : 0;
}

static gint allocation_order(gconstpointer a, gconstpointer b, gpointer unused)
{
    const QasanAllocation *x = a, *y = b;
    return (x->start > y->start) - (x->start < y->start);
}

static gint allocation_search(gconstpointer node, gconstpointer query)
{
    const QasanAllocation *a = node, *q = query;
    if (q->end < a->start) return -1;
    if (q->start > a->end) return 1;
    return 0;
}

static QasanAllocation *allocation_at(uint64_t addr)
{
    QasanAllocation query = {.start = addr, .end = addr};
    return allocations ? g_tree_search(allocations, allocation_search, &query) : NULL;
}

static void stop_or_refuse(target_ulong pc)
{
    snapshot_finding_stop_boundary();
    /* A prefix/unclassified event cannot become an artifact reference, but
     * a failed explicit sanitizer request must not resume the rejected
     * access (or let an invalid free corrupt allocator state). */
    log_msg("[qasan] [unavailable] [reason unadmitted-shadow-finding] [pc %lx]\n", pc);
    exit(1);
}

void gpe_qasan_check(CPUArchState *env, target_ulong addr, target_ulong n,
                     target_ulong pc, bool automatic)
{
    if (!gpe_qasan_enabled() || !n || !supported(addr, n) ||
        (automatic && (disabled || !provenance_memcheck_pc_eligible(pc)))) return;
    uint64_t bad;
    uint8_t kind;
    if (!first_poison(addr, n, &bad, &kind, false)) return;
    QasanAllocation *allocation = allocation_at(bad);
    provenance_record_shadow_finding(env, pc, addr, n,
        allocation ? allocation->start : bad,
        allocation ? allocation->end - allocation->start : 0,
        allocation ? allocation->alloc_pc : 0, kind == 0xfd);
    /* Unlike post-success provenance checks, this is a complete pre-access
     * boundary. Never execute the rejected guest access. */
    stop_or_refuse(pc);
}

target_long gpe_qasan_action(CPUArchState *env, target_ulong action,
                             target_ulong a, target_ulong n, target_ulong value,
                             target_ulong pc)
{
    if (!gpe_qasan_enabled()) return -TARGET_ENOSYS;
    uint64_t bad;
    uint8_t kind;
    switch (action) {
    case 0: case 1:
        if (n && !supported(a, n)) return -TARGET_EFAULT;
        gpe_qasan_check(env, a, n, pc, false);
        return 0;
    case 2: case 3: case 4: case 5:
        if (!n) return 0;
        if (!supported(a, n)) return -TARGET_EFAULT;
        if (action == 5) return first_poison(a, n, &bad, &kind, false);
        if (action == 4) shadow_fill(a >> 3, (a >> 3) + (n + 7) / 8, 0);
        else poison(a, n, action == 3 ? 0xf7 : value);
        return 0;
    case 6: {
        if (n < a || !supported(a, n - a)) return -TARGET_EINVAL;
        if (!allocations) allocations = g_tree_new_full(allocation_order, NULL, g_free, NULL);
        QasanAllocation query = {.start = a, .end = n};
        QasanAllocation *old;
        while ((old = g_tree_search(allocations, allocation_search, &query))) {
            g_tree_remove(allocations, old);
        }
        QasanAllocation *allocation = g_new0(QasanAllocation, 1);
        *allocation = (QasanAllocation){.start = a, .end = n, .alloc_pc = pc};
        g_tree_insert(allocations, allocation, allocation);
        return 0;
    }
    case 7: {
        QasanAllocation *allocation = allocation_at(a);
        if (!allocation || allocation->start != a || allocation->freed) {
            provenance_record_shadow_finding(env, pc, a, 1, a, 0, 0, false);
            stop_or_refuse(pc);
            return -TARGET_EINVAL;
        }
        allocation->freed = true;
        allocation->free_pc = pc;
        return 0;
    }
    case 8: disabled = 0; return 0;
    case 9: disabled = 1; return 0;
    case 10: {
        int old = disabled;
        disabled = a;
        return old;
    }
    case 11: /* RUNTIME_READY, after libqasan startup */
        if (a != 1) return -TARGET_EINVAL;
        if ((getenv("BINRADAR_GPE_ENABLE") || getenv("BINRADAR_GPE_QASAN_LIBRARY_SHA256")) &&
            !provenance_qasan_runtime_pc(pc)) return -TARGET_EINVAL;
        runtime_ready = true;
        return 0;
    default: return -TARGET_EINVAL;
    }
}

target_ulong HELPER(gpe_qasan_action)(CPUArchState *env, target_ulong action,
                                      target_ulong a, target_ulong n,
                                      target_ulong value, target_ulong pc)
{
    return gpe_qasan_action(env, action, a, n, value, pc);
}

void HELPER(gpe_qasan_check)(CPUArchState *env, target_ulong addr,
                            target_ulong n, target_ulong pc)
{
    gpe_qasan_check(env, addr, n, pc, true);
}
