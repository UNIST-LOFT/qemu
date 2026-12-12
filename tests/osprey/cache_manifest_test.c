/* Host-only reader for the Python cross-language manifest tests. Include the
 * cache translation unit to exercise its private cleanup path on success too. */
#include "../../linux-user/binradar-cache.c"

void log_msg(const char *fmt, ...)
{
    va_list ap;
    va_start(ap, fmt);
    vfprintf(stderr, fmt, ap);
    va_end(ap);
}

int main(int argc, char **argv)
{
    BinradarManager manager = {0};
    uint32_t active_id = 0;
    if (argc < 2 || argc > 3) {
        fprintf(stderr, "usage: %s MANIFEST [ACTIVE_ID]\n", argv[0]);
        return 2;
    }
    if (argc == 3) {
        const char *cursor = argv[2];
        if (!binradar_parse_decimal_u32(&cursor, &active_id) || *cursor) return 2;
        manager.patch_list = &active_id;
        manager.patch_cnt = 1;
    }
    gint64 start = g_get_monotonic_time();
    if (!binradar_cache_load_manifest(&manager, argv[1])) return 1;
    printf("[manifest] [load-us %" G_GINT64_FORMAT "]\n", g_get_monotonic_time() - start);
    if (manager.patch_cnt) {
        const BinradarCachePredicate *row = &manager.cache_predicates[active_id];
        printf("[predicate] [id %u] [descriptor %s] [stack-bytes %u]\n",
               active_id, row->descriptor, row->stack_bytes);
    }
    binradar_manifest_free(manager.cache_predicates, manager.cache_predicate_count);
    return 0;
}
