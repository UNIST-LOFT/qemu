/* Host-only BRCH codec parity; never executes a guest. */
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
    if (argc != 8) return 2;
    BinradarManager manager = {0};
    manager.cache_bytes = g_byte_array_new();
    manager.cache_predicate_count = 2;
    manager.cache_predicates = g_new0(BinradarCachePredicate, 3);
    manager.cache_family = atoi(argv[3]) ? BRCACHE_FAMILY_CWE805 : BRCACHE_FAMILY_GENERIC;
    manager.cache_stack_size = strtoul(argv[4], NULL, 10);
    manager.observation_count = strtoul(argv[5], NULL, 10);
    manager.observation_crc32 = strtoul(argv[6], NULL, 10);
    if (!binradar_replay_load_capture(&manager, argv[1], 0) ||
        !binradar_replay_check_neutral_capture(&manager)) return 1;
    GArray *vector = NULL;
    bool neutral = strcmp(argv[7], "p0") == 0;
    if ((!neutral && !binradar_replay_parse(&manager, 1, argv[7])) ||
        !binradar_cache_vector(&manager, 0, neutral ? 0 : 1, &vector) ||
        vector->len == 0) return 1;
    for (guint i = 0; i < vector->len; i++) {
        if (g_array_index(vector, int, i) == 2) {
            g_array_free(vector, TRUE);
            return 1;
        }
    }
    for (guint i = 0; i < vector->len; i++)
        fprintf(stderr, "%d", g_array_index(vector, int, i));
    fputc('\n', stderr);
    g_array_free(vector, TRUE);
    GByteArray *stored = binradar_capture_encode(manager.cache_bytes);
    char *path = g_strconcat(argv[2], stored == manager.cache_bytes ? ".brch" : ".brch.zlib", NULL);
    if (!g_file_set_contents(path, (const char *)stored->data, stored->len, NULL)) return 1;
    g_byte_array_unref(stored);
    guint length = manager.cache_bytes->len;
    char *digest = binradar_replay_digest(&manager);
    if (!binradar_replay_load_capture(&manager, path, length) ||
        !binradar_replay_check_neutral_capture(&manager)) return 1;
    char *reloaded = binradar_replay_digest(&manager);
    if (strcmp(digest, reloaded)) return 1;
    /* Emit dense v3 to compare every logical slot/register/observation in Python. */
    for (size_t offset = 0; offset < manager.cache_bytes->len;) {
        BinradarDecodedSnapshot record;
        if (binradar_snapshot_decode(&manager, offset, 0, &record) != BRCACHE_CAPTURE_OK)
            return 1;
        record.header.version = 3;
        fwrite(&record.header, 1, sizeof(record.header), stdout);
        if (manager.cache_family == BRCACHE_FAMILY_CWE805)
            fwrite(record.clamps, 1, sizeof(record.clamps), stdout);
        fwrite(record.regs, 1, sizeof(record.regs), stdout);
        fwrite(record.stack, 1, manager.cache_stack_size, stdout);
        fwrite(record.status, 1, ((manager.observation_count + 7u) & ~7u) +
               manager.observation_count * sizeof(uint64_t), stdout);
        offset += record.size;
    }
    g_free(path);
    g_free(digest);
    g_free(reloaded);
    binradar_manifest_free(manager.cache_predicates, manager.cache_predicate_count);
    g_byte_array_unref(manager.cache_bytes);
    return ferror(stdout) ? 1 : 0;
}
