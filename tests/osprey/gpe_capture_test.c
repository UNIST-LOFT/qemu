/* Host-only BRGC/BRGM and selector regression. Never executes guest memory. */
#include "qemu/osdep.h"
#include "../../linux-user/binradar-gpe.h"

static unsigned record_decodes;
static bool counted_record_decode(const BrGpePlan *plan, const uint8_t *bytes,
    size_t length, uint32_t selected, uint32_t iteration, BrGpeRecord *record)
{
    record_decodes++;
    return brgpe_record_decode(plan, bytes, length, selected, iteration, record);
}
#define brgpe_record_decode counted_record_decode
#include "../../linux-user/binradar-cache.c"
#undef brgpe_record_decode
#include "../../linux-user/binradar-forkserver.h"

void log_msg(const char *fmt, ...)
{
    va_list ap;
    va_start(ap, fmt);
    vfprintf(stderr, fmt, ap);
    va_end(ap);
}

static bool handshake(bool gpe, bool resident, uint32_t peer)
{
    int control[2], status[2];
    if (pipe(control) || pipe(status)) return false;
    uint32_t word = gpe
        ? (resident ? BINRADAR_FORKSERVER_PROTOCOL_GPE_REPLAY : BINRADAR_FORKSERVER_PROTOCOL_GPE)
        : (resident ? BINRADAR_FORKSERVER_PROTOCOL_REPLAY : BINRADAR_FORKSERVER_PROTOCOL_V6);
    uint32_t reply = peer ^ UINT32_MAX;
    BinradarForkserverDriver driver = {.control_fd = control[0], .status_fd = status[1],
                                       .gpe_mode = gpe, .replay_mode = resident};
    bool ok = write(control[1], &reply, 4) == 4;
    bool admitted = binradar_forkserver_handshake(&driver);
    uint32_t actual;
    ok = ok && read(status[0], &actual, 4) == 4 && actual == word && admitted == (peer == word);
    if (admitted) ok = ok && read(status[0], &actual, 4) == 4 && actual == word;
    close(control[0]); close(control[1]); close(status[0]); close(status[1]);
    return ok;
}

static bool descriptor_frame(uint32_t length, bool truncated)
{
    FILE *stream = tmpfile();
    if (!stream) return false;
    int control = fileno(stream);
    BinradarForkserverDriver driver = {.control_fd = control, .gpe_mode = true};
    uint8_t bytes[BRGPE_LIMIT], decoded[BRGPE_LIMIT];
    for (unsigned i = 0; i < sizeof(bytes); i++) bytes[i] = i;
    uint32_t header[] = {7, length};
    bool ok = write(control, header, sizeof(header)) == sizeof(header);
    uint32_t payload = truncated && length ? length - 1 : length;
    if (length <= sizeof(bytes)) ok = ok && write(control, bytes, payload) == payload;
    ok = ok && lseek(control, 0, SEEK_SET) == 0;
    uint32_t mutation;
    char *text = NULL;
    bool admitted = binradar_forkserver_replay_case_request(&driver, &mutation, &text);
    if (length > BRGPE_LIMIT || truncated) {
        ok = ok && !admitted;
    } else {
        size_t actual;
        ok = ok && admitted && mutation == 7 &&
            brgpe_unhex(text, decoded, sizeof(decoded), &actual) && actual == length &&
            memcmp(bytes, decoded, length) == 0;
    }
    g_free(text);
    fclose(stream);
    return ok;
}

static bool selector_boundaries(void)
{
    static const uint8_t bytes[] = {'G', 'P', 'E', 1, 0};
    BinradarCachePredicate predicates[2] = {{0}};
    BinradarManager manager = {.cache_enabled = true, .cache_family = BRCACHE_FAMILY_GPE,
        .cache_predicates = predicates, .cache_predicate_count = 1,
        .selector_size = offsetof(BinradarPatchSelector, descriptor) + sizeof(bytes)};
    manager.selector = g_malloc0(manager.selector_size);
    manager.selector->descriptor_capacity = sizeof(bytes);
    predicates[1].gpe_descriptor = g_bytes_new_static(bytes, sizeof(bytes));
    bool ok = !binradar_cache_publish_selector(&manager, 1, 0) &&
        binradar_cache_publish_selector(&manager, 1, UINT32_MAX) &&
        manager.selector->iteration == UINT32_MAX && manager.selector->patch_id == 1 &&
        manager.selector->descriptor_length == sizeof(bytes) &&
        !memcmp(manager.selector->descriptor, bytes, sizeof(bytes));
    manager.selector->descriptor_capacity--;
    ok = ok && !binradar_cache_publish_selector(&manager, 1, 1);
    g_bytes_unref(predicates[1].gpe_descriptor);
    g_free(manager.selector);
    return ok;
}

/* A validation or CASE must not overwrite generation's neutral manifest,
 * in-progress result storage, selector iteration, or immutable oracle. */
static bool replay_scope_boundaries(void)
{
    BinradarCachePredicate generation[1] = {{0}};
    BinradarManager manager = {.replay_mode = true, .cache_enabled = true,
        .cache_family = BRCACHE_FAMILY_GENERIC, .cache_predicates = generation,
        .patch_max_id = 1, .gpe_capture_iteration = 9,
        .poc_fault_valid = true, .poc_fault_addr = 0x1234, .poc_fault_signal = 4,
        .selector_size = offsetof(BinradarPatchSelector, descriptor) + 16};
    manager.selector = g_malloc0(manager.selector_size);
    manager.selector->descriptor_capacity = 16;
    manager.cur_patch_id = &manager.selector->patch_id;
    manager.cur_iter = &manager.selector->iteration;
    manager.cache_bytes = g_byte_array_new();
    manager.current = binradar_cache_new_iteration(&manager);
    BinradarResult *current = manager.current;
    current->patch_results[0].br_taken = g_array_new(FALSE, FALSE, sizeof(int));
    int branch = 0;
    g_array_append_val(current->patch_results[0].br_taken, branch);
    bool ok = binradar_cache_publish_selector(&manager, 0, 9);
    for (unsigned request = 0; request < 3; request++) {
        BinradarReplayScope scope;
        binradar_replay_enter(&manager, &scope);
        ok = ok && manager.current != current && manager.cache_predicates != generation &&
            manager.cache_predicate_count == 2;
        if (request == 1) {
            ok = ok && !binradar_replay_descriptor(&manager, "invalid");
        } else {
            ok = ok && binradar_replay_descriptor(&manager, "p1") &&
                binradar_cache_publish_selector(&manager, 1, 2);
            manager.gpe_capture_iteration = 2;
            manager.current->patch_results[1].br_taken =
                g_array_new(FALSE, FALSE, sizeof(int));
            g_array_append_val(manager.current->patch_results[1].br_taken, branch);
        }
        binradar_replay_leave(&manager, &scope, request != 1);
        ok = ok && manager.current == current && manager.cache_predicates == generation &&
            manager.cache_predicate_count == 0 && manager.gpe_capture_iteration == 9 &&
            current->patch_results[0].br_taken->len == 1 &&
            manager.selector->patch_id == 0 && manager.selector->iteration == 9 &&
            manager.selector->descriptor_length == 2 &&
            !strcmp(manager.selector->descriptor, "p0") && manager.poc_fault_valid &&
            manager.poc_fault_addr == 0x1234 && manager.poc_fault_signal == 4;
    }
    binradar_replay_release(&manager);
    binradar_cache_clear_iteration(&manager);
    g_free(current->patch_results);
    g_free(current);
    g_byte_array_unref(manager.cache_bytes);
    g_free(manager.selector);
    return ok;
}

int main(int argc, char **argv)
{
    if (argc == 1) {
        const uint32_t peers[] = {BINRADAR_FORKSERVER_PROTOCOL_V6,
            BINRADAR_FORKSERVER_PROTOCOL_REPLAY, BINRADAR_FORKSERVER_PROTOCOL_GPE,
            BINRADAR_FORKSERVER_PROTOCOL_GPE_REPLAY,
            0x41464c0bu, 0x41464c0du, 0x41464c0eu};
        for (unsigned gpe = 0; gpe < 2; gpe++)
            for (unsigned resident = 0; resident < 2; resident++)
                for (unsigned i = 0; i < G_N_ELEMENTS(peers); i++)
                    if (!handshake(gpe, resident, peers[i])) return 1;
        return selector_boundaries() && replay_scope_boundaries() &&
            descriptor_frame(0, false) &&
            descriptor_frame(BRGPE_LIMIT, false) &&
            descriptor_frame(BRGPE_LIMIT + 1, false) &&
            descriptor_frame(BRGPE_LIMIT, true) ? 0 : 1;
    }
    if (argc != 7 && argc != 8) return 2;
    BinradarManager manager = {.replay_mode = true, .cache_enabled = true};
    uint32_t selected = strtoul(argv[4], NULL, 10);
    uint32_t iteration = strtoul(argv[5], NULL, 10);
    if (selected > 1 || !binradar_cache_load_manifest(&manager, argv[1])) return 1;
    manager.patch_max_id = 1;
    manager.cache_bytes = g_byte_array_new();
    manager.current = binradar_cache_new_iteration(&manager);
    manager.selector = g_malloc0(manager.selector_size);
    manager.selector->descriptor_capacity = manager.selector_size - 16;
    manager.cur_patch_id = &manager.selector->patch_id;
    manager.cur_iter = &manager.selector->iteration;
    if (!binradar_replay_descriptor(&manager, argv[3]) ||
        !binradar_cache_publish_selector(&manager, selected, iteration ? iteration : 1) ||
        !binradar_replay_load_capture(&manager, argv[2], 0)) return 1;
    /* Standalone non-SHM guest captures legitimately carry iteration zero;
     * publication itself always uses a nonzero iteration. */
    manager.gpe_capture_iteration = iteration;
    if (getenv("GPE_TEST_MISSING_CAPTURE")) g_byte_array_set_size(manager.cache_bytes, 0);
    /* The published selector must contain raw bytes, including embedded NUL. */
    uint8_t raw[BRGPE_LIMIT]; size_t raw_length;
    const char *executed = selected ? argv[3] : "4750450100";
    if (!brgpe_unhex(executed, raw, sizeof(raw), &raw_length) ||
        manager.selector->descriptor_length != raw_length ||
        memcmp(manager.selector->descriptor, raw, raw_length)) return 1;
    GArray *observed = g_array_new(FALSE, FALSE, sizeof(int));
    for (const char *p = argv[6]; *p && *p != '-'; p++) {
        if (*p < '0' || *p > '2') return 2;
        int branch = *p - '0';
        g_array_append_val(observed, branch);
    }
    if (getenv("GPE_TEST_EXECUTED_PREFIX") && !getenv("GPE_TEST_BRANCH_CHANNEL")) {
        manager.current->patch_results[selected].br_taken = observed;
        bool fired;
        bool trap = binradar_gpe_executed_trap(&manager, selected, &fired);
        puts(trap ? "trap" : fired ? "fired" : "gap");
        return trap || fired ? 0 : 1;
    }
    const char *channel = getenv("GPE_TEST_BRANCH_CHANNEL");
    if (channel) {
        manager.patch_result_parser = sbsv_parser_new(SBSV_PARSER_DEFAULT);
        sbsv_parser_add_schema(manager.patch_result_parser, "[patch] [id: int] [br: int] [v: int]");
        uint8_t text[4096]; size_t text_length;
        if (!brgpe_unhex(channel, text, sizeof(text), &text_length)) return 2;
        binradar_manager_handle_patch_bytes(&manager, (const char *)text, text_length, false);
        GArray *parsed = manager.current->patch_results[selected].br_taken;
        if (getenv("GPE_TEST_EXECUTED_PREFIX")) {
            bool fired;
            bool trap = binradar_gpe_executed_trap(&manager, selected, &fired);
            puts(trap ? "trap" : fired ? "fired" : "gap");
            return trap || fired ? 0 : 1;
        }
        GArray *vector = NULL;
        BinradarCaptureStatus status = binradar_cache_selected_vector(
            &manager, selected, parsed, &vector);
        if (status != BRCACHE_CAPTURE_OK) return 1;
        bool equal = binradar_cache_vectors_equal(vector, observed);
        g_array_free(vector, TRUE);
        return equal ? 0 : 1;
    }
    GArray *actual = NULL;
    if (binradar_cache_selected_vector(&manager, selected, observed, &actual) != BRCACHE_CAPTURE_OK)
        return 1;
    for (guint i = 0; i < actual->len; i++) printf("%d", g_array_index(actual, int, i));
    putchar('\n');
    if (argc == 8) {
        /* Register the admitted actual neutral path, then compare the request
         * through the same retained-file fallback used by the resident parent. */
        if (selected != 0) return 2;
        const char *comparison = getenv("GPE_TEST_COMPARE_CAPTURE");
        if (comparison) {
            /* Replace retained bytes after initial vector admission to exercise
             * late corruption without measuring initial admission decodes. */
            if (!binradar_replay_descriptor(&manager, argv[7]) ||
                !binradar_replay_load_capture(&manager, comparison, 0)) return 1;
            BinradarReplayRecord representative = {.selected = 0, .descriptor = "4750450100"};
            record_decodes = 0;
            int match = binradar_replay_matches(&manager, &representative, true);
            printf("match=%d decodes=%u\n", match, record_decodes);
        } else {
            manager.poc_fault_valid = true;
            if (!binradar_replay_register_capture(&manager, iteration, argv[2],
                    BINRADAR_REPLAY_OUTCOME_NORMAL, false, true) ||
                !binradar_replay_descriptor(&manager, argv[7])) return 1;
            BinradarReplayResult result;
            if (binradar_replay_lookup(&manager, iteration, &result)) {
                if (result.reason == BINRADAR_REPLAY_REASON_PREDICATE_TRAP) {
                    puts("trap");
                } else {
                    if (result.selected != 0 || strcmp(result.descriptor, "4750450100")) return 1;
                    puts("cache");
                    g_free(result.capture);
                    if (!binradar_replay_lookup(&manager, iteration, &result) ||
                        result.selected != 0 || strcmp(result.descriptor, "4750450100")) return 1;
                    puts(result.reuse);
                    g_free(result.capture);
                }
            } else {
                puts("execute");
            }
        }
    }
    g_array_free(actual, TRUE); g_array_free(observed, TRUE);
    binradar_replay_release(&manager);
    binradar_manifest_free(manager.cache_predicates, manager.cache_predicate_count);
    binradar_cache_clear_iteration(&manager);
    g_free(manager.current->patch_results); g_free(manager.current);
    g_free(manager.selector); g_byte_array_unref(manager.cache_bytes);
    return ferror(stdout) ? 1 : 0;
}
