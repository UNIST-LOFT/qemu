#include "binradar-cache.h"
#include "snapshot-observation.h"

#include <fcntl.h>
#include <inttypes.h>
#include <sys/stat.h>
#include <unistd.h>
#include <zlib.h>

/* BRGC guest budgets count records, not the binding or incomplete marker.
 * Keep the legacy BRCH ceiling unchanged. This is not a host cache budget. */
static size_t binradar_capture_limit(const BinradarManager *manager)
{
    return BRCACHE_MAX_CAPTURE_BYTES +
        (manager->cache_family == BRCACHE_FAMILY_GPE ? 256u + 4u : 0u);
}

/* Storage only: branch parsing and SHA-256 always use raw BRCH bytes. */
static GByteArray *binradar_capture_encode(GByteArray *raw)
{
    if (raw->len >= 4096 && raw->len <= BRCACHE_MAX_CAPTURE_BYTES) {
        uLongf size = compressBound(raw->len);
        GByteArray *encoded = g_byte_array_sized_new(size);
        g_byte_array_set_size(encoded, size);
        int result = compress2(encoded->data, &size, raw->data, raw->len,
                               Z_BEST_SPEED);
        if (result == Z_OK && size < raw->len) {
            g_byte_array_set_size(encoded, size);
            return encoded;
        }
        g_byte_array_unref(encoded);
    }
    return g_byte_array_ref(raw);
}

static int binradar_cache_write_exact(int fd, const void *buf, size_t len)
{
    const uint8_t *p = buf;
    size_t total = 0;
    while (total < len) {
        ssize_t n = write(fd, p + total, len - total);
        if (n < 0 && errno == EINTR) continue;
        if (n <= 0) return -1;
        total += (size_t)n;
    }
    return 0;
}

BinradarResult *binradar_cache_new_iteration(BinradarManager *manager) {
    if (manager == NULL) return NULL;
    BinradarResult *result = g_new0(BinradarResult, 1);
    result->iter = 0;
    result->patch_results = g_new0(PatchedResult, manager->patch_max_id + 1);
    return result;
}


int binradar_cache_patch_id(BinradarManager *manager, int new_patch_id) {
    if (manager == NULL) return -1;
    if (manager->current == NULL) return -1;
    if (new_patch_id >= 0) {
        *manager->cur_patch_id = new_patch_id;
    }
    return *manager->cur_patch_id;
}

int binradar_cache_iteration(BinradarManager *manager, int new_iter) {
    if (manager == NULL) return -1;
    if (manager->current == NULL) return -1;
    if (new_iter >= 0) {
        *manager->cur_iter = new_iter;
    }
    return *manager->cur_iter;
}

// Actual patch id for iteration index (0 = original program, then candidates)
int binradar_cache_patch_id_at(const BinradarManager *manager, uint32_t index) {
    if (manager == NULL) return 0;
    if (index == 0) return 0;
    if (index > manager->patch_cnt) return 0;
    if (manager->patch_list == NULL) return (int)index;
    return (int)manager->patch_list[index - 1];
}


uint16_t br_evidence_read_u16(const uint8_t *p)
{
    return (uint16_t)p[0] | ((uint16_t)p[1] << 8);
}

uint32_t br_evidence_read_u32(const uint8_t *p)
{
    return (uint32_t)p[0] | ((uint32_t)p[1] << 8) |
           ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}

static SnapshotFaultIdentity binradar_result_identity(const PatchedResult *result)
{
    return (SnapshotFaultIdentity){result->fault_reference_valid,
        result->fault_reference_source, result->fault_loc, &result->fault_site,
        result->fault_signal, &result->fault_callee_site};
}

static SnapshotFaultIdentity binradar_poc_identity(const BinradarManager *manager)
{
    return (SnapshotFaultIdentity){manager->poc_fault_valid,
        manager->poc_fault_source, manager->poc_fault_addr, &manager->poc_fault_site,
        manager->poc_fault_signal, &manager->poc_fault_callee_site};
}

bool binradar_matches_poc(const BinradarManager *manager,
                          const SnapshotExitInfo *info)
{
    SnapshotFaultIdentity observed = {info->fault_reference_valid,
        info->fault_reference_source, info->fault_addr, &info->fault_site,
        info->fault_signal, &info->fault_callee_site};
    return snapshot_fault_reference_equal(observed, binradar_poc_identity(manager));
}

static void br_evidence_append_u16(GByteArray *out, uint16_t value)
{
    uint8_t bytes[2] = {(uint8_t)value, (uint8_t)(value >> 8)};
    g_byte_array_append(out, bytes, sizeof(bytes));
}

static void br_evidence_append_u32(GByteArray *out, uint32_t value)
{
    uint8_t bytes[4] = {
        (uint8_t)value, (uint8_t)(value >> 8),
        (uint8_t)(value >> 16), (uint8_t)(value >> 24),
    };
    g_byte_array_append(out, bytes, sizeof(bytes));
}

static void br_evidence_append_u64(GByteArray *out, uint64_t value)
{
    uint8_t bytes[8];
    for (unsigned i = 0; i < sizeof(bytes); i++) {
        bytes[i] = (uint8_t)(value >> (i * 8u));
    }
    g_byte_array_append(out, bytes, sizeof(bytes));
}

static void br_evidence_append_uleb32(GByteArray *out, uint32_t value)
{
    do {
        uint8_t byte = (uint8_t)(value & 0x7fu);
        value >>= 7;
        if (value != 0) byte |= 0x80u;
        g_byte_array_append(out, &byte, 1);
    } while (value != 0);
}

static uint32_t br_evidence_crc32_update(uint32_t crc,
                                         const uint8_t *data, size_t len)
{
    crc = ~crc;
    for (size_t i = 0; i < len; i++) {
        crc ^= data[i];
        for (unsigned bit = 0; bit < 8; bit++) {
            uint32_t mask = (uint32_t)-(int32_t)(crc & 1u);
            crc = (crc >> 1) ^ (0xedb88320u & mask);
        }
    }
    return ~crc;
}

uint32_t br_evidence_frame_crc(uint16_t type, uint16_t flags,
                                      const uint8_t *payload, size_t len)
{
    uint8_t prefix[4] = {
        (uint8_t)type, (uint8_t)(type >> 8),
        (uint8_t)flags, (uint8_t)(flags >> 8),
    };
    uint32_t crc = br_evidence_crc32_update(0, prefix, sizeof(prefix));
    return br_evidence_crc32_update(crc, payload, len);
}

bool br_evidence_write_header(FILE *fp, uint16_t kind)
{
    GByteArray *header = g_byte_array_sized_new(BR_EVIDENCE_HEADER_SIZE);
    g_byte_array_append(header, (const uint8_t *)BR_EVIDENCE_MAGIC, 8);
    br_evidence_append_u16(header, kind == BR_EVIDENCE_KIND_BINRADAR
        ? BR_EVIDENCE_VERSION_BINRADAR : BR_EVIDENCE_VERSION);
    br_evidence_append_u16(header, kind);
    br_evidence_append_u32(header, 0);
    bool ok = fwrite(header->data, 1, header->len, fp) == header->len;
    g_byte_array_free(header, TRUE);
    return ok;
}

static bool br_evidence_write_frame(FILE *fp, uint16_t type, uint16_t flags,
                                    const GByteArray *payload)
{
    if (payload->len > BR_EVIDENCE_MAX_FRAME) return false;
    GByteArray *header = g_byte_array_sized_new(
        BR_EVIDENCE_FRAME_HEADER_SIZE);
    br_evidence_append_u32(header, payload->len);
    br_evidence_append_u16(header, type);
    br_evidence_append_u16(header, flags);
    uint32_t crc = br_evidence_frame_crc(type, flags, payload->data, payload->len);
    uint8_t checksum[4] = {
        (uint8_t)crc, (uint8_t)(crc >> 8),
        (uint8_t)(crc >> 16), (uint8_t)(crc >> 24),
    };
    bool ok = fwrite(header->data, 1, header->len, fp) == header->len &&
              fwrite(payload->data, 1, payload->len, fp) == payload->len &&
              fwrite(checksum, 1, sizeof(checksum), fp) == sizeof(checksum) &&
              fflush(fp) == 0;
    g_byte_array_free(header, TRUE);
    return ok;
}


static const char *binradar_feedback_mutation_kind(SnapshotMutationKind kind)
{
    switch (kind) {
    case SNAPSHOT_MUTATION_BYTES: return "bytes";
    case SNAPSHOT_MUTATION_POINTER_NULL: return "pointer-null";
    case SNAPSHOT_MUTATION_POINTER_OOB: return "pointer-oob";
    case SNAPSHOT_MUTATION_POINTER_FRESH: return "pointer-fresh";
    }
    return "invalid";
}

typedef struct BinradarPendingFeedback {
    GByteArray *snapshot;
    GString *metadata;
    char *snapshot_name;
    char *metadata_name;
} BinradarPendingFeedback;

static void binradar_feedback_clear_pending(BinradarManager *manager)
{
    BinradarPendingFeedback *pair = manager->feedback_pending;
    if (pair == NULL) return;
    g_byte_array_unref(pair->snapshot);
    g_string_free(pair->metadata, TRUE);
    g_free(pair->snapshot_name);
    g_free(pair->metadata_name);
    g_free(pair);
    manager->feedback_pending = NULL;
}

/* These files live in a fresh private directory until the evidence frame
 * commits. Never open or truncate a destination in the public directory. */
static bool binradar_feedback_stage_file(const char *directory, const char *name,
                                         const void *data, size_t size)
{
    char *path = g_build_filename(directory, name, NULL);
    int fd = open(path, O_WRONLY | O_CREAT | O_EXCL, 0600);
    bool ok = fd >= 0 && binradar_cache_write_exact(fd, data, size) == 0 &&
              fsync(fd) == 0;
    if (fd >= 0 && close(fd) != 0) ok = false;
    g_free(path);
    return ok;
}

static bool binradar_feedback_prepare(BinradarManager *manager)
{
    BinradarPendingFeedback *pair = manager->feedback_pending;
    if (pair == NULL) return true;
    if (manager->feedback_staging_dir == NULL) {
        char *directory = g_build_filename(manager->feedback_dir,
                                           ".staging-XXXXXX", NULL);
        if (g_mkdtemp(directory) == NULL) {
            log_msg("[binradar] [feedback] [error staging] [file %s]\n",
                    pair->snapshot_name);
            g_free(directory);
            return false;
        }
        manager->feedback_staging_dir = directory;
    }
    if (manager->feedback_staged_pairs == NULL) {
        manager->feedback_staged_pairs = g_ptr_array_new_with_free_func(g_free);
    }
    /* Transfer both names even on failure so drop cleans any partial file. */
    bool ok = binradar_feedback_stage_file(manager->feedback_staging_dir,
        pair->snapshot_name, pair->snapshot->data, pair->snapshot->len) &&
        binradar_feedback_stage_file(manager->feedback_staging_dir,
        pair->metadata_name, pair->metadata->str, pair->metadata->len);
    if (!ok) {
        log_msg("[binradar] [feedback] [error write] [file %s]\n",
                pair->snapshot_name);
    }
    g_ptr_array_add(manager->feedback_staged_pairs, pair->snapshot_name);
    g_ptr_array_add(manager->feedback_staged_pairs, pair->metadata_name);
    pair->snapshot_name = pair->metadata_name = NULL;
    binradar_feedback_clear_pending(manager);
    return ok;
}

/* Only real representatives can stage feedback. Patch-zero generation has
 * exactly one, so skipped plans never create a file or a staging directory.
 * Ordinary verification can have many: spill the preceding pair privately
 * before holding another, rather than keeping every child's 64 MiB buffer. */
bool binradar_cache_feedback_write(
    BinradarManager *manager, uint32_t iteration, uint32_t patch_id,
    const GArray *branches, const BinradarMutationFeedbackView *mutation)
{
    if (manager == NULL || manager->feedback_dir == NULL || iteration <= 1)
        return true;
    PatchedResult *run = binradar_cache_result(manager, patch_id);
    if (run->patch_id != patch_id || run->representative != patch_id ||
        manager->cache_bytes == NULL || branches == NULL ||
        manager->capture_status != BRCACHE_CAPTURE_OK ||
        manager->cache_bytes->len > binradar_capture_limit(manager) ||
        !binradar_feedback_prepare(manager)) {
        binradar_cache_feedback_drop(manager);
        return false;
    }

    char *stem = g_strdup_printf("iteration-%08u-patch-%08u",
                                 iteration, patch_id);
    GByteArray *stored = binradar_capture_encode(manager->cache_bytes);
    char *snapshot_name = g_strconcat(stem,
        manager->cache_family == BRCACHE_FAMILY_GPE
            ? (stored == manager->cache_bytes ? ".brgc" : ".brgc.zlib")
            : (stored == manager->cache_bytes ? ".brch" : ".brch.zlib"), NULL);
    char *metadata_name = g_strconcat(stem, ".sbsv", NULL);
    g_free(stem);
    GString *metadata = g_string_new(NULL);
    const bool same_fault = run->is_crash && snapshot_fault_reference_equal(
        binradar_result_identity(run), binradar_poc_identity(manager));
    char callee_image[65], poc_callee_image[65];
    snapshot_fault_site_image_text(&run->fault_callee_site, callee_image);
    snapshot_fault_site_image_text(&manager->poc_fault_callee_site, poc_callee_image);
    char fault_image[65], poc_fault_image[65];
    snapshot_fault_site_image_text(&run->fault_site, fault_image);
    snapshot_fault_site_image_text(&manager->poc_fault_site, poc_fault_image);
    const char *result = !run->is_crash ? "benign" :
        same_fault ? "malicious" : "ignored";
    const uint32_t mutation_writes = mutation != NULL
        ? mutation->write_count : 0;

    g_string_append_printf(metadata,
        "[binradar-feedback] [version 5] [iteration %u] [patch %u] "
        "[snapshot-file %s] [snapshot-count %u] [branches ",
        iteration, patch_id, snapshot_name, branches->len);
    if (branches->len == 0) g_string_append(metadata, "none");
    for (guint i = 0; i < branches->len; i++) {
        if (i != 0) g_string_append_c(metadata, ',');
        /* The authenticated BRCH vector contains only 0, 1 and 2. */
        g_string_append_c(metadata, '0' + g_array_index(branches, int, i));
    }
    g_string_append_printf(metadata,
        "] [outcome %s] [fault-addr %lx] [fault-valid %s] "
        "[fault-source %s] [poc-fault-addr %lx] [poc-fault-valid %s] "
        "[poc-fault-source %s] [same-fault %s] [result %s] "
        "[mutation-writes %u] [fault-image %s] [fault-image-offset %" PRIx64 "] "
        "[poc-fault-image %s] [poc-fault-image-offset %" PRIx64 "] "
        "[finding-stopped %s] [poc-finding-stopped %s] "
        "[fault-signal %d] [poc-fault-signal %d] "
        "[fault-callee-image %s] [fault-callee-offset %" PRIx64 "] "
        "[poc-fault-callee-image %s] [poc-fault-callee-offset %" PRIx64 "]\n",
        run->is_crash ? "crash" : "normal", run->fault_loc,
        run->fault_reference_valid ? "true" : "false",
        snapshot_fault_reference_source_name(run->fault_reference_source),
        manager->poc_fault_addr, manager->poc_fault_valid ? "true" : "false",
        snapshot_fault_reference_source_name(manager->poc_fault_source),
        same_fault ? "true" : "false", result, mutation_writes,
        fault_image, run->fault_site.valid ? run->fault_site.image_offset : 0,
        poc_fault_image, manager->poc_fault_site.valid
            ? manager->poc_fault_site.image_offset : 0,
        run->finding_stopped ? "true" : "false",
        manager->poc_finding_stopped ? "true" : "false",
        run->fault_signal, manager->poc_fault_signal,
        callee_image, run->fault_callee_site.valid ? run->fault_callee_site.image_offset : 0,
        poc_callee_image, manager->poc_fault_callee_site.valid
            ? manager->poc_fault_callee_site.image_offset : 0);

    for (uint32_t i = 0; mutation != NULL &&
                         i < mutation->write_count; i++) {
        const SnapshotMutationWrite *write = &mutation->writes[i];
        g_string_append_printf(metadata,
            "[binradar-mutation] [index %u] [kind %s] "
            "[addr %lx] [size %u] [value ", i,
            binradar_feedback_mutation_kind(write->kind), write->addr,
            write->size);
        if (write->kind == SNAPSHOT_MUTATION_POINTER_FRESH) {
            g_string_append(metadata, "dynamic");
        } else {
            for (uint32_t byte = 0; byte < write->size; byte++) {
                g_string_append_printf(metadata, "%02x", write->value[byte]);
            }
        }
        g_string_append_printf(metadata, "] [target-extent %llu]\n",
            (unsigned long long)write->target.extent);
    }

    manager->feedback_pending = g_new(BinradarPendingFeedback, 1);
    *manager->feedback_pending = (BinradarPendingFeedback){
        .snapshot = stored,
        .metadata = metadata,
        .snapshot_name = snapshot_name,
        .metadata_name = metadata_name,
    };
    log_msg("[binradar] [feedback] [staged] [iter %u] [patch %u] "
            "[snapshots %u] [bytes %u] [result %s]\n",
            iteration, patch_id, branches->len, manager->cache_bytes->len,
            result);
    return true;
}

/* Install complete files without overwriting a racing destination or symlink.
 * Drop removes private names; a collision rolls back only this attempt's links. */
bool binradar_cache_feedback_publish(BinradarManager *manager)
{
    GPtrArray *published;
    bool ok = true;

    if (manager == NULL) return false;
    if (!binradar_feedback_prepare(manager)) {
        binradar_cache_feedback_drop(manager);
        return false;
    }
    if (manager->feedback_staging_dir == NULL) return true;
    published = g_ptr_array_new_with_free_func(g_free);
    for (guint i = 0; i < manager->feedback_staged_pairs->len; i++) {
        const char *name = g_ptr_array_index(manager->feedback_staged_pairs, i);
        char *source = g_build_filename(manager->feedback_staging_dir,
                                        name, NULL);
        char *destination = g_build_filename(manager->feedback_dir, name,
                                             NULL);
        if (link(source, destination) != 0) {
            log_msg("[binradar] [feedback] [error publish] [file %s]\n", name);
            ok = false;
        } else {
            g_ptr_array_add(published, destination);
            destination = NULL;
        }
        g_free(destination);
        g_free(source);
        if (!ok) break;
    }
    if (!ok) {
        for (guint i = 0; i < published->len; i++) {
            unlink(g_ptr_array_index(published, i));
        }
    }
    g_ptr_array_free(published, TRUE);
    binradar_cache_feedback_drop(manager);
    return ok;
}

/* Drop every staged pair of the current attempt without publishing it. */
void binradar_cache_feedback_drop(BinradarManager *manager)
{
    if (manager == NULL) return;
    binradar_feedback_clear_pending(manager);
    if (manager->feedback_staging_dir != NULL &&
        manager->feedback_staged_pairs != NULL) {
        for (guint i = 0; i < manager->feedback_staged_pairs->len; i++) {
            const char *name =
                g_ptr_array_index(manager->feedback_staged_pairs, i);
            char *path = g_build_filename(manager->feedback_staging_dir,
                                          name, NULL);
            unlink(path);
            g_free(path);
        }
    }
    if (manager->feedback_staged_pairs != NULL) {
        g_ptr_array_set_size(manager->feedback_staged_pairs, 0);
    }
    if (manager->feedback_staging_dir != NULL) {
        rmdir(manager->feedback_staging_dir);
        g_free(manager->feedback_staging_dir);
        manager->feedback_staging_dir = NULL;
    }
}

/* Release feedback staging ownership when the manager is torn down. */
void binradar_cache_feedback_release(BinradarManager *manager)
{
    if (manager == NULL) return;
    binradar_cache_feedback_drop(manager);
    if (manager->feedback_staged_pairs != NULL) {
        g_ptr_array_free(manager->feedback_staged_pairs, TRUE);
        manager->feedback_staged_pairs = NULL;
    }
}

void binradar_cache_disable(BinradarManager *manager,
                                   const char *reason)
{
    if (!manager->cache_inference_enabled) return;
    manager->cache_inference_enabled = false;
    log_msg("[binradar] [cache-disabled] [reason %s]\n", reason);
}

bool binradar_cache_publish_selector(BinradarManager *manager,
                                      uint32_t patch_id, uint32_t iteration)
{
    if (!manager->cache_enabled) {
        binradar_cache_patch_id(manager, (int)patch_id);
        binradar_cache_iteration(manager, (int)iteration);
        return true;
    }
    if (manager->cache_family == BRCACHE_FAMILY_GPE) {
        static const uint8_t neutral[] = {'G', 'P', 'E', 1, 0};
        gsize length = sizeof(neutral);
        const void *bytes = neutral;
        if (patch_id) {
            if (patch_id > manager->cache_predicate_count ||
                manager->cache_predicates[patch_id].gpe_descriptor == NULL) return false;
            bytes = g_bytes_get_data(manager->cache_predicates[patch_id].gpe_descriptor,
                                     &length);
        }
        if (!iteration || length > manager->selector->descriptor_capacity ||
            manager->selector_size < offsetof(BinradarPatchSelector, descriptor) + length)
            return false;
        manager->selector->iteration = 0;
        __sync_synchronize();
        memcpy(manager->selector->descriptor, bytes, length);
        manager->selector->descriptor_length = length;
        manager->gpe_capture_iteration = iteration;
        manager->selector->patch_id = patch_id;
        __sync_synchronize();
        manager->selector->iteration = iteration;
        return true;
    }
    const char *descriptor = patch_id == 0 ? "p0" :
        manager->cache_predicates[patch_id].descriptor;
    size_t length = descriptor != NULL ? strlen(descriptor) : 0;
    if (length >= manager->selector->descriptor_capacity) return false;

    /* Iteration is the publication flag.  Keep it at the unpublished value
     * until the complete descriptor and patch id are visible. */
    binradar_cache_iteration(manager, 0);
    __sync_synchronize();
    memcpy(manager->selector->descriptor, descriptor, length + 1u);
    manager->selector->descriptor_length = (uint32_t)length;
    binradar_cache_patch_id(manager, (int)patch_id);
    __sync_synchronize();
    binradar_cache_iteration(manager, (int)iteration);
    return true;
}

void binradar_cache_clear_iteration(BinradarManager *manager)
{
    if (manager == NULL || manager->current == NULL) return;
    for (uint32_t patch = 0; patch <= manager->patch_max_id; patch++) {
        PatchedResult *result = &manager->current->patch_results[patch];
        if (result->br_taken != NULL) {
            g_array_free(result->br_taken, TRUE);
        }
    }
    manager->current->external_unsupported = false;
    memset(manager->current->patch_results, 0,
           sizeof(PatchedResult) * (manager->patch_max_id + 1u));
}

void binradar_cache_restore_uncovered(BinradarManager *manager,
                                                  bool *uncovered,
                                                  const bool *executed)
{
    if (manager == NULL || uncovered == NULL || executed == NULL) return;
    for (uint32_t i = 0; i < manager->patch_cnt; i++) {
        uint32_t patch = (uint32_t)binradar_cache_patch_id_at(manager,
                                                                i + 1u);
        if (executed[patch]) continue;
        PatchedResult *result = binradar_cache_result(manager, patch);
        if (result->br_taken != NULL) {
            g_array_free(result->br_taken, TRUE);
        }
        memset(result, 0, sizeof(*result));
        uncovered[patch] = true;
    }
}

static GArray *binradar_clone_branch_vector(const GArray *source)
{
    GArray *clone = g_array_sized_new(FALSE, FALSE, sizeof(int), source->len);
    if (source->len != 0) {
        g_array_append_vals(clone, source->data, source->len);
    }
    return clone;
}

void binradar_cache_record_outcome(BinradarManager *manager,
                                    uint32_t patch_id,
                                    const SnapshotExitInfo *info)
{
    PatchedResult *result = binradar_cache_result(manager, patch_id);
    if (info == NULL || !info->valid) return;
    result->patch_id = patch_id;
    result->representative = patch_id;
    result->is_crash = info->crashed;
    result->finding_stopped = info->finding_stopped != 0;
    result->fault_reference_source = info->fault_reference_source;
    result->fault_loc = info->fault_addr;
    result->fault_site = info->fault_site;
    result->fault_signal = info->fault_signal;
    result->fault_callee_site = info->fault_callee_site;
    result->fault_reference_valid = info->fault_reference_valid != 0;
}

void binradar_cache_materialize(BinradarManager *manager,
                                 uint32_t patch_id,
                                 uint32_t representative,
                                 const GArray *branches,
                                 const SnapshotExitInfo *info)
{
    PatchedResult *result = binradar_cache_result(manager, patch_id);
    result->patch_id = patch_id;
    result->representative = representative;
    result->br_taken = branches->len == 0
        ? NULL : binradar_clone_branch_vector(branches);
    if (info != NULL && info->valid) {
        result->is_crash = info->crashed;
        result->finding_stopped = info->finding_stopped != 0;
        result->fault_reference_source = info->fault_reference_source;
        result->fault_loc = info->fault_addr;
        result->fault_site = info->fault_site;
        result->fault_signal = info->fault_signal;
        result->fault_callee_site = info->fault_callee_site;
        result->fault_reference_valid = info->fault_reference_valid != 0;
    }
}

static gint binradar_compare_u32(gconstpointer left, gconstpointer right)
{
    uint32_t a = *(const uint32_t *)left;
    uint32_t b = *(const uint32_t *)right;
    return a < b ? -1 : a > b;
}

bool binradar_cache_commit(BinradarManager *manager)
{
    GArray **members = NULL;
    GByteArray *payload = NULL;
    bool ok = false;
    uint32_t group_count = 0;

    if (manager == NULL || manager->current == NULL ||
        manager->evidence_file == NULL) return true;
    int cur_iter = binradar_cache_iteration(manager, -1);
    if (cur_iter < 1) return true;
    uint32_t result_count = cur_iter == 1 ? 1u : manager->patch_cnt + 1u;

    members = g_try_new0(GArray *, manager->patch_max_id + 1u);
    if (members == NULL) {
        binradar_cache_feedback_drop(manager);
        return false;
    }
    for (uint32_t i = 0; i < result_count; i++) {
        uint32_t patch = (uint32_t)binradar_cache_patch_id_at(manager, i);
        PatchedResult *result = &manager->current->patch_results[patch];
        uint32_t representative = result->representative;
        if (result->patch_id != patch ||
            representative > manager->patch_max_id ||
            result->finding_stopped != (result->is_crash &&
                (result->fault_reference_source ==
                     SNAPSHOT_FAULT_REFERENCE_PROVENANCE_ACCESS ||
                 result->fault_reference_source ==
                     SNAPSHOT_FAULT_REFERENCE_SYSCALL_REQUEST)) ||
            (result->is_crash &&
             (!result->fault_reference_valid ||
              (result->fault_reference_source !=
                   SNAPSHOT_FAULT_REFERENCE_GUEST_SIGNAL &&
               result->fault_reference_source !=
                   SNAPSHOT_FAULT_REFERENCE_PROVENANCE_ACCESS &&
               result->fault_reference_source !=
                   SNAPSHOT_FAULT_REFERENCE_SYSCALL_REQUEST))) ||
            (!result->is_crash &&
             (result->fault_reference_valid ||
              result->fault_reference_source !=
                  SNAPSHOT_FAULT_REFERENCE_UNAVAILABLE))) {
            log_msg("[binradar] [evidence] [error incomplete-result] "
                    "[iter %d] [patch %u]\n", cur_iter, patch);
            goto out;
        }
        PatchedResult *representative_result =
            &manager->current->patch_results[representative];
        if ((!result->is_crash && result->fault_site.valid) ||
            result->is_crash != representative_result->is_crash ||
            result->finding_stopped != representative_result->finding_stopped ||
            (!result->is_crash && (result->fault_signal || result->fault_callee_site.valid)) ||
            (result->is_crash && !snapshot_fault_reference_equal(
                binradar_result_identity(result),
                binradar_result_identity(representative_result)))) {
            log_msg("[binradar] [evidence] [error inconsistent-group] "
                    "[iter %d] [patch %u]\n", cur_iter, patch);
            goto out;
        }
        if (members[representative] == NULL) {
            members[representative] = g_array_new(FALSE, FALSE,
                                                   sizeof(uint32_t));
            group_count++;
        }
        g_array_append_val(members[representative], patch);
    }

    payload = g_byte_array_new();
    br_evidence_append_u32(payload, (uint32_t)cur_iter);
    br_evidence_append_u32(payload, group_count);
    for (uint32_t i = 0; i < result_count; i++) {
        uint32_t representative =
            (uint32_t)binradar_cache_patch_id_at(manager, i);
        GArray *group = members[representative];
        if (group == NULL) continue;
        g_array_sort(group, binradar_compare_u32);
        PatchedResult *result =
            &manager->current->patch_results[representative];
        uint8_t outcome = result->is_crash
            ? BR_EVIDENCE_OUTCOME_CRASH : BR_EVIDENCE_OUTCOME_NORMAL;
        uint8_t flags = result->br_taken == NULL
            ? BR_EVIDENCE_GROUP_BRANCH_NULL : 0;
        if (result->fault_site.valid) flags |= BR_EVIDENCE_GROUP_FAULT_SITE;
        if (result->finding_stopped) flags |= BR_EVIDENCE_GROUP_FINDING_STOP;
        if (result->fault_callee_site.valid) flags |= BR_EVIDENCE_GROUP_CALLEE_SITE;
        uint32_t branch_count = result->br_taken != NULL
            ? result->br_taken->len : 0;

        br_evidence_append_u32(payload, representative);
        g_byte_array_append(payload, &outcome, 1);
        g_byte_array_append(payload, &flags, 1);
        br_evidence_append_u16(payload, result->fault_reference_source);
        br_evidence_append_u64(payload, result->fault_loc);
        br_evidence_append_u32(payload, branch_count);
        br_evidence_append_u32(payload, group->len);
        if (result->fault_site.valid) {
            g_byte_array_append(payload, result->fault_site.image_id, 32);
            br_evidence_append_u64(payload, result->fault_site.image_offset);
        }
        if (result->is_crash) br_evidence_append_u16(payload, result->fault_signal);
        if (result->fault_callee_site.valid) {
            g_byte_array_append(payload, result->fault_callee_site.image_id, 32);
            br_evidence_append_u64(payload, result->fault_callee_site.image_offset);
        }

        uint8_t packed = 0;
        for (uint32_t branch = 0; branch < branch_count; branch++) {
            int value = g_array_index(result->br_taken, int, branch);
            if (value < 0 || value > 2) {
                log_msg("[binradar] [evidence] [error branch] "
                        "[iter %d] [patch %u]\n", cur_iter,
                        representative);
                goto out;
            }
            packed |= (uint8_t)value << ((branch % 4u) * 2u);
            if (branch % 4u == 3u || branch + 1u == branch_count) {
                g_byte_array_append(payload, &packed, 1);
                packed = 0;
            }
        }

        uint32_t previous = 0;
        for (guint member_index = 0; member_index < group->len;
             member_index++) {
            uint32_t member = g_array_index(group, uint32_t, member_index);
            uint32_t delta = member_index == 0 ? member : member - previous;
            br_evidence_append_uleb32(payload, delta);
            previous = member;
        }
    }

    /* Private file errors must not append a frame. Install the pairs only
     * after the flushed frame, reverting that append on publication errors. */
    if (!binradar_feedback_prepare(manager)) goto out;
    off_t frame_start = -1;
    if (manager->feedback_staging_dir != NULL) {
        frame_start = ftello(manager->evidence_file);
        if (frame_start < 0) {
            log_msg("[binradar] [evidence] [error position] [iter %d]\n", cur_iter);
            goto out;
        }
    }
    uint16_t flags = BR_EVIDENCE_ITERATION_TIMEOUT_EXCLUDED;
    if (manager->current->external_unsupported) {
        flags |= BR_EVIDENCE_ITERATION_EXTERNAL_UNSUPPORTED;
    }
    bool written = br_evidence_write_frame(manager->evidence_file,
        BR_EVIDENCE_RECORD_BINRADAR_ITERATION, flags, payload);
    if (!written) {
        log_msg("[binradar] [evidence] [error write] [iter %d]\n", cur_iter);
    }
    if (!written || !binradar_cache_feedback_publish(manager)) {
        if (frame_start >= 0 &&
            (fseeko(manager->evidence_file, frame_start, SEEK_SET) != 0 ||
             ftruncate(fileno(manager->evidence_file), frame_start) != 0)) {
            log_msg("[binradar] [evidence] [error rollback] [iter %d]\n", cur_iter);
        }
        goto out;
    }
    log_msg("[binradar] [commit] [iter %d] [groups %u] [patches %u] "
            "[bytes %u]\n", cur_iter, group_count, result_count,
            payload->len);
    ok = true;

out:
    if (payload != NULL) g_byte_array_free(payload, TRUE);
    for (uint32_t patch = 0; patch <= manager->patch_max_id; patch++) {
        if (members[patch] != NULL) g_array_free(members[patch], TRUE);
    }
    g_free(members);
    if (!ok) {
        binradar_cache_feedback_drop(manager);
        return false;
    }
    if (cur_iter == 1) {
        /* Only the committed selected-artifact patch-zero execution defines
         * the mutation oracle. Later mutations must never replace it. */
        const PatchedResult *baseline = &manager->current->patch_results[0];
        manager->poc_fault_valid = baseline->is_crash;
        manager->poc_finding_stopped = baseline->finding_stopped;
        manager->poc_fault_signal = baseline->fault_signal;
        manager->poc_fault_callee_site = baseline->fault_callee_site;
        manager->poc_fault_source = baseline->is_crash
            ? baseline->fault_reference_source
            : SNAPSHOT_FAULT_REFERENCE_UNAVAILABLE;
        manager->poc_fault_addr = baseline->is_crash ? baseline->fault_loc : 0;
        manager->poc_fault_site = baseline->is_crash
            ? baseline->fault_site : (ProvenanceFaultSite){0};
    }
    binradar_cache_clear_iteration(manager);
    return true;
}

PatchedResult *binradar_cache_result(BinradarManager *manager,
                                     uint32_t patch_id)
{
    if (manager == NULL || manager->current == NULL ||
        patch_id > manager->patch_max_id) {
        log_msg("[binradar] [invalid-result] [patch %u]\n", patch_id);
        exit(EXIT_FAILURE);
    }
    return &manager->current->patch_results[patch_id];
}

static void binradar_manager_handle_patch_line(BinradarManager *manager,
                                               const char *line,
                                               bool log_results) {
    sbsv_row *row = NULL;
    if (log_results) log_msg("[binradar] [patch-res] %s\n", line);
    sbsv_parser_parse_line_detached(manager->patch_result_parser, line, 0, &row);
    long long cur_iter = manager->cache_family == BRCACHE_FAMILY_GPE && manager->selector
        ? manager->selector->iteration : binradar_cache_iteration(manager, -1);
    if ((manager->replay_mode || manager->cache_family == BRCACHE_FAMILY_GPE) &&
        (row == NULL || strcmp(sbsv_row_schema_name(row), "patch") != 0)) {
        manager->capture_status = BRCACHE_CAPTURE_INVALID;
    }
    if (row != NULL) {
        if (strcmp(sbsv_row_schema_name(row), "patch") == 0) {
            // Process patch row
            long long patch_id = sbsv_row_get_int(row, "id", NULL);
            long long br = sbsv_row_get_int(row, "br", NULL);
            long long iter = sbsv_row_get_int(row, "v", NULL);
            if (manager->cache_family == BRCACHE_FAMILY_GPE) {
                char expected[128];
                g_snprintf(expected, sizeof(expected),
                    "[patch] [id %lld] [br %lld] [v %lld]", patch_id, br, iter);
                if (strcmp(line, expected) || manager->line_idx != strlen(expected) + 1) {
                    manager->capture_status = BRCACHE_CAPTURE_INVALID;
                    sbsv_row_free(row);
                    return;
                }
            }
            if ((manager->replay_mode || manager->cache_family == BRCACHE_FAMILY_GPE) &&
                (iter != cur_iter || manager->selector == NULL ||
                 patch_id != manager->selector->patch_id || br < 0 || br > 2)) {
                manager->capture_status = BRCACHE_CAPTURE_INVALID;
                sbsv_row_free(row);
                return;
            }
            if (iter != cur_iter) {
                log_msg("[binradar] [iter-mismatch] [v %lld] [iter %lld] [id %lld] [br %lld]\n", iter, cur_iter, patch_id, br);
                sbsv_row_free(row);
                return;
            }
            if (patch_id < 0 || patch_id > UINT32_MAX) {
                log_msg("[binradar] [invalid-patch-id] [id %lld]\n", patch_id);
                sbsv_row_free(row);
                return;
            }
            PatchedResult *result = binradar_cache_result(
                manager, (uint32_t)patch_id);
            if (result->br_taken == NULL) {
                result->br_taken = g_array_new(FALSE, FALSE, sizeof(int));
            }
            int br_taken = (int)br;
            g_array_append_val(result->br_taken, br_taken);
        }
        sbsv_row_free(row);
    }
}

static void binradar_manager_handle_patch_bytes(BinradarManager *manager,
                                                const char *buf, size_t len,
                                                bool log_results) {
    for (size_t i = 0; i < len; i++) {
        char c = buf[i];
        if (c == '\0' && manager->cache_family == BRCACHE_FAMILY_GPE)
            manager->capture_status = BRCACHE_CAPTURE_INVALID;

        if (manager->line_idx + 1 >= sizeof(manager->line_buf)) {
            if (manager->replay_mode || manager->cache_family == BRCACHE_FAMILY_GPE)
                manager->capture_status = BRCACHE_CAPTURE_INVALID;
            // Line too long, reset buffer
            manager->line_buf[manager->line_idx] = '\0';
            binradar_manager_handle_patch_line(manager, manager->line_buf,
                                               log_results);
            manager->line_idx = 0;
        }

        manager->line_buf[manager->line_idx++] = c;

        if (c == '\n') {
            manager->line_buf[manager->line_idx - 1] = '\0';
            binradar_manager_handle_patch_line(manager, manager->line_buf,
                                               log_results);
            manager->line_idx = 0;
        }
    }
}

void binradar_cache_drain_patch(BinradarManager *manager, bool log_results) {
    char buf[4096];
    for (;;) {
        ssize_t n = read(manager->patch_fd_r, buf, sizeof(buf));
        if (n > 0) {
            binradar_manager_handle_patch_bytes(manager, buf, (size_t)n,
                                                log_results);
            continue;
        }
        if (n == 0) {
            // write end closed
            break;
        }
        if (errno == EAGAIN || errno == EWOULDBLOCK) {
            break;
        }
        if (errno == EINTR) {
            continue;
        }
        if (manager->cache_family == BRCACHE_FAMILY_GPE)
            manager->capture_status = BRCACHE_CAPTURE_INVALID;
        break;
    }
}

void binradar_cache_drain_capture(BinradarManager *manager) {
    uint8_t buf[8192];
    if (manager == NULL || manager->cache_fd_r < 0) return;
    for (;;) {
        ssize_t n = read(manager->cache_fd_r, buf, sizeof(buf));
        if (n > 0) {
            /* Keep draining after the cap without masking transport errors. */
            if (manager->capture_status != BRCACHE_CAPTURE_OK) continue;
            if ((size_t)n > binradar_capture_limit(manager) - manager->cache_bytes->len) {
                manager->capture_status = BRCACHE_CAPTURE_OVERFLOW;
                continue;
            }
            g_byte_array_append(manager->cache_bytes, buf, (guint)n);
            continue;
        }
        if (n == 0 || errno == EAGAIN || errno == EWOULDBLOCK) break;
        if (errno == EINTR) continue;
        manager->capture_status = BRCACHE_CAPTURE_INVALID;
        break;
    }
}

void binradar_cache_reset_child(BinradarManager *manager) {
    if (manager == NULL) return;
    manager->line_idx = 0;
    memset(manager->line_buf, 0, sizeof(manager->line_buf));
    if (manager->feedback_pending != NULL &&
        manager->feedback_pending->snapshot == manager->cache_bytes) {
        g_byte_array_unref(manager->cache_bytes);
        manager->cache_bytes = g_byte_array_new();
    } else if (manager->cache_bytes != NULL) {
        g_byte_array_set_size(manager->cache_bytes, 0);
    }
    manager->capture_status = BRCACHE_CAPTURE_OK;
}


typedef struct BinradarExprParser {
    const char *cursor;
    GArray *nodes;
    uint32_t depth;
} BinradarExprParser;

static bool binradar_parse_u64(const char **cursor, uint64_t *value)
{
    const char *p = *cursor;
    uint64_t result = 0;
    if (*p < '0' || *p > '9') return false;
    do {
        uint32_t digit = (uint32_t)(*p - '0');
        if (result > (UINT64_MAX - digit) / 10u) return false;
        result = result * 10u + digit;
        p++;
    } while (*p >= '0' && *p <= '9');
    *cursor = p;
    *value = result;
    return true;
}

static bool binradar_parse_expr(BinradarExprParser *parser,
                                uint32_t *index_out)
{
    BinradarExprNode node = {0};
    uint64_t number;
    char op;
    if (parser->depth++ >= BRCACHE_MAX_EXPR_DEPTH ||
        *parser->cursor == '\0') {
        parser->depth--;
        return false;
    }
    op = *parser->cursor++;
    if (op == 'p' || op == 'n' || op == 'v' || op == 'o' || op == 'V') {
        if (!binradar_parse_u64(&parser->cursor, &number)) goto invalid;
        if (op == 'v' || op == 'o' || op == 'V') {
            if (number >= (op == 'v' ? 16u : BRCACHE_MAX_OBSERVATIONS)) goto invalid;
            node.op = op == 'v' ? BRCACHE_EXPR_VARIABLE :
                      op == 'o' ? BRCACHE_EXPR_OBSERVATION : BRCACHE_EXPR_VALID;
            node.variable = (uint16_t)number;
        } else {
            node.op = BRCACHE_EXPR_LITERAL;
            node.literal = (int64_t)(op == 'n' ? 0u - number : number);
        }
    } else if (op == '~') {
        node.op = BRCACHE_EXPR_NOT;
        if (!binradar_parse_expr(parser, &node.left)) goto invalid;
    } else {
        switch (op) {
        case '=': node.op = BRCACHE_EXPR_EQ; break;
        case '!': node.op = BRCACHE_EXPR_NE; break;
        case '>':
            node.op = *parser->cursor == '=' ? BRCACHE_EXPR_GE
                                              : BRCACHE_EXPR_GT;
            if (*parser->cursor == '=') parser->cursor++;
            break;
        case '<':
            node.op = *parser->cursor == '=' ? BRCACHE_EXPR_LE
                                              : BRCACHE_EXPR_LT;
            if (*parser->cursor == '=') parser->cursor++;
            break;
        case '+': node.op = BRCACHE_EXPR_ADD; break;
        case '-': node.op = BRCACHE_EXPR_SUB; break;
        case '*': node.op = BRCACHE_EXPR_MUL; break;
        case '/': node.op = BRCACHE_EXPR_DIV; break;
        case '%': node.op = BRCACHE_EXPR_REM; break;
        case 'A': node.op = BRCACHE_EXPR_LOGICAL_AND; break;
        case 'O': node.op = BRCACHE_EXPR_LOGICAL_OR; break;
        case '&': node.op = BRCACHE_EXPR_AND; break;
        case '|': node.op = BRCACHE_EXPR_OR; break;
        case '^': node.op = BRCACHE_EXPR_XOR; break;
        case 'l': node.op = BRCACHE_EXPR_SHL; break;
        case 'r': node.op = BRCACHE_EXPR_SHR; break;
        default: goto invalid;
        }
        if (!binradar_parse_expr(parser, &node.left) ||
            !binradar_parse_expr(parser, &node.right)) goto invalid;
    }
    g_array_append_val(parser->nodes, node);
    *index_out = parser->nodes->len - 1;
    parser->depth--;
    return true;
invalid:
    parser->depth--;
    return false;
}

static bool binradar_parse_generic_predicate(BinradarCachePredicate *predicate,
                                             const char *descriptor)
{
    BinradarExprParser parser = {0};
    parser.cursor = descriptor;
    parser.nodes = g_array_new(FALSE, FALSE, sizeof(BinradarExprNode));
    if (!binradar_parse_expr(&parser, &predicate->expr_root) ||
        *parser.cursor != '\0') {
        g_array_free(parser.nodes, TRUE);
        return false;
    }
    predicate->expr_nodes = parser.nodes;
    return true;
}

static bool binradar_parse_decimal_u32(const char **cursor, uint32_t *value)
{
    uint64_t parsed;
    if (!binradar_parse_u64(cursor, &parsed) || parsed > UINT32_MAX) {
        return false;
    }
    *value = (uint32_t)parsed;
    return true;
}

static bool binradar_parse_cwe_node(BinradarExprParser *parser,
                                    uint32_t *index, uint32_t *stack_bytes)
{
    BinradarExprNode node = {0};
    uint32_t value, width = 0;
    const char *p = parser->cursor;
    if (parser->depth++ >= BRCACHE_MAX_EXPR_DEPTH) goto invalid;
    if (*p == 'A' || *p == 'O') {
        node.op = *p == 'A' ? BRCACHE_EXPR_LOGICAL_AND :
                             BRCACHE_EXPR_LOGICAL_OR;
        parser->cursor = p + 1;
        if (!binradar_parse_cwe_node(parser, &node.left, stack_bytes) ||
            !binradar_parse_cwe_node(parser, &node.right, stack_bytes)) {
            goto invalid;
        }
    } else if (*p == 'V' || *p == 'I') {
        node.op = *p++ == 'V' ? BRCACHE_EXPR_VALID : BRCACHE_EXPR_INVALID;
        if (!binradar_parse_decimal_u32(&p, &value) ||
            value >= BRCACHE_MAX_OBSERVATIONS) goto invalid;
        node.variable = value;
        parser->cursor = p;
    } else {
        if (*p++ != 'c') goto invalid;
        char kind = *p++;
        if (kind == '5') {
            if (*p++ != 'o' || !binradar_parse_decimal_u32(&p, &value) ||
                value >= BRCACHE_MAX_OBSERVATIONS) goto invalid;
            node.op = BRCACHE_EXPR_COMPARE;
            node.variable = value;
            node.comparison = *p++;
            if (!node.comparison || !strchr("=!<L>G", node.comparison)) goto invalid;
        } else if (kind == '1' || kind == '2' || kind == '4') {
            node.op = kind == '1' ? BRCACHE_EXPR_POINTER : BRCACHE_EXPR_SIZE;
            node.inclusive = kind == '4';
        } else {
            goto invalid;
        }
        if (*p == 'p') {
            p++;
            node.cell_kind = BRCACHE_CELL_REGISTER;
            if (!binradar_parse_decimal_u32(&p, &value) || value > 15) {
                goto invalid;
            }
            node.cell_index = value;
        } else if (*p == 'o') {
            p++;
            node.cell_kind = BRCACHE_CELL_OBSERVATION;
            if (!binradar_parse_decimal_u32(&p, &value) ||
                value >= BRCACHE_MAX_OBSERVATIONS) goto invalid;
            node.cell_index = value;
        } else if (*p == 'u' && node.op == BRCACHE_EXPR_COMPARE) {
            p++;
            node.cell_kind = BRCACHE_CELL_LITERAL;
            if (!binradar_parse_u64(&p, &node.unsigned_literal)) goto invalid;
        } else if (*p == 's' && node.op != BRCACHE_EXPR_COMPARE) {
            p++;
            if (!binradar_parse_decimal_u32(&p, &value) || *p != 'i') {
                goto invalid;
            }
            p++;
            switch (value) {
            case 8: node.cell_kind = BRCACHE_CELL_STACK8; width = 1; break;
            case 16: node.cell_kind = BRCACHE_CELL_STACK16; width = 2; break;
            case 32: node.cell_kind = BRCACHE_CELL_STACK32; width = 4; break;
            case 64: node.cell_kind = BRCACHE_CELL_STACK64; width = 8; break;
            default: goto invalid;
            }
            if (!binradar_parse_decimal_u32(&p, &value) || value > 65535) {
                goto invalid;
            }
            node.cell_index = value;
            *stack_bytes = MAX(*stack_bytes, (value + 1u) * width);
        } else {
            goto invalid;
        }
        if (node.op == BRCACHE_EXPR_POINTER) {
            if (width != 0 && width != 8) goto invalid;
            node.scale = 1;
        } else if (node.op == BRCACHE_EXPR_SIZE) {
            if (width == 8 || *p != 'q') goto invalid;
            p++;
            if (!binradar_parse_decimal_u32(&p, &value) ||
                (value != 1 && value != 2 && value != 4 && value != 8)) {
                goto invalid;
            }
            node.scale = value;
        }
        parser->cursor = p;
    }
    g_array_append_val(parser->nodes, node);
    *index = parser->nodes->len - 1u;
    parser->depth--;
    return true;
invalid:
    parser->depth--;
    return false;
}

static bool binradar_parse_cwe_predicate(BinradarCachePredicate *predicate,
                                         const char *descriptor)
{
    BinradarExprParser parser = { .cursor = descriptor };
    uint32_t stack_bytes = 0, root;
    if (g_str_has_prefix(descriptor, "c3")) {
        parser.cursor += 2;
        if (*parser.cursor != 'A' && *parser.cursor != 'O' &&
            *parser.cursor != 'V' && *parser.cursor != 'I') return false;
    } else if (*descriptor != 'c') {
        return false;
    }
    parser.nodes = g_array_new(FALSE, FALSE, sizeof(BinradarExprNode));
    if (!binradar_parse_cwe_node(&parser, &root, &stack_bytes) ||
        *parser.cursor != '\0') {
        g_array_free(parser.nodes, TRUE);
        return false;
    }
    predicate->expr_nodes = parser.nodes;
    predicate->expr_root = root;
    predicate->stack_bytes = stack_bytes;
    return true;
}

/* Validate every node, including short-circuited leaves, against the bound plan. */
static bool binradar_observation_indexes(const BinradarCachePredicate *predicate,
                                         uint32_t count)
{
    if (predicate->expr_nodes == NULL) return false;
    for (guint i = 0; i < predicate->expr_nodes->len; i++) {
        const BinradarExprNode *node = &g_array_index(
            predicate->expr_nodes, BinradarExprNode, i);
        if ((node->op == BRCACHE_EXPR_OBSERVATION ||
             node->op == BRCACHE_EXPR_VALID || node->op == BRCACHE_EXPR_INVALID ||
             node->op == BRCACHE_EXPR_COMPARE) &&
            node->variable >= count) return false;
        if (node->cell_kind == BRCACHE_CELL_OBSERVATION &&
            node->cell_index >= count) return false;
    }
    return true;
}

/* SBSV v3 has a fixed field order and no quoting or optional fields. Read
 * one physical line, keeping the last value NUL-terminated in the buffer.
 * A NUL in the input hides the LF from strlen and is always rejected. */
static const char *binradar_manifest_line(FILE *file, char *line,
                                          size_t *bytes, uint32_t number)
{
    if (!fgets(line, BRCACHE_MAX_MANIFEST_LINE + 1u, file)) {
        log_msg("[binradar] [cache-manifest] [error %s] [line %u]\n",
                ferror(file) ? "read-failed" : "truncated", number);
        return NULL;
    }
    size_t len = strlen(line);
    if (len < 2 || line[len - 2] != ']' || line[len - 1] != '\n') {
        log_msg("[binradar] [cache-manifest] [error invalid-line] [line %u]\n",
                number);
        return NULL;
    }
    *bytes += len;
    if (*bytes > BRCACHE_MAX_MANIFEST_BYTES) {
        log_msg("[binradar] [cache-manifest] [error file-size]\n");
        return NULL;
    }
    line[len - 2] = '\0';
    return line + len - 2;
}

static inline bool binradar_manifest_take(const char **cursor, const char *text)
{
    size_t len = strlen(text);
    if (strncmp(*cursor, text, len) != 0) return false;
    *cursor += len;
    return true;
}

static bool binradar_manifest_u32(const char **cursor, uint32_t *value)
{
    const char *start = *cursor;
    return binradar_parse_decimal_u32(cursor, value) &&
           (*start != '0' || *cursor == start + 1);
}

static bool binradar_manifest_observation(BinradarManager *manager,
                                           const char *cursor)
{
    uint32_t count, crc;
    if (!binradar_manifest_take(&cursor, "[observation] [schema_version 1] [count ") ||
        !binradar_manifest_u32(&cursor, &count) || count > BRCACHE_MAX_OBSERVATIONS ||
        !binradar_manifest_take(&cursor, "] [plan_crc32 ") ||
        !binradar_manifest_u32(&cursor, &crc) ||
        !binradar_manifest_take(&cursor, "] [plan_sha256 ") || strlen(cursor) != 64) {
        return false;
    }
    const char *sha = cursor;
    bool nonzero = false;
    for (size_t i = 0; i < 64; i++) {
        if (!((sha[i] >= '0' && sha[i] <= '9') ||
              (sha[i] >= 'a' && sha[i] <= 'f'))) return false;
        nonzero |= sha[i] != '0';
    }
    const char *bound_sha = getenv("BINRADAR_BROBS_SHA256");
    const char *bound_count = getenv("BINRADAR_BROBS_COUNT");
    const char *bound_crc = getenv("BINRADAR_BROBS_CRC32");
    if (count == 0) {
        if (crc || nonzero || (bound_count && strcmp(bound_count, "0")) ||
            (bound_crc && strcmp(bound_crc, "0")) ||
            (bound_sha && strcmp(bound_sha, sha))) return false;
    } else {
        uint32_t parsed;
        if (!nonzero || !bound_sha || strcmp(sha, bound_sha) ||
            !getenv("BINRADAR_BROBS_PC") || !bound_count || !bound_crc ||
            !binradar_parse_decimal_u32(&bound_count, &parsed) ||
            *bound_count || parsed != count ||
            !binradar_parse_decimal_u32(&bound_crc, &parsed) ||
            *bound_crc || parsed != crc) return false;
    }
    manager->observation_count = count;
    manager->observation_crc32 = crc;
    memcpy(manager->observation_sha256, sha, 65);
    return true;
}

static void binradar_manifest_free(BinradarCachePredicate *rows, uint32_t count)
{
    if (rows == NULL) return;
    for (uint32_t id = 1; id <= count; id++) {
        g_free(rows[id].descriptor);
        if (rows[id].expr_nodes) g_array_free(rows[id].expr_nodes, TRUE);
        g_free(rows[id].gpe_program);
        if (rows[id].gpe_descriptor) g_bytes_unref(rows[id].gpe_descriptor);
    }
    g_free(rows);
}

static bool binradar_gpe_predicate(BinradarManager *manager,
                                    BinradarCachePredicate *row,
                                    const uint8_t *bytes, size_t length)
{
    row->gpe_program = brgpe_compile(&manager->gpe_plan, bytes, length);
    if (row->gpe_program == NULL) return false;
    row->gpe_descriptor = g_bytes_new(bytes, length);
    row->descriptor = brgpe_hex(bytes, length);
    return true;
}

static bool binradar_gpe_manifest(BinradarManager *manager, const char *path)
{
    GByteArray *data = g_byte_array_new();
    BinradarCachePredicate *rows = NULL;
    uint32_t maximum = 0, allocated = 0;
    bool ok = false;
    FILE *file = fopen(path, "rb");
    if (!file) goto done;
    uint8_t chunk[8192];
    size_t n;
    while ((n = fread(chunk, 1, sizeof(chunk), file)) != 0) {
        if (n > BRCACHE_MAX_MANIFEST_BYTES - data->len) goto done;
        g_byte_array_append(data, chunk, n);
    }
    if (ferror(file) || data->len < 16 + BRGPE_BINDING_SIZE + BRGPE_PLAN_SIZE)
        goto done;
    const uint8_t *b = data->data;
    uint32_t count = br_evidence_read_u32(b + 12);
    if (memcmp(b, "BRGM", 4) || br_evidence_read_u32(b + 4) != 1 ||
        br_evidence_read_u32(b + 8) != data->len ||
        count > BRCACHE_MAX_MANIFEST_PREDICATES ||
        !brgpe_plan_decode(&manager->gpe_plan, b + 16 + BRGPE_BINDING_SIZE) ||
        !brgpe_binding_validate(b + 16, &manager->gpe_plan)) goto done;
    uint8_t binding[BRGPE_BINDING_SIZE];
    size_t binding_size;
    if (!brgpe_unhex(getenv("BINRADAR_GPE_BINDING"), binding, sizeof(binding),
                     &binding_size) || binding_size != sizeof(binding) ||
        memcmp(binding, b + 16, sizeof(binding))) goto done;
    const char *count_text = getenv("BINRADAR_BROBS_COUNT");
    uint32_t obs_count;
    if (count_text && (!binradar_parse_decimal_u32(&count_text, &obs_count) ||
                      *count_text || obs_count != manager->gpe_plan.observation_count))
        goto done;
    if (manager->gpe_plan.observation_count) {
        const char *crc_text = getenv("BINRADAR_BROBS_CRC32");
        const char *sha = getenv("BINRADAR_BROBS_SHA256");
        uint32_t crc;
        if (!count_text || !crc_text || !sha || strlen(sha) != 64 ||
            memcmp(sha, binding + 128, 64) ||
            !binradar_parse_decimal_u32(&crc_text, &crc) || *crc_text ||
            !getenv("BINRADAR_BROBS_PC")) goto done;
        manager->observation_crc32 = crc;
    }
    /* First walk bounds IDs and every entry before sizing the indexed table. */
    size_t offset = 16 + BRGPE_BINDING_SIZE + BRGPE_PLAN_SIZE;
    for (uint32_t i = 0; i < count; i++) {
        if (data->len - offset < 8) goto done;
        uint32_t id = br_evidence_read_u32(b + offset);
        uint32_t length = br_evidence_read_u32(b + offset + 4);
        offset += 8;
        if (!id || id > BRCACHE_MAX_MANIFEST_PREDICATES || length < 5 ||
            length > BRGPE_LIMIT || length > data->len - offset) goto done;
        maximum = MAX(maximum, id);
        offset += length;
    }
    if (offset != data->len) goto done;
    allocated = MAX(maximum, manager->replay_mode ? 2u : 0u);
    rows = g_new0(BinradarCachePredicate, allocated + 1u);
    offset = 16 + BRGPE_BINDING_SIZE + BRGPE_PLAN_SIZE;
    for (uint32_t i = 0; i < count; i++) {
        uint32_t id = br_evidence_read_u32(b + offset);
        uint32_t length = br_evidence_read_u32(b + offset + 4);
        offset += 8;
        if (rows[id].descriptor ||
            !binradar_gpe_predicate(manager, &rows[id], b + offset, length))
            goto done;
        offset += length;
    }
    for (uint32_t i = 0; i < manager->patch_cnt; i++) {
        uint32_t id = manager->patch_list ? manager->patch_list[i] : i + 1u;
        if (!id || id > maximum || rows[id].descriptor == NULL) goto done;
    }
    memcpy(manager->gpe_binding, binding, sizeof(binding));
    manager->cache_family = BRCACHE_FAMILY_GPE;
    manager->cache_predicates = rows;
    manager->cache_predicate_count = maximum;
    manager->cache_stack_size = manager->gpe_plan.stack_size;
    manager->observation_count = manager->gpe_plan.observation_count;
    memcpy(manager->observation_sha256, binding + 128, 64);
    manager->observation_sha256[64] = 0;
    manager->selector_size = offsetof(BinradarPatchSelector, descriptor) + BRGPE_LIMIT;
    rows = NULL;
    ok = true;
done:
    if (file) fclose(file);
    binradar_manifest_free(rows, allocated);
    g_byte_array_unref(data);
    return ok;
}

bool binradar_cache_load_manifest(BinradarManager *manager, const char *path)
{
    if (g_strcmp0(getenv("BINRADAR_GPE_ENABLE"), "1") == 0)
        return binradar_gpe_manifest(manager, path);
    char line[BRCACHE_MAX_MANIFEST_LINE + 1u];
    const char *cursor = line;
    const char *kind;
    struct stat st;
    size_t bytes = 0;
    uint32_t count, started = 0;
    BinradarCachePredicate *rows = NULL;
    /* Patch zero publishes p0 even when the manifest has no candidates. */
    size_t max_descriptor = sizeof("p0") - 1u;
    FILE *file = fopen(path, "rb");
    if (!file) {
        log_msg("[binradar] [cache-manifest] [error open] [file %s] [reason %s]\n",
                path, strerror(errno));
        return false;
    }
    /* Reject oversized files before allocating trees. The running byte
     * count also covers streams and files that grow after fstat. */
    if (fstat(fileno(file), &st) == 0 && st.st_size > BRCACHE_MAX_MANIFEST_BYTES) {
        log_msg("[binradar] [cache-manifest] [error file-size]\n");
        goto fail;
    }
    if (!binradar_manifest_line(file, line, &bytes, 1)) goto fail;
    if (!binradar_manifest_take(&cursor, "[manifest] [version 3] [kind ")) {
        log_msg("[binradar] [cache-manifest] [error invalid-version]\n");
        goto fail;
    }
    if (binradar_manifest_take(&cursor, "generic-erm]")) {
        kind = "generic-erm";
        manager->cache_family = BRCACHE_FAMILY_GENERIC;
    } else if (binradar_manifest_take(&cursor, "CWE805-erm]")) {
        kind = "CWE805-erm";
        manager->cache_family = BRCACHE_FAMILY_CWE805;
    } else {
        log_msg("[binradar] [cache-manifest] [error invalid-family]\n");
        goto fail;
    }
    if (!binradar_manifest_take(&cursor, " [count ") ||
        !binradar_manifest_u32(&cursor, &count) || *cursor ||
        count > BRCACHE_MAX_MANIFEST_PREDICATES) {
        log_msg("[binradar] [cache-manifest] [error invalid-predicates]\n");
        goto fail;
    }
    if (!binradar_manifest_line(file, line, &bytes, 2)) goto fail;
    if (!binradar_manifest_observation(manager, line)) {
        log_msg("[binradar] [cache-manifest] [error observation-binding]\n");
        goto fail;
    }
    rows = g_new0(BinradarCachePredicate,
                  MAX(count + 1u, manager->replay_mode ? BINRADAR_REPLAY_SLOT_COUNT : 1u));
    for (uint32_t expected = 1; expected <= count; expected++) {
        const char *end = binradar_manifest_line(file, line, &bytes, expected + 2u);
        if (!end) goto fail;
        cursor = line;
        uint32_t id, source_line;
        if (!binradar_manifest_take(&cursor, "[predicate] [id ") ||
            !binradar_manifest_u32(&cursor, &id) || id != expected ||
            !binradar_manifest_take(&cursor, "] [source_line ") ||
            !binradar_manifest_u32(&cursor, &source_line) || !source_line ||
            !binradar_manifest_take(&cursor, "] [descriptor ")) {
            log_msg("[binradar] [cache-manifest] [error invalid-row] "
                    "[index %u]\n", expected);
            goto fail;
        }
        size_t len = end - cursor;
        if (!len || len > BRCACHE_MAX_DESCRIPTOR) {
            log_msg("[binradar] [cache-manifest] [error descriptor-size] "
                    "[id %u]\n", id);
            goto fail;
        }
        /* Both closed grammars consume the entire descriptor and accept only
         * ASCII operator tokens and decimal digits, never escapes or brackets. */
        BinradarCachePredicate *predicate = &rows[id];
        started = id;
        bool parsed = manager->cache_family == BRCACHE_FAMILY_GENERIC
            ? binradar_parse_generic_predicate(predicate, cursor)
            : binradar_parse_cwe_predicate(predicate, cursor);
        if (!parsed || !binradar_observation_indexes(predicate, manager->observation_count)) {
            log_msg("[binradar] [cache-manifest] [error descriptor-grammar] "
                    "[id %u]\n", id);
            goto fail;
        }
        predicate->descriptor = g_malloc(len + 1u);
        memcpy(predicate->descriptor, cursor, len + 1u);
        max_descriptor = MAX(max_descriptor, len);
    }
    if (fgetc(file) != EOF || ferror(file)) {
        log_msg("[binradar] [cache-manifest] [error %s] [line %u]\n",
                ferror(file) ? "read-failed" : "trailing-data", count + 3u);
        goto fail;
    }
    for (uint32_t i = 0; i < manager->patch_cnt; i++) {
        uint32_t id = manager->patch_list ? manager->patch_list[i] : i + 1u;
        if (!id || id > count) {
            log_msg("[binradar] [cache-manifest] [error missing-active-id] "
                    "[id %u]\n", id);
            goto fail;
        }
    }
    fclose(file);
    manager->cache_predicates = rows;
    manager->cache_predicate_count = count;
    manager->selector_size = offsetof(BinradarPatchSelector, descriptor) +
        (manager->replay_mode ? BRCACHE_MAX_DESCRIPTOR : max_descriptor) + 1u;
    log_msg("[binradar] [cache-manifest] [loaded] [family %s] "
            "[predicates %u] [selector-size %zu]\n", kind,
            count, manager->selector_size);
    return true;
fail:
    fclose(file);
    binradar_manifest_free(rows, started);
    return false;
}

static void binradar_manager_install_filter(BinradarManager *manager,
                                             GArray *ids,
                                             const char *path)
{
    if (ids->len == 0) {
        log_msg("[binradar] [patch-filter] [no-survivors] [file %s]\n", path);
        manager->patch_cnt = 0;
        manager->patch_max_id = 0;
        return;
    }
    manager->patch_list = g_new(uint32_t, ids->len);
    uint32_t max_id = 0;
    for (guint i = 0; i < ids->len; i++) {
        uint32_t patch = g_array_index(ids, uint32_t, i);
        manager->patch_list[i] = patch;
        max_id = MAX(max_id, patch);
    }
    manager->patch_cnt = ids->len;
    manager->patch_max_id = max_id;
    log_msg("[binradar] [patch-filter] [file %s] [cnt %u] [max-id %u]\n",
            path, manager->patch_cnt, manager->patch_max_id);
}

static bool binradar_manager_load_filter_binary(BinradarManager *manager,
                                                 const char *path,
                                                 const uint8_t *data,
                                                 size_t size)
{
    if (size < BR_EVIDENCE_HEADER_SIZE + BR_EVIDENCE_FRAME_HEADER_SIZE + 4u ||
        memcmp(data, BR_EVIDENCE_MAGIC, 8) != 0 ||
        br_evidence_read_u16(data + 8) != BR_EVIDENCE_VERSION ||
        br_evidence_read_u16(data + 10) != BR_EVIDENCE_KIND_FILTER ||
        br_evidence_read_u32(data + 12) != 0) {
        return false;
    }
    const uint8_t *frame = data + BR_EVIDENCE_HEADER_SIZE;
    uint32_t length = br_evidence_read_u32(frame);
    uint16_t type = br_evidence_read_u16(frame + 4);
    uint16_t flags = br_evidence_read_u16(frame + 6);
    size_t expected_size = BR_EVIDENCE_HEADER_SIZE +
        BR_EVIDENCE_FRAME_HEADER_SIZE + (size_t)length + 4u;
    if (length > BR_EVIDENCE_MAX_FRAME || expected_size != size ||
        type != BR_EVIDENCE_RECORD_FILTER || flags != 0 || length < 12u) {
        return false;
    }
    const uint8_t *payload = frame + BR_EVIDENCE_FRAME_HEADER_SIZE;
    uint32_t expected_crc = br_evidence_read_u32(payload + length);
    if (br_evidence_frame_crc(type, flags, payload, length) != expected_crc) {
        return false;
    }
    uint32_t total = br_evidence_read_u32(payload);
    uint32_t passed = br_evidence_read_u32(payload + 4);
    uint32_t bitmap_size = br_evidence_read_u32(payload + 8);
    if (total == UINT32_MAX ||
        (uint64_t)bitmap_size != ((uint64_t)total + 7u) / 8u ||
        length != 12u + bitmap_size) {
        return false;
    }
    const uint8_t *bitmap = payload + 12;
    if (total % 8u != 0 && bitmap_size > 0 &&
        (bitmap[bitmap_size - 1u] >> (total % 8u)) != 0) {
        return false;
    }
    GArray *ids = g_array_sized_new(FALSE, FALSE, sizeof(uint32_t), passed);
    for (uint32_t patch = 1; patch <= total; patch++) {
        if (bitmap[(patch - 1u) / 8u] & (1u << ((patch - 1u) % 8u))) {
            g_array_append_val(ids, patch);
        }
    }
    if (ids->len != passed || passed != manager->patch_cnt) {
        g_array_free(ids, TRUE);
        return false;
    }
    binradar_manager_install_filter(manager, ids, path);
    g_array_free(ids, TRUE);
    return true;
}

bool binradar_cache_load_filter(BinradarManager *manager,
                                const char *path)
{
    gchar *contents = NULL;
    gsize size = 0;
    if (!g_file_get_contents(path, &contents, &size, NULL)) {
        log_msg("[binradar] [patch-filter] [error read] [file %s]\n", path);
        return false;
    }
    if (size >= 8 && memcmp(contents, BR_EVIDENCE_MAGIC, 8) == 0) {
        bool ok = binradar_manager_load_filter_binary(
            manager, path, (const uint8_t *)contents, size);
        g_free(contents);
        if (!ok) {
            log_msg("[binradar] [patch-filter] [error binary] [file %s]\n",
                    path);
            return false;
        }
        return true;
    }
    g_free(contents);

    FILE *fp = fopen(path, "r");
    if (fp == NULL) {
        log_msg("[binradar] [patch-filter] [error open] [file %s]\n", path);
        return false;
    }
    sbsv_parser *parser = sbsv_parser_new(SBSV_PARSER_DEFAULT);
    sbsv_parser_add_schema(parser, "[patch] [id: int] [pass: bool]");
    sbsv_status status = sbsv_parser_load_file(parser, fp);
    fclose(fp);
    if (status != SBSV_OK) {
        log_msg("[binradar] [patch-filter] [error parse] [file %s] "
                "[status %s]\n", path, sbsv_status_str(status));
        sbsv_parser_free(parser);
        return false;
    }
    const sbsv_row **rows = NULL;
    size_t count = 0;
    if (sbsv_parser_get_rows(parser, "patch", &rows, &count) != SBSV_OK) {
        sbsv_parser_free(parser);
        return false;
    }
    GArray *ids = g_array_new(FALSE, FALSE, sizeof(uint32_t));
    for (size_t i = 0; i < count; i++) {
        long long id = sbsv_row_get_int(rows[i], "id", NULL);
        int pass = sbsv_row_get_bool(rows[i], "pass", NULL);
        if (pass && id > 0 && (uint64_t)id <= UINT32_MAX) {
            uint32_t patch = (uint32_t)id;
            g_array_append_val(ids, patch);
        }
    }
    sbsv_free_row_ref_array(rows);
    sbsv_parser_free(parser);
    if (ids->len != manager->patch_cnt) {
        g_array_free(ids, TRUE);
        log_msg("[binradar] [patch-filter] [error count] [file %s]\n", path);
        return false;
    }
    binradar_manager_install_filter(manager, ids, path);
    g_array_free(ids, TRUE);
    return true;
}


static int64_t binradar_shift_right(int64_t value, int64_t amount)
{
    if (amount >= 64) return value < 0 ? -1 : 0;
    if (amount <= -64) return 0;
    if (amount < 0) return (int64_t)((uint64_t)value << (uint64_t)-amount);
    if (amount == 0) return value;
    uint64_t bits = (uint64_t)value >> (uint64_t)amount;
    if (value < 0) bits |= ~(uint64_t)0 << (64u - (uint64_t)amount);
    return (int64_t)bits;
}

static int64_t binradar_shift_left(int64_t value, int64_t amount)
{
    if (amount >= 64) return 0;
    if (amount <= -64) return value < 0 ? -1 : 0;
    if (amount < 0) return binradar_shift_right(value, -amount);
    return (int64_t)((uint64_t)value << (uint64_t)amount);
}

static bool binradar_eval_expr(const BinradarCachePredicate *predicate,
                               uint32_t index, const uint64_t regs[16],
                               const uint64_t *obs, const uint8_t *status,
                               int64_t *value, bool *crashed)
{
    if (predicate->expr_nodes == NULL ||
        index >= predicate->expr_nodes->len) return false;
    const BinradarExprNode *node = &g_array_index(
        predicate->expr_nodes, BinradarExprNode, index);
    int64_t left = 0, right = 0;
    if (node->op == BRCACHE_EXPR_LITERAL) {
        *value = node->literal;
        return true;
    }
    if (node->op == BRCACHE_EXPR_VARIABLE) {
        *value = (int64_t)regs[node->variable];
        return true;
    }
    if (node->op == BRCACHE_EXPR_OBSERVATION || node->op == BRCACHE_EXPR_VALID) {
        *value = node->op == BRCACHE_EXPR_VALID ? status[node->variable] == 0 :
                 (int64_t)obs[node->variable];
        if (node->op == BRCACHE_EXPR_OBSERVATION && status[node->variable])
            *crashed = true;
        return true;
    }
    if (!binradar_eval_expr(predicate, node->left, regs, obs, status, &left, crashed)) {
        return false;
    }
    if (*crashed) { *value = 0; return true; }
    if (node->op == BRCACHE_EXPR_NOT) {
        *value = ~left;
        return true;
    }
    if ((node->op == BRCACHE_EXPR_LOGICAL_AND && left == 0) ||
        (node->op == BRCACHE_EXPR_LOGICAL_OR && left != 0)) {
        *value = left != 0;
        return true;
    }
    if (!binradar_eval_expr(predicate, node->right, regs, obs, status, &right, crashed)) {
        return false;
    }
    if (*crashed) { *value = 0; return true; }
    switch (node->op) {
    case BRCACHE_EXPR_LOGICAL_AND:
    case BRCACHE_EXPR_LOGICAL_OR: *value = right != 0; break;
    case BRCACHE_EXPR_EQ: *value = left == right; break;
    case BRCACHE_EXPR_NE: *value = left != right; break;
    case BRCACHE_EXPR_GT: *value = left > right; break;
    case BRCACHE_EXPR_GE: *value = left >= right; break;
    case BRCACHE_EXPR_LT: *value = left < right; break;
    case BRCACHE_EXPR_LE: *value = left <= right; break;
    case BRCACHE_EXPR_ADD:
        *value = (int64_t)((uint64_t)left + (uint64_t)right); break;
    case BRCACHE_EXPR_SUB:
        *value = (int64_t)((uint64_t)left - (uint64_t)right); break;
    case BRCACHE_EXPR_MUL:
        *value = (int64_t)((uint64_t)left * (uint64_t)right); break;
    case BRCACHE_EXPR_DIV:
        if (right == 0 || (left == INT64_MIN && right == -1)) {
            *crashed = true;
            *value = 0;
        } else {
            *value = left / right;
        }
        break;
    case BRCACHE_EXPR_REM:
        if (right == 0 || (left == INT64_MIN && right == -1)) {
            *crashed = true;
            *value = 0;
        } else {
            *value = left % right;
        }
        break;
    case BRCACHE_EXPR_AND: *value = left & right; break;
    case BRCACHE_EXPR_OR: *value = left | right; break;
    case BRCACHE_EXPR_XOR: *value = left ^ right; break;
    case BRCACHE_EXPR_SHL: *value = binradar_shift_left(left, right); break;
    case BRCACHE_EXPR_SHR: *value = binradar_shift_right(left, right); break;
    default: return false;
    }
    return true;
}

typedef struct BinradarCacheClamp {
    uint64_t begin;
    uint64_t end;
} BinradarCacheClamp;

static bool binradar_cache_read_cell(const BinradarExprNode *predicate,
                                     const uint64_t regs[16],
                                     const uint8_t *stack, size_t stack_size,
                                     uint64_t *value)
{
    if (predicate->cell_kind == BRCACHE_CELL_REGISTER) {
        *value = regs[predicate->cell_index];
        return true;
    }
    size_t width = predicate->cell_kind == BRCACHE_CELL_STACK8 ? 1u :
                   predicate->cell_kind == BRCACHE_CELL_STACK16 ? 2u :
                   predicate->cell_kind == BRCACHE_CELL_STACK32 ? 4u : 8u;
    if (predicate->cell_index > SIZE_MAX / width) return false;
    size_t offset = (size_t)predicate->cell_index * width;
    if (offset > stack_size || width > stack_size - offset) return false;
    *value = 0;
    memcpy(value, stack + offset, width);
    return true;
}

/* Values are cached only after a visited leaf loads successfully.  This
 * scratch belongs to one hit, never to the immutable descriptor or capture. */
static bool binradar_eval_cwe_node(
        const BinradarCachePredicate *predicate, uint32_t index,
        const uint64_t regs[16], const uint8_t *stack, size_t stack_size,
        const BinradarCacheClamp *clamp, const uint64_t *obs,
        const uint8_t *status, uint64_t *values, uint8_t *ready,
        bool *safe, bool *crashed)
{
    const BinradarExprNode *node = &g_array_index(
        predicate->expr_nodes, BinradarExprNode, index);
    if (node->op == BRCACHE_EXPR_LOGICAL_AND ||
        node->op == BRCACHE_EXPR_LOGICAL_OR) {
        if (!binradar_eval_cwe_node(predicate, node->left, regs, stack,
                stack_size, clamp, obs, status, values, ready, safe, crashed)) return false;
        if (*crashed ||
            (node->op == BRCACHE_EXPR_LOGICAL_AND && !*safe) ||
            (node->op == BRCACHE_EXPR_LOGICAL_OR && *safe)) return true;
        return binradar_eval_cwe_node(predicate, node->right, regs, stack,
                stack_size, clamp, obs, status, values, ready, safe, crashed);
    }
    if (node->op == BRCACHE_EXPR_VALID || node->op == BRCACHE_EXPR_INVALID) {
        bool valid = status[node->variable] == 0;
        *safe = node->op == BRCACHE_EXPR_VALID ? valid : !valid;
        return true;
    }
    if (node->op == BRCACHE_EXPR_COMPARE) {
        if (!ready[index]) {
            if (status[node->variable] || (node->cell_kind == BRCACHE_CELL_OBSERVATION &&
                                            status[node->cell_index])) {
                *crashed = true;
                return true;
            }
            uint64_t left = obs[node->variable], right;
            switch (node->cell_kind) {
            case BRCACHE_CELL_OBSERVATION: right = obs[node->cell_index]; break;
            case BRCACHE_CELL_REGISTER: right = regs[node->cell_index]; break;
            case BRCACHE_CELL_LITERAL: right = node->unsigned_literal; break;
            default: return false;
            }
            switch (node->comparison) {
            case '=': values[index] = left == right; break;
            case '!': values[index] = left != right; break;
            case '<': values[index] = left < right; break;
            case 'L': values[index] = left <= right; break;
            case '>': values[index] = left > right; break;
            case 'G': values[index] = left >= right; break;
            default: return false;
            }
            ready[index] = 1;
        }
        *safe = values[index] != 0;
        return true;
    }
    if (node->op != BRCACHE_EXPR_POINTER && node->op != BRCACHE_EXPR_SIZE) {
        return false;
    }
    if (!ready[index]) {
        if (node->cell_kind == BRCACHE_CELL_OBSERVATION) {
            if (status[node->cell_index]) { *crashed = true; return true; }
            values[index] = obs[node->cell_index];
        } else if (!binradar_cache_read_cell(node, regs, stack, stack_size,
                                             &values[index])) return false;
        if (node->op == BRCACHE_EXPR_SIZE) {
            if (values[index] > UINT64_MAX / node->scale) {
                *crashed = true;
                return true;
            }
            values[index] *= node->scale;
        }
        ready[index] = 1;
    }
    if (node->op == BRCACHE_EXPR_POINTER) {
        *safe = values[index] >= clamp->begin && values[index] < clamp->end;
    } else if (node->inclusive) {
        *safe = clamp->begin < clamp->end && values[index] <= clamp->end - clamp->begin;
    } else {
        *safe = values[index] < clamp->end - clamp->begin;
    }
    return true;
}

static bool binradar_eval_cache_predicate(
        const BinradarManager *manager, uint32_t patch_id,
        const uint64_t regs[16], const BinradarCacheClamp *clamps,
        const uint8_t *stack, size_t stack_size, const uint64_t *obs,
        const uint8_t *status, int *branch)
{
    if (patch_id == 0) {
        *branch = 0;
        return true;
    }
    if (patch_id > manager->cache_predicate_count) return false;
    const BinradarCachePredicate *predicate =
        &manager->cache_predicates[patch_id];
    if (manager->cache_family == BRCACHE_FAMILY_GENERIC) {
        int64_t value = 0;
        bool crashed = false;
        if (!binradar_eval_expr(predicate, predicate->expr_root, regs,
                                obs, status, &value, &crashed)) return false;
        *branch = crashed ? 2 : value != 0;
        return true;
    }
    if (clamps == NULL || predicate->expr_nodes == NULL ||
        predicate->expr_nodes->len == 0 ||
        predicate->stack_bytes > stack_size) return false;
    /* Allocate only actual CWE node count, not a maximum generic arena. */
    uint64_t values[predicate->expr_nodes->len];
    uint8_t ready[predicate->expr_nodes->len];
    memset(ready, 0, sizeof(ready));
    for (size_t i = 256; i-- > 0;) {
        bool safe = false, crashed = false;
        if (!binradar_eval_cwe_node(predicate, predicate->expr_root, regs,
                stack, stack_size, &clamps[i], obs, status, values, ready, &safe,
                &crashed)) return false;
        if (crashed || safe) {
            *branch = crashed ? 2 : 0;
            return true;
        }
    }
    *branch = 1;
    return true;
}

static bool binradar_snapshot_observations(const BinradarManager *manager,
                                            const uint8_t *status,
                                            uint64_t values[64])
{
    size_t padded = (manager->observation_count + 7u) & ~7u;
    for (uint32_t i = 0; i < manager->observation_count; i++) {
        memcpy(&values[i], status + padded + i * sizeof(uint64_t), sizeof(uint64_t));
        if (status[i] > 4 || (status[i] != 0 && values[i] != 0)) return false;
    }
    for (size_t i = manager->observation_count; i < padded; i++)
        if (status[i] != 0) return false;
    return true;
}

typedef struct BinradarDecodedSnapshot {
    BinradarSnapshotHeader header;
    union {
        BrGpeRecord gpe;
        struct {
            BinradarCacheClamp clamps[256];
            uint64_t regs[16], obs[64];
            const uint8_t *stack, *status;
        };
    };
    size_t size;
} BinradarDecodedSnapshot;

/* One framing walk for ordinary inference, replay admission and replay lookup.
 * Restore all zero slots: removing them changes ordered short-circuit/trap rules. */
static BinradarCaptureStatus binradar_snapshot_decode(
    const BinradarManager *manager, size_t offset, uint32_t selected,
    BinradarDecodedSnapshot *record)
{
    if (manager->cache_bytes == NULL || offset > manager->cache_bytes->len)
        return BRCACHE_CAPTURE_INVALID;
    size_t remaining = manager->cache_bytes->len - offset;
    if (manager->cache_family == BRCACHE_FAMILY_GPE) {
        size_t prefix = offset == 0 ? BRGPE_BINDING_SIZE : 0;
        const uint8_t *bytes = manager->cache_bytes->data + offset;
        if (remaining < prefix || (prefix && memcmp(bytes, manager->gpe_binding, prefix)))
            return BRCACHE_CAPTURE_INVALID;
        bytes += prefix;
        remaining -= prefix;
        if (remaining >= 4 && br_evidence_read_u32(bytes) == 0)
            return remaining == 4 ? BRCACHE_CAPTURE_TRUNCATED : BRCACHE_CAPTURE_INVALID;
        if (!brgpe_record_decode(&manager->gpe_plan, bytes, remaining, selected,
                                 manager->gpe_capture_iteration, &record->gpe))
            return BRCACHE_CAPTURE_INVALID;
        record->header.patch_id = record->gpe.selected;
        record->header.branch = record->gpe.branch;
        record->size = prefix + record->gpe.size;
        return BRCACHE_CAPTURE_OK;
    }
    if (remaining < sizeof(record->header)) return BRCACHE_CAPTURE_INVALID;
    const uint8_t *start = manager->cache_bytes->data + offset;
    memcpy(&record->header, start, sizeof(record->header));
    const BinradarSnapshotHeader *header = &record->header;
    uint64_t flags = manager->cache_family == BRCACHE_FAMILY_CWE805
        ? BRCACHE_FLAG_CWE805 : 0;
    if (manager->observation_count) flags |= BRCACHE_FLAG_HAS_OBS;
    if (header->magic != BRCACHE_SNAPSHOT_MAGIC ||
        (header->version != 3 && header->version != BRCACHE_SNAPSHOT_VERSION) ||
        header->patch_id != selected || header->branch > 2 ||
        header->obs_count != manager->observation_count ||
        header->obs_plan_crc32 != manager->observation_crc32)
        return BRCACHE_CAPTURE_INVALID;
    /* write_marker() emits just the header, even for a nonzero stack plan.
     * Never infer a limit from an arbitrary short payload or trailing bytes. */
    if (header->flags == (flags | BRCACHE_FLAG_TRUNCATED) &&
        header->stack_size == 0 && remaining == sizeof(*header))
        return BRCACHE_CAPTURE_TRUNCATED;
    if (header->flags != flags || header->stack_size != manager->cache_stack_size)
        return BRCACHE_CAPTURE_INVALID;
    const uint8_t *payload = start + sizeof(*header);
    remaining -= sizeof(*header);
    if (flags & BRCACHE_FLAG_CWE805) {
        if (header->version == 3) {
            if (remaining < sizeof(record->clamps)) return BRCACHE_CAPTURE_INVALID;
            memcpy(record->clamps, payload, sizeof(record->clamps));
            payload += sizeof(record->clamps);
            remaining -= sizeof(record->clamps);
        } else {
            if (remaining < 4) return BRCACHE_CAPTURE_INVALID;
            uint32_t count = br_evidence_read_u32(payload);
            payload += 4;
            remaining -= 4;
            if (count > 256 || remaining < count * 20u) return BRCACHE_CAPTURE_INVALID;
            memset(record->clamps, 0, sizeof(record->clamps));
            uint32_t previous = 0;
            for (uint32_t i = 0; i < count; i++, payload += 20) {
                uint32_t index = br_evidence_read_u32(payload);
                if (index >= 256 || (i != 0 && index <= previous)) return BRCACHE_CAPTURE_INVALID;
                memcpy(&record->clamps[index], payload + 4, sizeof(record->clamps[index]));
                if (record->clamps[index].begin == 0 && record->clamps[index].end == 0)
                    return BRCACHE_CAPTURE_INVALID;
                previous = index;
            }
            remaining -= count * 20u;
        }
    }
    size_t body = sizeof(record->regs) + manager->cache_stack_size +
        ((manager->observation_count + 7u) & ~7u) +
        manager->observation_count * sizeof(uint64_t);
    if (remaining < body) return BRCACHE_CAPTURE_INVALID;
    memcpy(record->regs, payload, sizeof(record->regs));
    record->stack = payload + sizeof(record->regs);
    record->status = record->stack + manager->cache_stack_size;
    record->size = payload - start + body;
    return binradar_snapshot_observations(manager, record->status, record->obs)
        ? BRCACHE_CAPTURE_OK : BRCACHE_CAPTURE_INVALID;
}

static bool binradar_eval_snapshot(const BinradarManager *manager,
                                    uint32_t patch, const BinradarDecodedSnapshot *record,
                                    int *branch)
{
    if (manager->cache_family == BRCACHE_FAMILY_GPE) {
        if (patch > manager->cache_predicate_count) return false;
        *branch = patch == 0 ? 0 : brgpe_evaluate(&manager->gpe_plan,
            manager->cache_predicates[patch].gpe_program, &record->gpe);
        return *branch <= 2;
    }
    return binradar_eval_cache_predicate(manager, patch, record->regs,
        manager->cache_family == BRCACHE_FAMILY_CWE805 ? record->clamps : NULL,
        record->stack, manager->cache_stack_size, record->obs, record->status, branch);
}

static BinradarCaptureStatus binradar_cache_eval_vector(
    const BinradarManager *manager, uint32_t selected_patch,
    uint32_t evaluated_patch, const GArray *observed, GArray **vector_out)
{
    GArray *vector = g_array_new(FALSE, FALSE, sizeof(int));
    size_t offset = 0;
    if (manager->cache_family == BRCACHE_FAMILY_GPE) {
        if (manager->cache_bytes->len < BRGPE_BINDING_SIZE ||
            memcmp(manager->cache_bytes->data, manager->gpe_binding, BRGPE_BINDING_SIZE))
            goto invalid;
        offset = BRGPE_BINDING_SIZE;
    }
    while (offset < manager->cache_bytes->len) {
        BinradarDecodedSnapshot record;
        BinradarCaptureStatus status = binradar_snapshot_decode(
            manager, offset, selected_patch, &record);
        if (status == BRCACHE_CAPTURE_INVALID) goto invalid;
        if (manager->cache_family == BRCACHE_FAMILY_GPE &&
            status == BRCACHE_CAPTURE_TRUNCATED) {
            g_array_free(vector, TRUE);
            return status;
        }
        /* Text continues after a limit. Check every available binary label,
         * including the marker, before classifying the incomplete capture. */
        if (observed && (vector->len >= observed->len ||
            g_array_index(observed, int, vector->len) != (int)record.header.branch))
            goto invalid;
        if (status == BRCACHE_CAPTURE_TRUNCATED) {
            g_array_free(vector, TRUE);
            return observed && (selected_patch != 0 || record.header.branch == 0)
                ? BRCACHE_CAPTURE_TRUNCATED : BRCACHE_CAPTURE_INVALID;
        }
        int evaluated;
        if (!binradar_eval_snapshot(manager, evaluated_patch, &record, &evaluated))
            goto invalid;
        if (evaluated_patch == selected_patch &&
            evaluated != (int)record.header.branch) goto invalid;
        g_array_append_val(vector, evaluated);
        if (manager->cache_family == BRCACHE_FAMILY_GPE &&
            evaluated_patch != selected_patch && evaluated != (int)record.header.branch)
            break;
        offset += record.size;
    }
    if (observed && observed->len != vector->len) goto invalid;
    *vector_out = vector;
    return BRCACHE_CAPTURE_OK;
invalid:
    g_array_free(vector, TRUE);
    return BRCACHE_CAPTURE_INVALID;
}

BinradarCaptureStatus binradar_cache_selected_vector(
    BinradarManager *manager, uint32_t selected_patch,
    const GArray *observed, GArray **vector_out)
{
    if (manager->line_idx != 0) return BRCACHE_CAPTURE_INVALID;
    if (manager->capture_status != BRCACHE_CAPTURE_OK) return manager->capture_status;
    if (!observed && manager->cache_family == BRCACHE_FAMILY_GPE) {
        /* A complete writer binding and an independently drained empty text
         * channel witness zero hits. Missing bytes or diagnostics do not. */
        if (manager->cache_bytes->len != BRGPE_BINDING_SIZE)
            return BRCACHE_CAPTURE_INVALID;
        const GArray empty = {NULL, 0};
        return binradar_cache_eval_vector(manager, selected_patch, selected_patch,
                                          &empty, vector_out);
    }
    if (!observed && manager->cache_bytes->len != 0)
        return BRCACHE_CAPTURE_INVALID;
    return binradar_cache_eval_vector(manager, selected_patch, selected_patch,
                                      observed, vector_out);
}

bool binradar_cache_vector(BinradarManager *manager, uint32_t selected_patch,
                           uint32_t evaluated_patch, GArray **vector_out)
{
    return binradar_cache_eval_vector(manager, selected_patch, evaluated_patch,
                                      NULL, vector_out) == BRCACHE_CAPTURE_OK;
}

bool binradar_cache_vectors_equal(const GArray *left,
                                          const GArray *right)
{
    if (left == NULL || right == NULL || left->len != right->len) return false;
    for (guint i = 0; i < left->len; i++) {
        if (g_array_index(left, int, i) != g_array_index(right, int, i)) {
            return false;
        }
    }
    return true;
}

/* A child normally replays from the entry of the function containing
 * PATCH_LOC and reaches the cached dest() action.  A mutation can still divert
 * control before PATCH_LOC; then no text row is written and br_taken remains
 * NULL.  The corresponding capture vector is empty because neither channel
 * observed a patch-site branch.  Keep the committed value NULL -- .brpatched
 * and FINAL encode that honest no-observation state as `[br null]`; publishing
 * an empty array would produce the invalid SBSV token `[br ]`. */
bool binradar_cache_observed_matches(const GArray *observed,
                                             const GArray *other)
{
    if (observed == NULL) return other != NULL && other->len == 0;
    return binradar_cache_vectors_equal(observed, other);
}

/* Resident replay result cache.
 *
 * Captures are immutable files written by a completed real child; only one is
 * decoded at a time.  Keys are the retained mutation id plus the caller's
 * lowered descriptor, never a caller patch id or request number.  A capture's
 * embedded patch id always keeps its original execution identity.
 *
 * Request-local predicate slots: 0 is the reserved unpatched baseline, 1 is the
 * candidate being evaluated, and 2 independently re-evaluates a retained
 * representative.  A vector hit therefore never trusts a capture's own
 * recorded branch labels alone.
 */
typedef struct BinradarReplayRecord {
    uint32_t mutation;
    /* Original execution identity of the capture.  Generation patch-zero
     * representatives keep 0; admitted replay children keep 1. */
    uint32_t selected;
    char *descriptor;
    char *path;
    char *sha256;
    guint length;
    BinradarReplayOutcome outcome;
    bool finding_stopped;
} BinradarReplayRecord;

static void binradar_replay_record_free(gpointer value)
{
    BinradarReplayRecord *record = value;
    g_free(record->descriptor);
    g_free(record->path);
    g_free(record->sha256);
    g_free(record);
}

const char *binradar_replay_reason_name(BinradarReplayReason reason)
{
    switch (reason) {
    case BINRADAR_REPLAY_REASON_NONE: return "none";
    case BINRADAR_REPLAY_REASON_UNKNOWN_MUTATION: return "unknown-mutation";
    case BINRADAR_REPLAY_REASON_INVALID_DESCRIPTOR: return "invalid-descriptor";
    case BINRADAR_REPLAY_REASON_UNSUPPORTED_EXTERNAL_STATE:
        return "unsupported-external-state";
    case BINRADAR_REPLAY_REASON_CANCELLED: return "cancelled";
    case BINRADAR_REPLAY_REASON_TIMEOUT: return "timeout";
    case BINRADAR_REPLAY_REASON_INCOMPLETE_OBSERVATION:
        return "incomplete-observation";
    case BINRADAR_REPLAY_REASON_PREDICATE_TRAP: return "predicate-trap";
    }
    return "unknown";
}

const char *binradar_replay_outcome_name(BinradarReplayOutcome outcome)
{
    switch (outcome) {
    case BINRADAR_REPLAY_OUTCOME_NORMAL: return "normal";
    case BINRADAR_REPLAY_OUTCOME_TARGET_CRASH: return "target-crash";
    case BINRADAR_REPLAY_OUTCOME_OTHER_CRASH: return "other-crash";
    case BINRADAR_REPLAY_OUTCOME_UNAVAILABLE: return "unavailable";
    case BINRADAR_REPLAY_OUTCOME_IGNORED: return "ignored";
    }
    return "unavailable";
}

static void binradar_replay_ensure_owned(BinradarManager *manager)
{
    if (manager->replay_records == NULL) {
        manager->replay_records = g_ptr_array_new_with_free_func(
            binradar_replay_record_free);
    }
    if (manager->replay_by_mutation == NULL) {
        manager->replay_by_mutation = g_hash_table_new_full(
            g_direct_hash, g_direct_equal, NULL, (GDestroyNotify)g_ptr_array_unref);
    }
    if (manager->replay_exact == NULL) {
        manager->replay_exact = g_hash_table_new_full(
            g_str_hash, g_str_equal, g_free, NULL);
    }
}

static void binradar_replay_record_add(BinradarManager *manager,
                                      BinradarReplayRecord *record)
{
    gpointer key = GUINT_TO_POINTER(record->mutation);
    GPtrArray *records = g_hash_table_lookup(manager->replay_by_mutation, key);
    if (records == NULL) {
        records = g_ptr_array_new();
        g_hash_table_insert(manager->replay_by_mutation, key, records);
    }
    g_ptr_array_add(records, record);
    g_ptr_array_add(manager->replay_records, record);
}

static void binradar_replay_predicate_clear(BinradarCachePredicate *predicate)
{
    g_free(predicate->descriptor);
    if (predicate->expr_nodes != NULL) g_array_free(predicate->expr_nodes, TRUE);
    g_free(predicate->gpe_program);
    if (predicate->gpe_descriptor) g_bytes_unref(predicate->gpe_descriptor);
    memset(predicate, 0, sizeof(*predicate));
}

void binradar_replay_enter(BinradarManager *manager, BinradarReplayScope *scope)
{
    *scope = (BinradarReplayScope){
        .predicates = manager->cache_predicates,
        .predicate_count = manager->cache_predicate_count,
        .current = manager->current,
        .patch_max_id = manager->patch_max_id,
        .capture_iteration = manager->gpe_capture_iteration,
        .selector_iteration = manager->selector->iteration,
        .selector_length = manager->selector->descriptor_length,
    };
    if (manager->replay_predicates == NULL)
        manager->replay_predicates = g_new0(BinradarCachePredicate,
                                           BINRADAR_REPLAY_SLOT_COUNT);
    manager->cache_predicates = manager->replay_predicates;
    manager->cache_predicate_count = BINRADAR_REPLAY_SLOT_COUNT - 1u;
    manager->patch_max_id = 1;
    if (manager->replay_current == NULL)
        manager->replay_current = binradar_cache_new_iteration(manager);
    manager->current = manager->replay_current;
    /* Generation has already committed/dropped its pending pair. reset_child
     * detaches a retained feedback buffer rather than overwriting it. */
    binradar_cache_reset_child(manager);
}

void binradar_replay_leave(BinradarManager *manager,
                           const BinradarReplayScope *scope, bool restore_selector)
{
    binradar_cache_clear_iteration(manager);
    binradar_cache_reset_child(manager);
    manager->cache_predicates = scope->predicates;
    manager->cache_predicate_count = scope->predicate_count;
    manager->current = scope->current;
    manager->patch_max_id = scope->patch_max_id;
    manager->gpe_capture_iteration = scope->capture_iteration;
    if (!restore_selector) return; /* VALIDATE never publishes a selector. */
    /* Resident generation has no candidates: its selector is always neutral,
     * or unpublished before the first attempt. Never leave a CASE descriptor
     * visible to the next generation child. */
    BinradarPatchSelector *selector = manager->selector;
    selector->iteration = 0;
    __sync_synchronize();
    selector->patch_id = 0;
    selector->descriptor_length = scope->selector_length;
    if (scope->selector_length) {
        if (manager->cache_family == BRCACHE_FAMILY_GPE) {
            static const uint8_t neutral[] = {'G', 'P', 'E', 1, 0};
            memcpy(selector->descriptor, neutral, sizeof(neutral));
        } else {
            memcpy(selector->descriptor, "p0", sizeof("p0"));
        }
    } else {
        selector->descriptor[0] = '\0';
    }
    __sync_synchronize();
    selector->iteration = scope->selector_iteration;
}

/* Parse one caller descriptor into a request-local slot. */
static bool binradar_replay_parse(BinradarManager *manager, uint32_t slot,
                                  const char *descriptor)
{
    BinradarCachePredicate *predicate;
    bool parsed;
    if (manager == NULL || manager->cache_predicates == NULL || slot == 0 ||
        slot >= BINRADAR_REPLAY_SLOT_COUNT) {
        return false;
    }
    predicate = &manager->cache_predicates[slot];
    if (manager->cache_family == BRCACHE_FAMILY_GPE && predicate->gpe_program &&
        g_strcmp0(predicate->descriptor, descriptor) == 0) return true;
    binradar_replay_predicate_clear(predicate);
    if (manager->cache_family == BRCACHE_FAMILY_GPE) {
        uint8_t bytes[BRGPE_LIMIT];
        size_t length;
        return brgpe_unhex(descriptor, bytes, sizeof(bytes), &length) &&
            binradar_gpe_predicate(manager, predicate, bytes, length);
    }
    if (descriptor == NULL || descriptor[0] == '\0' ||
        strlen(descriptor) > BRCACHE_MAX_DESCRIPTOR) {
        return false;
    }
    predicate->descriptor = g_strdup(descriptor);
    parsed = manager->cache_family == BRCACHE_FAMILY_GENERIC
        ? binradar_parse_generic_predicate(predicate, descriptor)
        : binradar_parse_cwe_predicate(predicate, descriptor);
    parsed = parsed && binradar_observation_indexes(predicate, manager->observation_count);
    if (parsed && manager->cache_family == BRCACHE_FAMILY_CWE805) {
        parsed = predicate->stack_bytes <= manager->cache_stack_size;
    }
    if (!parsed) binradar_replay_predicate_clear(predicate);
    return parsed;
}

bool binradar_replay_descriptor(BinradarManager *manager, const char *descriptor)
{
    if (manager == NULL || !manager->replay_mode || manager->selector == NULL)
        return false;
    /* Caller descriptors are request-local slots, not manifest candidates.
     * The vector evaluator bounds evaluated ids by the predicate count, so
     * the replay table must at least cover slots 1 and 2.  patch_cnt stays
     * zero: no generation candidate exists. */
    if (manager->cache_predicate_count < BINRADAR_REPLAY_SLOT_COUNT - 1u) {
        manager->cache_predicate_count = BINRADAR_REPLAY_SLOT_COUNT - 1u;
    }
    /* Parse the request once. Slot 2 is populated only from a retained
     * representative during lookup; never parse the candidate there too. */
    if (manager->cache_family != BRCACHE_FAMILY_GPE)
        binradar_replay_predicate_clear(&manager->cache_predicates[2]);
    return binradar_replay_parse(manager, 1, descriptor);
}

/* The parent owns the replay files. Check the original length even for a
 * truncation on a record boundary. Zero means first admission. */
static bool binradar_replay_load_capture(BinradarManager *manager,
                                         const char *path, guint length)
{
    struct stat info;
    size_t offset = 0;
    if (manager == NULL || manager->cache_bytes == NULL || path == NULL)
        return false;
    bool compressed = g_str_has_suffix(path, manager->cache_family == BRCACHE_FAMILY_GPE
        ? ".brgc.zlib" : ".brch.zlib");
    int fd = open(path, O_RDONLY | O_NOFOLLOW | O_NONBLOCK);
    if (fd < 0) return false;
    if (fstat(fd, &info) != 0 || !S_ISREG(info.st_mode) || info.st_size <= 0 ||
        (!compressed && length && info.st_size != length) ||
        (uint64_t)info.st_size > binradar_capture_limit(manager)) {
        close(fd);
        return false;
    }
    GByteArray *stored = compressed ? g_byte_array_new() : manager->cache_bytes;
    g_byte_array_set_size(stored, (guint)info.st_size);
    while (offset < stored->len) {
        ssize_t count = read(fd, stored->data + offset, stored->len - offset);
        if (count < 0 && errno == EINTR) continue;
        if (count <= 0) break;
        offset += (size_t)count;
    }
    close(fd);
    bool ok = offset == stored->len;
    if (compressed) {
        z_stream stream = {0};
        stream.next_in = stored->data;
        stream.avail_in = stored->len;
        g_byte_array_set_size(manager->cache_bytes, 0);
        if (ok && inflateInit(&stream) == Z_OK) {
            uint8_t chunk[65536];
            int status;
            do {
                stream.next_out = chunk;
                stream.avail_out = sizeof(chunk);
                status = inflate(&stream, Z_NO_FLUSH);
                size_t count = sizeof(chunk) - stream.avail_out;
                if (count > binradar_capture_limit(manager) - manager->cache_bytes->len) {
                    ok = false;
                    break;
                }
                g_byte_array_append(manager->cache_bytes, chunk, count);
            } while (status == Z_OK);
            ok = ok && status == Z_STREAM_END && stream.avail_in == 0;
            inflateEnd(&stream);
        } else {
            ok = false;
        }
        g_byte_array_unref(stored);
    }
    return ok && (!length || manager->cache_bytes->len == length);
}

static char *binradar_replay_digest(const BinradarManager *manager)
{
    return g_compute_checksum_for_data(G_CHECKSUM_SHA256,
        manager->cache_bytes->data, manager->cache_bytes->len);
}

/* Validate the complete patch-zero generation stream. Every record must
 * carry the neutral selector and branch, with a supported complete body. */
static bool binradar_replay_check_neutral_capture(const BinradarManager *manager)
{
    size_t offset = 0;
    if (manager->cache_bytes == NULL || manager->cache_bytes->len == 0) return false;
    if (manager->cache_family == BRCACHE_FAMILY_GPE) {
        if (manager->cache_bytes->len < BRGPE_BINDING_SIZE ||
            memcmp(manager->cache_bytes->data, manager->gpe_binding, BRGPE_BINDING_SIZE))
            return false;
        offset = BRGPE_BINDING_SIZE;
    }
    while (offset < manager->cache_bytes->len) {
        BinradarDecodedSnapshot record;
        if (binradar_snapshot_decode(manager, offset, 0, &record) != BRCACHE_CAPTURE_OK ||
            record.header.branch != 0) return false;
        offset += record.size;
    }
    return offset == manager->cache_bytes->len;
}

/* Authenticate the representative and compare the request in one streaming
 * decode. Slot 1 stays parsed across representatives, each of which supplies
 * its own pre-branch states. Exact aliases only revalidate their representative:
 * their candidate equivalence was established by an earlier complete walk. */
/* 0: gap/divergence, 1: complete equality, 2: authenticated prefix trap. */
static int binradar_replay_matches(BinradarManager *manager,
                                    const BinradarReplayRecord *representative,
                                    bool compare_candidate)
{
    size_t offset = 0;
    /* p0 is the reserved neutral baseline, not a family predicate.  In
     * particular the CWE grammar has no p0 descriptor. */
    uint32_t slot = 2;
    if (strcmp(representative->descriptor, manager->cache_family == BRCACHE_FAMILY_GPE
        ? "4750450100" : "p0") == 0 && representative->selected == 0) {
        slot = 0;
    } else if (strcmp(representative->descriptor,
                      manager->cache_predicates[1].descriptor) == 0) {
        slot = 1;
        compare_candidate = false;
    }
    if (manager->cache_bytes == NULL || manager->cache_bytes->len == 0 ||
        (slot == 2 && !binradar_replay_parse(manager, slot,
                                              representative->descriptor))) {
        return false;
    }
    if (manager->cache_family == BRCACHE_FAMILY_GPE) {
        if (manager->cache_bytes->len < BRGPE_BINDING_SIZE ||
            memcmp(manager->cache_bytes->data, manager->gpe_binding, BRGPE_BINDING_SIZE))
            return false;
        offset = BRGPE_BINDING_SIZE;
    }
    int result = 1;
    while (offset < manager->cache_bytes->len) {
        BinradarDecodedSnapshot record;
        int actual, candidate;
        if (binradar_snapshot_decode(manager, offset, representative->selected,
                                     &record) != BRCACHE_CAPTURE_OK ||
            record.header.branch > 1 ||
            !binradar_eval_snapshot(manager, slot, &record, &actual) ||
            actual != (int)record.header.branch) return 0;
        if (compare_candidate && result == 1) {
            if (!binradar_eval_snapshot(manager, 1, &record, &candidate)) return 0;
            if (manager->cache_family == BRCACHE_FAMILY_GPE && candidate == 2) {
                /* Defer rejection until the entire representative authenticates.
                 * Its remaining states must never evaluate this candidate. */
                result = 2;
            } else if (candidate != actual) {
                /* Neither equality nor a trap can be established past divergence. */
                return 0;
            }
        }
        offset += record.size;
    }
    return offset == manager->cache_bytes->len ? result : 0;
}

static char *binradar_replay_capture_path(BinradarManager *manager,
                                          uint32_t mutation, bool compressed)
{
    const char *dir = getenv("BINRADAR_REPLAY_DIR");
    if (dir == NULL || dir[0] != '/') return NULL;
    for (;;) {
        char *path = g_strdup_printf("%s/capture-%08u-%08u.%s%s", dir, mutation,
                                    ++manager->replay_serial,
                                    manager->cache_family == BRCACHE_FAMILY_GPE ? "brgc" : "brch",
                                    compressed ? ".zlib" : "");
        if (!g_file_test(path, G_FILE_TEST_EXISTS)) return path;
        g_free(path);
    }
}

static bool binradar_replay_copy_capture(const char *source, int destination)
{
    int input = open(source, O_RDONLY);
    if (input < 0) return false;
    bool ok = true;
    uint8_t buffer[65536];
    for (;;) {
        ssize_t size = read(input, buffer, sizeof(buffer));
        if (size < 0 && errno == EINTR) continue;
        if (size == 0) break;
        if (size < 0 || binradar_cache_write_exact(destination, buffer, size) != 0) {
            ok = false;
            break;
        }
    }
    close(input);
    return ok;
}

bool binradar_replay_register_capture(BinradarManager *manager,
                                      uint32_t mutation, const char *path,
                                      BinradarReplayOutcome outcome,
                                      bool finding_stopped, bool reusable)
{
    BinradarReplayRecord *record;
    if (manager == NULL || !manager->replay_mode || path == NULL ||
        path[0] != '/' || mutation == 0) {
        return false;
    }
    /* Structural validation is required even when the generation child's
     * external-state audit makes its result ineligible for reuse. */
    manager->gpe_capture_iteration = mutation;
    if (!binradar_replay_load_capture(manager, path, 0) ||
        !binradar_replay_check_neutral_capture(manager)) {
        log_msg("[replay] [retain] [mutation %u] [error capture]\n", mutation);
        return false;
    }
    if (!reusable || !manager->poc_fault_valid ||
        (outcome != BINRADAR_REPLAY_OUTCOME_NORMAL &&
         outcome != BINRADAR_REPLAY_OUTCOME_TARGET_CRASH &&
         outcome != BINRADAR_REPLAY_OUTCOME_OTHER_CRASH)) {
        return true;
    }
    char *owned_path = binradar_replay_capture_path(manager, mutation,
        g_str_has_suffix(path, manager->cache_family == BRCACHE_FAMILY_GPE
            ? ".brgc.zlib" : ".brch.zlib"));
    if (owned_path == NULL ||
        g_mkdir_with_parents(getenv("BINRADAR_REPLAY_DIR"), 0700) != 0) {
        g_free(owned_path);
        return false;
    }
    /* Both names belong to the immutable producer run. Never replace a
     * collision or follow a symlink. Separate mounts need a private copy. */
    if (link(path, owned_path) != 0) {
        if (errno != EXDEV && errno != EOPNOTSUPP && errno != EMLINK) {
            g_free(owned_path);
            return false;
        }
        int fd = open(owned_path, O_WRONLY | O_CREAT | O_EXCL, 0600);
        bool written = fd >= 0 && binradar_replay_copy_capture(path, fd);
        if (fd >= 0 && close(fd) != 0) written = false;
        if (!written) {
            if (fd >= 0) unlink(owned_path);
            g_free(owned_path);
            return false;
        }
    }
    binradar_replay_ensure_owned(manager);
    record = g_new0(BinradarReplayRecord, 1);
    record->mutation = mutation;
    record->length = manager->cache_bytes->len;
    record->sha256 = binradar_replay_digest(manager);
    record->selected = 0;
    record->descriptor = g_strdup(manager->cache_family == BRCACHE_FAMILY_GPE
        ? "4750450100" : "p0");
    record->path = owned_path;
    /* The representative outcome is the real observation of the child that
     * produced this capture; a mutated patch-zero run may itself crash. */
    record->outcome = outcome;
    record->finding_stopped = finding_stopped;
    binradar_replay_record_add(manager, record);
    return true;
}

static void binradar_replay_result(const BinradarReplayRecord *record,
                                    BinradarReplaySource source,
                                    const char *reuse,
                                    BinradarReplayResult *result)
{
    result->source = source;
    result->outcome = record->outcome;
    result->finding_stopped = record->finding_stopped;
    result->capture = g_strdup(record->path);
    result->descriptor = record->descriptor;
    result->selected = record->selected;
    result->reuse = reuse;
    g_strlcpy(result->sha256, record->sha256, sizeof(result->sha256));
}

bool binradar_replay_lookup(BinradarManager *manager, uint32_t mutation,
                            BinradarReplayResult *result)
{
    BinradarReplayRecord *fallback = NULL;
    if (!manager || !result || !manager->poc_fault_valid || !manager->replay_mode ||
        !manager->replay_by_mutation || !manager->cache_predicates)
        return false;
    memset(result, 0, sizeof(*result));
    manager->gpe_capture_iteration = mutation;
    const char *descriptor = manager->cache_predicates[1].descriptor;
    GPtrArray *records = g_hash_table_lookup(manager->replay_by_mutation,
                                            GUINT_TO_POINTER(mutation));
    if (!records || !descriptor) return false;
    char *key = g_strdup_printf("%u:%s", mutation, descriptor);
    BinradarReplayRecord *exact = g_hash_table_lookup(manager->replay_exact, key);
    if (exact != NULL) {
        g_free(key);
        bool valid = binradar_replay_load_capture(manager, exact->path, exact->length) &&
                     binradar_replay_matches(manager, exact, false) == 1;
        if (valid) {
            /* The exact lookup key can be an alias of another program. BRCH
             * labels the lookup; GPE labels the actual representative. */
            bool alias = manager->cache_family == BRCACHE_FAMILY_GPE &&
                         strcmp(exact->descriptor, descriptor) != 0;
            binradar_replay_result(exact, BINRADAR_REPLAY_SOURCE_CACHE,
                alias ? "full-vector-equivalent" : "exact-descriptor", result);
        }
        binradar_cache_reset_child(manager);
        return valid;
    }
    /* Canonical lowering does not promise algebraic equivalence. Evaluate the
     * request over each representative's own complete ordered capture, never
     * carrying a candidate vector between different pre-branch states. */
    for (guint i = 0; i < records->len; i++) {
        BinradarReplayRecord *record = g_ptr_array_index(records, i);
        if (!binradar_replay_load_capture(manager, record->path, record->length))
            continue;
        int match = binradar_replay_matches(manager, record, true);
        if (match == 2) {
            result->source = BINRADAR_REPLAY_SOURCE_CACHE;
            result->outcome = BINRADAR_REPLAY_OUTCOME_UNAVAILABLE;
            result->reason = BINRADAR_REPLAY_REASON_PREDICATE_TRAP;
            g_free(key);
            binradar_cache_reset_child(manager);
            return true;
        }
        if (match == 1) {
            fallback = record;
            break;
        }
    }
    if (fallback != NULL) {
        g_hash_table_insert(manager->replay_exact, key, fallback);
        binradar_replay_result(fallback, BINRADAR_REPLAY_SOURCE_CACHE,
                               "full-vector-equivalent", result);
    } else {
        g_free(key);
    }
    binradar_cache_reset_child(manager);
    return fallback != NULL;
}

static bool binradar_gpe_executed_trap(const BinradarManager *manager,
                                       uint32_t selected, bool *fired)
{
    const GArray *observed = manager->current->patch_results[selected].br_taken;
    bool trapped = false;
    *fired = false;
    /* Only canonical events for the published ID and iteration enter this
     * vector. Branch logging continues after the BRGC writer stops. The
     * caller has also verified the actual descriptor against the selector. */
    for (guint i = 0; observed && i < observed->len; i++) {
        int branch = g_array_index(observed, int, i);
        if (branch == 2) trapped = true;
        if (branch == 1) *fired = true;
        if (trapped && *fired) break;
    }
    return trapped;
}

bool binradar_replay_admit(BinradarManager *manager, uint32_t mutation,
                           uint32_t selected, const char *descriptor,
                           const SnapshotExitInfo *outcome,
                           BinradarReplayResult *result)
{
    BinradarReplayRecord *record;
    GArray *vector = NULL;
    char *path;
    int fd;
    bool written;
    if (result == NULL) return false;
    memset(result, 0, sizeof(*result));
    /* Bind positive trap evidence to the executed request, not a descriptor
     * evaluated over another representative's state or a stale selector. */
    if (manager == NULL || !manager->replay_mode || !manager->cache_enabled ||
        descriptor == NULL || mutation == 0 || selected != 1 ||
        manager->current == NULL || selected > manager->patch_max_id ||
        manager->cache_predicates == NULL ||
        selected > manager->cache_predicate_count ||
        g_strcmp0(manager->cache_predicates[selected].descriptor, descriptor) ||
        manager->selector == NULL || manager->cache_bytes == NULL) {
        return false;
    }
    size_t length = strlen(descriptor);
    if (manager->cache_family == BRCACHE_FAMILY_GPE) {
        gsize raw_length;
        const void *raw = g_bytes_get_data(manager->cache_predicates[selected].gpe_descriptor,
                                           &raw_length);
        if (!raw_length || raw_length > manager->selector->descriptor_capacity ||
            manager->selector_size < offsetof(BinradarPatchSelector, descriptor) + raw_length ||
            manager->selector->descriptor_length != raw_length ||
            manager->selector->patch_id != selected ||
            manager->selector->iteration != mutation ||
            memcmp(manager->selector->descriptor, raw, raw_length)) return false;
        manager->gpe_capture_iteration = mutation;
    } else if (length == 0 || length > BRCACHE_MAX_DESCRIPTOR ||
        manager->selector_size < offsetof(BinradarPatchSelector, descriptor) +
                                      length + 1u ||
        manager->selector->descriptor_capacity <= length ||
        manager->selector->descriptor_length != length ||
        manager->selector->patch_id != selected ||
        manager->selector->iteration != mutation ||
        memcmp(manager->selector->descriptor, descriptor, length + 1u) != 0) {
        return false;
    }
    if (manager->cache_family == BRCACHE_FAMILY_GPE &&
        binradar_gpe_executed_trap(manager, selected, &result->prefix_fired)) {
        result->source = BINRADAR_REPLAY_SOURCE_EXECUTED;
        result->outcome = BINRADAR_REPLAY_OUTCOME_UNAVAILABLE;
        result->reason = BINRADAR_REPLAY_REASON_PREDICATE_TRAP;
        return true;
    }
    if (manager->capture_status != BRCACHE_CAPTURE_OK || manager->line_idx != 0 ||
        manager->cache_bytes->len == 0) {
        log_msg("[replay] [admit-skip] [overflow %d] [line-idx %zu] "
                "[bytes %u]\n", manager->capture_status == BRCACHE_CAPTURE_OVERFLOW,
                manager->line_idx, manager->cache_bytes->len);
        return false;
    }
    /* The real child's text rows must agree with its binary capture and the
     * requested descriptor.  A trap (branch 2) is never reusable. */
    if (!binradar_cache_vector(manager, selected, selected, &vector) ||
        (vector->len == 0 && manager->cache_family != BRCACHE_FAMILY_GPE) ||
        !binradar_cache_observed_matches(
            binradar_cache_result(manager, selected)->br_taken, vector)) {
        log_msg("[replay] [admit-skip] [mutation %u] [reason vector] "
                "[len %u]\n", mutation, vector != NULL ? vector->len : 0);
        if (vector != NULL) g_array_free(vector, TRUE);
        return false;
    }
    for (guint i = 0; manager->cache_family != BRCACHE_FAMILY_GPE && i < vector->len; i++) {
        if (g_array_index(vector, int, i) == 2) {
            g_array_free(vector, TRUE);
            result->source = BINRADAR_REPLAY_SOURCE_EXECUTED;
            result->outcome = BINRADAR_REPLAY_OUTCOME_UNAVAILABLE;
            result->reason = BINRADAR_REPLAY_REASON_PREDICATE_TRAP;
            return true;
        }
    }
    g_array_free(vector, TRUE);
    /* Reuse additionally needs a complete reproducible child outcome and its
     * oracle. These cannot hide independently authenticated positive traps. */
    if (outcome == NULL || !manager->poc_fault_valid || !outcome->valid ||
        (outcome->crashed && !outcome->fault_reference_valid)) {
        return false;
    }
    binradar_replay_ensure_owned(manager);
    GByteArray *stored = binradar_capture_encode(manager->cache_bytes);
    path = binradar_replay_capture_path(manager, mutation, stored != manager->cache_bytes);
    if (path == NULL) {
        log_msg("[replay] [admit-skip] [mutation %u] [reason missing-dir]\n",
                mutation);
        g_byte_array_unref(stored);
        return false;
    }
    if (g_mkdir_with_parents(getenv("BINRADAR_REPLAY_DIR"), 0700) != 0) {
        log_msg("[replay] [admit-skip] [mutation %u] [reason create-dir]\n",
                mutation);
        g_byte_array_unref(stored);
        g_free(path);
        return false;
    }
    fd = open(path, O_WRONLY | O_CREAT | O_EXCL, 0600);
    written = fd >= 0 && binradar_cache_write_exact(fd, stored->data, stored->len) == 0;
    g_byte_array_unref(stored);
    if (fd >= 0 && close(fd) != 0) written = false;
    if (!written) {
        log_msg("[replay] [admit-skip] [mutation %u] [reason write] "
                "[path %s]\n", mutation, path);
        if (fd >= 0) unlink(path);
        g_free(path);
        return false;
    }
    record = g_new0(BinradarReplayRecord, 1);
    record->mutation = mutation;
    record->length = manager->cache_bytes->len;
    record->sha256 = binradar_replay_digest(manager);
    record->selected = selected;
    record->descriptor = g_strdup(descriptor);
    record->path = path;
    record->finding_stopped = outcome->finding_stopped != 0;
    record->outcome = !outcome->crashed
        ? BINRADAR_REPLAY_OUTCOME_NORMAL
        : binradar_matches_poc(manager, outcome)
            ? BINRADAR_REPLAY_OUTCOME_TARGET_CRASH
            : BINRADAR_REPLAY_OUTCOME_OTHER_CRASH;
    binradar_replay_record_add(manager, record);
    g_hash_table_insert(manager->replay_exact,
                        g_strdup_printf("%u:%s", mutation, descriptor),
                        record);
    /* Replay adds representatives, not retained mutation plans. */
    binradar_replay_result(record, BINRADAR_REPLAY_SOURCE_EXECUTED,
                           "fresh", result);
    return true;
}

void binradar_replay_release(BinradarManager *manager)
{
    if (manager == NULL) return;
    if (manager->replay_exact != NULL)
        g_hash_table_destroy(manager->replay_exact);
    if (manager->replay_by_mutation != NULL)
        g_hash_table_destroy(manager->replay_by_mutation);
    if (manager->replay_records != NULL)
        g_ptr_array_free(manager->replay_records, TRUE);
    manager->replay_exact = NULL;
    manager->replay_by_mutation = NULL;
    manager->replay_records = NULL;
    if (manager->replay_predicates != NULL) {
        for (uint32_t slot = 0; slot < BINRADAR_REPLAY_SLOT_COUNT; slot++)
            binradar_replay_predicate_clear(&manager->replay_predicates[slot]);
        g_free(manager->replay_predicates);
        manager->replay_predicates = NULL;
    }
    if (manager->replay_current != NULL) {
        for (uint32_t patch = 0; patch <= 1; patch++) {
            GArray *branches = manager->replay_current->patch_results[patch].br_taken;
            if (branches != NULL) g_array_free(branches, TRUE);
        }
        g_free(manager->replay_current->patch_results);
        g_free(manager->replay_current);
        manager->replay_current = NULL;
    }
    manager->retained_mutations = 0;
}
