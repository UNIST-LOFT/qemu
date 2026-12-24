/* Dedicated, bounded, concrete observation analysis.  No solver or replay ABI. */
#include "qemu/osdep.h"
#include "cpu.h"
#include "qemu.h"
#include "tcg-op.h"
#include "exec/helper-proto.h"
#include "exec/exec-all.h"
#include "observation-analysis.h"
#include "provenance.h"
#include "sem-events.h"
#include "tcg/symbolic/symbolic-instrumentation.h"
#include "syscall_nr.h"
#include <zlib.h>
#include <stdio_ext.h>

/* Exported by the existing symbolic TCG helper registry. */
const char *tcg_find_helper(TCGContext *s, uintptr_t value);

#define OBS_QUARANTINE 2048
#define OBS_OBJECTS 65536u
#define OBS_SEGMENTS 4096u
#define OBS_SAMPLE 4096u
#define OBS_BYTES (8u * 1024u * 1024u)
#define OBS_DESCRIPTOR_CHUNK 256u
#define OBS_VISITS 16
#define OBS_EVENT_BYTES (256u * 1024u * 1024u)
#define OBS_TEMP_END (16 + TCG_MAX_TEMPS)
#define OBS_HIDDEN_BASE OBS_TEMP_END
#define OBS_SAVED_BASE (OBS_HIDDEN_BASE + (sizeof(CPUX86State) + 7) / 8)
#define OBS_DEPS 65536
#define OBS_SOURCES 16
#define OBS_INIT_PAGE 4096

bool observation_analysis_enabled;
typedef struct ObsCompressed {
    z_stream stream;
    GString *bytes;
    size_t limit;
    bool dirty, overflow;
} ObsCompressed;

static FILE *trace, *trace_output;
static ObsCompressed event_buffer;
static GString *events;
static size_t max_trace_bytes = OBS_EVENT_BYTES, header_bytes;
static size_t snapshot_compressed_bytes, payload_compressed_bytes;
#define OBS_TERMINAL_BYTES 16384u
static bool full_active, deactivation_pending, instrumentation_retired;
static bool window_suspend_pending, full_ever_activated;
static bool captured_visit, stop_at_finding, exit_at_finding, finding_suspended;
static bool finding_stop_completed;
static uint64_t snapshot_stride = 1, required_hit = UINT64_MAX;
static target_ulong patch_pc, image_bias, code_start, code_end, data_start, data_end;
static unsigned event_count, max_events = 2000000, branch_count;
static target_ulong target_fault_pc;
static bool snapshot_only, oracle_only;
static unsigned saved_epoch = 1;
static bool saved_used[OBS_DEPS - OBS_SAVED_BASE];
static ObservationArgs *active_args;
static unsigned model_address_mask, model_size_mask;
static size_t shadow_bytes, max_shadow_bytes = OBS_BYTES;
static unsigned max_objects = OBS_OBJECTS;
static uint64_t hit_id;
static size_t snapshot_bytes;
static uint64_t total_visits, snapshot_encodes;
static bool hit, ended, faulted_window;
static const char *failure, *hard_failure;
static bool defined[OBS_DEPS];
/* Patch live-ins, unknowns and loads are never dependency-free. Only scalar
 * producers whose entire pre-operation input set has this proof may compact. */
static bool dependency_free[OBS_DEPS];
/* One proof bit per scalar bit; partial-register writes must not lose a
 * known low byte merely because preserved upper bytes are uninitialized. */
static uint64_t value_initialized[OBS_DEPS];
static target_ulong current_pc;
static int allocator_kind;
static target_ulong allocator_old;
static unsigned bound_args[3], saved_next = OBS_SAVED_BASE;
static bool globals_initialized = true;
typedef struct ObsImageRange {
    target_ulong base, end;
} ObsImageRange;
static GArray *image_ranges;
static GHashTable *init_pages;

#define OBS_INIT_RANGES 4
#define OBS_OBJECT_PAGE 512u
#define OBS_INLINE_BYTES (OBS_INIT_RANGES * sizeof(ObsInitRange))
/* Charge fixed inline storage and conservative hash storage as well as bits. */
#define OBS_INIT_TABLE_BYTES 256u
#define OBS_INIT_PAGE_BYTES (OBS_OBJECT_PAGE / 8 + 64u)
typedef struct ObsInitRange {
    target_ulong lo, hi;
} ObsInitRange;
typedef struct ObsObject {
    target_ulong base, size, pc;
    uint64_t id;
    uint32_t gen;
    bool live, lifetime_known, init_default, init_small;
    /* The default applies only to this prefix. Realloc extensions are false
     * without materializing a shadow proportional to the new extent. */
    target_ulong init_extent;
    unsigned init_count;
    union {
        ObsInitRange init[OBS_INIT_RANGES];
        uint8_t small_bits[OBS_INLINE_BYTES];
    };
    /* Object-relative exception bits, promoted lazily after four intervals.
     * Ownership is unique; snapshot metadata never borrows this table. */
    GHashTable *init_bitmap;
} ObsObject;
static GHashTable *live_objects;
static GSequence *object_index;
static GQueue freed_objects = G_QUEUE_INIT;
static ObsObject *object_cache;
static ObsObject *realloc_source;

static size_t bitmap_bytes(target_ulong size)
{
    return size / 8 + !!(size & 7);
}

static void release_bitmap(ObsObject *o)
{
    if (o->init_bitmap) {
        shadow_bytes -= OBS_INIT_TABLE_BYTES +
                        (size_t)g_hash_table_size(o->init_bitmap) * OBS_INIT_PAGE_BYTES;
        g_hash_table_destroy(o->init_bitmap);
        o->init_bitmap = NULL;
    }
    o->init_count = 0;
    o->init_small = false;
}

static gint object_compare(gconstpointer a, gconstpointer b, gpointer unused)
{
    const ObsObject *x = a, *y = b;
    (void)unused;
    return (x->base > y->base) - (x->base < y->base);
}

typedef enum ObsOpKind { O_INSN, O_DEF, O_PARALLEL, O_LOAD, O_STORE, O_BRANCH, O_DIV, O_BAD, O_CPU_HELPER } ObsOpKind;
typedef enum ObsInitKind {
    I_GENERIC, I_MOVE, I_ZEXT, I_SEXT, I_EXTRACT, I_SEXTRACT, I_DEPOSIT,
    I_AND, I_OR, I_XOR, I_SHL, I_SHR, I_SAR, I_DIV, I_ENV_LOAD, I_ENV_STORE,
    I_HELPER
} ObsInitKind;
typedef struct ObsOp {
    target_ulong pc;
    unsigned kind, dst, count, src[OBS_SOURCES], width, cond;
    unsigned nout, out[OBS_SOURCES];
    unsigned init_kind, init_start, init_length;
    uint64_t *src_bits, *result_bits;
    const char *opcode, *helper;
    bool sign, word32, all_regs, all_mem, lifetime, initialized_outputs;
} ObsOp;
typedef struct ObsDescriptorChunk {
    struct ObsDescriptorChunk *next;
    ObsOp ops[OBS_DESCRIPTOR_CHUNK];
} ObsDescriptorChunk;
static ObsDescriptorChunk *descriptor_chunks;
static unsigned descriptor_count;

typedef struct ObsSegment {
    target_ulong offset, size;
} ObsSegment;
typedef struct ObsObjectIdentity {
    target_ulong pc;
    uint64_t id;
    uint32_t gen;
    bool live, lifetime_known;
} ObsObjectIdentity;
typedef struct ObsRegion {
    const char *kind;
    target_ulong base, size, captured;
    uint64_t payload_id;
    ObsObjectIdentity object;
    GArray *segments;
} ObsRegion;
typedef struct ObsPayload {
    char digest[65];
    uint64_t id;
    unsigned refs;
    bool published;
    GString *encoded;
} ObsPayload;
static GHashTable *interned_payloads;
static uint64_t next_payload_id;

typedef struct ObsSnapshot {
    uint64_t id, regs[16];
    size_t bytes;
    GArray *regions;
    GPtrArray *payloads;
    GString *encoded;
    unsigned fixed_bases[6], fixed_count, segment_count, heap_start, heap_end;
    bool partial, dense;
} ObsSnapshot;
static ObsSnapshot *snapshots[OBS_VISITS];
static unsigned snapshot_count;
static const ObsOp *pending_access;
static target_ulong pending_addr;
static bool pending_valid;
static const ObsOp *last_access;
static target_ulong last_addr;
static bool have_finding;
static ProvFindingRecord admitted_finding;
static size_t finding_end;
static const char *finding_failure;
static bool have_terminal_signal, terminal_signal_seen, writing_fault;
static int terminal_sig;
static target_ulong terminal_pc, terminal_actual_pc;
static unsigned finding_sources[OBS_SOURCES], finding_source_count;
static unsigned finding_addr_sources[OBS_SOURCES], finding_addr_count;
static unsigned finding_size_sources[OBS_SOURCES], finding_size_count;
static bool modeled_body, external_pending, executing_main;
static bool model_effects = true;
static bool main_entry_armed, main_entry_pending;
static target_ulong main_callback_pc, main_argc, main_argv;
typedef struct ObsStdio {
    target_ulong read_base, read_size, input_base, input_size, dst, capacity;
    ObservationArgs deps;
    bool loaded;
} ObsStdio;
static GArray *stdio_frames;
static void stdio_load(target_ulong addr, target_ulong size);
static bool stdio_store(target_ulong addr, target_ulong size);

static bool window_failed(void)
{
    return !faulted_window && failure && !strcmp(failure, "window_overflow");
}

static void reject_fault_window(void)
{
    if (failure && !strcmp(failure, "window_overflow")) {
        /* A real first finding owns this refused visit. A later patch cannot
         * replace that first-fault history with a different finding. */
        faulted_window = true;
        window_suspend_pending = false;
        if (full_active) deactivation_pending = true;
        else if (full_ever_activated) instrumentation_retired = true;
    }
}

static bool collector_stopped(void)
{
    return ended || (failure && (!window_failed() || have_finding)) ||
           (have_finding && (snapshot_only || oracle_only || finding_suspended));
}

static target_ulong normalized(target_ulong pc)
{
    return pc >= code_start && pc < code_end ? pc - image_bias : pc;
}

/* Diagnostic-only, first-occurrence records deliberately live outside all
 * snapshot/event rewind state. No guest payloads or dynamically sized output. */
#define OBS_DIAGNOSTIC_LINE 2048u
#define OBS_DIAGNOSTIC_TOTAL 8192u
typedef enum ObsDiagnosticKind {
    D_START, D_PATCH, D_CANDIDATE, D_ADMITTED, D_REFUSAL, D_FINISH, D_PUBLISHED
} ObsDiagnosticKind;
static const char *const diagnostic_kinds[] = {
    "start", "patch", "finding_candidate", "finding_admitted", "refusal",
    "finish", "published"
};
static FILE *diagnostic_output;
static gint64 diagnostic_start;
static unsigned diagnostic_seen;
static size_t diagnostic_bytes;
typedef struct ObsDiagnosticRow {
    char bytes[OBS_DIAGNOSTIC_LINE];
    size_t used;
    bool valid;
} ObsDiagnosticRow;
typedef struct ObsRefusalOperands {
    uint64_t global_bytes, stack_bytes, heap_bytes, projected_bytes;
    uint64_t requested_bytes, realloc_credit_bytes;
    uint64_t encoded_bytes, encoded_limit_bytes;
    uint64_t object_id, generation, object_base, object_size, object_site;
    bool bitmap_oversize, shadow_exhausted, address_wrap;
} ObsRefusalOperands;

static void diagnostic_error(void)
{
    fprintf(stderr, "observation-analysis: diagnostics-write-failed\n");
    if (diagnostic_output) fclose(diagnostic_output);
    diagnostic_output = NULL;
}

static void diagnostic_append(ObsDiagnosticRow *row, const char *format, ...)
    GCC_FMT_ATTR(2, 3);
static void diagnostic_append(ObsDiagnosticRow *row, const char *format, ...)
{
    if (!row->valid) return;
    va_list ap;
    va_start(ap, format);
    int n = vsnprintf(row->bytes + row->used, sizeof(row->bytes) - row->used,
                      format, ap);
    va_end(ap);
    if (n < 0 || (size_t)n >= sizeof(row->bytes) - row->used) {
        row->valid = false;
        return;
    }
    row->used += n;
}

static bool diagnostic_begin(ObsDiagnosticRow *row, ObsDiagnosticKind kind)
{
    if (!diagnostic_output || (diagnostic_seen & (1u << kind))) return false;
    diagnostic_seen |= 1u << kind;
    row->used = 0;
    row->valid = true;
    diagnostic_append(row, "{\"schema_version\":1,\"kind\":\"%s\",\"elapsed_us\":%"
                      PRId64, diagnostic_kinds[kind],
                      kind == D_START ? (int64_t)0 :
                      (int64_t)MAX((gint64)0, g_get_monotonic_time() - diagnostic_start));
    return true;
}

static void diagnostic_string(ObsDiagnosticRow *row, const char *name,
                              const char *value)
{
    diagnostic_append(row, ",\"%s\":\"", name);
    for (unsigned i = 0; value && value[i] && i < 128; i++) {
        unsigned char c = value[i];
        if (c == '"' || c == '\\') diagnostic_append(row, "\\%c", c);
        else if (c < 32 || c >= 127) diagnostic_append(row, "\\u%04x", c);
        else diagnostic_append(row, "%c", c);
    }
    diagnostic_append(row, "\"");
}

static void diagnostic_end(ObsDiagnosticRow *row)
{
    diagnostic_append(row, "}\n");
    if (!row->valid || row->used > OBS_DIAGNOSTIC_TOTAL - diagnostic_bytes) {
        diagnostic_error();
        return;
    }
    if (fwrite(row->bytes, 1, row->used, diagnostic_output) != row->used ||
        fflush(diagnostic_output) || ferror(diagnostic_output)) {
        diagnostic_error();
        return;
    }
    diagnostic_bytes += row->used;
}

static void diagnostic_pc(ObsDiagnosticKind kind, target_ulong pc)
{
    ObsDiagnosticRow row;
    if (!diagnostic_begin(&row, kind)) return;
    diagnostic_append(&row, ",\"pc\":%" PRIu64, (uint64_t)normalized(pc));
    if (kind == D_ADMITTED)
        diagnostic_append(&row, ",\"event_count\":%u,\"finding_end_bytes\":%zu",
                          event_count, finding_end);
    diagnostic_end(&row);
}

static void diagnostic_refusal(const char *reason, const char *resource,
                               const char *detail, target_ulong pc,
                               const ObsRefusalOperands *operands)
{
    ObsDiagnosticRow row;
    if (!diagnostic_begin(&row, D_REFUSAL)) return;
    diagnostic_string(&row, "reason", reason);
    diagnostic_string(&row, "resource", resource);
    diagnostic_string(&row, "detail", detail);
    diagnostic_append(&row, ",\"pc\":%" PRIu64 ",\"event_count\":%u,\"event_limit\":%u"
                      ",\"finding_admitted\":%s,\"finding_end_bytes\":%zu"
                      ",\"descriptor_count\":%u,\"visits\":%" PRIu64
                      ",\"retained_snapshots\":%u,\"snapshot_bytes\":%zu"
                      ",\"snapshot_compressed_bytes\":%zu,\"event_bytes\":%zu"
                      ",\"trace_limit_bytes\":%zu,\"shadow_bytes\":%zu"
                      ",\"shadow_limit_bytes\":%zu,\"live_objects\":%u"
                      ",\"object_limit\":%u,\"init_pages\":%u",
                      (uint64_t)normalized(pc), event_count, max_events,
                      have_finding ? "true" : "false", finding_end,
                      descriptor_count, total_visits, snapshot_count, snapshot_bytes,
                      snapshot_compressed_bytes, events ? events->len : 0,
                      max_trace_bytes, shadow_bytes, max_shadow_bytes,
                      live_objects ? g_hash_table_size(live_objects) : 0, max_objects,
                      init_pages ? g_hash_table_size(init_pages) : 0);
    if (operands) {
        const ObsRefusalOperands *o = operands;
        diagnostic_append(&row, ",\"requested_bytes\":%" PRIu64, o->requested_bytes);
        if (!strcmp(resource, "trace"))
            diagnostic_append(&row, ",\"encoded_bytes\":%" PRIu64
                              ",\"encoded_limit_bytes\":%" PRIu64,
                              o->encoded_bytes, o->encoded_limit_bytes);
        else
            diagnostic_append(&row, ",\"object_base\":%" PRIu64, o->object_base);
        if (!strcmp(resource, "snapshot"))
            diagnostic_append(&row, ",\"global_bytes\":%" PRIu64
                              ",\"stack_bytes\":%" PRIu64 ",\"heap_bytes\":%" PRIu64
                              ",\"projected_bytes\":%" PRIu64 ",\"snapshot_limit_bytes\":%u",
                              o->global_bytes, o->stack_bytes, o->heap_bytes,
                              o->projected_bytes, OBS_BYTES);
        if (!strcmp(resource, "shadow") && strcmp(detail, "init-page-shadow"))
            diagnostic_append(&row, ",\"bitmap_oversize\":%s,\"shadow_exhausted\":%s"
                              ",\"address_wrap\":%s,\"realloc_credit_bytes\":%" PRIu64,
                              o->bitmap_oversize ? "true" : "false",
                              o->shadow_exhausted ? "true" : "false",
                              o->address_wrap ? "true" : "false", o->realloc_credit_bytes);
        if (strcmp(resource, "trace") && strcmp(detail, "init-page-shadow"))
            diagnostic_append(&row, ",\"object_id\":%" PRIu64 ",\"generation\":%" PRIu64
                              ",\"object_size\":%" PRIu64 ",\"object_site\":%" PRIu64,
                              o->object_id, o->generation, o->object_size, o->object_site);
    }
    diagnostic_end(&row);
}

static void diagnostic_terminal(ObsDiagnosticKind kind)
{
    ObsDiagnosticRow row;
    if (!diagnostic_begin(&row, kind)) return;
    diagnostic_string(&row, "status", failure ? failure : "ok");
    if (kind == D_FINISH)
        diagnostic_append(&row, ",\"finding_admitted\":%s,\"event_count\":%u"
                          ",\"event_bytes\":%zu,\"visits\":%" PRIu64
                          ",\"snapshot_encodes\":%" PRIu64 ",\"shadow_bytes\":%zu"
                          ",\"retained_payloads\":%u,\"payload_compressed_bytes\":%zu"
                          ",\"instrumentation_retired\":%s",
                          have_finding ? "true" : "false", event_count,
                          events->len, total_visits, snapshot_encodes, shadow_bytes,
                          interned_payloads ? g_hash_table_size(interned_payloads) : 0,
                          payload_compressed_bytes, instrumentation_retired ? "true" : "false");
    diagnostic_end(&row);
}

void observation_analysis_unsupported(const char *reason)
{
    if (observation_analysis_enabled) {
        diagnostic_refusal(reason, !strcmp(reason, "trace-byte-capacity") ? "trace" : "other",
                           reason, current_pc, NULL);
        if (!strcmp(reason, "unsupported-process-or-thread-transition"))
            hard_failure = reason;
        if (hard_failure) failure = hard_failure;
        else if (!failure || window_failed()) failure = reason;
        if (!window_failed() || have_finding) {
            if (full_active) {
                deactivation_pending = true;
                window_suspend_pending = false;
            } else if (full_ever_activated) {
                instrumentation_retired = true;
                window_suspend_pending = false;
            }
        } else if (full_active) {
            /* A recoverable window overflow only needs lightweight
             * instrumentation until a later patch restarts full capture. */
            window_suspend_pending = true;
        }
    }
}

/* Each retained window is already gzip-compressed. A closed member is an
 * exact rewind point for a deferred finding; no uncompressed window or copy
 * of zlib's dictionary is needed. JSON/hex is streamed through bounded scratch. */
static void compressed_init(ObsCompressed *c, size_t limit)
{
    c->bytes = g_string_new(NULL);
    c->limit = limit;
    if (deflateInit2(&c->stream, Z_BEST_SPEED, Z_DEFLATED,
                     15 + 16, 8, Z_DEFAULT_STRATEGY) != Z_OK) {
        fprintf(stderr, "observation-analysis: gzip-init-failed\n");
        exit(1);
    }
}

static bool compressed_pump(ObsCompressed *c, int flush)
{
    unsigned char output[16384];
    int result;
    do {
        c->stream.next_out = output;
        c->stream.avail_out = sizeof(output);
        result = deflate(&c->stream, flush);
        size_t written = sizeof(output) - c->stream.avail_out;
        if ((result != Z_OK && result != Z_STREAM_END) ||
            c->bytes->len > c->limit || written > c->limit - c->bytes->len) {
            const ObsRefusalOperands operands = {
                .requested_bytes = written, .encoded_bytes = c->bytes->len,
                .encoded_limit_bytes = c->limit
            };
            diagnostic_refusal(c == &event_buffer ? "window_overflow" : "trace-byte-capacity",
                               c == &event_buffer ? "event" : "trace",
                               c == &event_buffer ? "event-buffer" : "encoded-byte-capacity",
                               current_pc, &operands);
            c->overflow = true;
            return false;
        }
        g_string_append_len(c->bytes, (const char *)output, written);
    } while (c->stream.avail_in ||
             (flush == Z_FINISH && result != Z_STREAM_END));
    return true;
}

static ssize_t compressed_write(void *opaque, const char *bytes, size_t size)
{
    ObsCompressed *c = opaque;
    if (!c->overflow) {
        c->dirty = true;
        c->stream.next_in = (unsigned char *)bytes;
        c->stream.avail_in = size;
        compressed_pump(c, Z_NO_FLUSH);
    }
    return size;
}

static void compressed_rewind(ObsCompressed *c, size_t end)
{
    /* The stdio tail belongs to the discarded continuation/window too. A
     * finding cursor is installed only after compressed_seal flushes it. */
    if (c == &event_buffer && trace) __fpurge(trace);
    deflateReset(&c->stream);
    g_string_truncate(c->bytes, end);
    c->dirty = c->overflow = false;
}

static bool compressed_seal(ObsCompressed *c)
{
    if (c == &event_buffer && trace && fflush(trace)) {
        observation_analysis_unsupported("trace-write-failed");
        return false;
    }
    if (c->overflow) return false;
    if (c->dirty) {
        c->stream.next_in = NULL;
        c->stream.avail_in = 0;
        if (!compressed_pump(c, Z_FINISH)) return false;
        deflateReset(&c->stream);
        c->dirty = false;
    }
    return true;
}

static void compressed_destroy(ObsCompressed *c)
{
    deflateEnd(&c->stream);
    g_string_free(c->bytes, true);
}

static FILE *compressed_file(ObsCompressed *c)
{
    cookie_io_functions_t io = {.write = compressed_write};
    FILE *out = fopencookie(c, "w", io);
    if (!out) { perror("observation-analysis gzip buffer"); exit(1); }
    setvbuf(out, NULL, _IOFBF, 16384);
    return out;
}

static size_t event_limit(void)
{
    size_t reserved = header_bytes + snapshot_compressed_bytes +
                      payload_compressed_bytes + OBS_TERMINAL_BYTES;
    return reserved < max_trace_bytes ? max_trace_bytes - reserved : 0;
}

static ssize_t event_write(void *opaque, const char *bytes, size_t size)
{
    (void)opaque;
    if (failure) return size;
    event_buffer.limit = event_limit() + (writing_fault ? OBS_TERMINAL_BYTES / 2 : 0);
    compressed_write(&event_buffer, bytes, size);
    if (event_buffer.overflow) observation_analysis_unsupported("window_overflow");
    return size;
}

static bool event(void)
{
    if (!hit || ended || snapshot_only || oracle_only || failure) return false;
    if (++event_count > max_events || event_buffer.overflow) {
        diagnostic_refusal("window_overflow", "event",
                           event_count > max_events ? "event-limit" : "event-buffer",
                           current_pc, NULL);
        observation_analysis_unsupported("window_overflow");
        return false;
    }
    return true;
}

static void ids(const unsigned *src, unsigned count)
{
    fputc('[', trace);
    for (unsigned i = 0; i < count; i++) fprintf(trace, "%s%u", i ? "," : "", src[i]);
    fputc(']', trace);
}

static void invalidate_initialized(target_ulong addr, target_ulong size, bool all);

static void diagnostic(const char *value)
{
    fputc('"', trace);
    for (unsigned i = 0; value && value[i] && i < 96; i++) {
        unsigned char c = value[i];
        if (c == '"' || c == '\\') fprintf(trace, "\\%c", c);
        else if (c < 32 || c >= 127) fprintf(trace, "\\u%04x", c);
        else fputc(c, trace);
    }
    fputc('"', trace);
}

static void unknown_at(target_ulong pc, const char *reason,
                       const unsigned *regs, unsigned nregs,
                       target_ulong addr, target_ulong size,
                       bool all_regs, bool all_mem, bool lifetime,
                       const char *opcode, const char *helper)
{
    if (!observation_analysis_enabled || oracle_only || collector_stopped()) return;
    /* Unbounded prefix uncertainty is not evidence of a write or retirement.
     * Actual bounded mapping changes remain authoritative before the patch. */
    if (!hit) all_mem = false;
    if (!size) lifetime = false;
    if (nregs > OBS_SOURCES || (!lifetime && size > OBS_BYTES) || addr + size < addr) {
        observation_analysis_unsupported("unknown-effect-capacity");
        return;
    }
    for (unsigned i = 0; i < nregs; i++) {
        if (regs[i] >= OBS_DEPS) {
            observation_analysis_unsupported("dependency-capacity");
            return;
        }
        defined[regs[i]] = true;
        dependency_free[regs[i]] = false;
        value_initialized[regs[i]] = false;
    }
    if (all_regs) {
        memset(defined, 1, OBS_TEMP_END * sizeof(*defined));
        memset(dependency_free, 0, OBS_SAVED_BASE * sizeof(*dependency_free));
        memset(value_initialized, 0, OBS_TEMP_END * sizeof(*value_initialized));
    }
    invalidate_initialized(addr, size, all_mem);
    if (lifetime && size) {
        ObsObject key = {.base = addr};
        GSequenceIter *it = g_sequence_search(object_index, &key, object_compare, NULL);
        if (!g_sequence_iter_is_begin(it)) it = g_sequence_iter_prev(it);
        for (; !g_sequence_iter_is_end(it); it = g_sequence_iter_next(it)) {
            ObsObject *o = g_sequence_get(it);
            if (o->base >= addr && o->base - addr >= size) break;
            if (addr < o->base + o->size && o->base < addr + size)
                o->lifetime_known = false;
        }
        for (GList *it = freed_objects.head; it; it = it->next) {
            ObsObject *o = it->data;
            if (!size || (addr < o->base + o->size && o->base < addr + size))
                o->lifetime_known = false;
        }
    }
    if (!event()) return;
    fprintf(trace, "{\"kind\":\"unknown\",\"pc\":%" PRIu64 ",\"reason\":", (uint64_t)normalized(pc));
    diagnostic(reason && *reason ? reason : "unknown-effect");
    fprintf(trace, ",\"regs\":"); ids(regs, nregs);
    fprintf(trace, ",\"mem\":[");
    if (size) fprintf(trace, "{\"addr\":%" PRIu64 ",\"size\":%" PRIu64 "}", (uint64_t)addr, (uint64_t)size);
    fprintf(trace, "],\"all_regs\":%s,\"all_mem\":%s,\"lifetime\":%s",
            all_regs ? "true" : "false", all_mem ? "true" : "false", lifetime ? "true" : "false");
    if (opcode) { fprintf(trace, ",\"opcode\":"); diagnostic(opcode); }
    if (helper) { fprintf(trace, ",\"helper\":"); diagnostic(helper); }
    fprintf(trace, "}\n");
}

void observation_analysis_unknown(const char *reason, const unsigned *regs,
                                  unsigned nregs, target_ulong addr,
                                  target_ulong size, bool all_regs,
                                  bool all_mem, bool lifetime)
{
    unknown_at(current_pc, reason, regs, nregs, addr, size,
               all_regs, all_mem, lifetime, NULL, NULL);
}

static void need(const ObsOp *op)
{
    if (!hit || snapshot_only || oracle_only) return;
    for (unsigned i = 0; i < op->count; i++) {
        unsigned dep = op->src[i];
        if (dep >= OBS_DEPS) {
            observation_analysis_unsupported("dependency-capacity");
            return;
        }
        if (!defined[dep]) {
            value_initialized[dep] = false;
            unknown_at(op->pc, "undefined-scratch-live-in", &dep, 1,
                       0, 0, false, false, false, op->opcode, op->helper);
        }
    }
}

static ObsObject *object_at(target_ulong addr)
{
    if (object_cache && addr >= object_cache->base &&
        addr - object_cache->base < object_cache->size) return object_cache;
    /* GLib search allocates a temporary sequence node. Stack/global bytes
     * and an empty heap need no tree search at all; derive bounds from the
     * current index so allocation/free cannot leave a stale negative cache. */
    GSequenceIter *first = g_sequence_get_begin_iter(object_index);
    if (g_sequence_iter_is_end(first) || addr < ((ObsObject *)g_sequence_get(first))->base)
        return NULL;
    ObsObject *last = g_sequence_get(g_sequence_iter_prev(g_sequence_get_end_iter(object_index)));
    if (addr >= last->base && addr - last->base >= last->size) return NULL;
    ObsObject key = {.base = addr};
    GSequenceIter *it = g_sequence_search(object_index, &key, object_compare, NULL);
    if (g_sequence_iter_is_begin(it)) return NULL;
    ObsObject *o = g_sequence_get(g_sequence_iter_prev(it));
    if (addr < o->base || addr - o->base >= o->size) return NULL;
    return object_cache = o;
}

/* Only ELF data and observed successful writes establish initialization.
 * Readability, including mapped stack bytes, is not an initialization proof. */
static uint8_t *init_page(target_ulong addr, bool create)
{
    target_ulong base = addr & ~((target_ulong)OBS_INIT_PAGE - 1);
    gpointer key = (gpointer)(uintptr_t)(base / OBS_INIT_PAGE + 1);
    uint8_t *bits = g_hash_table_lookup(init_pages, key);
    if (!bits && create) {
        if (OBS_INIT_PAGE / 8 > max_shadow_bytes - shadow_bytes) {
            const ObsRefusalOperands operands = {
                .requested_bytes = OBS_INIT_PAGE / 8, .object_base = base
            };
            diagnostic_refusal("initialization-shadow-capacity", "shadow",
                               "init-page-shadow", current_pc, &operands);
            observation_analysis_unsupported("initialization-shadow-capacity");
            return NULL;
        }
        bits = g_malloc0(OBS_INIT_PAGE / 8);
        shadow_bytes += OBS_INIT_PAGE / 8;
        if (globals_initialized && image_ranges) {
            for (unsigned i = 0; i < image_ranges->len; i++) {
                ObsImageRange r = g_array_index(image_ranges, ObsImageRange, i);
                target_ulong lo = MAX(base, r.base), hi = MIN(base + OBS_INIT_PAGE, r.end);
                for (target_ulong a = lo; a < hi; a++) bits[(a - base) >> 3] |= 1u << (a & 7);
            }
        }
        g_hash_table_insert(init_pages, key, bits);
    }
    return bits;
}

static bool shadow_charge(size_t bytes)
{
    if (bytes <= max_shadow_bytes - shadow_bytes) {
        shadow_bytes += bytes;
        return true;
    }
    const ObsRefusalOperands operands = {
        .requested_bytes = bytes, .shadow_exhausted = true
    };
    diagnostic_refusal("initialization-shadow-capacity", "shadow",
                       "fragmented-object-shadow", current_pc, &operands);
    observation_analysis_unsupported("initialization-shadow-capacity");
    return false;
}

static void assign_bits(uint8_t *bits, unsigned lo, unsigned hi, bool value)
{
    while (lo < hi && (lo & 7)) {
        uint8_t mask = 1u << (lo & 7);
        if (value) bits[lo >> 3] |= mask;
        else bits[lo >> 3] &= ~mask;
        lo++;
    }
    unsigned bytes = (hi - lo) / 8;
    if (bytes) memset(bits + lo / 8, value ? 255 : 0, bytes);
    lo += bytes * 8;
    while (lo < hi) {
        uint8_t mask = 1u << (lo & 7);
        if (value) bits[lo >> 3] |= mask;
        else bits[lo >> 3] &= ~mask;
        lo++;
    }
}

static bool object_page_empty(const uint8_t *bits)
{
    static const uint8_t zero[OBS_OBJECT_PAGE / 8];
    return !memcmp(bits, zero, sizeof(zero));
}

static void object_bitmap_range(ObsObject *o, target_ulong lo,
                                 target_ulong hi, bool exception)
{
    if (lo >= hi) return;
    /* Resetting a large default span touches existing pages only. Small
     * clears use direct lookups, never a scan of all fragmented pages. */
    if (!exception) {
        target_ulong first = lo / OBS_OBJECT_PAGE, last = (hi - 1) / OBS_OBJECT_PAGE;
        if (last - first < g_hash_table_size(o->init_bitmap)) {
            for (target_ulong page = first; page <= last; page++) {
                uint8_t *bits = g_hash_table_lookup(o->init_bitmap,
                    (gpointer)(uintptr_t)(page + 1));
                if (!bits) continue;
                target_ulong base = page * OBS_OBJECT_PAGE;
                assign_bits(bits, MAX(lo, base) - base,
                            MIN(hi - base, (target_ulong)OBS_OBJECT_PAGE), false);
                if (object_page_empty(bits)) {
                    g_hash_table_remove(o->init_bitmap, (gpointer)(uintptr_t)(page + 1));
                    shadow_bytes -= OBS_INIT_PAGE_BYTES;
                }
            }
        } else {
            GHashTableIter it;
            gpointer key, value;
            g_hash_table_iter_init(&it, o->init_bitmap);
            while (g_hash_table_iter_next(&it, &key, &value)) {
                target_ulong base = ((uintptr_t)key - 1) * OBS_OBJECT_PAGE;
                if (base >= hi || (lo >= base && lo - base >= OBS_OBJECT_PAGE)) continue;
                assign_bits(value, MAX(lo, base) - base,
                            MIN(hi - base, (target_ulong)OBS_OBJECT_PAGE), false);
                if (object_page_empty(value)) {
                    g_hash_table_iter_remove(&it);
                    shadow_bytes -= OBS_INIT_PAGE_BYTES;
                }
            }
        }
        return;
    }
    while (lo < hi && !collector_stopped()) {
        target_ulong page = lo / OBS_OBJECT_PAGE;
        gpointer key = (gpointer)(uintptr_t)(page + 1);
        uint8_t *bits = g_hash_table_lookup(o->init_bitmap, key);
        if (!bits) {
            if (!shadow_charge(OBS_INIT_PAGE_BYTES)) return;
            bits = g_malloc0(OBS_OBJECT_PAGE / 8);
            g_hash_table_insert(o->init_bitmap, key, bits);
        }
        unsigned first = lo % OBS_OBJECT_PAGE;
        unsigned n = MIN(hi - lo, (target_ulong)OBS_OBJECT_PAGE - first);
        assign_bits(bits, first, first + n, true);
        lo += n;
    }
}

static bool promote_bitmap(ObsObject *o)
{
    if (!o->init_small && o->size <= OBS_INLINE_BYTES * 8) {
        ObsInitRange ranges[OBS_INIT_RANGES];
        unsigned count = o->init_count;
        memcpy(ranges, o->init, count * sizeof(*ranges));
        memset(o->small_bits, 0, sizeof(o->small_bits));
        for (unsigned i = 0; i < count; i++)
            assign_bits(o->small_bits, ranges[i].lo, ranges[i].hi, true);
        o->init_count = 0;
        o->init_small = true;
        return true;
    }
    if (!shadow_charge(OBS_INIT_TABLE_BYTES)) return false;
    o->init_bitmap = g_hash_table_new_full(g_direct_hash, g_direct_equal, NULL, g_free);
    if (o->init_small) {
        if (!shadow_charge(OBS_INIT_PAGE_BYTES)) return false;
        uint8_t *bits = g_malloc0(OBS_OBJECT_PAGE / 8);
        memcpy(bits, o->small_bits, sizeof(o->small_bits));
        g_hash_table_insert(o->init_bitmap, (gpointer)(uintptr_t)1, bits);
        o->init_small = false;
    } else for (unsigned i = 0; i < o->init_count; i++)
        object_bitmap_range(o, o->init[i].lo, o->init[i].hi, true);
    o->init_count = 0;
    return !collector_stopped();
}

static void object_exceptions(ObsObject *o, target_ulong lo, target_ulong hi,
                               bool exception)
{
    if (o->init_small) {
        if (hi <= sizeof(o->small_bits) * 8) {
            assign_bits(o->small_bits, lo, hi, exception);
            return;
        }
        if (!promote_bitmap(o)) return;
    }
    if (o->init_bitmap) {
        object_bitmap_range(o, lo, hi, exception);
        return;
    }
    ObsInitRange ranges[OBS_INIT_RANGES + 1];
    unsigned count = 0;
    if (exception) {
        bool inserted = false;
        for (unsigned i = 0; i < o->init_count; i++) {
            ObsInitRange r = o->init[i];
            if (r.hi < lo) ranges[count++] = r;
            else if (r.lo > hi) {
                if (!inserted) { ranges[count++] = (ObsInitRange){lo, hi}; inserted = true; }
                ranges[count++] = r;
            } else { lo = MIN(lo, r.lo); hi = MAX(hi, r.hi); }
        }
        if (!inserted) ranges[count++] = (ObsInitRange){lo, hi};
    } else {
        for (unsigned i = 0; i < o->init_count; i++) {
            ObsInitRange r = o->init[i];
            if (r.hi <= lo || r.lo >= hi) ranges[count++] = r;
            else {
                if (r.lo < lo) ranges[count++] = (ObsInitRange){r.lo, lo};
                if (r.hi > hi) ranges[count++] = (ObsInitRange){hi, r.hi};
            }
        }
    }
    if (count <= OBS_INIT_RANGES) {
        memcpy(o->init, ranges, count * sizeof(*ranges));
        o->init_count = count;
    } else if (promote_bitmap(o)) object_exceptions(o, lo, hi, exception);
}

static void object_initialized(ObsObject *o, target_ulong lo, target_ulong hi,
                               bool value)
{
    if (lo >= hi || collector_stopped()) return;
    if (!lo && hi == o->size) {
        release_bitmap(o);
        o->init_default = value;
        o->init_extent = o->size;
        return;
    }
    if (o->init_default && lo < o->init_extent) {
        target_ulong end = MIN(hi, o->init_extent);
        object_exceptions(o, lo, end, !value);
        lo = end;
    }
    if (lo < hi) object_exceptions(o, lo, hi, value);
}

static bool object_init_value(const ObsObject *o, target_ulong offset)
{
    bool exception = false;
    if (o->init_small) {
        exception = offset < sizeof(o->small_bits) * 8 &&
                    ((o->small_bits[offset >> 3] >> (offset & 7)) & 1);
    } else if (o->init_bitmap) {
        uint8_t *bits = g_hash_table_lookup(o->init_bitmap,
            (gpointer)(uintptr_t)(offset / OBS_OBJECT_PAGE + 1));
        exception = bits && ((bits[(offset % OBS_OBJECT_PAGE) >> 3] >> (offset & 7)) & 1);
    } else for (unsigned i = 0; i < o->init_count; i++) {
        if (o->init[i].lo > offset) break;
        if (offset < o->init[i].hi) { exception = true; break; }
    }
    return (o->init_default && offset < o->init_extent) != exception;
}

static bool initialized(target_ulong addr)
{
    ObsObject *o = object_at(addr);
    if (o) {
        return object_init_value(o, addr - o->base);
    }
    size_t bit = addr % OBS_INIT_PAGE;
    uint8_t *bits = init_page(addr, false);
    if (bits) return (bits[bit >> 3] >> (bit & 7)) & 1;
    if (globals_initialized && image_ranges) {
        for (unsigned i = 0; i < image_ranges->len; i++) {
            ObsImageRange r = g_array_index(image_ranges, ObsImageRange, i);
            if (addr >= r.base && addr < r.end) return true;
        }
    }
    return false;
}

static void set_initialized(target_ulong addr, bool value)
{
    ObsObject *o = object_at(addr);
    if (o) {
        object_initialized(o, addr - o->base, addr - o->base + 1, value);
        return;
    }
    size_t bit = addr % OBS_INIT_PAGE;
    uint8_t *bits = init_page(addr, true);
    if (!bits) return;
    if (value) bits[bit >> 3] |= 1u << (bit & 7);
    else bits[bit >> 3] &= ~(1u << (bit & 7));
}

static void clear_bits(uint8_t *bits, size_t first, size_t end)
{
    while (first < end && (first & 7)) {
        bits[first >> 3] &= ~(1u << (first & 7)); first++;
    }
    size_t bytes = (end - first) / 8;
    if (bytes) memset(bits + first / 8, 0, bytes);
    first += bytes * 8;
    while (first < end) {
        bits[first >> 3] &= ~(1u << (first & 7)); first++;
    }
}

static void initialize_range(target_ulong addr, target_ulong size, bool value)
{
    while (size && !collector_stopped()) {
        ObsObject *o = object_at(addr);
        target_ulong n;
        if (o) {
            n = MIN(size, o->size - (addr - o->base));
            object_initialized(o, addr - o->base, addr - o->base + n, value);
        } else {
            n = MIN(size, OBS_INIT_PAGE - addr % OBS_INIT_PAGE);
            /* A live allocation may begin inside this page. */
            ObsObject key = {.base = addr};
            GSequenceIter *it = g_sequence_search(object_index, &key, object_compare, NULL);
            if (!g_sequence_iter_is_end(it))
                n = MIN(n, ((ObsObject *)g_sequence_get(it))->base - addr);
            uint8_t *bits = init_page(addr, true);
            if (!bits) return;
            size_t lo = addr % OBS_INIT_PAGE;
            if (!value) clear_bits(bits, lo, lo + n);
            else {
                size_t end = lo + n;
                while (lo < end && (lo & 7)) { bits[lo >> 3] |= 1u << (lo & 7); lo++; }
                size_t bytes = (end - lo) / 8;
                memset(bits + lo / 8, 255, bytes); lo += bytes * 8;
                while (lo < end) { bits[lo >> 3] |= 1u << (lo & 7); lo++; }
            }
        }
        addr += n; size -= n;
    }
}

static void invalidate_initialized(target_ulong addr, target_ulong size, bool all)
{
    if (all) {
        globals_initialized = false;
        for (GSequenceIter *it = g_sequence_get_begin_iter(object_index);
             !g_sequence_iter_is_end(it); it = g_sequence_iter_next(it)) {
            ObsObject *o = g_sequence_get(it);
            release_bitmap(o);
            o->init_default = false;
        }
        for (GList *it = freed_objects.head; it; it = it->next) {
            ObsObject *o = it->data;
            release_bitmap(o);
            o->init_default = false;
        }
        GHashTableIter iter;
        gpointer value;
        g_hash_table_iter_init(&iter, init_pages);
        while (g_hash_table_iter_next(&iter, NULL, &value)) memset(value, 0, OBS_INIT_PAGE / 8);
    } else if (size) {
        target_ulong end = addr + size;
        ObsObject range_key = {.base = addr};
        GSequenceIter *it = g_sequence_search(object_index, &range_key, object_compare, NULL);
        if (!g_sequence_iter_is_begin(it)) it = g_sequence_iter_prev(it);
        for (; !g_sequence_iter_is_end(it); it = g_sequence_iter_next(it)) {
            ObsObject *o = g_sequence_get(it);
            if (o->base >= addr && o->base - addr >= size) break;
            target_ulong lo = MAX(addr, o->base), hi = MIN(end, o->base + o->size);
            if (lo < hi) object_initialized(o, lo - o->base, hi - o->base, false);
        }
        /* Existing pages and ELF data are the only non-object positive
         * proofs. Never allocate a shadow for an arbitrary unmapped span. */
        GHashTableIter iter;
        gpointer key, value;
        g_hash_table_iter_init(&iter, init_pages);
        while (g_hash_table_iter_next(&iter, &key, &value)) {
            target_ulong base = ((uintptr_t)key - 1) * OBS_INIT_PAGE;
            target_ulong lo = MAX(addr, base), hi = MIN(end, base + OBS_INIT_PAGE);
            if (lo < hi) clear_bits(value, lo - base, hi - base);
        }
        if (image_ranges) for (unsigned i = 0; i < image_ranges->len; i++) {
            ObsImageRange r = g_array_index(image_ranges, ObsImageRange, i);
            target_ulong lo = MAX(addr, r.base), hi = MIN(end, r.end);
            for (target_ulong a = lo; a < hi;) {
                uint8_t *bits = init_page(a, true);
                if (!bits) break;
                unsigned start = a % OBS_INIT_PAGE;
                unsigned count = MIN(hi - a, OBS_INIT_PAGE - start);
                clear_bits(bits, start, start + count);
                a += count;
            }
        }
    }
}

void observation_analysis_store(target_ulong addr, target_ulong size)
{
    if (!observation_analysis_enabled || oracle_only || collector_stopped() || !size) return;
    if (!model_effects && !executing_main) return;
    if (addr + size < addr) {
        observation_analysis_unsupported("write-interval-capacity");
        return;
    }
    if (stdio_store(addr, size)) return;
    /* Dependence uncertainty is distinct from initialization evidence. Do
     * not invalidate and recreate shadow pages for an actual successful write. */
    initialize_range(addr, size, true);
    if (event()) fprintf(trace, "{\"kind\":\"unknown\",\"pc\":%" PRIu64
                         ",\"reason\":\"unsupported-helper-store-semantics\",\"regs\":[],"
                         "\"mem\":[{\"addr\":%" PRIu64 ",\"size\":%" PRIu64
                         "}],\"all_regs\":false,\"all_mem\":false,\"lifetime\":false}\n",
                         (uint64_t)normalized(current_pc), (uint64_t)addr, (uint64_t)size);
}

static void release_snapshot(ObsSnapshot *s)
{
    if (s->regions) {
        for (unsigned i = 0; i < s->regions->len; i++) {
            GArray *segments = g_array_index(s->regions, ObsRegion, i).segments;
            if (segments) g_array_free(segments, true);
        }
        g_array_free(s->regions, true);
    }
    if (s->payloads) {
        for (unsigned i = 0; i < s->payloads->len; i++) {
            ObsPayload *p = g_ptr_array_index(s->payloads, i);
            if (--p->refs) continue;
            g_hash_table_remove(interned_payloads, p->digest);
            payload_compressed_bytes -= p->encoded->len;
            g_string_free(p->encoded, true);
            g_free(p);
        }
        g_ptr_array_free(s->payloads, true);
    }
    if (s->encoded) g_string_free(s->encoded, true);
    g_free(s);
}

static void evict_snapshot(unsigned index)
{
    snapshot_bytes -= snapshots[index]->bytes;
    snapshot_compressed_bytes -= snapshots[index]->encoded->len;
    release_snapshot(snapshots[index]);
    snapshot_count--;
    memmove(snapshots + index, snapshots + index + 1,
            (snapshot_count - index) * sizeof(*snapshots));
}

static unsigned snapshot_victim(void)
{
    unsigned index = snapshot_count > 8 ? 8 : 0;
    if (snapshot_only && snapshots[index]->id == required_hit)
        index = index + 1 < snapshot_count ? index + 1 : 0;
    return snapshot_only && snapshots[index]->id == required_hit ? snapshot_count : index;
}

/* No raw region is retained. Permission-checked page chunks are streamed
 * while the guest is stopped at the patch, with bounded stack scratch only. */
static void capture_range(ObsSnapshot *s, ObsRegion *r,
                           target_ulong offset, target_ulong length)
{
    target_ulong end = offset + MIN(length, r->size - offset);
    while (offset < end && s->bytes < OBS_BYTES) {
        target_ulong addr = r->base + offset;
        target_ulong n = MIN(end - offset, OBS_INIT_PAGE - addr % OBS_INIT_PAGE);
        n = MIN(n, OBS_BYTES - s->bytes);
        if (access_ok(VERIFY_READ, addr, n)) {
            if (!r->segments) {
                if (!s->dense && s->segment_count == OBS_SEGMENTS) return;
                r->segments = g_array_new(false, false, sizeof(ObsSegment));
            }
            /* Merge adjacent windows; repeated roots never duplicate bytes. */
            unsigned at = 0;
            while (at < r->segments->len &&
                   g_array_index(r->segments, ObsSegment, at).offset +
                   g_array_index(r->segments, ObsSegment, at).size < offset) at++;
            target_ulong lo = offset, hi = offset + n, credit = 0;
            unsigned last = at;
            while (last < r->segments->len) {
                ObsSegment old = g_array_index(r->segments, ObsSegment, last);
                if (old.offset > hi) break;
                lo = MIN(lo, old.offset); hi = MAX(hi, old.offset + old.size);
                credit += old.size; last++;
            }
            unsigned removed = last - at;
            if (!removed && !s->dense && s->segment_count == OBS_SEGMENTS) return;
            if (removed) g_array_remove_range(r->segments, at, removed);
            ObsSegment segment = {lo, hi - lo};
            g_array_insert_val(r->segments, at, segment);
            s->segment_count += 1; s->segment_count -= removed;
            s->bytes += segment.size - credit;
            r->captured += segment.size - credit;
        }
        offset += n;
    }
}

static void region(ObsSnapshot *s, const char *kind, target_ulong base,
                   target_ulong size, const ObsObject *object)
{
    ObsRegion r = {.kind = kind, .base = base, .size = object ? object->size : size};
    if (object)
        r.object = (ObsObjectIdentity){.pc = object->pc, .id = object->id,
            .gen = object->gen, .live = object->live, .lifetime_known = object->lifetime_known};
    g_array_append_val(s->regions, r);
}

static void capture_root(ObsSnapshot *s, target_ulong root)
{
    ObsRegion *r = NULL;
    for (unsigned i = 0; i < s->heap_start; i++) {
        ObsRegion *candidate = &g_array_index(s->regions, ObsRegion, i);
        if (root >= candidate->base && root - candidate->base < candidate->size) {
            r = candidate; break;
        }
    }
    if (!r) {
        unsigned lo = s->heap_start, hi = s->heap_end;
        while (lo < hi) {
            unsigned mid = lo + (hi - lo) / 2;
            if (g_array_index(s->regions, ObsRegion, mid).base <= root) lo = mid + 1;
            else hi = mid;
        }
        if (lo == s->heap_start) return;
        r = &g_array_index(s->regions, ObsRegion, lo - 1);
        if (root - r->base >= r->size) return;
    }
    target_ulong offset = root - r->base, lo = offset > 64 ? offset - 64 : 0;
    capture_range(s, r, lo, MIN(r->size - lo, offset - lo + OBS_SAMPLE + 8));
}

static void hex_bytes(FILE *out, const uint8_t *bytes, size_t count)
{
    static const char digits[] = "0123456789abcdef";
    char buffer[8192];
    while (count) {
        size_t n = MIN(count, sizeof(buffer) / 2);
        for (size_t i = 0; i < n; i++) {
            buffer[2 * i] = digits[bytes[i] >> 4];
            buffer[2 * i + 1] = digits[bytes[i] & 15];
        }
        fwrite(buffer, 2, n, out);
        bytes += n; count -= n;
    }
}

static void payload_init_bits(target_ulong base, size_t size, uint8_t *bits)
{
    memset(bits, 0, bitmap_bytes(size));
    ObsObject *o = size ? object_at(base) : NULL;
    if (o && size <= o->size - (base - o->base)) {
        target_ulong offset = base - o->base;
        if (!o->init_bitmap && !o->init_small && !o->init_count) {
            size_t initialized_size = o->init_default && offset < o->init_extent ?
                MIN((target_ulong)size, o->init_extent - offset) : 0;
            assign_bits(bits, 0, initialized_size, true);
            return;
        }
        for (size_t i = 0; i < size; i++)
            if (object_init_value(o, offset + i)) bits[i >> 3] |= 1u << (i & 7);
        return;
    }
    for (size_t i = 0; i < size; i++)
        if (initialized(base + i)) bits[i >> 3] |= 1u << (i & 7);
}

static void write_payload(FILE *out, target_ulong base, target_ulong size, GChecksum *hash)
{
    uint8_t captured[OBS_INIT_PAGE];
    fprintf(out, "\"data\":\"");
    for (target_ulong at = 0; at < size;) {
        size_t n = MIN(size - at, OBS_INIT_PAGE - (base + at) % OBS_INIT_PAGE);
        void *p = lock_user(VERIFY_READ, base + at, n, 1);
        if (!p) {
            observation_analysis_unsupported("snapshot-read-race");
            return;
        }
        if (hash) {
            /* A shared mapping can change even while this guest is stopped.
             * Hash and encode the same captured chunk, not two live reads. */
            memcpy(captured, p, n);
            g_checksum_update(hash, captured, n);
            hex_bytes(out, captured, n);
        } else {
            hex_bytes(out, p, n);
        }
        unlock_user(p, base + at, 0); at += n;
    }
    fprintf(out, "\",\"init\":\"");
    uint8_t bits[512];
    for (target_ulong at = 0; at < size;) {
        size_t n = MIN(size - at, sizeof(bits) * 8);
        payload_init_bits(base + at, n, bits);
        if (hash) g_checksum_update(hash, bits, bitmap_bytes(n));
        hex_bytes(out, bits, bitmap_bytes(n)); at += n;
    }
    fprintf(out, "\"");
}

static ObsPayload *intern_payload(ObsSnapshot *s, const ObsRegion *r)
{
    /* Hash actual bytes AND initialization, never just allocation identity or
     * a dirty flag: unsupported writers may still change readable memory. */
    GChecksum *hash = g_checksum_new(G_CHECKSUM_SHA256);
    g_checksum_update(hash, (const guchar *)&r->size, sizeof(r->size));
    for (target_ulong at = 0; at < r->size;) {
        size_t n = MIN(r->size - at, OBS_INIT_PAGE - (r->base + at) % OBS_INIT_PAGE);
        void *bytes = lock_user(VERIFY_READ, r->base + at, n, 1);
        if (!bytes) {
            g_checksum_free(hash);
            observation_analysis_unsupported("snapshot-read-race");
            return NULL;
        }
        g_checksum_update(hash, bytes, n);
        unlock_user(bytes, r->base + at, 0);
        at += n;
    }
    uint8_t bits[512];
    for (target_ulong at = 0; at < r->size;) {
        size_t n = MIN(r->size - at, sizeof(bits) * 8);
        payload_init_bits(r->base + at, n, bits);
        g_checksum_update(hash, bits, bitmap_bytes(n));
        at += n;
    }
    char digest[65];
    memcpy(digest, g_checksum_get_string(hash), sizeof(digest));
    g_checksum_free(hash);
    ObsPayload *p = interned_payloads ? g_hash_table_lookup(interned_payloads, digest) : NULL;
    if (!p) {
        uint64_t id = ++next_payload_id;
        ObsCompressed encoded = {0};
        compressed_init(&encoded, event_limit());
        FILE *out = compressed_file(&encoded);
        fprintf(out, "{\"kind\":\"snapshot_payload\",\"id\":%" PRIu64
                ",\"size\":%" PRIu64 ",", id, (uint64_t)r->size);
        GChecksum *captured_hash = g_checksum_new(G_CHECKSUM_SHA256);
        g_checksum_update(captured_hash, (const guchar *)&r->size, sizeof(r->size));
        write_payload(out, r->base, r->size, captured_hash);
        if (strcmp(digest, g_checksum_get_string(captured_hash)))
            observation_analysis_unsupported("snapshot-read-race");
        g_checksum_free(captured_hash);
        fprintf(out, "}\n");
        fclose(out);
        if (failure || !compressed_seal(&encoded)) {
            compressed_destroy(&encoded);
            if (!failure) observation_analysis_unsupported("trace-byte-capacity");
            return NULL;
        }
        p = g_new0(ObsPayload, 1);
        memcpy(p->digest, digest, sizeof(digest));
        p->id = id;
        p->encoded = encoded.bytes;
        deflateEnd(&encoded.stream);
        if (!interned_payloads) interned_payloads = g_hash_table_new(g_str_hash, g_str_equal);
        g_hash_table_insert(interned_payloads, p->digest, p);
        payload_compressed_bytes += p->encoded->len;
    }
    if (!s->payloads) s->payloads = g_ptr_array_new();
    p->refs++;
    g_ptr_array_add(s->payloads, p);
    return p;
}

static void write_snapshot(FILE *out, const ObsSnapshot *s)
{
    fprintf(out, "{\"kind\":\"patch\",\"hit_id\":%" PRIu64 ",\"pc\":%" PRIu64
            ",\"load_bias\":%" PRIu64 ",\"regs\":[", s->id, (uint64_t)patch_pc, (uint64_t)image_bias);
    for (unsigned i = 0; i < 16; i++) fprintf(out, "%s%" PRIu64, i ? "," : "", s->regs[i]);
    fprintf(out, "],\"architectural_live_ins\":[");
    for (unsigned i = 0; i < s->fixed_count; i++)
        fprintf(out, "%s{\"reg\":%u,\"kind\":\"fixed\",\"value\":0,"
                "\"proof\":\"x86_64_flat_segment_base\"}",
                i ? "," : "", s->fixed_bases[i]);
    fprintf(out, "],\"regions\":[");
    for (unsigned i = 0; i < s->regions->len; i++) {
        const ObsRegion *r = &g_array_index(s->regions, ObsRegion, i);
        const ObsObjectIdentity *o = &r->object;
        fprintf(out, "%s{\"kind\":\"%s\",\"base\":%" PRIu64 ",\"size\":%" PRIu64,
                i ? "," : "", r->kind, (uint64_t)r->base, (uint64_t)r->size);
        if (o->id) fprintf(out, ",\"object_id\":%" PRIu64 ",\"generation\":%u,\"alloc_pc\":%" PRIu64
                          ",\"state\":\"%s\",\"lifetime_known\":%s", o->id, o->gen,
                          (uint64_t)normalized(o->pc), o->live ? "live" : "freed",
                          o->lifetime_known ? "true" : "false");
        if (r->payload_id) {
            fprintf(out, ",\"payload_id\":%" PRIu64, r->payload_id);
        } else if (r->captured == r->size || (o->id && !o->live)) {
            fputc(',', out); write_payload(out, r->base, r->captured, NULL);
        } else {
            fprintf(out, ",\"segments\":[");
            for (unsigned j = 0; r->segments && j < r->segments->len; j++) {
                ObsSegment segment = g_array_index(r->segments, ObsSegment, j);
                fprintf(out, "%s{\"offset\":%" PRIu64 ",", j ? "," : "",
                        (uint64_t)segment.offset);
                write_payload(out, r->base + segment.offset, segment.size, NULL);
                fputc('}', out);
            }
            fputc(']', out);
        }
        fputc('}', out);
    }
    fprintf(out, "]%s}\n", s->partial ? ",\"capture_complete\":false" : "");
}

static void snapshot(CPUArchState *env)
{
    diagnostic_pc(D_PATCH, patch_pc + image_bias);
    if (oracle_only) {
        if (!hit) {
            hit = true;
            fprintf(trace, "{\"kind\":\"patch\",\"hit_id\":0,\"pc\":%" PRIu64 "}\n", (uint64_t)patch_pc);
        }
        return;
    }
    /* A provisional finding pins its snapshot/window until a real signal
     * supersedes it. Later ignored patch boundaries are not sampled visits. */
    if (have_finding || (failure && !window_failed())) return;
    if (total_visits == UINT64_MAX) {
        observation_analysis_unsupported("visit-counter-capacity");
        return;
    }
    /* Only an actual patch boundary recovers a refused event window. */
    failure = NULL;
    window_suspend_pending = false;
    hit_id = total_visits++;
    hit = true;
    bool previous_captured = captured_visit;
    captured_visit = false;
    event_count = branch_count = 0;
    pending_valid = false;
    last_access = NULL;
    external_pending = false;
    if (!snapshot_only) {
        saved_epoch++;
        saved_next = OBS_SAVED_BASE;
        memset(saved_used, 0, sizeof(saved_used));
        compressed_rewind(&event_buffer, 0);
    } else if (previous_captured) {
        /* Clear the last captured branch window once. Unsampled visits
         * emit no events and never reserve saved-argument IDs. */
        compressed_rewind(&event_buffer, 0);
    }
    if (snapshot_only && hit_id >= 8) {
        if ((hit_id - 8) / snapshot_stride >= 8 && snapshot_stride <= UINT64_MAX / 2) {
            snapshot_stride *= 2;
            /* A requested primary fault hit remains an actual pinned sample,
             * not a renumbered geometric hit or an end-state substitute. */
            for (unsigned i = snapshot_count; i-- > 0;)
                if (snapshots[i]->id >= 8 && snapshots[i]->id != required_hit &&
                    (snapshots[i]->id - 8) % snapshot_stride) evict_snapshot(i);
        }
        if ((hit_id - 8) % snapshot_stride && hit_id != required_hit) return;
    }
    captured_visit = true;
    if (snapshot_count == OBS_VISITS) evict_snapshot(snapshot_victim());
    target_ulong sp = env->regs[R_ESP], stack_size = 0;
    while (stack_size < OBS_SAMPLE && stack_size <= (target_ulong)-1 - sp) {
        target_ulong addr = sp + stack_size;
        target_ulong n = MIN((target_ulong)OBS_SAMPLE - stack_size,
                             TARGET_PAGE_SIZE - (addr & ~TARGET_PAGE_MASK));
        if (n - 1 > (target_ulong)-1 - addr || !access_ok(VERIFY_READ, addr, n)) break;
        stack_size += n;
    }
    size_t projected = MIN(data_end - data_start, (target_ulong)OBS_BYTES + 1);
    projected = MIN((size_t)OBS_BYTES + 1, projected + stack_size);
    for (GSequenceIter *it = g_sequence_get_begin_iter(object_index);
         projected <= OBS_BYTES && !g_sequence_iter_is_end(it); it = g_sequence_iter_next(it)) {
        const ObsObject *o = g_sequence_get(it);
        projected += MIN(o->size, (target_ulong)(OBS_BYTES + 1 - projected));
    }
    bool dense = projected <= OBS_BYTES;
    ObsSnapshot *s = g_new0(ObsSnapshot, 1);
    s->id = hit_id;
    s->dense = dense;
    for (unsigned i = 0; i < 16; i++) s->regs[i] = env->regs[i];
    /* Long-mode CS/DS/ES/SS bases are architecturally ignored. Only their
     * whole zero slots qualify; FS/GS, df, mxcsr and FP state never qualify
     * merely because observed values happen to repeat across snapshots. */
    if (env->hflags & HF_CS64_MASK) {
        static const unsigned flat[] = {R_CS, R_DS, R_ES, R_SS};
        for (unsigned i = 0; i < G_N_ELEMENTS(flat); i++) {
            unsigned seg = flat[i];
            size_t offset = offsetof(CPUX86State, segs) + seg * sizeof(env->segs[0]) +
                            offsetof(SegmentCache, base);
            if (!(offset & 7) && sizeof(env->segs[seg].base) == 8 && !env->segs[seg].base)
                s->fixed_bases[s->fixed_count++] = OBS_HIDDEN_BASE + offset / 8;
        }
    }
    s->regions = g_array_new(false, false, sizeof(ObsRegion));
    if (data_end != data_start) region(s, "global", data_start, data_end - data_start, NULL);
    if (stack_size) region(s, "stack", sp, stack_size, NULL);
    s->heap_start = s->regions->len;
    for (GSequenceIter *it = g_sequence_get_begin_iter(object_index);
         !g_sequence_iter_is_end(it); it = g_sequence_iter_next(it)) {
        ObsObject *o = g_sequence_get(it);
        region(s, "heap", o->base, o->size, o);
    }
    s->heap_end = s->regions->len;
    for (GList *it = freed_objects.head; it; it = it->next) {
        ObsObject *o = it->data;
        region(s, "heap", o->base, 0, o);
    }
    if (!dense) {
        /* Prioritize the readable stack, then direct register and initialized
         * stack-cell pointer windows. Prefixes retain the ordinary path bound. */
        for (unsigned i = 0; i < s->regions->len; i++) {
            ObsRegion *r = &g_array_index(s->regions, ObsRegion, i);
            if (!strcmp(r->kind, "stack")) capture_range(s, r, 0, r->size);
        }
        for (unsigned i = 0; i < 16; i++) capture_root(s, s->regs[i]);
        for (target_ulong at = 0; at + 8 <= stack_size; at += 8) {
            bool valid = true;
            for (unsigned b = 0; b < 8; b++) valid &= initialized(sp + at + b);
            if (!valid) continue;
            target_ulong root;
            if (!get_user_u64(root, sp + at)) capture_root(s, root);
        }
    }
    for (unsigned i = 0; i < s->regions->len; i++) {
        ObsRegion *r = &g_array_index(s->regions, ObsRegion, i);
        if (r->object.id && !r->object.live) continue;
        capture_range(s, r, 0, dense ? r->size : MIN(r->size, (target_ulong)OBS_SAMPLE + 8));
        if (r->captured != r->size) s->partial = true;
    }
    while (snapshot_count && s->bytes > OBS_BYTES - snapshot_bytes) {
        unsigned victim = snapshot_victim();
        if (victim == snapshot_count) {
            /* A later sample cannot displace the specifically requested
             * primary fault visit. Omission remains explicit sampling. */
            captured_visit = false;
            release_snapshot(s);
            return;
        }
        evict_snapshot(victim);
    }
    /* Pool only complete dense live bytes. Sparse gaps and tiny/stack data
     * keep the existing inline representation and logical byte accounting. */
    for (unsigned i = 0; i < s->regions->len; i++) {
        ObsRegion *r = &g_array_index(s->regions, ObsRegion, i);
        if (r->captured != r->size || r->captured < OBS_INIT_PAGE ||
            !strcmp(r->kind, "stack") || (r->object.id && !r->object.live)) continue;
        ObsPayload *payload = intern_payload(s, r);
        if (!payload) {
            release_snapshot(s);
            return;
        }
        r->payload_id = payload->id;
    }
    ObsCompressed encoded = {0};
    compressed_init(&encoded, event_limit());
    FILE *out = compressed_file(&encoded);
    snapshot_encodes++;
    write_snapshot(out, s);
    fclose(out);
    if (failure || !compressed_seal(&encoded)) {
        compressed_destroy(&encoded);
        release_snapshot(s);
        if (!failure) observation_analysis_unsupported("trace-byte-capacity");
        return;
    }
    s->encoded = encoded.bytes;
    deflateEnd(&encoded.stream);
    /* Retain compressed snapshots only, not region/segment metadata. */
    for (unsigned i = 0; i < s->regions->len; i++) {
        GArray *segments = g_array_index(s->regions, ObsRegion, i).segments;
        if (segments) g_array_free(segments, true);
    }
    g_array_free(s->regions, true);
    s->regions = NULL;
    snapshots[snapshot_count++] = s;
    snapshot_bytes += s->bytes;
    snapshot_compressed_bytes += s->encoded->len;
    if (snapshot_only) return;
    memset(defined, 0, sizeof(defined));
    memset(dependency_free, 0, sizeof(dependency_free));
    memset(value_initialized, 0, sizeof(value_initialized));
    for (unsigned i = 0; i < 16; i++) {
        defined[i] = true;
        value_initialized[i] = UINT64_MAX;
    }
    for (unsigned i = OBS_HIDDEN_BASE; i < OBS_SAVED_BASE; i++) {
        defined[i] = true;
        value_initialized[i] = UINT64_MAX;
    }
}

static void initial_stack_tables(void)
{
    static bool seeded;
    if (seeded) return;
    seeded = true;
    const TaskState *ts = thread_cpu->opaque;
    const struct image_info *info = ts->info;
    /* create_elf_tables writes argc, argv/envp pointers and their terminators,
     * followed immediately by the auxiliary vector. Do not initialize stack
     * alignment padding, arbitrary readable bytes, or unused frame storage. */
    target_ulong end = info->saved_auxv + info->auxv_len;
    if (end < info->saved_auxv || end < info->start_stack ||
        end - info->start_stack > OBS_BYTES) {
        observation_analysis_unsupported("initial-stack-table-capacity");
        return;
    }
    for (target_ulong a = info->start_stack; a < end; a++) set_initialized(a, true);
}

void observation_analysis_main_entry(target_ulong main_pc, target_ulong argc,
                                     target_ulong argv)
{
    if (!observation_analysis_enabled || main_entry_armed || have_finding || ended) return;
    const TaskState *ts = thread_cpu->opaque;
    const struct image_info *info = ts->info;
    /* The symbol resolver authenticates the callee. Authenticate its process
     * arguments against the loader's table, not readable guest stack contents.
     * No guarantee is inferred for an arbitrary call with different arguments. */
    if (main_pc < code_start || main_pc >= code_end ||
        info->arg_end < info->arg_start ||
        (info->arg_end - info->arg_start) % sizeof(target_ulong) ||
        argc != (info->arg_end - info->arg_start) / sizeof(target_ulong) ||
        argv != info->arg_start) return;
    main_callback_pc = main_pc; main_argc = argc; main_argv = argv;
    main_entry_armed = main_entry_pending = true;
}

static uint64_t low_bits(unsigned width)
{
    return width >= 64 ? UINT64_MAX : (UINT64_C(1) << width) - 1;
}

static uint64_t scalar_initialized(const ObsOp *op, uint64_t a, uint64_t b,
                                   unsigned output)
{
    unsigned width = op->word32 ? 32 : 64;
    uint64_t active = low_bits(width), result = 0;
    uint64_t x = op->count ? value_initialized[op->src[0]] : UINT64_MAX;
    uint64_t y = op->count > 1 ? value_initialized[op->src[1]] : UINT64_MAX;
    switch (op->init_kind) {
    case I_ENV_LOAD: {
        unsigned shift = op->init_start, bits = op->init_length;
        result = x >> shift;
        if (shift && op->count > 1) result |= y << (64 - shift);
        result &= low_bits(bits);
        if (!op->sign || (result & (UINT64_C(1) << (bits - 1))))
            result |= ~low_bits(bits);
        break;
    }
    case I_ENV_STORE: {
        uint64_t field = low_bits(op->init_length) << op->init_start;
        result = ((x >> op->cond) << op->init_start) & field;
        if (op->count > 1) result |= y & ~field;
        break;
    }
    case I_HELPER: {
        bool valid = true;
        for (unsigned i = 0; i < op->count; i++)
            valid &= (value_initialized[op->src[i]] & op->src_bits[i]) == op->src_bits[i];
        uint64_t field = op->result_bits[output];
        unsigned dst = op->kind == O_PARALLEL ? op->out[output] : op->dst;
        result = (valid ? field : 0) | (value_initialized[dst] & ~field);
        break;
    }
    case I_MOVE:
        result = x;
        break;
    case I_ZEXT:
    case I_EXTRACT: {
        uint64_t field = low_bits(op->init_length);
        result = (x >> op->init_start) | ~field;
        break;
    }
    case I_SEXT:
    case I_SEXTRACT: {
        uint64_t field = low_bits(op->init_length);
        result = (x >> op->init_start) & field;
        if (result & (UINT64_C(1) << (op->init_length - 1))) result |= ~field;
        break;
    }
    case I_DEPOSIT: {
        uint64_t field = low_bits(op->init_length) << op->init_start;
        result = (x & ~field) | ((y << op->init_start) & field);
        break;
    }
    case I_AND:
        result = (x & y) | (x & ~a) | (y & ~b);
        break;
    case I_OR:
        result = (x & y) | (x & a) | (y & b);
        break;
    case I_XOR:
        result = op->src[0] == op->src[1] ? UINT64_MAX : x & y;
        break;
    case I_SHL:
    case I_SHR:
    case I_SAR:
        if ((y & (width - 1)) != width - 1 || b >= width) break;
        if (op->init_kind == I_SHL) result = (x << b) | low_bits(b);
        else {
            result = (x & active) >> b;
            if (op->init_kind == I_SHR || (x & (UINT64_C(1) << (width - 1))))
                result |= active & ~low_bits(width - b);
        }
        break;
    case I_DIV: {
        unsigned n = op->width;
        unsigned implicit = n == 8 ? 1 : 2;
        uint64_t operand = low_bits(n);
        bool valid = true;
        for (unsigned i = 0; i < op->count - implicit; i++)
            valid &= (value_initialized[op->src[i]] & operand) == operand;
        uint64_t dividend = low_bits(n == 8 ? 16 : n);
        valid &= (value_initialized[0] & dividend) == dividend;
        if (n != 8) valid &= (value_initialized[2] & operand) == operand;
        unsigned written = n == 8 ? 16 : n;
        uint64_t field = low_bits(written);
        result = valid ? field : 0;
        if (n < 32) result |= value_initialized[output ? 2 : 0] & ~field;
        else if (n == 32) result |= ~field;
        break;
    }
    default: {
        uint64_t common = active;
        for (unsigned i = 0; i < op->count; i++) common &= value_initialized[op->src[i]];
        result = common == active ? UINT64_MAX : 0;
        break;
    }
    }
    /* I32 temporaries have no meaningful upper bits; their conversion to I64
     * is explicitly zero/sign-extended by a separate TCG operation. */
    return (result & active) | ~active;
}

enum {
    H_BINARY, H_UNARY, H_COMPARE, H_FROM_INT, H_TO_INT, H_MOVE_INT,
    H_SHUFFLE, H_UNPACK_LO, H_UNPACK_HI, H_UNKNOWN
};

static unsigned env_dependency(size_t offset);
static void record(uint64_t descriptor, uint64_t a, uint64_t b);
static void refusal_boundary(uintptr_t retaddr);

static void helper_source(ObsOp *d, size_t offset, unsigned bytes)
{
    while (bytes) {
        unsigned n = MIN(bytes, 8 - (offset & 7));
        unsigned id = env_dependency(offset);
        uint64_t bits = low_bits(n * 8) << ((offset & 7) * 8);
        unsigned i;
        for (i = 0; i < d->count; i++) if (d->src[i] == id) break;
        if (i == d->count) d->src[d->count++] = id;
        d->src_bits[i] |= bits;
        offset += n; bytes -= n;
    }
}

static void helper_output(ObsOp *d, size_t offset, unsigned bytes)
{
    while (bytes) {
        unsigned n = MIN(bytes, 8 - (offset & 7));
        d->out[d->nout] = env_dependency(offset);
        d->result_bits[d->nout++] = low_bits(n * 8) << ((offset & 7) * 8);
        offset += n; bytes -= n;
    }
}

static void cpu_helper(const ObsOp *op, uint64_t a, uint64_t b)
{
    CPUArchState *env = thread_cpu->env_ptr;
    uintptr_t base = (uintptr_t)env;
    unsigned kind = op->cond, dst_bytes = op->init_start, src_bytes = op->init_length;
    bool scalar_out = kind == H_TO_INT;
    bool scalar_in = kind == H_FROM_INT || kind == H_MOVE_INT;
    bool second = kind == H_BINARY || kind == H_UNARY || kind == H_COMPARE ||
                  kind == H_SHUFFLE || kind == H_UNPACK_LO || kind == H_UNPACK_HI;
    if (a < base || a - base > sizeof(*env) - (scalar_out ? src_bytes : dst_bytes) ||
        (second && (b < base || b - base > sizeof(*env) - src_bytes))) {
        /* These audited helpers accept CPU-state pointers, never guest
         * addresses. An unexpected pointer is scoped CPU uncertainty. */
        unknown_at(op->pc, "unsupported-cpu-helper-operand", NULL, 0, 0, 0,
                   true, false, false, op->opcode, op->helper);
        return;
    }
    size_t dst = a - base, src = b - base;
    if (kind == H_UNKNOWN) {
        unsigned out[8], nout = 0;
        for (unsigned i = 0; i < dst_bytes; i += 8) out[nout++] = env_dependency(dst + i);
        out[nout++] = env_dependency(offsetof(CPUX86State, cc_src));
        if (strstr(op->helper, "pcmpestr") || strstr(op->helper, "pcmpistr")) {
            out[nout++] = 1;
            out[nout++] = env_dependency(offsetof(CPUX86State, xmm_regs[0]));
            out[nout++] = env_dependency(offsetof(CPUX86State, xmm_regs[0]) + 8);
        }
        unknown_at(op->pc, "unsupported-cpu-helper-semantics", out, nout,
                   0, 0, false, false, false, op->opcode, op->helper);
        return;
    }
    uint64_t src_bits[OBS_SOURCES] = {0}, result_bits[OBS_SOURCES] = {0};
    ObsOp d = {.pc = op->pc, .kind = O_PARALLEL, .init_kind = I_HELPER,
               .src_bits = src_bits, .result_bits = result_bits,
               .opcode = op->opcode, .helper = op->helper};
    bool zero = op->helper && (!strcmp(op->helper, "pxor_xmm") ||
                               !strcmp(op->helper, "pxor_mmx")) && a == b;
    if (scalar_in) {
        d.src[0] = op->src[0]; d.src_bits[0] = low_bits(src_bytes * 8); d.count = 1;
    } else if (!zero) {
        if (kind == H_UNPACK_LO || kind == H_UNPACK_HI) {
            unsigned lane = kind == H_UNPACK_HI ? 8 : 0;
            helper_source(&d, dst + lane, 8);
            helper_source(&d, src + lane, 8);
        } else {
            if (kind == H_BINARY || kind == H_COMPARE) helper_source(&d, dst, dst_bytes);
            helper_source(&d, scalar_out ? dst : src, src_bytes);
        }
    }
    if (op->sign && !zero) helper_source(&d, offsetof(CPUX86State, mxcsr), sizeof(uint32_t));
    if (kind == H_COMPARE) {
        helper_output(&d, offsetof(CPUX86State, cc_src), sizeof(target_ulong));
    } else if (scalar_out) {
        d.out[d.nout] = op->dst;
        d.result_bits[d.nout++] = UINT64_MAX;
    } else {
        helper_output(&d, dst, dst_bytes);
        if (kind == H_MOVE_INT && op->width == 16) {
            /* MOVD/MOVQ zero the remainder of the vector, independently of
             * initialization of the integer source. */
            ObsOp upper = {.pc = op->pc, .kind = O_DEF,
                           .dst = env_dependency(dst + 8), .init_kind = I_GENERIC};
            record((uintptr_t)&upper, 0, 0);
        }
    }
    /* Read/preserve every aliased output before any definition is published. */
    for (unsigned j = 0; j < d.nout; j++) {
        if (d.result_bits[j] == UINT64_MAX) continue;
        unsigned i;
        for (i = 0; i < d.count; i++) if (d.src[i] == d.out[j]) break;
        if (i == d.count) d.src[d.count++] = d.out[j];
    }
    record((uintptr_t)&d, 0, 0);
}

static bool compare(unsigned cond, uint64_t a, uint64_t b, bool word32)
{
    if (word32) { a = (uint32_t)a; b = (uint32_t)b; }
    int64_t sa = word32 ? (int32_t)a : (int64_t)a;
    int64_t sb = word32 ? (int32_t)b : (int64_t)b;
    switch (cond) {
    case TCG_COND_ALWAYS: return true;
    case TCG_COND_NEVER: return false;
    case TCG_COND_EQ: return a == b;
    case TCG_COND_NE: return a != b;
    case TCG_COND_LT: return sa < sb;
    case TCG_COND_GE: return sa >= sb;
    case TCG_COND_LE: return sa <= sb;
    case TCG_COND_GT: return sa > sb;
    case TCG_COND_LTU: return a < b;
    case TCG_COND_GEU: return a >= b;
    case TCG_COND_LEU: return a <= b;
    case TCG_COND_GTU: return a > b;
    default: observation_analysis_unsupported("unsupported-branch-condition"); return false;
    }
}

static void record(uint64_t descriptor, uint64_t a, uint64_t b)
{
    const ObsOp *op = (const ObsOp *)(uintptr_t)descriptor;
    /* sign marks a direct JIT boundary helper, not a nested model call. */
    if (op->kind == O_INSN && op->sign) {
        if (deactivation_pending) refusal_boundary(GETPC());
        else if (window_suspend_pending) {
            if (op->pc == patch_pc + image_bias && !b) {
                window_suspend_pending = false;
            } else {
                refusal_boundary(GETPC());
            }
        }
    }
    if (collector_stopped()) return;
    CPUArchState *env = thread_cpu->env_ptr;
    if (oracle_only) {
        if (op->kind == O_INSN && op->pc == patch_pc + image_bias) snapshot(env);
        return;
    }
    if (op->kind == O_INSN) {
        initial_stack_tables();
        executing_main = op->pc >= code_start && op->pc < code_end;
        if (!executing_main) {
            if (current_pc && !modeled_body && !sem_allocator_body) external_pending = true;
            return;
        }
        /* This is an external execution barrier, not a return detector:
         * callbacks (including startup's main callback) can also re-enter the
         * image. Audited argument forwarding is applied only after it. */
        if (external_pending) {
            const unsigned caller_saved[] = {0, 1, 2, 6, 7, 8, 9, 10, 11};
            unknown_at(op->pc, "unsupported-external-call-effects", caller_saved,
                       G_N_ELEMENTS(caller_saved), 0, 0, false, false, false,
                       NULL, NULL);
        }
        external_pending = false;
        if (main_entry_pending && op->pc == main_callback_pc) {
            main_entry_pending = false;
            if (env->regs[R_EDI] == main_argc && env->regs[R_ESI] == main_argv)
                value_initialized[R_EDI] = value_initialized[R_ESI] = UINT64_MAX;
        }
        current_pc = op->pc;
        pending_valid = false;
        if (op->dst) {
            memset(defined + op->dst, 0, (OBS_TEMP_END - op->dst) * sizeof(bool));
            memset(dependency_free + op->dst, 0, (OBS_TEMP_END - op->dst) * sizeof(bool));
            memset(value_initialized + op->dst, 0, (OBS_TEMP_END - op->dst) * sizeof(*value_initialized));
        }
        if (op->pc == patch_pc + image_bias && !b) snapshot(env);
        return;
    }
    if (sem_allocator_body) return;
    if ((!hit || snapshot_only) && op->kind != O_BRANCH) return;
    if (op->kind == O_CPU_HELPER) {
        cpu_helper(op, a, b);
        return;
    }
    if (op->kind == O_LOAD || op->kind == O_STORE || op->kind == O_DIV) {
        pending_access = op;
        pending_addr = a;
        pending_valid = true;
        return;
    }
    if (op->kind == O_BAD) {
        unknown_at(op->pc, "unsupported-tcg-semantics", op->out, op->nout,
                   0, 0, op->all_regs, op->all_mem, op->lifetime,
                   op->opcode, op->helper);
        if (op->initialized_outputs)
            for (unsigned i = 0; i < op->nout; i++) value_initialized[op->out[i]] = UINT64_MAX;
        return;
    }
    need(op);
    bool constant = op->kind == O_DEF || op->kind == O_PARALLEL;
    for (unsigned i = 0; i < op->count; i++) constant &= dependency_free[op->src[i]];
    bool redundant = constant;
    if (op->kind == O_PARALLEL) {
        for (unsigned i = 0; i < op->nout; i++) redundant &= dependency_free[op->out[i]];
    } else if (op->kind == O_DEF) redundant &= dependency_free[op->dst];
    if (op->kind == O_PARALLEL) {
        uint64_t masks[OBS_SOURCES];
        /* Read every pre-operation proof before publishing aliased outputs. */
        masks[0] = scalar_initialized(op, a, b, 0);
        for (unsigned i = 1; i < op->nout; i++)
            masks[i] = op->init_kind == I_DIV || op->init_kind == I_HELPER ?
                scalar_initialized(op, a, b, i) : masks[0];
        for (unsigned i = 0; i < op->nout; i++) {
            defined[op->out[i]] = true;
            dependency_free[op->out[i]] = constant;
            value_initialized[op->out[i]] = masks[i];
        }
        if (pending_valid && pending_access->kind == O_DIV) pending_valid = false;
    } else if (op->kind == O_DEF) {
        uint64_t mask = scalar_initialized(op, a, b, 0);
        defined[op->dst] = true;
        dependency_free[op->dst] = constant;
        value_initialized[op->dst] = mask;
    }
    if (redundant) return;
    if (snapshot_only && op->kind == O_BRANCH) {
        if (!hit || !captured_visit || failure || branch_count++ >= 1024) return;
    } else if (!event()) return;
    if (op->kind == O_BRANCH) {
        fprintf(trace, "{\"kind\":\"branch\",\"pc\":%" PRIu64 ",\"src\":", (uint64_t)normalized(op->pc));
        ids(op->src, op->count);
        fprintf(trace, ",\"taken\":%s}\n", compare(op->cond, a, b, op->word32) ? "true" : "false");
    } else if (op->kind == O_PARALLEL) {
        fprintf(trace, "{\"kind\":\"parallel_def\",\"pc\":%" PRIu64 ",\"dst\":", (uint64_t)normalized(op->pc));
        ids(op->out, op->nout);
        fprintf(trace, ",\"src\":"); ids(op->src, constant ? 0 : op->count);
        fprintf(trace, "}\n");
        for (unsigned i = 0; i < op->nout; i++) defined[op->out[i]] = true;
    } else {
        defined[op->dst] = true;
        fprintf(trace, "{\"kind\":\"def\",\"pc\":%" PRIu64 ",\"dst\":%u,\"src\":", (uint64_t)normalized(op->pc), op->dst);
        ids(op->src, constant ? 0 : op->count);
        fprintf(trace, "}\n");
    }
}

static void commit(uint64_t unused, uint64_t a, uint64_t b)
{
    if (collector_stopped()) return;
    (void)unused; (void)a; (void)b;
    if (!pending_valid || sem_allocator_body) return;
    const ObsOp *op = pending_access;
    target_ulong addr = pending_addr;
    last_access = op; last_addr = addr;
    pending_valid = false;
    /* Only complete byte summaries suppress body writes: observing them
     * early would corrupt overlapping memmove's entry shadow. A supported
     * register/stdio model alone does not own memory; callbacks stay tracked. */
    if (op->pc < code_start || op->pc >= code_end) {
        /* DSO address/value temps have no instrumented definitions. Never
         * consult their IDs; only successful concrete stores are evidence. */
        if (op->kind == O_STORE && model_effects)
            observation_analysis_store(addr, op->width);
        else if (op->kind == O_LOAD) stdio_load(addr, op->width);
        return;
    }
    need(op);
    if (op->kind == O_STORE) {
        ObsOp value = {.pc = op->pc, .count = 1, .src = {op->dst}};
        need(&value);
        uint64_t mask = value_initialized[op->dst];
        for (unsigned i = 0; i < op->width; i++)
            set_initialized(addr + i, ((mask >> (i * 8)) & 0xff) == 0xff);
    } else {
        unsigned bits = op->width * 8;
        uint64_t mask = op->sign ? 0 : ~low_bits(bits);
        for (unsigned i = 0; i < op->width; i++)
            if (initialized(addr + i)) mask |= UINT64_C(0xff) << (i * 8);
        if (op->sign && (mask & (UINT64_C(1) << (bits - 1)))) mask |= ~low_bits(bits);
        defined[op->dst] = true;
        dependency_free[op->dst] = false;
        value_initialized[op->dst] = mask;
    }
    if (op->pc < code_start || op->pc >= code_end) return;
    if (!event()) return;
    fprintf(trace, "{\"kind\":\"%s\",\"pc\":%" PRIu64 ",\"addr\":%" PRIu64 ",\"size\":%u,", op->kind == O_LOAD ? "load" : "store", (uint64_t)normalized(op->pc), (uint64_t)addr, op->width);
    if (op->kind == O_LOAD) {
        fprintf(trace, "\"dst\":%u,\"signed\":%s,\"addr_regs\":", op->dst, op->sign ? "true" : "false");
        ids(op->src, op->count);
        defined[op->dst] = true;
    } else {
        fprintf(trace, "\"src\":[%u],\"addr_regs\":", op->dst);
        ids(op->src, op->count);
    }
    fprintf(trace, "}\n");
}

/* Insert before optimization/liveness.  Unlike symbolic post-liveness
 * instrumentation these calls participate in ordinary TCG allocation. */
static void call(TCGContext *s, TCGOp *anchor, bool after, void *fn,
                 const ObsOp *desc, TCGArg a, TCGArg b, bool word32)
{
    TCGOp *at = anchor;
    TCGTemp *args[3];
    for (unsigned i = 0; i < 3; i++) args[i] = tcg_temp_new_internal(TCG_TYPE_I64, false);
    for (unsigned i = 0; i < 3; i++) {
        bool supplied = i == 1 ? a != (TCGArg)-1 : i == 2 && b != (TCGArg)-1;
        TCGOpcode opc = supplied ? (word32 ? INDEX_op_extu_i32_i64 : INDEX_op_mov_i64) : INDEX_op_movi_i64;
        TCGOp *p = after ? tcg_op_insert_after(s, at, opc) : tcg_op_insert_before(s, anchor, opc);
        p->args[0] = temp_arg(args[i]);
        p->args[1] = supplied ? (i == 1 ? a : b) : (i == 0 ? (uintptr_t)desc : 0);
        at = p;
    }
    TCGOp *p = after ? tcg_op_insert_after(s, at, INDEX_op_call) : tcg_op_insert_before(s, anchor, INDEX_op_call);
    for (unsigned i = 0; i < 3; i++) p->args[i] = temp_arg(args[i]);
    p->args[3] = (uintptr_t)fn; p->args[4] = 0;
    TCGOP_CALLI(p) = 3; TCGOP_CALLO(p) = 0;
    for (unsigned i = 0; i < 3; i++) tcg_temp_free_internal(args[i]);
}

static unsigned env_dependency(size_t offset)
{
    if (offset - offsetof(CPUX86State, regs) < sizeof(((CPUX86State *)0)->regs))
        return (offset - offsetof(CPUX86State, regs)) / sizeof(target_ulong);
    return OBS_HIDDEN_BASE + offset / 8;
}

static unsigned dependency(TCGContext *s, TCGArg arg)
{
    TCGTemp *t = arg_temp(arg);
    unsigned index = t - s->temps;
    if (index < s->nb_globals && t->mem_base && t->mem_base->fixed_reg &&
        t->mem_offset >= 0 && t->mem_offset < sizeof(CPUX86State))
        return env_dependency(t->mem_offset);
    return 16 + index;
}

static ObsOp *descriptor(void)
{
    unsigned slot = descriptor_count++ % OBS_DESCRIPTOR_CHUNK;
    if (!slot) {
        ObsDescriptorChunk *chunk = g_new0(ObsDescriptorChunk, 1);
        chunk->next = descriptor_chunks;
        descriptor_chunks = chunk;
    }
    /* Old TBs, including queued flush/retranslation users, keep their exact
     * pointers. Chunks are nonmoving and are reclaimed only at finalization. */
    return &descriptor_chunks->ops[slot];
}

static bool bookkeeping_helper(const char *name)
{
    if (!name) return false;
    for (const SemHelperClass *h = sem_helper_class_table; h->helper_name; h++)
        if (!strcmp(name, h->helper_name)) return true;
    static const char *const names[] = {
        "instrument_call", "instrument_ret", "lookup_tb_ptr",
        "raise_exception", "raise_interrupt", "syscall", "exit_atomic"
    };
    for (unsigned i = 0; i < G_N_ELEMENTS(names); i++)
        if (!strcmp(name, names[i])) return true;
    return false;
}

static unsigned division_width(const char *name)
{
    static const char *const names[] = {
        "divb_AL", "idivb_AL", "divw_AX", "idivw_AX",
        "divl_EAX", "idivl_EAX", "divq_EAX", "idivq_EAX"
    };
    for (unsigned i = 0; i < G_N_ELEMENTS(names); i++)
        if (name && !strcmp(name, names[i])) return 8u << (i / 2);
    return 0;
}

static void outputs(TCGContext *s, const TCGOp *op, unsigned no, ObsOp *d)
{
    for (unsigned i = 0; i < no; i++) {
        unsigned id = dependency(s, op->args[i]);
        bool present = false;
        for (unsigned j = 0; j < d->nout; j++) present |= d->out[j] == id;
        if (!present) d->out[d->nout++] = id;
    }
}

static bool initialization_op(const TCGOp *op, ObsOp *d)
{
    d->word32 = !(tcg_op_defs[op->opc].flags & TCG_OPF_64BIT);
    switch (op->opc) {
    case INDEX_op_mov_i32: case INDEX_op_mov_i64:
        d->init_kind = I_MOVE; break;
    case INDEX_op_ext8u_i32: case INDEX_op_ext8u_i64:
        d->init_kind = I_ZEXT; d->init_length = 8; break;
    case INDEX_op_ext16u_i32: case INDEX_op_ext16u_i64:
        d->init_kind = I_ZEXT; d->init_length = 16; break;
    case INDEX_op_ext32u_i64: case INDEX_op_extu_i32_i64:
        d->init_kind = I_ZEXT; d->init_length = 32; break;
    case INDEX_op_ext8s_i32: case INDEX_op_ext8s_i64:
        d->init_kind = I_SEXT; d->init_length = 8; break;
    case INDEX_op_ext16s_i32: case INDEX_op_ext16s_i64:
        d->init_kind = I_SEXT; d->init_length = 16; break;
    case INDEX_op_ext32s_i64: case INDEX_op_ext_i32_i64:
        d->init_kind = I_SEXT; d->init_length = 32; break;
    case INDEX_op_extrl_i64_i32:
        d->init_kind = I_ZEXT; d->init_length = 32; break;
    case INDEX_op_extrh_i64_i32:
        d->init_kind = I_EXTRACT; d->init_start = 32; d->init_length = 32; break;
    case INDEX_op_deposit_i32: case INDEX_op_deposit_i64:
        d->init_kind = I_DEPOSIT; d->init_start = op->args[3]; d->init_length = op->args[4]; break;
    case INDEX_op_extract_i32: case INDEX_op_extract_i64:
        d->init_kind = I_EXTRACT; d->init_start = op->args[2]; d->init_length = op->args[3]; break;
    case INDEX_op_sextract_i32: case INDEX_op_sextract_i64:
        d->init_kind = I_SEXTRACT; d->init_start = op->args[2]; d->init_length = op->args[3]; break;
    case INDEX_op_and_i32: case INDEX_op_and_i64: d->init_kind = I_AND; break;
    case INDEX_op_or_i32: case INDEX_op_or_i64: d->init_kind = I_OR; break;
    case INDEX_op_xor_i32: case INDEX_op_xor_i64: d->init_kind = I_XOR; break;
    case INDEX_op_shl_i32: case INDEX_op_shl_i64: d->init_kind = I_SHL; break;
    case INDEX_op_shr_i32: case INDEX_op_shr_i64: d->init_kind = I_SHR; break;
    case INDEX_op_sar_i32: case INDEX_op_sar_i64: d->init_kind = I_SAR; break;
    default: break;
    }
    return d->init_kind == I_AND || d->init_kind == I_OR ||
           d->init_kind == I_SHL || d->init_kind == I_SHR || d->init_kind == I_SAR;
}

typedef struct ObsHelper {
    const char *name;
    unsigned kind, first, second, dst_bytes, src_bytes, vector_bytes;
} ObsHelper;

/* These signatures and read/write sets are from ops_sse.h, not suffix-based
 * guesses about arbitrary helpers. Pointer operands refer to actual env slots. */
#define VEC(n, k) {n "_xmm", k, 1, 2, 16, 16, 16}, {n "_mmx", k, 1, 2, 8, 8, 8}
#define FLOAT(n, k) {n "sd", k, 1, 2, 8, 8, 16}, {n "ss", k, 1, 2, 4, 4, 16}, \
                    {n "pd", k, 1, 2, 16, 16, 16}, {n "ps", k, 1, 2, 16, 16, 16}
static const ObsHelper cpu_helpers[] = {
    VEC("pxor", H_BINARY), VEC("pand", H_BINARY), VEC("pandn", H_BINARY), VEC("por", H_BINARY),
    VEC("pcmpeqb", H_BINARY), VEC("pcmpeqw", H_BINARY), VEC("pcmpeql", H_BINARY),
    VEC("pcmpgtb", H_BINARY), VEC("pcmpgtw", H_BINARY), VEC("pcmpgtl", H_BINARY),
    VEC("punpcklbw", H_BINARY), VEC("punpcklwd", H_BINARY), VEC("punpckldq", H_BINARY),
    VEC("punpckhbw", H_BINARY), VEC("punpckhwd", H_BINARY), VEC("punpckhdq", H_BINARY),
    {"punpcklqdq_xmm", H_UNPACK_LO, 1, 2, 16, 16, 16},
    {"punpckhqdq_xmm", H_UNPACK_HI, 1, 2, 16, 16, 16},
    {"pshufd_xmm", H_SHUFFLE, 0, 1, 16, 16, 16},
    {"pshuflw_xmm", H_SHUFFLE, 0, 1, 16, 16, 16},
    {"pshufhw_xmm", H_SHUFFLE, 0, 1, 16, 16, 16},
    {"pshufw_mmx", H_SHUFFLE, 0, 1, 8, 8, 8},
    {"shufpd", H_BINARY, 0, 1, 16, 16, 16},
    {"shufps", H_BINARY, 0, 1, 16, 16, 16},
    FLOAT("add", H_BINARY), FLOAT("sub", H_BINARY), FLOAT("mul", H_BINARY),
    FLOAT("div", H_BINARY), FLOAT("min", H_BINARY), FLOAT("max", H_BINARY),
    FLOAT("sqrt", H_UNARY),
    FLOAT("cmpeq", H_BINARY), FLOAT("cmplt", H_BINARY), FLOAT("cmple", H_BINARY),
    FLOAT("cmpunord", H_BINARY), FLOAT("cmpneq", H_BINARY), FLOAT("cmpnlt", H_BINARY),
    FLOAT("cmpnle", H_BINARY), FLOAT("cmpord", H_BINARY),
    {"ucomisd", H_COMPARE, 1, 2, 8, 8, 16}, {"comisd", H_COMPARE, 1, 2, 8, 8, 16},
    {"ucomiss", H_COMPARE, 1, 2, 4, 4, 16}, {"comiss", H_COMPARE, 1, 2, 4, 4, 16},
    {"cvtsi2sd", H_FROM_INT, 1, 2, 8, 4, 16}, {"cvtsq2sd", H_FROM_INT, 1, 2, 8, 8, 16},
    {"cvtsi2ss", H_FROM_INT, 1, 2, 4, 4, 16}, {"cvtsq2ss", H_FROM_INT, 1, 2, 4, 8, 16},
    {"cvttsd2si", H_TO_INT, 1, 0, 4, 8, 16}, {"cvttsd2sq", H_TO_INT, 1, 0, 8, 8, 16},
    {"cvttss2si", H_TO_INT, 1, 0, 4, 4, 16}, {"cvttss2sq", H_TO_INT, 1, 0, 8, 4, 16},
    {"cvtsd2si", H_TO_INT, 1, 0, 4, 8, 16}, {"cvtsd2sq", H_TO_INT, 1, 0, 8, 8, 16},
    {"cvtss2si", H_TO_INT, 1, 0, 4, 4, 16}, {"cvtss2sq", H_TO_INT, 1, 0, 8, 4, 16},
    {"cvtss2sd", H_UNARY, 1, 2, 8, 4, 16}, {"cvtsd2ss", H_UNARY, 1, 2, 4, 8, 16},
    {"cvtps2pd", H_UNARY, 1, 2, 16, 8, 16},
    {"movl_mm_T0_xmm", H_MOVE_INT, 0, 1, 8, 4, 16},
    {"movq_mm_T0_xmm", H_MOVE_INT, 0, 1, 8, 8, 16},
    {"movl_mm_T0_mmx", H_MOVE_INT, 0, 1, 8, 4, 8},
    {"movq_mm_T0_mmx", H_MOVE_INT, 0, 1, 8, 8, 8},
    {"movmskps", H_TO_INT, 1, 0, 4, 16, 16},
    {"movmskpd", H_TO_INT, 1, 0, 4, 16, 16},
    {"pmovmskb_xmm", H_TO_INT, 1, 0, 4, 16, 16},
    {"pmovmskb_mmx", H_TO_INT, 1, 0, 4, 8, 8},
};
#undef FLOAT
#undef VEC

static bool simd_cpu_helper(const char *name)
{
    /* ops_sse.h's only guest-memory writer is maskmov, whose successful
     * sparse stores already have semantic callbacks. Reuse the exact helper
     * declaration inventory rather than guessing purity from suffixes. */
    static const char *const names[] = {
#define OBS_HELPER_NAME(n) #n
#define DEF_HELPER_FLAGS_2(n, ...) OBS_HELPER_NAME(n),
#define DEF_HELPER_FLAGS_3(n, ...) OBS_HELPER_NAME(n),
#define DEF_HELPER_FLAGS_4(n, ...) OBS_HELPER_NAME(n),
#define DEF_HELPER_FLAGS_5(n, ...) OBS_HELPER_NAME(n),
#define SHIFT 0
#include "../target/i386/ops_sse_header.h"
#define SHIFT 1
#include "../target/i386/ops_sse_header.h"
#undef DEF_HELPER_FLAGS_2
#undef DEF_HELPER_FLAGS_3
#undef DEF_HELPER_FLAGS_4
#undef DEF_HELPER_FLAGS_5
#undef OBS_HELPER_NAME
    };
    if (!name || !strcmp(name, "maskmov_xmm") || !strcmp(name, "maskmov_mmx") ||
        !strcmp(name, "crc32")) return false;
    for (unsigned i = 0; i < G_N_ELEMENTS(names); i++)
        if (!strcmp(name, names[i])) return true;
    return false;
}

static bool instrument_cpu_helper(TCGContext *s, TCGOp *op, target_ulong pc,
                                   const char *name, unsigned no)
{
    if (!name) return false;
    if (!strcmp(name, "ldmxcsr")) {
        ObsOp *d = descriptor();
        *d = (ObsOp){.pc = pc, .kind = O_PARALLEL, .count = 1,
                     .src = {dependency(s, op->args[no + 1])},
                     .helper = name, .opcode = "call"};
        d->out[d->nout++] = env_dependency(offsetof(CPUX86State, mxcsr));
        const size_t starts[] = {offsetof(CPUX86State, fp_status), offsetof(CPUX86State, sse_status)};
        for (unsigned i = 0; i < G_N_ELEMENTS(starts); i++) {
            for (size_t at = starts[i] & ~(size_t)7;
                 at < starts[i] + sizeof(((CPUX86State *)0)->fp_status); at += 8) {
                if (d->nout == OBS_SOURCES) {
                    call(s, op, false, record, d, -1, -1, false);
                    d = descriptor();
                    *d = (ObsOp){.pc = pc, .kind = O_PARALLEL, .count = 1,
                                 .src = {dependency(s, op->args[no + 1])},
                                 .helper = name, .opcode = "call"};
                }
                d->out[d->nout++] = env_dependency(at);
            }
        }
        call(s, op, false, record, d, -1, -1, false);
        return true;
    }
    for (unsigned i = 0; i < G_N_ELEMENTS(cpu_helpers); i++) {
        const ObsHelper *h = &cpu_helpers[i];
        if (strcmp(name, h->name)) continue;
        ObsOp *d = descriptor();
        *d = (ObsOp){.pc = pc, .kind = O_CPU_HELPER, .cond = h->kind,
                     .init_start = h->dst_bytes, .init_length = h->src_bytes,
                     .width = h->vector_bytes, .helper = name, .opcode = "call",
                     .sign = h->first == 1 && !strchr(name, '_') &&
                             strcmp(name, "movmskps") && strcmp(name, "movmskpd")};
        bool scalar_in = h->kind == H_FROM_INT || h->kind == H_MOVE_INT;
        bool scalar_out = h->kind == H_TO_INT;
        if (scalar_in) d->src[d->count++] = dependency(s, op->args[no + h->second]);
        if (scalar_out) d->dst = dependency(s, op->args[0]);
        call(s, op, false, record, d, op->args[no + h->first],
             scalar_in || scalar_out ? (TCGArg)-1 : op->args[no + h->second], false);
        return true;
    }
    if (simd_cpu_helper(name)) {
        ObsOp *d = descriptor();
        unsigned width = g_str_has_suffix(name, "_mmx") ? 8 : 16;
        *d = (ObsOp){.pc = pc, .kind = O_CPU_HELPER, .cond = H_UNKNOWN,
                     .init_start = width, .helper = name, .opcode = "call"};
        call(s, op, false, record, d, op->args[no + 1], -1, false);
        return true;
    }
    return false;
}

static bool cpu_only_helper(const char *name)
{
    /* Audited fpu_helper.c scalar/stack operations, shift_helper_template.h
     * rotations, and seg_helper.c descriptor queries. No guest stores. */
    static const char *const names[] = {
        "rclb", "rclw", "rcll", "rclq", "rcrb", "rcrw", "rcrl", "rcrq",
        "flds_FT0", "fldl_FT0", "fildl_FT0", "flds_ST0", "fldl_ST0",
        "fildl_ST0", "fildll_ST0", "fsts_ST0", "fstl_ST0", "fist_ST0",
        "fistl_ST0", "fistll_ST0", "fistt_ST0", "fisttl_ST0", "fisttll_ST0",
        "fpush", "fpop", "fdecstp", "fincstp", "ffree_STN", "fmov_ST0_FT0",
        "fmov_FT0_STN", "fmov_ST0_STN", "fmov_STN_ST0", "fxchg_ST0_STN",
        "fcom_ST0_FT0", "fucom_ST0_FT0", "fcomi_ST0_FT0", "fucomi_ST0_FT0",
        "fadd_ST0_FT0", "fmul_ST0_FT0", "fsub_ST0_FT0", "fsubr_ST0_FT0",
        "fdiv_ST0_FT0", "fdivr_ST0_FT0", "fadd_STN_ST0", "fmul_STN_ST0",
        "fsub_STN_ST0", "fsubr_STN_ST0", "fdiv_STN_ST0", "fdivr_STN_ST0",
        "fchs_ST0", "fabs_ST0", "fld1_ST0", "fldl2t_ST0", "fldl2e_ST0",
        "fldpi_ST0", "fldlg2_ST0", "fldln2_ST0", "fldz_ST0", "fldz_FT0",
        "fnstsw", "fnstcw", "fldcw", "fclex", "fwait", "fninit",
        "f2xm1", "fyl2x", "fptan", "fpatan", "fxtract", "fprem1", "fprem",
        "fxam_ST0", "fyl2xp1", "fsqrt", "fsincos", "frndint", "fscale", "fsin", "fcos",
        "enter_mmx", "emms", "verr", "verw", "lar", "lsl"
    };
    if (!name) return false;
    for (unsigned i = 0; i < G_N_ELEMENTS(names); i++)
        if (!strcmp(name, names[i])) return true;
    return false;
}

static unsigned env_access_width(TCGOpcode opc, bool *store, bool *sign)
{
    *store = *sign = false;
    switch (opc) {
    case INDEX_op_ld8s_i32: case INDEX_op_ld8s_i64: *sign = true; /* fall through */
    case INDEX_op_ld8u_i32: case INDEX_op_ld8u_i64: return 1;
    case INDEX_op_ld16s_i32: case INDEX_op_ld16s_i64: *sign = true; /* fall through */
    case INDEX_op_ld16u_i32: case INDEX_op_ld16u_i64: return 2;
    case INDEX_op_ld32s_i64: *sign = true; /* fall through */
    case INDEX_op_ld32u_i64: case INDEX_op_ld_i32: return 4;
    case INDEX_op_ld_i64: return 8;
    case INDEX_op_st8_i32: case INDEX_op_st8_i64: *store = true; return 1;
    case INDEX_op_st16_i32: case INDEX_op_st16_i64: *store = true; return 2;
    case INDEX_op_st_i32: case INDEX_op_st32_i64: *store = true; return 4;
    case INDEX_op_st_i64: *store = true; return 8;
    default: return 0;
    }
}

static bool eip_only_constant(TCGContext *s, TCGOp *op)
{
    if (op->opc != INDEX_op_movi_i64 && op->opc != INDEX_op_movi_i32) return false;
    unsigned dst = dependency(s, op->args[0]);
    if (dst < 16 || dst >= OBS_HIDDEN_BASE) return false;
    TCGOp *store = QTAILQ_NEXT(op, link);
    bool write, sign;
    if (!store || env_access_width(store->opc, &write, &sign) != sizeof(target_ulong) ||
        !write || store->args[0] != op->args[0] ||
        !arg_temp(store->args[1])->fixed_reg ||
        store->args[2] != offsetof(CPUX86State, eip)) return false;
    /* A reused temp's constant is a real backwards-slice kill. Elide only
     * when every remaining use until redefinition is the skipped EIP store. */
    for (TCGOp *later = QTAILQ_NEXT(store, link); later;
         later = QTAILQ_NEXT(later, link)) {
        const TCGOpDef *def = &tcg_op_defs[later->opc];
        unsigned no = later->opc == INDEX_op_call ? TCGOP_CALLO(later) : def->nb_oargs;
        unsigned ni = later->opc == INDEX_op_call ? TCGOP_CALLI(later) : def->nb_iargs;
        for (unsigned i = 0; i < ni; i++)
            if (later->args[no + i] == op->args[0]) return false;
        for (unsigned i = 0; i < no; i++)
            if (later->args[i] == op->args[0]) return true;
    }
    return true;
}

static bool instrument_env(TCGContext *s, TCGOp *op, target_ulong pc)
{
    bool store, sign;
    unsigned width = env_access_width(op->opc, &store, &sign);
    if (!width || !arg_temp(op->args[1])->fixed_reg ||
        op->args[2] > sizeof(CPUX86State) - width) return false;
    size_t offset = op->args[2];
    /* EIP is dispatch bookkeeping, not a branch predicate or guest value.
     * Constants for other/reused scratch destinations still emit kills. */
    if (store && offset >= offsetof(CPUX86State, eip) &&
        offset + width <= offsetof(CPUX86State, eip) + sizeof(target_ulong))
        return true;
    unsigned shift = (offset & 7) * 8;
    if (!store) {
        ObsOp *d = descriptor();
        *d = (ObsOp){.pc = pc, .kind = O_DEF, .dst = dependency(s, op->args[0]),
                     .count = 1, .src = {env_dependency(offset)}, .sign = sign,
                     .init_kind = I_ENV_LOAD, .init_start = shift,
                     .init_length = width * 8,
                     .word32 = !(tcg_op_defs[op->opc].flags & TCG_OPF_64BIT),
                     .opcode = tcg_op_defs[op->opc].name};
        if (shift + width * 8 > 64) d->src[d->count++] = env_dependency((offset & ~7u) + 8);
        call(s, op, false, record, d, -1, -1, false);
    } else {
        unsigned consumed = 0;
        while (consumed < width) {
            size_t at = offset + consumed;
            unsigned bytes = MIN(width - consumed, 8 - (at & 7));
            ObsOp *d = descriptor();
            *d = (ObsOp){.pc = pc, .kind = O_DEF, .dst = env_dependency(at),
                         .count = 1, .src = {dependency(s, op->args[0])},
                         .init_kind = I_ENV_STORE, .init_start = (at & 7) * 8,
                         .init_length = bytes * 8, .cond = consumed * 8,
                         .opcode = tcg_op_defs[op->opc].name};
            if (bytes != 8) d->src[d->count++] = d->dst;
            call(s, op, false, record, d, -1, -1, false);
            consumed += bytes;
        }
    }
    return true;
}

static void lightweight_boundary(uint64_t pc, uint64_t a, uint64_t b)
{
    (void)a; (void)b;
    ObsOp context = {.pc = pc, .kind = O_INSN};
    /* Boundary-only context must never count the patch twice. */
    record((uintptr_t)&context, 0, 1);
}

static void lightweight_store(uint64_t width, uint64_t addr, uint64_t unused)
{
    (void)unused;
    if (!sem_allocator_body) observation_analysis_store(addr, width);
}

static void refusal_boundary(uintptr_t retaddr)
{
    if ((!deactivation_pending && !window_suspend_pending) || instrumentation_retired) return;
    CPUState *cpu = thread_cpu;
    /* This helper is emitted only at insn_start, never inside a multi-effect
     * instruction or a model/memory helper. Restart its untouched instruction
     * exactly once with ordinary memcheck/provenance instrumentation intact. */
    if (!cpu_restore_state(cpu, retaddr, true)) {
        hard_failure = failure = "deactivation-restore-failed";
        return;
    }
    if (deactivation_pending) instrumentation_retired = true;
    full_active = false;
    deactivation_pending = false;
    window_suspend_pending = false;
    tb_flush(cpu);
    cpu->exception_index = EXCP_INTERRUPT;
    cpu_loop_exit(cpu);
}

static void patch_entry(uint64_t unused, uint64_t a, uint64_t b)
{
    (void)unused; (void)a; (void)b;
    if (collector_stopped()) return;
    diagnostic_pc(D_PATCH, patch_pc + image_bias);
    if (!snapshot_only && !oracle_only && !full_active) {
        CPUState *cpu = thread_cpu;
        /* Helper calls spill architectural globals. Restore lazy x86 flags
         * and the exact instruction PC from this host return address BEFORE
         * queuing the flush. No guest effect of PATCH_LOC has run yet, even
         * when its insn_start lies in the middle of an old cached TB. */
        if (!cpu_restore_state(cpu, GETPC(), true)) {
            observation_analysis_unsupported("activation-restore-failed");
            return;
        }
        full_active = true;
        full_ever_activated = true;
        tb_flush(cpu);
        /* tb_flush is queued exclusive work, NOT an immediate invalidation.
         * Leave cpu_exec entirely so linux-user drains it before tb_find.
         * Returning or only leaving the TB could execute stale cached code. */
        cpu->exception_index = EXCP_INTERRUPT;
        cpu_loop_exit(cpu);
    }
    snapshot(thread_cpu->env_ptr);
}

static void instrument_lightweight(TCGContext *s)
{
    TCGOp *op, *next;
    target_ulong pc = 0;
    bool first = true;
    QTAILQ_FOREACH_SAFE(op, &s->ops, link, next) {
        if (op->opc == INDEX_op_insn_start) {
            pc = op->args[0];
            if (!oracle_only && first)
                call(s, op, true, lightweight_boundary,
                     (const ObsOp *)(uintptr_t)pc, -1, -1, false);
            first = false;
            if (pc == patch_pc + image_bias)
                call(s, op, true, patch_entry, NULL, -1, -1, false);
        } else if (!oracle_only && (op->opc == INDEX_op_qemu_st_i64 ||
                                    op->opc == INDEX_op_qemu_st_i32)) {
            unsigned width = 1u << (get_memop(op->args[2]) & MO_SIZE);
            /* Called after successful qemu_st only: faulting attempts do not
             * initialize bytes, and no scalar descriptor is needed. */
            call(s, op, true, lightweight_store,
                 (const ObsOp *)(uintptr_t)width, op->args[1], -1, false);
        } else if (snapshot_only && pc >= code_start && pc < code_end &&
                   (op->opc == INDEX_op_brcond_i64 || op->opc == INDEX_op_brcond_i32)) {
            ObsOp *d = descriptor();
            *d = (ObsOp){.pc = pc, .kind = O_BRANCH, .cond = op->args[2],
                         .word32 = op->opc == INDEX_op_brcond_i32};
            call(s, op, false, record, d, op->args[0], op->args[1], d->word32);
        }
    }
}

void observation_analysis_instrument(TCGContext *s)
{
    if (!observation_analysis_enabled || (collector_stopped() &&
                                          !deactivation_pending && !window_suspend_pending)) return;
    if (s->nb_temps > TCG_MAX_TEMPS - 3) {
        observation_analysis_unsupported("translation-temp-capacity");
        return;
    }
    TCGTempSet saved[TCG_TYPE_COUNT * 2];
    memcpy(saved, s->free_temps, sizeof(saved));
    /* Never reuse a translator temp still present in the raw op stream. */
    memset(s->free_temps, 0, sizeof(s->free_temps));
    if (deactivation_pending || window_suspend_pending) {
        TCGOp *op;
        QTAILQ_FOREACH(op, &s->ops, link) {
            if (op->opc != INDEX_op_insn_start) continue;
            ObsOp *d = descriptor();
            *d = (ObsOp){.pc = op->args[0], .kind = O_INSN, .sign = true};
            call(s, op, true, record, d, -1, -1, false);
            break;
        }
        memcpy(s->free_temps, saved, sizeof(saved));
        return;
    }
    if (!full_active) {
        instrument_lightweight(s);
        memcpy(s->free_temps, saved, sizeof(saved));
        return;
    }
    TCGOp *op, *next;
    target_ulong pc = 0;
    bool first = true;
    QTAILQ_FOREACH_SAFE(op, &s->ops, link, next) {
        if (op->opc == INDEX_op_insn_start) pc = op->args[0];
        bool main = pc >= code_start && pc < code_end;
        bool mem = op->opc == INDEX_op_qemu_ld_i64 || op->opc == INDEX_op_qemu_ld_i32 || op->opc == INDEX_op_qemu_st_i64 || op->opc == INDEX_op_qemu_st_i32;
        if (!main && !mem && op->opc != INDEX_op_insn_start) continue;
        const TCGOpDef *def = &tcg_op_defs[op->opc];
        unsigned no = def->nb_oargs, ni = def->nb_iargs;
        bool branch = op->opc == INDEX_op_brcond_i64 || op->opc == INDEX_op_brcond_i32;
        if (op->opc == INDEX_op_call) {
            no = TCGOP_CALLO(op); ni = TCGOP_CALLI(op);
            const char *name = tcg_find_helper(s, op->args[no + ni]);
            /* Audit exact registry entries, never a helper-name prefix. */
            if (bookkeeping_helper(name)) continue;
            if (no > OBS_SOURCES || ni > OBS_SOURCES - 2) {
                observation_analysis_unsupported("dependency-capacity"); break;
            }
            if (name && (!strcmp(name, "rdtsc") || !strcmp(name, "rdtscp") ||
                         !strcmp(name, "rdpmc") || !strcmp(name, "cpuid"))) {
                ObsOp *d = descriptor();
                *d = (ObsOp){.pc = pc, .kind = O_BAD, .opcode = def->name, .helper = name,
                             .nout = 2, .out = {0, 2}, .initialized_outputs = true};
                if (!strcmp(name, "rdtscp") || !strcmp(name, "cpuid")) d->out[d->nout++] = 1;
                if (!strcmp(name, "cpuid")) d->out[d->nout++] = 3;
                call(s, op, true, record, d, -1, -1, false);
                continue;
            }
            unsigned width = division_width(name);
            if (!no && width) {
                ObsOp *d = descriptor();
                *d = (ObsOp){.pc = pc, .kind = O_DIV, .width = width, .init_kind = I_DIV,
                             .opcode = def->name, .helper = name};
                for (unsigned i = 0; i < ni; i++) {
                    TCGArg arg = op->args[i];
                    if (arg != TCG_CALL_DUMMY_ARG && !arg_temp(arg)->fixed_reg)
                        d->src[d->count++] = dependency(s, arg);
                }
                /* Faults include implicit dividends (overflow is not only a
                 * divisor-zero fault). Byte division preserves upper RAX;
                 * word division preserves both upper halves. */
                d->src[d->count++] = 0;
                if (width != 8) d->src[d->count++] = 2;
                call(s, op, false, record, d, -1, -1, false);
                ObsOp *result = descriptor();
                *result = *d;
                result->kind = O_PARALLEL;
                result->out[result->nout++] = 0;
                if (width != 8) result->out[result->nout++] = 2;
                call(s, op, true, record, result, -1, -1, false);
                continue;
            }
            if (instrument_cpu_helper(s, op, pc, name, no)) continue;
            bool pure = name && (!strcmp(name, "cc_compute_all") ||
                                  !strcmp(name, "cc_compute_c") ||
                                  !strcmp(name, "pdep") || !strcmp(name, "pext"));
            if (!pure || !no) {
                ObsOp *bad = descriptor();
                bool local = (op->args[no + ni + 1] & TCG_CALL_NO_RWG_SE) == TCG_CALL_NO_RWG_SE;
                bool cpu = cpu_only_helper(name);
                *bad = (ObsOp){.pc = pc, .kind = O_BAD, .opcode = def->name,
                               .helper = name, .all_regs = !local && !cpu,
                               .all_mem = false, .lifetime = false};
                outputs(s, op, no, bad);
                if (cpu) {
                    size_t lo = offsetof(CPUX86State, fpstt), hi = offsetof(CPUX86State, mmx_status);
                    if (name[0] == 'r' || !strcmp(name, "verr") || !strcmp(name, "verw") ||
                        !strcmp(name, "lar") || !strcmp(name, "lsl")) {
                        lo = offsetof(CPUX86State, cc_src); hi = lo + sizeof(target_ulong);
                    }
                    for (size_t at = lo & ~(size_t)7; at < hi; at += 8) {
                        if (bad->nout == OBS_SOURCES) {
                            call(s, op, true, record, bad, -1, -1, false);
                            bad = descriptor();
                            *bad = (ObsOp){.pc = pc, .kind = O_BAD,
                                           .opcode = def->name, .helper = name};
                        }
                        bad->out[bad->nout++] = env_dependency(at);
                    }
                }
                call(s, op, true, record, bad, -1, -1, false);
                continue;
            }
        }
        if (op->opc == INDEX_op_insn_start) {
            ObsOp *d = descriptor();
            *d = (ObsOp){.pc = pc, .kind = O_INSN, .sign = true,
                         .dst = first ? 16u + s->nb_globals : 0};
            first = false;
            call(s, op, true, record, d, -1, -1, false);
        } else if (mem) {
            ObsOp *d = descriptor();
            TCGMemOp mo = get_memop(op->args[2]);
            bool load = op->opc == INDEX_op_qemu_ld_i64 || op->opc == INDEX_op_qemu_ld_i32;
            *d = (ObsOp){.pc = pc, .kind = load ? O_LOAD : O_STORE, .dst = dependency(s, op->args[0]), .count = 1, .width = 1u << (mo & MO_SIZE), .sign = (mo & MO_SIGN) != 0};
            d->src[0] = dependency(s, op->args[1]);
            call(s, op, false, record, d, op->args[1], -1, false);
            call(s, op, true, commit, d, -1, -1, false);
        } else if (eip_only_constant(s, op) || instrument_env(s, op, pc)) {
            continue;
        } else if ((no && !strncmp(def->name, "ld", 2)) || (def->flags & TCG_OPF_VECTOR)) {
            if (no > OBS_SOURCES) { observation_analysis_unsupported("dependency-capacity"); break; }
            ObsOp *d = descriptor();
            *d = (ObsOp){.pc = pc, .kind = O_BAD, .opcode = def->name,
                         .all_regs = !no};
            outputs(s, op, no, d);
            if (!no && ni && arg_temp(op->args[ni - 1])->fixed_reg &&
                op->args[ni] < sizeof(CPUX86State)) {
                d->all_regs = false;
                d->out[d->nout++] = OBS_HIDDEN_BASE + op->args[ni] / 8;
            }
            call(s, op, true, record, d, -1, -1, false);
        } else if (branch || no) {
            if (ni > OBS_SOURCES || no > OBS_SOURCES) { observation_analysis_unsupported("dependency-capacity"); break; }
            if (op->opc == INDEX_op_discard) continue;
            ObsOp *d = descriptor();
            *d = (ObsOp){.pc = pc, .kind = branch ? O_BRANCH : no > 1 ? O_PARALLEL : O_DEF,
                         .dst = branch ? 0 : dependency(s, op->args[0]),
                         .word32 = op->opc == INDEX_op_brcond_i32, .opcode = def->name};
            if (no > 1) outputs(s, op, no, d);
            for (unsigned i = 0; i < ni; i++) {
                TCGArg arg = op->args[no + i];
                if (arg == TCG_CALL_DUMMY_ARG || arg_temp(arg)->fixed_reg) continue;
                d->src[d->count++] = dependency(s, arg);
            }
            if (branch) d->cond = op->args[2];
            bool values = !branch && op->opc != INDEX_op_call && initialization_op(op, d);
            call(s, op, false, record, d,
                 branch ? op->args[0] : values ? op->args[no] : (TCGArg)-1,
                 branch ? op->args[1] : values ? op->args[no + 1] : (TCGArg)-1,
                 d->word32);
        } else if (main && op->opc != INDEX_op_set_label && op->opc != INDEX_op_br &&
                   op->opc != INDEX_op_mb && op->opc != INDEX_op_exit_tb &&
                   op->opc != INDEX_op_goto_tb && op->opc != INDEX_op_goto_ptr &&
                   op->opc != INDEX_op_discard) {
            ObsOp *d = descriptor();
            *d = (ObsOp){.pc = pc, .kind = O_BAD, .opcode = def->name,
                         .all_regs = true};
            call(s, op, true, record, d, -1, -1, false);
        }
    }
    memcpy(s->free_temps, saved, sizeof(saved));
}

void observation_analysis_image_range(target_ulong base, target_ulong size)
{
    if (!observation_analysis_enabled || !size) return;
    if (!image_ranges) image_ranges = g_array_new(false, false, sizeof(ObsImageRange));
    ObsImageRange range = {.base = base, .end = base + size};
    g_array_append_val(image_ranges, range);
}

void observation_analysis_image(target_ulong bias, target_ulong code,
                                target_ulong end, target_ulong data,
                                target_ulong dend)
{
    if (!observation_analysis_enabled) return;
    image_bias = bias; code_start = code; code_end = end;
    data_start = data; data_end = dend;
    if (patch_pc + bias < code || patch_pc + bias >= end) observation_analysis_unsupported("patch-outside-main-image");
}

static const unsigned argument_regs[] = {7, 6, 2};

static unsigned reserve_arg(void)
{
    for (unsigned n = 0; n < G_N_ELEMENTS(saved_used); n++) {
        unsigned id = saved_next++;
        if (saved_next == OBS_DEPS) saved_next = OBS_SAVED_BASE;
        if (!saved_used[id - OBS_SAVED_BASE]) {
            saved_used[id - OBS_SAVED_BASE] = true;
            return id;
        }
    }
    observation_analysis_unsupported("saved-argument-capacity");
    return 0;
}

const unsigned *observation_analysis_args(ObservationArgs *args)
{
    if (!observation_analysis_enabled || oracle_only || collector_stopped()) return argument_regs;
    if (!hit || snapshot_only) {
        /* Summaries still need entry initialization, not caller-saved values
         * clobbered by the callee. These scratch proofs reserve no frame IDs
         * and emit no dependencies outside a full event window. */
        static const unsigned proof_args[] = {OBS_SAVED_BASE, OBS_SAVED_BASE + 1, OBS_SAVED_BASE + 2};
        for (unsigned i = 0; i < 3; i++) {
            defined[proof_args[i]] = true;
            value_initialized[proof_args[i]] = args->initialized[i];
        }
        return proof_args;
    }
    if (args->epoch == saved_epoch) return args->ids;
    /* A frame may span a patch visit (e.g. a libc callback). Its entry
     * arguments are not necessarily the registers at that visit. Keep their
     * initialization, but explicitly leave their old dependencies unresolved. */
    args->epoch = saved_epoch;
    for (unsigned i = 0; i < 3; i++) {
        args->ids[i] = reserve_arg();
        unknown_at(current_pc, "model-argument-before-patch", &args->ids[i], 1,
                   0, 0, false, false, false, NULL, NULL);
        value_initialized[args->ids[i]] = args->initialized[i];
    }
    return args->ids;
}

void observation_analysis_save_args(CPUArchState *env, ObservationArgs *args)
{
    (void)env;
    memset(args, 0, sizeof(*args));
    if (!observation_analysis_enabled || oracle_only || collector_stopped()) return;
    for (unsigned i = 0; i < 3; i++)
        args->initialized[i] = !hit || snapshot_only ? UINT64_MAX : value_initialized[argument_regs[i]];
    if (!hit || snapshot_only) return;
    args->epoch = saved_epoch;
    for (unsigned i = 0; i < 3; i++) {
        args->ids[i] = reserve_arg();
        ObsOp d = {.pc = current_pc, .kind = O_DEF, .dst = args->ids[i],
                   .count = 1, .src = {argument_regs[i]}, .init_kind = I_MOVE};
        /* Reuse is safe within a window: every reservation defines the new
         * version, so a reverse slice crosses each call's own operands. */
        record((uintptr_t)&d, 0, 0);
    }
}

void observation_analysis_release_args(ObservationArgs *args)
{
    if (!observation_analysis_enabled || args->epoch != saved_epoch) return;
    for (unsigned i = 0; i < 3; i++) {
        unsigned id = args->ids[i];
        if (id >= OBS_SAVED_BASE && id < OBS_DEPS) saved_used[id - OBS_SAVED_BASE] = false;
    }
    args->epoch = 0;
}

void observation_analysis_active_args(ObservationArgs *args)
{
    active_args = args;
}

void observation_analysis_model_access(unsigned address_mask, unsigned size_mask)
{
    if (!observation_analysis_enabled) return;
    model_address_mask = address_mask;
    model_size_mask = size_mask;
}

bool observation_analysis_accept_finding(target_ulong pc)
{
    return !observation_analysis_enabled ||
        (hit && (!target_fault_pc || normalized(pc) == target_fault_pc));
}

void observation_analysis_bind_args(const unsigned args[3], int kind, target_ulong old_base)
{
    if (!observation_analysis_enabled || oracle_only || collector_stopped()) return;
    if (realloc_source) {
        /* A zero-size realloc can retire without publishing a replacement. */
        release_bitmap(realloc_source);
        realloc_source = NULL;
    }
    memcpy(bound_args, args, sizeof(bound_args));
    allocator_kind = kind; allocator_old = old_base;
}

static void result_to(unsigned dst, const unsigned args[3], unsigned mask,
                      target_ulong a, target_ulong an,
                      target_ulong b, target_ulong bn)
{
    if (!observation_analysis_enabled || oracle_only || collector_stopped()) return;
    if (an > OBS_BYTES || bn > OBS_BYTES - an || a + an < a || b + bn < b) {
        observation_analysis_unsupported("summary-interval-capacity"); return;
    }
    if (!hit || snapshot_only) {
        defined[dst] = true;
        value_initialized[dst] = UINT64_MAX;
        return;
    }
    ObsOp d = {.pc = current_pc};
    for (unsigned i = 0; i < 3; i++) if (mask & (1u << i)) d.src[d.count++] = args[i];
    need(&d);
    bool valid = true;
    for (unsigned i = 0; i < d.count; i++) valid &= value_initialized[d.src[i]] == UINT64_MAX;
    for (target_ulong i = 0; i < an; i++) valid &= initialized(a + i);
    for (target_ulong i = 0; i < bn; i++) valid &= initialized(b + i);
    defined[dst] = true; dependency_free[dst] = false;
    value_initialized[dst] = valid ? UINT64_MAX : 0;
    if (!event()) return;
    fprintf(trace, "{\"kind\":\"summary\",\"pc\":%" PRIu64 ",\"dst\":%u,\"src\":", (uint64_t)normalized(current_pc), dst);
    ids(d.src, d.count);
    fprintf(trace, ",\"mem\":[");
    if (an) fprintf(trace, "{\"addr\":%" PRIu64 ",\"size\":%" PRIu64 "}", (uint64_t)a, (uint64_t)an);
    if (bn) fprintf(trace, "%s{\"addr\":%" PRIu64 ",\"size\":%" PRIu64 "}", an ? "," : "", (uint64_t)b, (uint64_t)bn);
    fprintf(trace, "]}\n");
}

void observation_analysis_result(const unsigned args[3], unsigned mask,
                                 target_ulong a, target_ulong an,
                                 target_ulong b, target_ulong bn)
{
    result_to(0, args, mask, a, an, b, bn);
}

void observation_analysis_save_result(ObservationArgs *saved,
                                      const unsigned args[3], unsigned mask,
                                      target_ulong a, target_ulong an,
                                      target_ulong b, target_ulong bn)
{
    memset(saved, 0, sizeof(*saved));
    if (!observation_analysis_enabled || oracle_only || collector_stopped()) return;
    saved->epoch = saved_epoch;
    for (unsigned i = 0; i < 3; i++) saved->ids[i] = reserve_arg();
    result_to(saved->ids[0], args, mask, a, an, b, bn);
    saved->initialized[0] = value_initialized[saved->ids[0]];
    for (unsigned i = 1; i < 3; i++) {
        ObsOp d = {.pc = current_pc, .kind = O_DEF, .dst = saved->ids[i]};
        record((uintptr_t)&d, 0, 0);
        saved->initialized[i] = UINT64_MAX;
    }
}

void observation_analysis_result_store(const unsigned args[3], unsigned mask,
                                       target_ulong a, target_ulong an,
                                       target_ulong b, target_ulong bn,
                                       target_ulong dst, target_ulong size)
{
    if (!observation_analysis_enabled || oracle_only || collector_stopped() || !size) return;
    if (size > OBS_BYTES || dst + size < dst) {
        observation_analysis_unsupported("result-store-capacity"); return;
    }
    unsigned id = reserve_arg();
    result_to(id, args, mask, a, an, b, bn);
    initialize_range(dst, size, true);
    if (event()) fprintf(trace, "{\"kind\":\"store\",\"pc\":%" PRIu64
                         ",\"addr\":%" PRIu64 ",\"size\":%" PRIu64
                         ",\"src\":[%u],\"addr_regs\":[]}\n",
                         (uint64_t)normalized(current_pc), (uint64_t)dst,
                         (uint64_t)size, id);
    if (id >= OBS_SAVED_BASE) saved_used[id - OBS_SAVED_BASE] = false;
}

void observation_analysis_stdio_begin(target_ulong read_base,
                                      target_ulong read_size,
                                      target_ulong dst, target_ulong capacity)
{
    if (!observation_analysis_enabled || oracle_only || collector_stopped()) return;
    if (!stdio_frames) stdio_frames = g_array_new(false, false, sizeof(ObsStdio));
    ObsStdio f = {.read_base = read_base, .read_size = read_size,
                  .dst = dst, .capacity = capacity};
    if (read_base + read_size < read_base) f.read_size = 0;
    if (dst + capacity < dst) f.capacity = 0;
    const unsigned empty[3] = {0};
    observation_analysis_save_result(&f.deps, empty, 0, 0, 0, 0, 0);
    g_array_append_val(stdio_frames, f);
}

static void stdio_load_span(ObsStdio *f, target_ulong addr, target_ulong size,
                             target_ulong base, target_ulong length)
{
    target_ulong lo = MAX(addr, base), hi = MIN(addr + size, base + length);
    if (lo >= hi) return;
    const unsigned *args = observation_analysis_args(&f->deps);
    result_to(args[0], args, f->loaded ? 1 : 0, lo, hi - lo, 0, 0);
    f->deps.initialized[0] = value_initialized[args[0]];
    f->loaded = true;
}

static void stdio_load(target_ulong addr, target_ulong size)
{
    if (!stdio_frames || !size || addr + size < addr) return;
    for (unsigned i = 0; i < stdio_frames->len; i++) {
        ObsStdio *f = &g_array_index(stdio_frames, ObsStdio, i);
        stdio_load_span(f, addr, size, f->read_base, f->read_size);
        if (f->input_base != f->read_base || f->input_size != f->read_size)
            stdio_load_span(f, addr, size, f->input_base, f->input_size);
    }
}

static bool stdio_store(target_ulong addr, target_ulong size)
{
    if (!stdio_frames || !stdio_frames->len || executing_main) return false;
    ObsStdio *f = &g_array_index(stdio_frames, ObsStdio, stdio_frames->len - 1);
    target_ulong lo = MAX(addr, f->dst), hi = MIN(addr + size, f->dst + f->capacity);
    if (!f->loaded || lo >= hi) return false;
    if (addr < lo) unknown_at(current_pc, "unsupported-helper-store-semantics", NULL, 0,
                              addr, lo - addr, false, false, false, NULL, NULL);
    if (hi < addr + size) unknown_at(current_pc, "unsupported-helper-store-semantics", NULL, 0,
                                     hi, addr + size - hi, false, false, false, NULL, NULL);
    const unsigned *args = observation_analysis_args(&f->deps);
    if (event()) fprintf(trace, "{\"kind\":\"store\",\"pc\":%" PRIu64
                         ",\"addr\":%" PRIu64 ",\"size\":%" PRIu64
                         ",\"src\":[%u],\"addr_regs\":[]}\n",
                         (uint64_t)normalized(current_pc), (uint64_t)lo,
                         (uint64_t)(hi - lo), args[0]);
    initialize_range(addr, size, true);
    return true;
}

void observation_analysis_stdio_end(const unsigned args[3], unsigned mask,
                                    bool result_reads)
{
    if (!observation_analysis_enabled || ended || !stdio_frames || !stdio_frames->len) return;
    ObsStdio *f = &g_array_index(stdio_frames, ObsStdio, stdio_frames->len - 1);
    observation_analysis_result(args, mask, 0, 0, 0, 0);
    if (result_reads && f->loaded) {
        const unsigned *deps = observation_analysis_args(&f->deps);
        ObsOp d = {.pc = current_pc, .kind = O_DEF, .dst = 0,
                   .count = 2, .src = {0, deps[0]}};
        record((uintptr_t)&d, 0, 0);
    }
    observation_analysis_release_args(&f->deps);
    g_array_set_size(stdio_frames, stdio_frames->len - 1);
}

void observation_analysis_clobber(void)
{
    if (!observation_analysis_enabled) return;
    const unsigned saved[] = {0, 1, 2, 6, 7, 8, 9, 10, 11};
    observation_analysis_unknown("caller-saved-clobber", saved, G_N_ELEMENTS(saved),
                                 0, 0, false, false, false);
}

void observation_analysis_model(bool active, bool supported)
{
    if (!observation_analysis_enabled) return;
    (void)supported;
    modeled_body = active;
    if (!active) model_effects = true;
}

void observation_analysis_model_effects(bool enabled)
{
    if (observation_analysis_enabled) model_effects = enabled;
}

void observation_analysis_alloc(target_ulong base, target_ulong size, target_ulong pc,
                                uint64_t id, uint32_t gen, int producer)
{
    if (!observation_analysis_enabled || oracle_only || collector_stopped()) return;
    ObsObject *old = producer == PROV_PRODUCER_REALLOC_RETURN ? realloc_source : NULL;
    if (base + size < base) {
        observation_analysis_unsupported("object-address-wrap");
        return;
    }
    /* A freed object normally leaves live_objects before retirement, but an
     * unhooked free path can leave a stale entry at a soon-to-be-reused base. */
    ObsObject *stale = g_hash_table_lookup(live_objects, (gpointer)(uintptr_t)base);
    if (stale) {
        g_hash_table_remove(live_objects, (gpointer)(uintptr_t)base);
        GSequenceIter *stale_it = g_sequence_lookup(object_index, stale,
                                                    object_compare, NULL);
        if (stale_it) g_sequence_remove(stale_it);
        object_cache = NULL;
        stale->live = false;
        release_bitmap(stale);
        g_queue_push_tail(&freed_objects, stale);
        if (freed_objects.length > OBS_QUARANTINE) {
            ObsObject *evicted = g_queue_pop_head(&freed_objects);
            release_bitmap(evicted);
            shadow_bytes -= OBS_INLINE_BYTES;
            g_free(evicted);
        }
    }
    if (g_hash_table_size(live_objects) >= max_objects) {
        diagnostic_refusal("object-metadata-capacity", "object", "live-object-limit",
                           pc, NULL);
        observation_analysis_unsupported("object-metadata-capacity");
        return;
    }
    if (!shadow_charge(OBS_INLINE_BYTES)) return;
    ObsObject *o = g_new0(ObsObject, 1);
    *o = (ObsObject){.base = base, .size = size, .pc = pc, .id = id, .gen = gen,
                     .live = true, .lifetime_known = true, .init_extent = size,
                     .init_default = producer == PROV_PRODUCER_CALLOC_RETURN};
    target_ulong preserved = old ? MIN(size, old->size) : 0;
    if (old) {
        if (old->lifetime_known) {
            o->init_default = old->init_default;
            o->init_extent = MIN(old->init_extent, preserved);
            o->init_bitmap = old->init_bitmap; old->init_bitmap = NULL;
            if (o->init_bitmap) {
                GHashTableIter it;
                gpointer key, value;
                g_hash_table_iter_init(&it, o->init_bitmap);
                while (g_hash_table_iter_next(&it, &key, &value)) {
                    target_ulong base = ((uintptr_t)key - 1) * OBS_OBJECT_PAGE;
                    if (base >= preserved) {
                        g_hash_table_iter_remove(&it);
                        shadow_bytes -= OBS_INIT_PAGE_BYTES;
                    } else if (preserved - base < OBS_OBJECT_PAGE)
                        assign_bits(value, preserved - base, OBS_OBJECT_PAGE, false);
                }
            } else if (old->init_small) {
                o->init_small = true;
                memcpy(o->small_bits, old->small_bits, sizeof(o->small_bits));
                if (preserved < sizeof(o->small_bits) * 8)
                    assign_bits(o->small_bits, preserved, sizeof(o->small_bits) * 8, false);
                old->init_small = false;
            } else {
                for (unsigned i = 0; i < old->init_count; i++) {
                    ObsInitRange r = old->init[i];
                    if (r.lo >= preserved) break;
                    r.hi = MIN(r.hi, preserved);
                    o->init[o->init_count++] = r;
                }
            }
            old->init_count = 0;
        } else release_bitmap(old);
        realloc_source = NULL;
    }
    g_hash_table_insert(live_objects, (gpointer)(uintptr_t)base, o);
    g_sequence_insert_sorted(object_index, o, object_compare, NULL);
    object_cache = NULL;
    ObsOp deps = {.pc = pc};
    if (allocator_kind == PROV_OP_REALLOC) {
        deps.src[deps.count++] = bound_args[0];
        deps.src[deps.count++] = bound_args[1];
    } else {
        deps.src[deps.count++] = bound_args[0];
        if (allocator_kind == PROV_OP_CALLOC) deps.src[deps.count++] = bound_args[1];
    }
    need(&deps);
    defined[0] = true;
    dependency_free[0] = false;
    value_initialized[0] = UINT64_MAX;
    if (!event()) return;
    fprintf(trace, "{\"kind\":\"alloc\",\"pc\":%" PRIu64 ",\"addr\":%" PRIu64 ",\"size\":%" PRIu64 ",\"object_id\":%" PRIu64 ",\"generation\":%u,\"src\":", (uint64_t)normalized(pc), (uint64_t)base, (uint64_t)size, id, gen);
    ids(deps.src, deps.count);
    if (producer == PROV_PRODUCER_REALLOC_RETURN)
        fprintf(trace, ",\"old_addr\":%" PRIu64 ",\"preserved_size\":%" PRIu64, (uint64_t)allocator_old, (uint64_t)preserved);
    fprintf(trace, ",\"dst\":0}\n");
}

void observation_analysis_free(target_ulong base)
{
    if (!observation_analysis_enabled || oracle_only || collector_stopped()) return;
    ObsObject *o = g_hash_table_lookup(live_objects, (gpointer)(uintptr_t)base);
    if (!o) return;
    g_hash_table_remove(live_objects, (gpointer)(uintptr_t)base);
    GSequenceIter *it = g_sequence_lookup(object_index, o, object_compare, NULL);
    if (it) g_sequence_remove(it);
    object_cache = NULL;
    o->live = false;
    /* Realloc publishes retirement before creation. Only that pending
     * transfer needs initialization exceptions; tombstones retain metadata. */
    if (allocator_kind == PROV_OP_REALLOC && allocator_old == base) realloc_source = o;
    else release_bitmap(o);
    g_queue_push_tail(&freed_objects, o);
    if (freed_objects.length > OBS_QUARANTINE) {
        ObsObject *old = g_queue_pop_head(&freed_objects);
        release_bitmap(old);
        shadow_bytes -= OBS_INLINE_BYTES;
        g_free(old);
    }
    ObsOp deps = {.pc = current_pc, .count = 1, .src = {bound_args[0]}};
    need(&deps);
    if (event()) fprintf(trace, "{\"kind\":\"free\",\"pc\":%" PRIu64 ",\"addr\":%" PRIu64 ",\"object_id\":%" PRIu64 ",\"generation\":%u,\"src\":[%u]}\n", (uint64_t)normalized(current_pc), (uint64_t)base, o->id, o->gen, bound_args[0]);
}

void observation_analysis_copy(CPUArchState *env, target_ulong src, target_ulong dst, target_ulong size)
{
    (void)env;
    if (!observation_analysis_enabled || oracle_only || !size || collector_stopped() || !model_effects) return;
    if (src + size < src || dst + size < dst) { observation_analysis_unsupported("copy-capacity"); return; }
    /* Read the entire source run before changing the destination. Direction
     * preserves entry proofs for overlapping memmove, even before the patch. */
    bool reverse = dst > src && dst - src < size;
    target_ulong remaining = size, done = 0;
    while (remaining && !collector_stopped()) {
        target_ulong a = reverse ? src + remaining - 1 : src + done;
        bool value = initialized(a);
        target_ulong n = 1;
        ObsObject *o = object_at(a);
        if (o && !o->init_bitmap && !o->init_small) {
            target_ulong offset = a - o->base, lo = 0, hi = o->size;
            if (o->init_default && o->init_extent < o->size) {
                if (offset < o->init_extent) hi = o->init_extent;
                else lo = o->init_extent;
            }
            for (unsigned i = 0; i < o->init_count; i++) {
                ObsInitRange r = o->init[i];
                if (r.hi <= offset) lo = MAX(lo, r.hi);
                else if (r.lo > offset) { hi = MIN(hi, r.lo); break; }
                else { lo = MAX(lo, r.lo); hi = MIN(hi, r.hi); break; }
            }
            n = MIN(remaining, reverse ? offset - lo + 1 : hi - offset);
        } else {
            target_ulong offset = o ? a - o->base : a;
            unsigned page_size = o ? OBS_OBJECT_PAGE : OBS_INIT_PAGE;
            target_ulong limit = MIN(remaining, reverse ? offset % page_size + 1 :
                                                        page_size - offset % page_size);
            if (o) {
                limit = MIN(limit, reverse ? offset + 1 : o->size - offset);
                if (o->init_default) {
                    if (offset < o->init_extent && !reverse) limit = MIN(limit, o->init_extent - offset);
                    else if (offset >= o->init_extent && reverse) limit = MIN(limit, offset - o->init_extent + 1);
                }
            }
            uint8_t *page = o && o->init_bitmap ? g_hash_table_lookup(o->init_bitmap,
                (gpointer)(uintptr_t)(offset / OBS_OBJECT_PAGE + 1)) : NULL;
            if (o && o->init_bitmap && !page) n = limit;
            else while (n < limit && initialized(reverse ? a - n : a + n) == value) n++;
        }
        target_ulong offset = reverse ? remaining - n : done;
        initialize_range(dst + offset, n, value);
        remaining -= n; done += n;
    }
    ObsOp deps = {.pc = current_pc, .count = 3};
    memcpy(deps.src, bound_args, sizeof(bound_args));
    need(&deps);
    if (event()) fprintf(trace, "{\"kind\":\"copy\",\"pc\":%" PRIu64 ",\"src_addr\":%" PRIu64 ",\"dst_addr\":%" PRIu64 ",\"size\":%" PRIu64 ",\"addr_regs\":[%u,%u],\"size_regs\":[%u]}\n", (uint64_t)normalized(current_pc), (uint64_t)src, (uint64_t)dst, (uint64_t)size, bound_args[0], bound_args[1], bound_args[2]);
}

void observation_analysis_overwrite(CPUArchState *env, target_ulong addr, target_ulong size, int cls)
{
    if (!observation_analysis_enabled || oracle_only || !size || collector_stopped()) return;
    /* A complete allocator summary owns its internal arena mappings. They do
     * not overwrite caller stack/global bytes or unrelated live objects. */
    if (cls == SEM_OP_MAPPING && sem_allocator_body && !executing_main) return;
    if (cls == SEM_OP_LIBC_MODEL && !model_effects) return;
    if (addr + size < addr) {
        observation_analysis_unsupported("overwrite-capacity"); return;
    }
    if (cls == SEM_OP_SYSCALL) {
        /* Every exact committed kernel output is an external input interval,
         * regardless of the syscall's numeric return value or family. */
        observation_analysis_read(env, addr, size);
    } else if (cls == SEM_OP_LIBC_MODEL) {
        ObsOp deps = {.pc = current_pc, .count = 2,
                      .src = {bound_args[0], bound_args[2]}};
        bool zero = allocator_kind == OBSERVATION_ANALYSIS_ZERO_FILL;
        if (!zero) deps.src[deps.count++] = bound_args[1];
        need(&deps);
        bool byte_initialized = !hit || snapshot_only || zero ||
                                (value_initialized[bound_args[1]] & 0xff) == 0xff;
        initialize_range(addr, size, byte_initialized);
        if (!event()) return;
        fprintf(trace, "{\"kind\":\"overwrite\",\"pc\":%" PRIu64 ",\"addr\":%" PRIu64 ",\"size\":%" PRIu64 ",\"src\":[", (uint64_t)normalized(current_pc), (uint64_t)addr, (uint64_t)size);
        if (!zero) fprintf(trace, "%u", bound_args[1]);
        fprintf(trace, "],\"addr_regs\":[%u],\"size_regs\":[%u]}\n", bound_args[0], bound_args[2]);
    } else {
        observation_analysis_unknown("unsupported-semantic-overwrite", NULL, 0,
                                     addr, size, false, false, cls == SEM_OP_MAPPING);
    }
}

void observation_analysis_io_result(void)
{
    if (!observation_analysis_enabled || oracle_only || collector_stopped()) return;
    defined[0] = true;
    dependency_free[0] = false;
    value_initialized[0] = UINT64_MAX;
    if (event())
        fprintf(trace, "{\"kind\":\"external_input\",\"pc\":%" PRIu64
                ",\"dst\":0,\"source\":\"post_patch_io_state\"}\n",
                (uint64_t)normalized(current_pc));
}

void observation_analysis_syscall_return(void)
{
    if (!observation_analysis_enabled) return;
    const unsigned regs[] = {0, 1, 11};
    observation_analysis_unknown("syscall-return", regs, G_N_ELEMENTS(regs),
                                 0, 0, false, false, false);
    for (unsigned i = 0; i < G_N_ELEMENTS(regs); i++) value_initialized[regs[i]] = UINT64_MAX;
}

void observation_analysis_read(CPUArchState *env, target_ulong addr, target_ulong size)
{
    (void)env;
    if (!observation_analysis_enabled || oracle_only || !size || collector_stopped()) return;
    if (addr + size < addr) {
        observation_analysis_unsupported("external-write-capacity"); return;
    }
    initialize_range(addr, size, true);
    if (event()) fprintf(trace, "{\"kind\":\"sys_read\",\"pc\":%" PRIu64 ",\"addr\":%" PRIu64 ",\"size\":%" PRIu64 ",\"src\":[]}\n", (uint64_t)normalized(current_pc), (uint64_t)addr, (uint64_t)size);
    if (stdio_frames) for (unsigned i = 0; i < stdio_frames->len; i++) {
        ObsStdio *f = &g_array_index(stdio_frames, ObsStdio, i);
        f->input_base = addr; f->input_size = size;
        /* Direct-to-caller reads have no later DSO load/store pair. */
        stdio_load_span(f, addr, size, f->dst, f->capacity);
    }
}

void observation_analysis_signal(CPUArchState *env, int sig, target_ulong addr)
{
    if (!observation_analysis_enabled || ended) return;
    target_ulong reference_pc = env->eip;
    provenance_signal_reference_pc(env, env->eip, &reference_pc);
    terminal_signal_seen = true;
    terminal_sig = sig;
    terminal_pc = normalized(reference_pc);
    terminal_actual_pc = env->eip;
    /* A supplied exact-target finding owns its earlier event cutoff. An
     * unrelated later signal still authenticates the real process outcome,
     * but must not silently replace that target with a different guest PC. */
    if (have_finding && target_fault_pc &&
        normalized(admitted_finding.access_pc) == target_fault_pc &&
        normalized(reference_pc) != target_fault_pc) {
        have_terminal_signal = true;
        observation_analysis_finish(env);
        return;
    }
    /* Retirement cannot supply the dependency window of a later same-PC
     * real signal. Refuse this capture so the planner can use one bounded
     * full-continuation replay; never relabel it as the earlier finding. */
    if (have_finding && finding_suspended && instrumentation_retired) {
        have_finding = false;
        finding_suspended = false;
        have_terminal_signal = true;
        observation_analysis_unsupported("continuation-signal-window");
        observation_analysis_finish(env);
        return;
    }
    /* Before retirement (including a fault in the finding instruction), the
     * current full window still supports ordinary real-signal precedence. */
    have_finding = false;
    finding_suspended = false;
    deactivation_pending = false;
    bool main = env->eip >= code_start && env->eip < code_end;
    bool access = main && pending_valid && !failure;
    unsigned unresolved = OBS_HIDDEN_BASE;
    const unsigned *sources = NULL;
    unsigned count = 0;
    if (!oracle_only && sig != TARGET_SIGABRT) {
        if (access) {
            sources = pending_access->src;
            count = pending_access->count;
        } else if (!main && active_args) {
            sources = observation_analysis_args(active_args);
            count = 3;
        } else {
            sources = &unresolved;
            count = 1;
            unknown_at(env->eip, "unsupported-signal-seed", sources, count,
                       0, 0, false, false, false, NULL, NULL);
        }
        ObsOp seed = {.pc = env->eip, .count = count};
        if (count) memcpy(seed.src, sources, count * sizeof(*sources));
        need(&seed);
    }
    if (hit && !snapshot_only && !oracle_only && event_count >= max_events) {
        diagnostic_refusal("window_overflow", "event", "event-limit", env->eip, NULL);
        observation_analysis_unsupported("window_overflow");
    }
    if (failure) {
        have_terminal_signal = true;
        observation_analysis_finish(env);
        return;
    }
    if (hit) {
        writing_fault = true;
        fprintf(trace, "{\"kind\":\"fault\",\"pc\":%" PRIu64
                ",\"actual_pc\":%" PRIu64 ",\"fault_kind\":\"signal-%d\",\"regs\":",
                (uint64_t)normalized(reference_pc), (uint64_t)env->eip, sig);
        ids(sources, count);
        fprintf(trace, ",\"hit_id\":%" PRIu64 ",\"mem\":[", hit_id);
        if (access && pending_access->kind != O_DIV && sig != TARGET_SIGABRT)
            fprintf(trace, "{\"addr\":%" PRIu64 ",\"size\":%u}",
                    (uint64_t)(addr ? addr : pending_addr), pending_access->width);
        fprintf(trace, "]}\n");
        fflush(trace);
        writing_fault = false;
    }
    observation_analysis_finish(env);
}

static void admit_finding(const ProvFindingRecord *f)
{
    if (!compressed_seal(&event_buffer)) {
        observation_analysis_unsupported("window_overflow");
        reject_fault_window();
        return;
    }
    finding_end = events->len;
    finding_failure = failure;
    admitted_finding = *f;
    have_finding = true;
    diagnostic_pc(D_ADMITTED, f->access_pc);
    if (!target_fault_pc || normalized(f->access_pc) != target_fault_pc) return;
    if (stop_at_finding && full_active) {
        finding_suspended = true;
        deactivation_pending = true;
    }
}

void observation_analysis_finding_boundary(CPUArchState *env)
{
    if (!observation_analysis_enabled || ended || !exit_at_finding ||
        !have_finding || !target_fault_pc ||
        normalized(admitted_finding.access_pc) != target_fault_pc) return;
    /* Same-event promotion and all instruction/model effects now exist.
     * Strict continuation modes 0/1 never take this worker-only exit. */
    finding_stop_completed = true;
    observation_analysis_finish(env);
    fflush(NULL);
    _exit(failure ? EXIT_FAILURE : EXIT_SUCCESS);
}

void observation_analysis_finding(void)
{
    if (!observation_analysis_enabled || ended) return;
    ProvPublishedFinding preferred;
    if (!provenance_snapshot_pending_finding(&preferred)) return;
    const ProvFindingRecord *f = &preferred.payload;
    if (!observation_analysis_accept_finding(f->access_pc)) return;
    diagnostic_pc(D_CANDIDATE, f->access_pc);
    if (have_finding) {
        /* coverage-v8 admits promotion only for the same origin, actual PC,
         * address and width. Never infer a replacement or move its cursor. */
        if (f->origin != admitted_finding.origin ||
            f->actual_pc != admitted_finding.actual_pc ||
            f->access_addr != admitted_finding.access_addr ||
            f->access_width != admitted_finding.access_width) {
            diagnostic_refusal("inconsistent-provenance-publication", "other",
                               "inconsistent-provenance-publication", f->access_pc, NULL);
            hard_failure = failure = "inconsistent-provenance-publication";
            if (full_active) deactivation_pending = true;
            return;
        }
        admitted_finding = *f;
        return;
    }
    if (snapshot_only || oracle_only ? !hit || failure : !event()) {
        reject_fault_window();
        return;
    }
    finding_source_count = 0;
    if (oracle_only) {
        admit_finding(f);
        return;
    }
    finding_addr_count = finding_size_count = 0;
    bool metadata_only = f->origin == PROV_FINDING_ORIGIN_SYSCALL_REQUEST || f->access_width > 8;
    if (f->origin == PROV_FINDING_ORIGIN_SYSCALL_REQUEST) {
        CPUArchState *env = thread_cpu->env_ptr;
        if (env->regs[R_EAX] == TARGET_NR_write &&
            f->actual_pc >= code_start && f->actual_pc < code_end) {
            finding_addr_sources[finding_addr_count++] = 6; /* RSI buffer */
            finding_size_sources[finding_size_count++] = 2; /* RDX request */
        } else {
            /* writev lengths originate in guest iovecs, not a GPR length.
             * Do not pretend the iovec count is the requested payload size. */
            const unsigned unresolved = OBS_HIDDEN_BASE;
            observation_analysis_unknown("unsupported-syscall-request-fault-seed", &unresolved, 1,
                                         0, 0, false, false, false);
            finding_sources[finding_source_count++] = unresolved;
        }
    } else if (active_args && ((f->actual_pc < code_start || f->actual_pc >= code_end) ||
                               (metadata_only && model_address_mask))) {
        const unsigned *args = observation_analysis_args(active_args);
        if (metadata_only && model_address_mask) {
            for (unsigned i = 0; i < 3; i++) {
                if (model_address_mask & (1u << i))
                    finding_addr_sources[finding_addr_count++] = args[i];
                if (model_size_mask & (1u << i))
                    finding_size_sources[finding_size_count++] = args[i];
            }
            if (!model_size_mask) {
                /* A scanned string length is not an unused third ABI argument. */
                const unsigned unresolved = OBS_HIDDEN_BASE;
                observation_analysis_unknown("unsupported-bulk-count-fault-seed", &unresolved, 1,
                                             0, 0, false, false, false);
                finding_sources[finding_source_count++] = unresolved;
            }
        } else {
            finding_source_count = 3;
            memcpy(finding_sources, args, sizeof(unsigned) * 3);
        }
    } else {
        const ObsOp *access = f->actual_pc >= code_start && f->actual_pc < code_end &&
            pending_valid && pending_access->pc == f->actual_pc &&
            pending_addr == f->access_addr ? pending_access :
            f->actual_pc >= code_start && f->actual_pc < code_end &&
            last_access && last_access->pc == f->actual_pc &&
            last_addr == f->access_addr ? last_access : NULL;
        if (access) {
            finding_source_count = access->count;
            memcpy(finding_sources, access->src,
                   finding_source_count * sizeof(finding_sources[0]));
        } else if (f->ea_base_reg >= 0 && f->ea_base_reg < 16) {
            finding_sources[finding_source_count++] = f->ea_base_reg;
        } else {
            const unsigned unresolved = OBS_HIDDEN_BASE;
            observation_analysis_unknown("unsupported-provenance-fault-seed", &unresolved, 1,
                                         0, 0, false, false, false);
            finding_sources[finding_source_count++] = unresolved;
        }
    }
    ObsOp seed = {.count = finding_source_count};
    memcpy(seed.src, finding_sources, finding_source_count * sizeof(seed.src[0]));
    need(&seed);
    seed.count = finding_addr_count;
    memcpy(seed.src, finding_addr_sources, finding_addr_count * sizeof(seed.src[0]));
    need(&seed);
    seed.count = finding_size_count;
    memcpy(seed.src, finding_size_sources, finding_size_count * sizeof(seed.src[0]));
    need(&seed);
    if (failure) {
        reject_fault_window();
        return;
    }
    admit_finding(f);
}

static void publish_finding(void)
{
    if (!have_finding) return;
    compressed_rewind(&event_buffer, finding_end);
    failure = hard_failure ? hard_failure : finding_failure;
    if (failure) return;
    writing_fault = true;
    const ProvFindingRecord *f = &admitted_finding;
    const char *kind = f->origin == PROV_FINDING_ORIGIN_SYSCALL_REQUEST ?
        "syscall-request" : f->is_uaf ? "heap-use-after-free" : "heap-buffer-overflow";
    fprintf(trace, "{\"kind\":\"fault\",\"pc\":%" PRIu64
            ",\"fault_kind\":\"%s\",\"object_id\":%" PRIu64
            ",\"generation\":%u,\"object_base\":%" PRIu64
            ",\"requested_size\":%" PRIu64 ",\"tracked_offset\":%" PRId64
            ",\"actual_pc\":%" PRIu64 ",\"quality\":\"%s\",\"regs\":",
            (uint64_t)normalized(f->access_pc), kind, f->object_id, f->generation,
            (uint64_t)f->object_base, (uint64_t)f->requested_size,
            f->tracked_offset, (uint64_t)f->actual_pc,
            f->quality == PROV_FINDING_TAGGED ? "tagged" : "fallback");
    ids(finding_sources, finding_source_count);
    fprintf(trace, ",\"hit_id\":%" PRIu64, hit_id);
    fprintf(trace, ",\"addr_regs\":"); ids(finding_addr_sources, finding_addr_count);
    fprintf(trace, ",\"size_regs\":"); ids(finding_size_sources, finding_size_count);
    fprintf(trace, ",\"access_addr\":%" PRIu64 ",\"access_width\":%" PRIu64 ",\"mem\":[",
            (uint64_t)f->access_addr, (uint64_t)f->access_width);
    if (f->origin != PROV_FINDING_ORIGIN_SYSCALL_REQUEST && f->access_width <= 8)
        fprintf(trace, "{\"addr\":%" PRIu64 ",\"size\":%" PRIu64 "}",
                (uint64_t)f->access_addr, (uint64_t)f->access_width);
    fprintf(trace, "]}\n");
    fflush(trace);
    writing_fault = false;
}

void observation_analysis_finish(CPUArchState *env)
{
    (void)env;
    if (!observation_analysis_enabled || ended) return;
    publish_finding();
    diagnostic_terminal(D_FINISH);
    if (!hit && !failure) {
        diagnostic_refusal("patch-not-reached", "other", "patch-not-reached", current_pc, NULL);
        failure = "patch-not-reached";
    }
    fprintf(stderr, "observation-analysis: descriptors=%u activated=%u visits=%" PRIu64
            " retained=%u raw_bytes=%zu event_bytes=%zu retired=%u\n", descriptor_count,
            full_ever_activated, total_visits, snapshot_count,
            snapshot_bytes, events->len, instrumentation_retired);
    /* Resolve the saved finding first. Failed captures publish no discarded
     * snapshot/event body, and do not spend time sealing that body. */
    if (!failure && !compressed_seal(&event_buffer))
        observation_analysis_unsupported("window_overflow");
    if (failure && terminal_signal_seen) have_terminal_signal = true;
    if (!failure) for (unsigned i = 0; i < snapshot_count; i++) {
        const ObsSnapshot *s = snapshots[i];
        for (unsigned j = 0; s->payloads && j < s->payloads->len; j++) {
            ObsPayload *p = g_ptr_array_index(s->payloads, j);
            if (p->published) continue;
            fwrite(p->encoded->str, 1, p->encoded->len, trace_output);
            p->published = true;
        }
    }
    for (unsigned i = 0; i < snapshot_count; i++) {
        if (!failure)
            fwrite(snapshots[i]->encoded->str, 1, snapshots[i]->encoded->len, trace_output);
        release_snapshot(snapshots[i]);
    }
    if (!failure) fwrite(events->str, 1, events->len, trace_output);
    if (interned_payloads) {
        g_hash_table_destroy(interned_payloads);
        interned_payloads = NULL;
    }
    ObsCompressed terminal = {0};
    compressed_init(&terminal, OBS_TERMINAL_BYTES / 2);
    FILE *out = compressed_file(&terminal);
    if (have_terminal_signal)
        fprintf(out, "{\"kind\":\"terminal_signal\",\"pc\":%" PRIu64
                ",\"actual_pc\":%" PRIu64 ",\"fault_kind\":\"signal-%d\"}\n",
                (uint64_t)terminal_pc, (uint64_t)terminal_actual_pc, terminal_sig);
    fprintf(out, "{\"kind\":\"end\",\"status\":\"%s\"", failure ? failure : "ok");
    if (!failure && have_finding && finding_stop_completed)
        fprintf(out, ",\"stopped_at_finding\":true");
    if (!failure && total_visits > snapshot_count)
        fprintf(out, ",\"sampling\":{\"total_visits\":%" PRIu64
                ",\"retained_visits\":%u%s}", total_visits, snapshot_count,
                snapshot_only ? ",\"policy\":\"geometric\"" : "");
    fprintf(out, "}\n");
    fclose(out);
    bool trace_ok = compressed_seal(&terminal);
    if (trace_ok)
        fwrite(terminal.bytes->str, 1, terminal.bytes->len, trace_output);
    else
        diagnostic_refusal("trace-byte-capacity", "trace", "terminal-buffer", current_pc, NULL);
    compressed_destroy(&terminal);
    if (fflush(trace_output) || ferror(trace_output)) trace_ok = false;
    ended = true;
    if (fclose(trace)) trace_ok = false;
    if (fclose(trace_output)) trace_ok = false;
    compressed_destroy(&event_buffer);
    while (descriptor_chunks) {
        ObsDescriptorChunk *next = descriptor_chunks->next;
        g_free(descriptor_chunks);
        descriptor_chunks = next;
    }
    if (trace_ok) diagnostic_terminal(D_PUBLISHED);
    else {
        hard_failure = failure = "trace-write-failed";
        fprintf(stderr, "observation-analysis: trace-write-failed\n");
    }
    if (diagnostic_output) {
        FILE *out = diagnostic_output;
        diagnostic_output = NULL;
        if (fclose(out)) diagnostic_error();
    }
}

static unsigned configured_limit(const char *name, unsigned fallback,
                                 const char *description)
{
    const char *value = getenv(name);
    if (!value) return fallback;
    char *end;
    errno = 0;
    uint64_t n = strtoull(value, &end, 10);
    if (errno || *value < '0' || *value > '9' || *end || !n || n > 2147483647u) {
        fprintf(stderr, "observation-analysis: invalid %s cap\n", description);
        exit(1);
    }
    return n;
}

void observation_analysis_init(void)
{
    const char *enabled = getenv("BINRADAR_OBS_ANALYSIS");
    if (!enabled || !strcmp(enabled, "0")) return;
    if (strcmp(enabled, "1")) { fprintf(stderr, "observation-analysis: invalid opt-in\n"); exit(1); }
#if !defined(TARGET_X86_64)
    fprintf(stderr, "observation-analysis: x86-64 only\n"); exit(1);
#endif
    const char *incompatible[] = {"BINRADAR_FORKSERVER_ENABLE", "BINRADAR_REPLAY_SERVER", "BINRADAR_OSPREY_ENABLE", "E9_EXCLUDE_RANGES", "E9_RELOCATED_INSTRUCTIONS"};
    for (unsigned i = 0; i < G_N_ELEMENTS(incompatible); i++) {
        const char *v = getenv(incompatible[i]);
        if (v && *v && strcmp(v, "0")) { fprintf(stderr, "observation-analysis: incompatible %s\n", incompatible[i]); exit(1); }
    }
    const char *location = getenv("BINRADAR_OBS_PATCH_LOC"), *path = getenv("BINRADAR_OBS_TRACE_FILE");
    char *end;
    errno = 0;
    patch_pc = location ? strtoull(location, &end, 0) : 0;
    if (!location || errno || !*location || *end || !patch_pc || !path || !*path || !getenv("PLT_INFO_FILE")) {
        fprintf(stderr, "observation-analysis: patch, trace path and PLT_INFO_FILE required\n"); exit(1);
    }
    const char *mode = getenv("BINRADAR_OBS_MODE");
    if (mode && strcmp(mode, "full") && strcmp(mode, "snapshot") && strcmp(mode, "oracle")) {
        fprintf(stderr, "observation-analysis: invalid capture mode\n"); exit(1);
    }
    snapshot_only = mode && !strcmp(mode, "snapshot");
    oracle_only = mode && !strcmp(mode, "oracle");
    const char *stop = getenv("BINRADAR_OBS_STOP_AT_FINDING");
    exit_at_finding = stop && !strcmp(stop, "2");
    if (stop && strcmp(stop, "0") && strcmp(stop, "1") && !exit_at_finding) {
        fprintf(stderr, "observation-analysis: invalid finding stop mode\n"); exit(1);
    }
    stop_at_finding = stop && !strcmp(stop, "1");
    const char *required = getenv("BINRADAR_OBS_REQUIRED_HIT");
    if (required) {
        errno = 0;
        required_hit = strtoull(required, &end, 10);
        if (errno || *required < '0' || *required > '9' || *end) {
            fprintf(stderr, "observation-analysis: invalid required hit\n"); exit(1);
        }
    }
    const char *fault = getenv("BINRADAR_OBS_FAULT_PC");
    if (fault) {
        errno = 0;
        target_fault_pc = strtoull(fault, &end, 0);
        if (errno || !*fault || *end || !target_fault_pc) {
            fprintf(stderr, "observation-analysis: invalid fault PC\n"); exit(1);
        }
    }
    if (exit_at_finding && (snapshot_only || !target_fault_pc)) {
        fprintf(stderr, "observation-analysis: early stop requires a full or oracle target PC\n");
        exit(1);
    }
    max_events = configured_limit("BINRADAR_OBS_MAX_EVENTS", max_events, "event");
    max_objects = configured_limit("BINRADAR_OBS_MAX_OBJECTS", max_objects, "object");
    max_shadow_bytes = configured_limit("BINRADAR_OBS_MAX_SHADOW_BYTES",
                                        max_shadow_bytes, "shadow byte");
    const char *byte_cap = getenv("BINRADAR_OBS_MAX_TRACE_BYTES");
    if (byte_cap) {
        errno = 0; uint64_t n = strtoull(byte_cap, &end, 10);
        if (errno || *byte_cap < '0' || *byte_cap > '9' || *end ||
            n < 32768 || n > 2147483647u) {
            fprintf(stderr, "observation-analysis: invalid trace byte cap\n"); exit(1);
        }
        max_trace_bytes = n;
    }
    const char *diagnostic_path = getenv("BINRADAR_OBS_DIAGNOSTICS_FILE");
    if (diagnostic_path) {
        diagnostic_start = g_get_monotonic_time();
        diagnostic_output = fopen(diagnostic_path, "w");
        if (!diagnostic_output) { perror("observation-analysis diagnostics"); exit(1); }
        ObsDiagnosticRow row;
        if (diagnostic_begin(&row, D_START)) {
            diagnostic_append(&row, ",\"clock\":\"monotonic\",\"monotonic_start_us\":%"
                              PRId64 ",\"mode\":\"%s\",\"event_limit\":%u"
                              ",\"trace_limit_bytes\":%zu,\"snapshot_limit_bytes\":%u"
                              ",\"shadow_limit_bytes\":%zu,\"object_limit\":%u",
                              (int64_t)diagnostic_start,
                              oracle_only ? "oracle" : snapshot_only ? "snapshot" : "full",
                              max_events, max_trace_bytes, OBS_BYTES,
                              max_shadow_bytes, max_objects);
            diagnostic_end(&row);
        }
    }
    trace_output = fopen(path, "wb");
    if (!trace_output) { perror("observation-analysis trace"); exit(1); }
    ObsCompressed header = {0};
    compressed_init(&header, OBS_TERMINAL_BYTES);
    FILE *out = compressed_file(&header);
    fprintf(out, "{\"kind\":\"header\",\"schema_version\":2,\"capture_mode\":\"%s\",%s\"architecture\":{"
            "\"scratch_base\":16,\"hidden_base\":%u,\"saved_base\":%u,\"saved_limit\":%u}}\n",
            oracle_only ? "oracle" : snapshot_only ? "snapshot" : "full",
            oracle_only ? "" : "\"snapshot_payloads\":1,",
            (unsigned)OBS_HIDDEN_BASE, (unsigned)OBS_SAVED_BASE, OBS_DEPS);
    fclose(out);
    if (!compressed_seal(&header)) {
        fprintf(stderr, "observation-analysis: gzip-header-failed\n"); exit(1);
    }
    header_bytes = header.bytes->len;
    fwrite(header.bytes->str, 1, header_bytes, trace_output);
    fflush(trace_output);
    compressed_destroy(&header);
    compressed_init(&event_buffer, event_limit());
    events = event_buffer.bytes;
    cookie_io_functions_t io = {.write = event_write};
    trace = fopencookie(NULL, "w", io);
    if (!trace) { perror("observation-analysis event buffer"); exit(1); }
    setvbuf(trace, NULL, _IOFBF, 16384);
    live_objects = g_hash_table_new(g_direct_hash, g_direct_equal);
    object_index = g_sequence_new(NULL);
    init_pages = g_hash_table_new_full(g_direct_hash, g_direct_equal, NULL, g_free);
    for (unsigned i = 0; i < 16; i++) {
        defined[i] = true;
        value_initialized[i] = UINT64_MAX;
    }
    /* Architectural state is a patch live-in, not an undefined TCG scratch.
     * These IDs have no fabricated unknown producer at the patch boundary. */
    for (unsigned i = OBS_HIDDEN_BASE; i < OBS_SAVED_BASE; i++) {
        defined[i] = true;
        value_initialized[i] = UINT64_MAX;
    }
    observation_analysis_enabled = true;
    binradar_memcheck_enabled = 1;
}
