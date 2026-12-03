/* Dedicated, bounded, concrete observation analysis.  No solver or replay ABI. */
#include "qemu/osdep.h"
#include "cpu.h"
#include "qemu.h"
#include "tcg-op.h"
#include "exec/helper-proto.h"
#include "observation-analysis.h"
#include "provenance.h"
#include "sem-events.h"
#include "tcg/symbolic/symbolic-instrumentation.h"
#include "syscall_nr.h"

/* Exported by the existing symbolic TCG helper registry. */
const char *tcg_find_helper(TCGContext *s, uintptr_t value);

#define OBS_QUARANTINE 2048
#define OBS_BYTES (8u * 1024u * 1024u)
#define OBS_DESCRIPTORS 1000000u
#define OBS_TEMP_END (16 + TCG_MAX_TEMPS)
#define OBS_HIDDEN_BASE OBS_TEMP_END
#define OBS_SAVED_BASE (OBS_HIDDEN_BASE + (sizeof(CPUX86State) + 7) / 8)
#define OBS_DEPS 65536
#define OBS_SOURCES 16
#define OBS_INIT_PAGE 4096

bool observation_analysis_enabled;
static FILE *trace;
static target_ulong patch_pc, image_bias, code_start, code_end, data_start, data_end;
static unsigned event_count, max_events = 2000000, branch_count;
static target_ulong target_fault_pc;
static bool snapshot_only;
static unsigned saved_epoch = 1;
static bool saved_used[OBS_DEPS - OBS_SAVED_BASE];
static ObservationArgs *active_args;
static size_t shadow_bytes;
static uint64_t hit_id;
static off_t snapshot_end;
static size_t snapshot_bytes;
static bool hit, ended;
static const char *failure;
static bool defined[OBS_DEPS];
/* One proof bit per scalar bit; partial-register writes must not lose a
 * known low byte merely because preserved upper bytes are uninitialized. */
static uint64_t value_initialized[OBS_DEPS];
static target_ulong current_pc;
static int allocator_kind;
static target_ulong allocator_old;
static unsigned bound_args[3], saved_next = OBS_SAVED_BASE;
static bool globals_initialized = true;
static GHashTable *init_pages;

typedef struct ObsObject {
    target_ulong base, size, pc;
    uint64_t id;
    uint32_t gen;
    bool live, lifetime_known;
    uint8_t *init;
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
    if (!o->init) return;
    shadow_bytes -= bitmap_bytes(o->size);
    g_free(o->init);
    o->init = NULL;
}

static gint object_compare(gconstpointer a, gconstpointer b, gpointer unused)
{
    const ObsObject *x = a, *y = b;
    (void)unused;
    return (x->base > y->base) - (x->base < y->base);
}

typedef enum ObsOpKind { O_INSN, O_DEF, O_PARALLEL, O_LOAD, O_STORE, O_BRANCH, O_DIV, O_BAD } ObsOpKind;
typedef enum ObsInitKind {
    I_GENERIC, I_MOVE, I_ZEXT, I_SEXT, I_EXTRACT, I_SEXTRACT, I_DEPOSIT,
    I_AND, I_OR, I_XOR, I_SHL, I_SHR, I_SAR, I_DIV
} ObsInitKind;
typedef struct ObsOp {
    target_ulong pc;
    unsigned kind, dst, count, src[OBS_SOURCES], width, cond;
    unsigned nout, out[OBS_SOURCES];
    unsigned init_kind, init_start, init_length;
    const char *opcode, *helper;
    bool sign, word32, all_regs, all_mem, lifetime, initialized_outputs;
} ObsOp;
static ObsOp *descriptors;
static unsigned descriptor_count;
static const ObsOp *pending_access;
static target_ulong pending_addr;
static bool pending_valid;
static const ObsOp *last_access;
static target_ulong last_addr;
static bool have_finding;
static ProvFindingRecord admitted_finding;
static off_t finding_end;
static unsigned finding_sources[OBS_SOURCES], finding_source_count;
static bool modeled_body, external_pending, executing_main;
static bool model_effects = true;
static bool main_entry_armed, main_entry_pending;
static target_ulong main_callback_pc, main_argc, main_argv;

static target_ulong normalized(target_ulong pc)
{
    return pc >= code_start && pc < code_end ? pc - image_bias : pc;
}

void observation_analysis_unsupported(const char *reason)
{
    if (observation_analysis_enabled && !have_finding && !failure) failure = reason;
}

static bool event(void)
{
    if (!hit || ended || snapshot_only || failure) return false;
    if (++event_count > max_events) {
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
    if (!observation_analysis_enabled || ended) return;
    if (nregs > OBS_SOURCES || size > OBS_BYTES || addr + size < addr) {
        observation_analysis_unsupported("unknown-effect-capacity");
        return;
    }
    for (unsigned i = 0; i < nregs; i++) {
        if (regs[i] >= OBS_DEPS) {
            observation_analysis_unsupported("dependency-capacity");
            return;
        }
        defined[regs[i]] = true;
        value_initialized[regs[i]] = false;
    }
    if (all_regs) {
        memset(defined, 1, OBS_TEMP_END * sizeof(*defined));
        memset(value_initialized, 0, OBS_TEMP_END * sizeof(*value_initialized));
    }
    invalidate_initialized(addr, size, all_mem);
    if (lifetime) {
        for (GSequenceIter *it = g_sequence_get_begin_iter(object_index);
             !g_sequence_iter_is_end(it); it = g_sequence_iter_next(it)) {
            ObsObject *o = g_sequence_get(it);
            if (!size || (addr < o->base + o->size && o->base < addr + size))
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
        if (shadow_bytes > OBS_BYTES - OBS_INIT_PAGE / 8) {
            observation_analysis_unsupported("initialization-shadow-capacity");
            return NULL;
        }
        bits = g_malloc0(OBS_INIT_PAGE / 8);
        shadow_bytes += OBS_INIT_PAGE / 8;
        if (globals_initialized) {
            target_ulong lo = MAX(base, data_start), hi = MIN(base + OBS_INIT_PAGE, data_end);
            for (target_ulong a = lo; a < hi; a++) bits[(a - base) >> 3] |= 1u << (a & 7);
        }
        g_hash_table_insert(init_pages, key, bits);
    }
    return bits;
}

static bool initialized(target_ulong addr)
{
    ObsObject *o = object_at(addr);
    size_t bit = o ? addr - o->base : addr % OBS_INIT_PAGE;
    uint8_t *bits = o ? o->init : init_page(addr, false);
    return bits ? (bits[bit >> 3] >> (bit & 7)) & 1 :
        globals_initialized && addr >= data_start && addr < data_end;
}

static void set_initialized(target_ulong addr, bool value)
{
    ObsObject *o = object_at(addr);
    size_t bit = o ? addr - o->base : addr % OBS_INIT_PAGE;
    uint8_t *bits = o ? o->init : init_page(addr, true);
    if (!bits) return;
    if (value) bits[bit >> 3] |= 1u << (bit & 7);
    else bits[bit >> 3] &= ~(1u << (bit & 7));
}

static void invalidate_initialized(target_ulong addr, target_ulong size, bool all)
{
    if (all) {
        globals_initialized = false;
        for (GSequenceIter *it = g_sequence_get_begin_iter(object_index);
             !g_sequence_iter_is_end(it); it = g_sequence_iter_next(it)) {
            ObsObject *o = g_sequence_get(it);
            memset(o->init, 0, bitmap_bytes(o->size));
        }
        for (GList *it = freed_objects.head; it; it = it->next) {
            ObsObject *o = it->data;
            if (o->init) memset(o->init, 0, bitmap_bytes(o->size));
        }
        GHashTableIter iter;
        gpointer value;
        g_hash_table_iter_init(&iter, init_pages);
        while (g_hash_table_iter_next(&iter, NULL, &value)) memset(value, 0, OBS_INIT_PAGE / 8);
    } else {
        for (target_ulong i = 0; i < size; i++) set_initialized(addr + i, false);
    }
}

void observation_analysis_store(target_ulong addr, target_ulong size)
{
    if (!observation_analysis_enabled || ended || !size) return;
    if (!model_effects && !executing_main) return;
    if (size > OBS_BYTES || addr + size < addr) {
        observation_analysis_unsupported("write-interval-capacity");
        return;
    }
    observation_analysis_unknown("unsupported-helper-store-semantics", NULL, 0,
                                 addr, size, false, false, false);
}

/* lock_user validates QEMU guest permissions.  Never call guest syscalls to
 * read snapshots, and never dereference unchecked guest pointers. */
static bool region(const char *kind, target_ulong base, target_ulong size,
                   const ObsObject *object, bool *comma)
{
    if (size > OBS_BYTES || base + size < base) return false;
    void *p = size ? lock_user(VERIFY_READ, base, size, 1) : NULL;
    if (size && !p) return false;
    fprintf(trace, "%s{\"kind\":\"%s\",\"base\":%" PRIu64 ",\"size\":%" PRIu64,
            *comma ? "," : "", kind, (uint64_t)base, (uint64_t)(object ? object->size : size));
    *comma = true;
    if (object) fprintf(trace, ",\"object_id\":%" PRIu64 ",\"generation\":%u,\"alloc_pc\":%" PRIu64 ",\"state\":\"%s\",\"lifetime_known\":%s",
                        object->id, object->gen, (uint64_t)normalized(object->pc), object->live ? "live" : "freed",
                        object->lifetime_known ? "true" : "false");
    fprintf(trace, ",\"data\":\"");
    for (target_ulong i = 0; i < size; i++) fprintf(trace, "%02x", ((uint8_t *)p)[i]);
    fprintf(trace, "\",\"init\":\"");
    for (target_ulong i = 0; i < size; i += 8) {
        unsigned bits = 0;
        for (unsigned j = 0; j < 8 && i + j < size; j++) {
            bool valid = object ? ((object->init[(i + j) >> 3] >> ((i + j) & 7)) & 1) : initialized(base + i + j);
            if (valid) bits |= 1u << j;
        }
        fprintf(trace, "%02x", bits);
    }
    fprintf(trace, "\"}");
    if (p) unlock_user(p, base, 0);
    return true;
}

static void snapshot(CPUArchState *env)
{
    if (failure || have_finding) return;
    size_t projected = data_end - data_start;
    if (projected > OBS_BYTES - 4096) {
        observation_analysis_unsupported("cumulative-snapshot-capacity");
        return;
    }
    projected += 4096;
    for (GSequenceIter *it = g_sequence_get_begin_iter(object_index);
         !g_sequence_iter_is_end(it); it = g_sequence_iter_next(it)) {
        const ObsObject *o = g_sequence_get(it);
        if (o->size > OBS_BYTES - projected) {
            observation_analysis_unsupported("cumulative-snapshot-capacity");
            return;
        }
        projected += o->size;
    }
    if (projected > OBS_BYTES - MIN(snapshot_bytes, OBS_BYTES)) {
        observation_analysis_unsupported("cumulative-snapshot-capacity");
        return;
    }
    bool first_hit = !hit;
    if (hit && ++hit_id >= 1024) {
        observation_analysis_unsupported("patch-visit-capacity");
        return;
    }
    hit = true;
    event_count = branch_count = 0;
    saved_epoch++;
    saved_next = OBS_SAVED_BASE;
    memset(saved_used, 0, sizeof(saved_used));
    pending_valid = false;
    have_finding = false;
    external_pending = false;
    /* Keep every bounded snapshot for any-visit initialization filtering,
     * but replace the old event window. snapshot_end precedes those events. */
    if (fflush(trace) || ftruncate(fileno(trace), snapshot_end) ||
        fseeko(trace, snapshot_end, SEEK_SET)) {
        observation_analysis_unsupported("trace-write-failed");
        return;
    }
    if (first_hit) fprintf(trace, "{\"kind\":\"header\",\"schema_version\":2}\n");
    fprintf(trace, "{\"kind\":\"patch\",\"hit_id\":%" PRIu64 ",\"pc\":%" PRIu64 ",\"load_bias\":%" PRIu64 ",\"regs\":[", hit_id, (uint64_t)patch_pc, (uint64_t)image_bias);
    for (unsigned i = 0; i < 16; i++) fprintf(trace, "%s%" PRIu64, i ? "," : "", (uint64_t)env->regs[i]);
    fprintf(trace, "],\"regions\":[");
    bool comma = false;
    size_t total = data_end - data_start;
    if (total > OBS_BYTES || (total && !region("global", data_start, total, NULL, &comma))) {
        observation_analysis_unsupported("global-snapshot-unreadable-or-capacity");
    }
    target_ulong sp = env->regs[R_ESP];
    target_ulong stack_size = 0;
    while (stack_size < 4096 && access_ok(VERIFY_READ, sp + stack_size, 1)) stack_size++;
    if (stack_size && !region("stack", sp, stack_size, NULL, &comma)) observation_analysis_unsupported("stack-snapshot-unreadable");
    total += stack_size;
    for (GSequenceIter *it = g_sequence_get_begin_iter(object_index);
         !g_sequence_iter_is_end(it); it = g_sequence_iter_next(it)) {
        ObsObject *o = g_sequence_get(it);
        if (o->size > OBS_BYTES - MIN(total, OBS_BYTES) ||
            !region("heap", o->base, o->size, o, &comma)) {
            observation_analysis_unsupported("heap-snapshot-unreadable-or-capacity");
            break;
        }
        total += o->size;
    }
    for (GList *it = freed_objects.head; it; it = it->next) {
        ObsObject *o = it->data;
        region("heap", o->base, 0, o, &comma);
    }
    fprintf(trace, "]}\n");
    if (total > OBS_BYTES - MIN(snapshot_bytes, OBS_BYTES)) {
        observation_analysis_unsupported("cumulative-snapshot-capacity");
    } else snapshot_bytes += total;
    snapshot_end = ftello(trace);
    if (snapshot_end < 0) observation_analysis_unsupported("trace-position-failed");
    memset(defined, 0, sizeof(defined));
    memset(value_initialized, 0, sizeof(value_initialized));
    for (unsigned i = 0; i < 16; i++) {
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
    if (ended) return;
    const ObsOp *op = (const ObsOp *)(uintptr_t)descriptor;
    CPUArchState *env = thread_cpu->env_ptr;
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
        if (external_pending)
            unknown_at(op->pc, "unsupported-external-call-effects", NULL, 0,
                       0, 0, true, true, true, NULL, NULL);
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
            memset(value_initialized + op->dst, 0, (OBS_TEMP_END - op->dst) * sizeof(*value_initialized));
        }
        if (op->pc == patch_pc + image_bias) snapshot(env);
        return;
    }
    if (sem_allocator_body) return;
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
    if (op->kind == O_PARALLEL) {
        uint64_t masks[OBS_SOURCES];
        /* Read every pre-operation proof before publishing aliased outputs. */
        masks[0] = scalar_initialized(op, a, b, 0);
        for (unsigned i = 1; i < op->nout; i++)
            masks[i] = op->init_kind == I_DIV ? scalar_initialized(op, a, b, i) : masks[0];
        for (unsigned i = 0; i < op->nout; i++) {
            defined[op->out[i]] = true;
            value_initialized[op->out[i]] = masks[i];
        }
        if (pending_valid && pending_access->kind == O_DIV) pending_valid = false;
    } else if (op->kind == O_DEF) {
        uint64_t mask = scalar_initialized(op, a, b, 0);
        defined[op->dst] = true;
        value_initialized[op->dst] = mask;
    }
    if (snapshot_only && op->kind == O_BRANCH) {
        if (!hit || failure || branch_count++ >= 1024) return;
    } else if (!event()) return;
    if (op->kind == O_BRANCH) {
        fprintf(trace, "{\"kind\":\"branch\",\"pc\":%" PRIu64 ",\"src\":", (uint64_t)normalized(op->pc));
        ids(op->src, op->count);
        fprintf(trace, ",\"taken\":%s}\n", compare(op->cond, a, b, op->word32) ? "true" : "false");
    } else if (op->kind == O_PARALLEL) {
        fprintf(trace, "{\"kind\":\"parallel_def\",\"pc\":%" PRIu64 ",\"dst\":", (uint64_t)normalized(op->pc));
        ids(op->out, op->nout);
        fprintf(trace, ",\"src\":"); ids(op->src, op->count);
        fprintf(trace, "}\n");
        for (unsigned i = 0; i < op->nout; i++) defined[op->out[i]] = true;
    } else {
        defined[op->dst] = true;
        fprintf(trace, "{\"kind\":\"def\",\"pc\":%" PRIu64 ",\"dst\":%u,\"src\":", (uint64_t)normalized(op->pc), op->dst);
        ids(op->src, op->count);
        fprintf(trace, "}\n");
    }
}

static void commit(uint64_t unused, uint64_t a, uint64_t b)
{
    if (ended) return;
    (void)unused; (void)a; (void)b;
    if (!pending_valid || sem_allocator_body) return;
    const ObsOp *op = pending_access;
    target_ulong addr = pending_addr;
    last_access = op; last_addr = addr;
    pending_valid = false;
    /* Successful model summaries own their entire byte transfer. Observing
     * body stores early would corrupt overlapping memmove's entry shadow.
     * Main-image callbacks still execute ordinary tracked operations. */
    if (modeled_body && (op->pc < code_start || op->pc >= code_end)) return;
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

static unsigned dependency(TCGContext *s, TCGArg arg)
{
    TCGTemp *t = arg_temp(arg);
    unsigned index = t - s->temps;
    static const char *const names[16] = {"rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"};
    if (index < s->nb_globals && t->name) {
        for (unsigned i = 0; i < 16; i++) if (!strcmp(t->name, names[i])) return i;
    }
    return 16 + index;
}

static ObsOp *descriptor(void)
{
    if (descriptor_count == OBS_DESCRIPTORS) {
        observation_analysis_unsupported("translation-capacity");
        return NULL;
    }
    return &descriptors[descriptor_count++];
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

void observation_analysis_instrument(TCGContext *s)
{
    if (!observation_analysis_enabled) return;
    if (s->nb_temps > TCG_MAX_TEMPS - 3) {
        observation_analysis_unsupported("translation-temp-capacity");
        return;
    }
    TCGTempSet saved[TCG_TYPE_COUNT * 2];
    memcpy(saved, s->free_temps, sizeof(saved));
    /* Never reuse a translator temp still present in the raw op stream. */
    memset(s->free_temps, 0, sizeof(s->free_temps));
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
            if (bookkeeping_helper(name)) {
                if (no) {
                    if (no > OBS_SOURCES) { observation_analysis_unsupported("dependency-capacity"); break; }
                    ObsOp *d = descriptor(); if (!d) break;
                    *d = (ObsOp){.pc = pc, .kind = O_BAD, .opcode = def->name, .helper = name};
                    outputs(s, op, no, d);
                    call(s, op, true, record, d, -1, -1, false);
                }
                continue;
            }
            if (no > OBS_SOURCES || ni > OBS_SOURCES - 2) {
                observation_analysis_unsupported("dependency-capacity"); break;
            }
            if (name && (!strcmp(name, "rdtsc") || !strcmp(name, "rdtscp") ||
                         !strcmp(name, "rdpmc") || !strcmp(name, "cpuid"))) {
                ObsOp *d = descriptor(); if (!d) break;
                *d = (ObsOp){.pc = pc, .kind = O_BAD, .opcode = def->name, .helper = name,
                             .nout = 2, .out = {0, 2}, .initialized_outputs = true};
                if (!strcmp(name, "rdtscp") || !strcmp(name, "cpuid")) d->out[d->nout++] = 1;
                if (!strcmp(name, "cpuid")) d->out[d->nout++] = 3;
                call(s, op, true, record, d, -1, -1, false);
                continue;
            }
            unsigned width = division_width(name);
            if (!no && width) {
                ObsOp *d = descriptor(); if (!d) break;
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
                ObsOp *result = descriptor(); if (!result) break;
                *result = *d;
                result->kind = O_PARALLEL;
                result->out[result->nout++] = 0;
                if (width != 8) result->out[result->nout++] = 2;
                call(s, op, true, record, result, -1, -1, false);
                continue;
            }
            bool pure = name && (!strcmp(name, "cc_compute_all") ||
                                  !strcmp(name, "cc_compute_c") ||
                                  !strcmp(name, "pdep") || !strcmp(name, "pext"));
            if (!pure || !no) {
                ObsOp *bad = descriptor(); if (!bad) break;
                bool local = (op->args[no + ni + 1] & TCG_CALL_NO_RWG_SE) == TCG_CALL_NO_RWG_SE;
                *bad = (ObsOp){.pc = pc, .kind = O_BAD, .opcode = def->name,
                               .helper = name, .all_regs = !local,
                               .all_mem = !local, .lifetime = !local};
                outputs(s, op, no, bad);
                call(s, op, true, record, bad, -1, -1, false);
                continue;
            }
        }
        if (op->opc == INDEX_op_insn_start) {
            ObsOp *d = descriptor(); if (!d) break;
            *d = (ObsOp){.pc = pc, .kind = O_INSN, .dst = first ? 16u + s->nb_globals : 0};
            first = false;
            call(s, op, true, record, d, -1, -1, false);
        } else if (mem) {
            ObsOp *d = descriptor(); if (!d) break;
            TCGMemOp mo = get_memop(op->args[2]);
            bool load = op->opc == INDEX_op_qemu_ld_i64 || op->opc == INDEX_op_qemu_ld_i32;
            *d = (ObsOp){.pc = pc, .kind = load ? O_LOAD : O_STORE, .dst = dependency(s, op->args[0]), .count = 1, .width = 1u << (mo & MO_SIZE), .sign = (mo & MO_SIGN) != 0};
            d->src[0] = dependency(s, op->args[1]);
            call(s, op, false, record, d, op->args[1], -1, false);
            call(s, op, true, commit, d, -1, -1, false);
        } else if ((no && !strncmp(def->name, "ld", 2)) || (def->flags & TCG_OPF_VECTOR)) {
            if (no > OBS_SOURCES) { observation_analysis_unsupported("dependency-capacity"); break; }
            ObsOp *d = descriptor(); if (!d) break;
            *d = (ObsOp){.pc = pc, .kind = O_BAD, .opcode = def->name,
                         .all_regs = !no, .all_mem = !no && ni && !arg_temp(op->args[ni - 1])->fixed_reg};
            outputs(s, op, no, d);
            if (!no && ni && arg_temp(op->args[ni - 1])->fixed_reg &&
                op->args[ni] < sizeof(CPUX86State)) {
                d->all_regs = false;
                d->out[d->nout++] = OBS_HIDDEN_BASE + op->args[ni] / 8;
            }
            call(s, op, true, record, d, -1, -1, false);
        } else if (op->opc == INDEX_op_goto_ptr) {
            ObsOp *d = descriptor(); if (!d) break;
            *d = (ObsOp){.pc = pc, .kind = O_BRANCH, .count = 1,
                         .src = {dependency(s, op->args[0])}, .cond = TCG_COND_NE,
                         .opcode = def->name};
            call(s, op, false, record, d, op->args[0], -1, false);
        } else if (branch || no) {
            if (ni > OBS_SOURCES || no > OBS_SOURCES) { observation_analysis_unsupported("dependency-capacity"); break; }
            if (op->opc == INDEX_op_discard) continue;
            ObsOp *d = descriptor(); if (!d) break;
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
        } else if (main && (op->opc == INDEX_op_st_i64 || op->opc == INDEX_op_st_i32 || op->opc == INDEX_op_st8_i32 || op->opc == INDEX_op_st16_i32 || op->opc == INDEX_op_st8_i64 || op->opc == INDEX_op_st16_i64 || op->opc == INDEX_op_st32_i64)) {
            /* RIP publication is bookkeeping. Other hidden writes must never
             * disappear merely because their TCG opcode has zero outputs. */
            bool cpu = arg_temp(op->args[1])->fixed_reg;
            if (cpu && op->args[2] == offsetof(CPUX86State, eip)) continue;
            ObsOp *d = descriptor(); if (!d) break;
            *d = (ObsOp){.pc = pc, .kind = O_BAD, .opcode = def->name,
                         .all_regs = true, .all_mem = !cpu};
            if (cpu && op->args[2] - offsetof(CPUX86State, regs) < sizeof(((CPUX86State *)0)->regs)) {
                d->all_regs = false;
                d->out[d->nout++] = (op->args[2] - offsetof(CPUX86State, regs)) / sizeof(target_ulong);
            } else if (cpu && op->args[2] < sizeof(CPUX86State)) {
                d->all_regs = false;
                d->out[d->nout++] = OBS_HIDDEN_BASE + op->args[2] / 8;
            }
            call(s, op, true, record, d, -1, -1, false);
        } else if (main && op->opc != INDEX_op_set_label && op->opc != INDEX_op_br &&
                   op->opc != INDEX_op_mb && op->opc != INDEX_op_exit_tb &&
                   op->opc != INDEX_op_goto_tb && op->opc != INDEX_op_goto_ptr) {
            ObsOp *d = descriptor(); if (!d) break;
            *d = (ObsOp){.pc = pc, .kind = O_BAD, .opcode = def->name,
                         .all_regs = true, .all_mem = true, .lifetime = true};
            call(s, op, true, record, d, -1, -1, false);
        }
    }
    memcpy(s->free_temps, saved, sizeof(saved));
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
    if (!observation_analysis_enabled) return argument_regs;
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
    if (!observation_analysis_enabled) return;
    for (unsigned i = 0; i < 3; i++) args->initialized[i] = value_initialized[argument_regs[i]];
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

bool observation_analysis_accept_finding(target_ulong pc)
{
    return !observation_analysis_enabled ||
        (hit && (!target_fault_pc || normalized(pc) == target_fault_pc));
}

void observation_analysis_bind_args(const unsigned args[3], int kind, target_ulong old_base)
{
    if (!observation_analysis_enabled) return;
    if (realloc_source) {
        /* A zero-size realloc can retire without publishing a replacement. */
        release_bitmap(realloc_source);
        realloc_source = NULL;
    }
    memcpy(bound_args, args, sizeof(bound_args));
    allocator_kind = kind; allocator_old = old_base;
}

void observation_analysis_result(const unsigned args[3], unsigned mask,
                                 target_ulong a, target_ulong an,
                                 target_ulong b, target_ulong bn)
{
    if (!observation_analysis_enabled || ended) return;
    if (an > OBS_BYTES || bn > OBS_BYTES - an || a + an < a || b + bn < b) {
        observation_analysis_unsupported("summary-interval-capacity"); return;
    }
    ObsOp d = {.pc = current_pc};
    for (unsigned i = 0; i < 3; i++) if (mask & (1u << i)) d.src[d.count++] = args[i];
    need(&d);
    bool valid = true;
    for (unsigned i = 0; i < d.count; i++) valid &= value_initialized[d.src[i]] == UINT64_MAX;
    for (target_ulong i = 0; i < an; i++) valid &= initialized(a + i);
    for (target_ulong i = 0; i < bn; i++) valid &= initialized(b + i);
    defined[0] = true; value_initialized[0] = valid ? UINT64_MAX : 0;
    if (!event()) return;
    fprintf(trace, "{\"kind\":\"summary\",\"pc\":%" PRIu64 ",\"dst\":0,\"src\":", (uint64_t)normalized(current_pc));
    ids(d.src, d.count);
    fprintf(trace, ",\"mem\":[");
    if (an) fprintf(trace, "{\"addr\":%" PRIu64 ",\"size\":%" PRIu64 "}", (uint64_t)a, (uint64_t)an);
    if (bn) fprintf(trace, "%s{\"addr\":%" PRIu64 ",\"size\":%" PRIu64 "}", an ? "," : "", (uint64_t)b, (uint64_t)bn);
    fprintf(trace, "]}\n");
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
    modeled_body = active;
    if (!active) model_effects = true;
    if (!supported) observation_analysis_unknown("unsupported-libc-model-dependencies",
                                                NULL, 0, 0, 0, true, true, true);
}

void observation_analysis_model_effects(bool enabled)
{
    if (observation_analysis_enabled) model_effects = enabled;
}

void observation_analysis_alloc(target_ulong base, target_ulong size, target_ulong pc,
                                uint64_t id, uint32_t gen, int producer)
{
    if (!observation_analysis_enabled) return;
    size_t bytes = bitmap_bytes(size);
    ObsObject *old = producer == PROV_PRODUCER_REALLOC_RETURN ? realloc_source : NULL;
    size_t old_bytes = old && old->init ? bitmap_bytes(old->size) : 0;
    if (bytes > OBS_BYTES || shadow_bytes - old_bytes > OBS_BYTES - bytes || base + size < base) {
        observation_analysis_unsupported("object-or-shadow-capacity"); return;
    }
    ObsObject *o = g_new0(ObsObject, 1);
    *o = (ObsObject){.base = base, .size = size, .pc = pc, .id = id, .gen = gen,
                     .live = true, .lifetime_known = true};
    target_ulong preserved = old ? MIN(size, old->size) : 0;
    if (old && old->init) {
        o->init = g_realloc(old->init, MAX(bytes, 1));
        old->init = NULL;
        shadow_bytes -= old_bytes;
        if (!old->lifetime_known) memset(o->init, 0, bytes);
        else {
            size_t whole = preserved / 8;
            if (bytes > whole) {
                unsigned tail = preserved & 7;
                uint8_t bits = tail ? o->init[whole] & ((1u << tail) - 1) : 0;
                memset(o->init + whole, 0, bytes - whole);
                o->init[whole] = bits;
            }
        }
        realloc_source = NULL;
    } else {
        o->init = g_malloc0(MAX(bytes, 1));
    }
    shadow_bytes += bytes;
    if (producer == PROV_PRODUCER_CALLOC_RETURN) memset(o->init, 255, bytes);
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
    if (!observation_analysis_enabled) return;
    ObsObject *o = g_hash_table_lookup(live_objects, (gpointer)(uintptr_t)base);
    if (!o) return;
    g_hash_table_remove(live_objects, (gpointer)(uintptr_t)base);
    GSequenceIter *it = g_sequence_lookup(object_index, o, object_compare, NULL);
    if (it) g_sequence_remove(it);
    object_cache = NULL;
    o->live = false;
    /* Realloc publishes retirement before creation. Only that pending
     * transfer needs the old bitmap; ordinary tombstones retain metadata. */
    if (allocator_kind == PROV_OP_REALLOC && allocator_old == base) realloc_source = o;
    else release_bitmap(o);
    g_queue_push_tail(&freed_objects, o);
    if (freed_objects.length > OBS_QUARANTINE) {
        ObsObject *old = g_queue_pop_head(&freed_objects);
        release_bitmap(old);
        g_free(old);
    }
    ObsOp deps = {.pc = current_pc, .count = 1, .src = {bound_args[0]}};
    need(&deps);
    if (event()) fprintf(trace, "{\"kind\":\"free\",\"pc\":%" PRIu64 ",\"addr\":%" PRIu64 ",\"object_id\":%" PRIu64 ",\"generation\":%u,\"src\":[%u]}\n", (uint64_t)normalized(current_pc), (uint64_t)base, o->id, o->gen, bound_args[0]);
}

void observation_analysis_copy(CPUArchState *env, target_ulong src, target_ulong dst, target_ulong size)
{
    (void)env;
    if (!observation_analysis_enabled || !size || ended || !model_effects) return;
    if (size > OBS_BYTES || src + size < src || dst + size < dst) { observation_analysis_unsupported("copy-capacity"); return; }
    if (dst > src) for (target_ulong i = size; i > 0; i--) set_initialized(dst + i - 1, initialized(src + i - 1));
    else for (target_ulong i = 0; i < size; i++) set_initialized(dst + i, initialized(src + i));
    ObsOp deps = {.pc = current_pc, .count = 3};
    memcpy(deps.src, bound_args, sizeof(bound_args));
    need(&deps);
    if (event()) fprintf(trace, "{\"kind\":\"copy\",\"pc\":%" PRIu64 ",\"src_addr\":%" PRIu64 ",\"dst_addr\":%" PRIu64 ",\"size\":%" PRIu64 ",\"addr_regs\":[%u,%u],\"size_regs\":[%u]}\n", (uint64_t)normalized(current_pc), (uint64_t)src, (uint64_t)dst, (uint64_t)size, bound_args[0], bound_args[1], bound_args[2]);
}

void observation_analysis_overwrite(CPUArchState *env, target_ulong addr, target_ulong size, int cls)
{
    if (!observation_analysis_enabled || !size || ended) return;
    /* A complete allocator summary owns its internal arena mappings. They do
     * not overwrite caller stack/global bytes or unrelated live objects. */
    if (cls == SEM_OP_MAPPING && sem_allocator_body && !executing_main) return;
    if (cls == SEM_OP_LIBC_MODEL && !model_effects) return;
    if (size > OBS_BYTES || addr + size < addr) {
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
        bool byte_initialized = zero || (value_initialized[bound_args[1]] & 0xff) == 0xff;
        for (target_ulong i = 0; i < size; i++) set_initialized(addr + i, byte_initialized);
        if (!event()) return;
        fprintf(trace, "{\"kind\":\"overwrite\",\"pc\":%" PRIu64 ",\"addr\":%" PRIu64 ",\"size\":%" PRIu64 ",\"src\":[", (uint64_t)normalized(current_pc), (uint64_t)addr, (uint64_t)size);
        if (!zero) fprintf(trace, "%u", bound_args[1]);
        fprintf(trace, "],\"addr_regs\":[%u],\"size_regs\":[%u]}\n", bound_args[0], bound_args[2]);
    } else {
        observation_analysis_unknown("unsupported-semantic-overwrite", NULL, 0,
                                     addr, size, false, false, cls == SEM_OP_MAPPING);
    }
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
    if (!observation_analysis_enabled || !size || ended) return;
    if (size > OBS_BYTES || addr + size < addr) {
        observation_analysis_unsupported("external-write-capacity"); return;
    }
    for (target_ulong i = 0; i < size; i++) set_initialized(addr + i, true);
    if (event()) fprintf(trace, "{\"kind\":\"sys_read\",\"pc\":%" PRIu64 ",\"addr\":%" PRIu64 ",\"size\":%" PRIu64 ",\"src\":[]}\n", (uint64_t)normalized(current_pc), (uint64_t)addr, (uint64_t)size);
}

void observation_analysis_signal(CPUArchState *env, int sig, target_ulong addr)
{
    if (!observation_analysis_enabled || ended) return;
    /* A deferred finding is provisional. Keep executing/tracking until a
     * real signal, which owns the final boundary and native fault identity. */
    have_finding = false;
    target_ulong reference_pc = env->eip;
    provenance_signal_reference_pc(env, env->eip, &reference_pc);
    bool main = env->eip >= code_start && env->eip < code_end;
    bool access = main && pending_valid;
    unsigned unresolved = OBS_HIDDEN_BASE;
    const unsigned *sources = NULL;
    unsigned count = 0;
    if (sig != TARGET_SIGABRT) {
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
    if (hit) {
        if (!snapshot_only && event_count >= max_events)
            observation_analysis_unsupported("window_overflow");
        fprintf(trace, "{\"kind\":\"fault\",\"pc\":%" PRIu64
                ",\"actual_pc\":%" PRIu64 ",\"fault_kind\":\"signal-%d\",\"regs\":",
                (uint64_t)normalized(reference_pc), (uint64_t)env->eip, sig);
        ids(sources, count);
        fprintf(trace, ",\"mem\":[");
        if (access && pending_access->kind != O_DIV && sig != TARGET_SIGABRT)
            fprintf(trace, "{\"addr\":%" PRIu64 ",\"size\":%u}",
                    (uint64_t)(addr ? addr : pending_addr), pending_access->width);
        fprintf(trace, "]}\n");
    }
    observation_analysis_finish(env);
}

void observation_analysis_finding(void)
{
    if (!observation_analysis_enabled || ended) return;
    ProvPublishedFinding preferred;
    if (!provenance_snapshot_pending_finding(&preferred)) return;
    const ProvFindingRecord *f = &preferred.payload;
    if (!observation_analysis_accept_finding(f->access_pc)) return;
    if (have_finding) {
        /* coverage-v7 admits promotion only for the same origin, actual PC,
         * address and width. Never infer a replacement or move its cursor. */
        if (f->origin != admitted_finding.origin ||
            f->actual_pc != admitted_finding.actual_pc ||
            f->access_addr != admitted_finding.access_addr ||
            f->access_width != admitted_finding.access_width) {
            failure = "inconsistent-provenance-publication";
            return;
        }
        admitted_finding = *f;
        return;
    }
    if (snapshot_only ? !hit || failure : !event()) return;
    finding_source_count = 0;
    if (f->access_width > OBS_BYTES) {
        observation_analysis_unsupported("unsupported-fault-interval-capacity");
    }
    if (f->origin == PROV_FINDING_ORIGIN_SYSCALL_REQUEST) {
        CPUArchState *env = thread_cpu->env_ptr;
        if (env->regs[R_EAX] == TARGET_NR_write &&
            f->actual_pc >= code_start && f->actual_pc < code_end) {
            finding_sources[finding_source_count++] = 6; /* RSI buffer */
            finding_sources[finding_source_count++] = 2; /* RDX request */
        } else {
            /* writev lengths originate in guest iovecs, not a GPR length.
             * Do not pretend the iovec count is the requested payload size. */
            const unsigned unresolved = OBS_HIDDEN_BASE;
            observation_analysis_unknown("unsupported-syscall-request-fault-seed", &unresolved, 1,
                                         0, 0, false, false, false);
            finding_sources[finding_source_count++] = unresolved;
        }
    } else if ((f->actual_pc < code_start || f->actual_pc >= code_end) && active_args) {
        finding_source_count = 3;
        memcpy(finding_sources, observation_analysis_args(active_args), sizeof(unsigned) * 3);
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
    finding_end = ftello(trace);
    if (finding_end < 0) observation_analysis_unsupported("trace-position-failed");
    admitted_finding = *f;
    have_finding = true;
}

static void publish_finding(void)
{
    if (!have_finding) return;
    if (fflush(trace) || finding_end < 0 ||
        ftruncate(fileno(trace), finding_end) ||
        fseeko(trace, finding_end, SEEK_SET)) {
        failure = "trace-write-failed";
        return;
    }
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
    fprintf(trace, ",\"mem\":[{\"addr\":%" PRIu64 ",\"size\":%" PRIu64 "}]}\n",
            (uint64_t)f->access_addr, (uint64_t)f->access_width);
}

void observation_analysis_finish(CPUArchState *env)
{
    (void)env;
    if (!observation_analysis_enabled || ended) return;
    if (!hit && !failure) failure = "patch-not-reached";
    publish_finding();
    fprintf(trace, "{\"kind\":\"end\",\"status\":\"%s\"}\n", failure ? failure : "ok");
    if (fflush(trace) || ferror(trace)) fprintf(stderr, "observation-analysis: trace-write-failed\n");
    ended = true;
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
    if (mode && strcmp(mode, "full") && strcmp(mode, "snapshot")) {
        fprintf(stderr, "observation-analysis: invalid capture mode\n"); exit(1);
    }
    snapshot_only = mode && !strcmp(mode, "snapshot");
    const char *fault = getenv("BINRADAR_OBS_FAULT_PC");
    if (fault) {
        errno = 0;
        target_fault_pc = strtoull(fault, &end, 0);
        if (errno || !*fault || *end || !target_fault_pc) {
            fprintf(stderr, "observation-analysis: invalid fault PC\n"); exit(1);
        }
    }
    const char *cap = getenv("BINRADAR_OBS_MAX_EVENTS");
    if (cap) {
        errno = 0; uint64_t n = strtoull(cap, &end, 10);
        if (errno || !*cap || *end || !n || n > 2000000) { fprintf(stderr, "observation-analysis: invalid event cap\n"); exit(1); }
        max_events = n;
    }
    trace = fopen(path, "w+");
    if (!trace) { perror("observation-analysis trace"); exit(1); }
    fprintf(trace, "{\"kind\":\"header\",\"schema_version\":2}\n"); fflush(trace);
    live_objects = g_hash_table_new(g_direct_hash, g_direct_equal);
    object_index = g_sequence_new(NULL);
    descriptors = g_new0(ObsOp, OBS_DESCRIPTORS);
    init_pages = g_hash_table_new_full(g_direct_hash, g_direct_equal, NULL, g_free);
    for (unsigned i = 0; i < 16; i++) {
        defined[i] = true;
        value_initialized[i] = UINT64_MAX;
    }
    observation_analysis_enabled = true;
    binradar_memcheck_enabled = 1;
}
