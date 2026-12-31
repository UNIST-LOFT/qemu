#include "qemu/osdep.h"
#include "binradar-gpe.h"
#include <inttypes.h>

enum { F, T, U, I, REG, OP, OBS, STACK, ADDR, SIZE, ACCESS, HEAP, DENIED,
       BEGIN, END, FITS, VALID, INVALID, I64, U64, SEXT, NOT, INV, FREED, RANGE,
       EQ=0x20, NE, LT, LE, GT, GE, AND, OR, ADD, SUB, MUL, DIV, REM, SHL, SHR,
       BAND, XOR, BOR, CADD, CSUB, CMUL, OADD, OSUB, OMUL, ANY, NONE };
enum { BAD, BOOL, UNSIGNED, SIGNED };

static uint32_t rd32(const uint8_t *p)
{
    return (uint32_t)p[0] | (uint32_t)p[1] << 8 |
           (uint32_t)p[2] << 16 | (uint32_t)p[3] << 24;
}

static uint64_t rd64(const uint8_t *p)
{
    return rd32(p) | (uint64_t)rd32(p + 4) << 32;
}

static bool zero(const uint8_t *p, size_t n)
{
    for (size_t i = 0; i < n; i++) {
        if (p[i]) return false;
    }
    return true;
}

static size_t align8(size_t n)
{
    return (n + 7) & ~(size_t)7;
}

static bool width(uint64_t n)
{
    return n == 1 || n == 2 || n == 4 || n == 8;
}

static unsigned ref_type(const BrGpePlan *p, BrGpeRef r)
{
    if (r.op != STACK && r.width) return BAD;
    switch (r.op) {
    case U: return UNSIGNED;
    case I: return SIGNED;
    case REG: return r.value < 16 ? UNSIGNED : BAD;
    case OP: return r.value < p->operand_count ? UNSIGNED : BAD;
    case OBS:
        return r.value < p->observation_count
            ? ((p->signed_observations >> r.value) & 1 ? SIGNED : UNSIGNED) : BAD;
    case STACK:
        return width(r.width) && r.value <= p->stack_size &&
            r.width <= p->stack_size - r.value ? UNSIGNED : BAD;
    case ADDR: case SIZE: case ACCESS:
        return r.value < p->memory_count ? UNSIGNED : BAD;
    default: return BAD;
    }
}

static bool range_ref(const BrGpePlan *p, BrGpeRef r, bool size)
{
    return ref_type(p, r) == UNSIGNED &&
        ((r.op >= REG && r.op <= STACK) ||
         (size ? (r.op == U || r.op == SIZE) : r.op == ADDR));
}

static bool same_ref(BrGpeRef a, BrGpeRef b)
{
    return a.op == b.op && a.width == b.width && a.value == b.value;
}

bool brgpe_plan_decode(BrGpePlan *p, const uint8_t *b)
{
    memset(p, 0, sizeof(*p));
    p->signed_observations = rd64(b);
    p->stack_size = rd32(b + 8);
    p->observation_count = b[12];
    p->operand_count = b[13];
    p->memory_count = b[14];
    p->range_count = b[15];
    p->heap_mask = b[16];
    p->denied_mask = b[17];
    p->freed_mask = b[18];
    p->projection = b[19];
    if (p->observation_count > 64 || p->operand_count > 8 || p->memory_count > 2 ||
        p->range_count > 64 || p->projection > 1 || p->stack_size > 1048576 ||
        !zero(b + 20, 4) ||
        ((p->heap_mask | p->denied_mask | p->freed_mask) >> p->memory_count) ||
        (p->observation_count < 64 &&
         (p->signed_observations >> p->observation_count))) return false;
    for (unsigned i = 0; i < 8; i++) {
        const uint8_t *v = b + 24 + 16 * i;
        BrGpeOperand *o = &p->operands[i];
        if (i >= p->operand_count) {
            if (!zero(v, 16)) return false;
            continue;
        }
        o->kind = v[0];
        o->width = v[1];
        o->index = v[2];
        o->shift = v[3];
        o->value = rd64(v + 8);
        if (!zero(v + 4, 4) || !width(o->width)) return false;
        if (o->kind == 1) {
            if (o->index >= 16 || o->value ||
                (o->shift && (o->shift != 8 || o->width != 1 || o->index >= 4)))
                return false;
        } else if (o->kind == 2) {
            if (o->index >= p->memory_count || o->shift || o->value) return false;
        } else if (o->kind == 3) {
            if (o->index || o->shift ||
                (o->width < 8 && (o->value >> (8 * o->width)))) return false;
        } else {
            return false;
        }
    }
    for (unsigned i = 0; i < 64; i++) {
        const uint8_t *v = b + 152 + 32 * i;
        BrGpeRange *r = &p->ranges[i];
        if (i >= p->range_count) {
            if (!zero(v, 32)) return false;
            continue;
        }
        r->base = (BrGpeRef){v[0], v[1], rd64(v + 8)};
        r->size = (BrGpeRef){v[16], v[17], rd64(v + 24)};
        if (!zero(v + 2, 6) || !zero(v + 18, 6) ||
            !range_ref(p, r->base, false) || !range_ref(p, r->size, true))
            return false;
        for (unsigned j = 0; j < i; j++) {
            if (same_ref(r->base, p->ranges[j].base) &&
                same_ref(r->size, p->ranges[j].size)) return false;
        }
    }
    p->life_count = __builtin_popcount(p->freed_mask) + p->range_count;
    p->operand_offset = 128 + MAX(p->memory_count, 1) * 24;
    p->observation_offset = p->operand_offset + MAX(p->operand_count, 1) * 8;
    p->status_offset = p->observation_offset + align8(p->observation_count) +
                       p->observation_count * 8;
    p->heap_offset = p->status_offset + MAX(p->operand_count, 1);
    p->life_offset = p->heap_offset + 2;
    p->stack_offset = p->life_offset + MAX((p->life_count + 3) / 4, 1);
    p->frame_size = align8(p->stack_offset + p->stack_size);
    return true;
}

bool brgpe_binding_validate(const uint8_t *b, const BrGpePlan *p)
{
    if (memcmp(b, "BRGC", 4) || rd32(b + 4) != 1 || rd32(b + 8) != 256 ||
        rd32(b + 12) != p->frame_size || rd32(b + 48) > 3 || rd32(b + 60))
        return false;
    if (rd32(b + 48) == 3 &&
        (!p->life_count || rd32(b + 52) || rd32(b + 56) ||
         rd64(b + 32) || rd64(b + 40))) return false;
    for (unsigned i = 64; i < 256; i++) {
        if (!((b[i] >= '0' && b[i] <= '9') || (b[i] >= 'a' && b[i] <= 'f')))
            return false;
    }
    /* This is the rendered plan initializer identity, not a source hash or a
     * digest of transport padding. Compute it only at admission. */
    GString *s = g_string_new("static const struct gpe_plan gpe_plan = {\n");
    g_string_append_printf(s, "    .signed_observations = 0x%016" PRIx64 "ULL,\n"
        "    .stack_size = %u,\n    .observation_count = %u,\n"
        "    .operand_count = %u,\n    .memory_count = %u,\n"
        "    .range_count = %u,\n    .heap_mask = %u,\n"
        "    .denied_mask = %u,\n    .freed_mask = %u,\n"
        "    .projection = %u,\n    .operands = {\n",
        p->signed_observations, p->stack_size, p->observation_count, p->operand_count,
        p->memory_count, p->range_count, p->heap_mask, p->denied_mask,
        p->freed_mask, p->projection);
    for (unsigned i = 0; i < p->operand_count; i++) {
        const BrGpeOperand *o = &p->operands[i];
        g_string_append_printf(s, "        {%u, %u, %u, %u, 0x%016" PRIx64 "ULL},\n",
                              o->kind, o->width, o->index, o->shift, o->value);
    }
    if (!p->operand_count) g_string_append(s, "        {0},\n");
    g_string_append(s, "    },\n    .ranges = {\n");
    for (unsigned i = 0; i < p->range_count; i++) {
        const BrGpeRange *r = &p->ranges[i];
        g_string_append_printf(s,
            "        {{0x%02x, %u, 0x%016" PRIx64 "ULL}, {0x%02x, %u, 0x%016" PRIx64 "ULL}},\n",
            r->base.op, r->base.width, r->base.value,
            r->size.op, r->size.width, r->size.value);
    }
    if (!p->range_count) g_string_append(s, "        {{0}, {0}},\n");
    g_string_append(s, "    },\n};\n");
    char *digest = g_compute_checksum_for_data(G_CHECKSUM_SHA256,
                                              (const guchar *)s->str, s->len);
    bool valid = !memcmp(b + 64, digest, 64);
    g_free(digest);
    g_string_free(s, TRUE);
    return valid;
}

typedef struct Reader {
    const uint8_t *at, *end;
    const BrGpePlan *plan;
    BrGpeProgram *program;
} Reader;

static bool uleb(Reader *r, uint64_t *out)
{
    uint64_t x = 0;
    for (unsigned shift = 0; shift <= 63 && r->at < r->end; shift += 7) {
        unsigned b = *r->at++;
        if (shift == 63 && b > 1) return false;
        x |= (uint64_t)(b & 127) << shift;
        if (!(b & 128)) {
            if (shift && !b) return false;
            *out = x;
            return true;
        }
    }
    return false;
}

static unsigned node(Reader *r, unsigned depth, bool bound)
{
    if (depth > 256 || r->at == r->end) return BAD;
    BrGpeNode *n = &r->program->nodes[r->program->count++];
    unsigned op = n->ref.op = *r->at++;
    const BrGpePlan *p = r->plan;
    if (op <= T) return n->type = BOOL;
    if ((op >= U && op <= DENIED) || op == FREED || op == SEXT) {
        uint64_t v;
        if (!uleb(r, &v)) return BAD;
        n->ref.value = v;
        if (op == STACK) {
            uint64_t w;
            if (!uleb(r, &w) || !width(w)) return BAD;
            n->ref.width = w;
        }
        if (op == I) n->ref.value = (v >> 1) ^ (0 - (v & 1));
        if (op <= ACCESS) return n->type = ref_type(p, n->ref);
        if (op != SEXT) {
            unsigned mask = op == HEAP ? p->heap_mask :
                            op == DENIED ? p->denied_mask : p->freed_mask;
            if (v >= p->memory_count || !(mask & (1u << v))) return BAD;
            if (op == FREED) n->fact = __builtin_popcount(mask & ((1u << v) - 1));
            return n->type = BOOL;
        }
        if (!v || v > 64) return BAD;
    }
    if (op == BEGIN || op == END) return n->type = bound ? UNSIGNED : BAD;
    bool scan = op == ANY || op == NONE;
    if ((scan && (bound || !p->projection)) || (op == FITS && !bound) ||
        (op > RANGE && op < EQ) || op > NONE) return BAD;
    const BrGpeNode *left = n + 1;
    unsigned a = node(r, depth + 1, bound || scan);
    if (!a) return BAD;
    switch (op) {
    case ANY: case NONE: case NOT:
        return n->type = a == BOOL ? BOOL : BAD;
    case VALID: case INVALID:
        return n->type = left->ref.op >= OP && left->ref.op <= STACK ? BOOL : BAD;
    case I64: case U64: case INV:
        return n->type = a == BOOL ? BAD : op == INV ? a : op == I64 ? SIGNED : UNSIGNED;
    case SEXT:
        return n->type = a == UNSIGNED ? SIGNED : BAD;
    }
    n->right = r->program->count;
    unsigned b = node(r, depth + 1, bound);
    if (!b) return BAD;
    const BrGpeNode *right = &r->program->nodes[n->right];
    if (op == SHL || op == SHR) return n->type = a != BOOL && b == UNSIGNED ? a : BAD;
    if (a != b) return BAD;
    if (op == EQ || op == NE) return n->type = BOOL;
    if (op == AND || op == OR) return n->type = a == BOOL ? BOOL : BAD;
    if (a == BOOL) return BAD;
    if (op == FITS) return n->type = a == UNSIGNED ? BOOL : BAD;
    if (op == RANGE) {
        for (unsigned i = 0; i < p->range_count; i++) {
            if (same_ref(left->ref, p->ranges[i].base) &&
                same_ref(right->ref, p->ranges[i].size)) {
                n->fact = __builtin_popcount(p->freed_mask) + i;
                return n->type = BOOL;
            }
        }
        return BAD;
    }
    return n->type = op <= GE || op >= OADD ? BOOL : a;
}

BrGpeProgram *brgpe_compile(const BrGpePlan *p, const uint8_t *b, size_t len)
{
    if (!b || len < 5 || len > BRGPE_LIMIT || memcmp(b, "GPE\1", 4)) return NULL;
    BrGpeProgram *program = g_malloc0(sizeof(*program) + (len - 4) * sizeof(BrGpeNode));
    Reader r = {b + 4, b + len, p, program};
    if (node(&r, 1, false) != BOOL || r.at != r.end) {
        g_free(program);
        return NULL;
    }
    return program;
}

bool brgpe_record_decode(const BrGpePlan *p, const uint8_t *b, size_t len,
                         uint32_t selected, uint32_t iteration, BrGpeRecord *r)
{
    if (len < 24) return false;
    uint32_t size = rd32(b), count = rd32(b + 16);
    if (count > 256 || (!p->projection && count) ||
        size != 24 + p->frame_size + count * 20u || size > len ||
        rd32(b + 4) != selected || rd32(b + 8) != iteration || rd32(b + 12) > 2 ||
        (!selected && rd32(b + 12)) || rd32(b + 20)) return false;
    r->size = size;
    r->selected = selected;
    r->iteration = iteration;
    r->branch = rd32(b + 12);
    r->frame = b + 24;
    const uint8_t *f = r->frame;
    for (unsigned i = 0; i < MAX(p->operand_count, 1); i++) {
        unsigned status = f[p->status_offset + i];
        uint64_t value = rd64(f + p->operand_offset + 8 * i);
        if (status > 4 || (status && value) ||
            (i >= p->operand_count && (status || value))) return false;
    }
    for (unsigned i = 0; i < p->observation_count; i++) {
        unsigned status = f[p->observation_offset + i];
        uint64_t value = rd64(f + p->observation_offset + align8(p->observation_count) + 8 * i);
        if (status > 4 || (status && value)) return false;
    }
    if (!zero(f + p->observation_offset + p->observation_count,
              align8(p->observation_count) - p->observation_count) ||
        (f[p->heap_offset] & ~p->heap_mask) ||
        (f[p->heap_offset + 1] & ~p->denied_mask)) return false;
    for (unsigned i = 0; i < MAX((p->life_count + 3) / 4, 1) * 4; i++) {
        unsigned fact = (f[p->life_offset + i / 4] >> (2 * (i % 4))) & 3;
        if ((i < p->life_count && fact == 3) || (i >= p->life_count && fact)) return false;
    }
    if (!zero(f + p->stack_offset + p->stack_size,
              p->frame_size - p->stack_offset - p->stack_size)) return false;
    if (!p->memory_count && !zero(f + 128, 24)) return false;
    for (unsigned i = 0; i < p->memory_count; i++) {
        if (rd64(f + 128 + i * 24 + 16) > 3) return false;
    }
    for (unsigned i = 0; i < p->operand_count; i++) {
        const BrGpeOperand *o = &p->operands[i];
        if (o->kind == 2 && (rd64(f + 128 + 24 * o->index + 8) != o->width ||
                            !(rd64(f + 128 + 24 * o->index + 16) & 1))) return false;
    }
    if (p->projection) memset(r->clamps, 0, sizeof(r->clamps));
    uint32_t prev = 0;
    for (unsigned i = 0; i < count; i++) {
        const uint8_t *v = f + p->frame_size + 20 * i;
        uint32_t at = rd32(v);
        uint64_t lo = rd64(v + 4), hi = rd64(v + 12);
        if (at >= 256 || (i && at <= prev) || (!lo && !hi)) return false;
        r->clamps[at] = (BrGpeClamp){lo, hi};
        prev = at;
    }
    return true;
}

typedef struct Eval {
    const BrGpePlan *p;
    const BrGpeProgram *program;
    const BrGpeRecord *r;
    int fault;
} Eval;

static uint64_t scalar(Eval *e, BrGpeRef r, unsigned validity)
{
    const BrGpePlan *p = e->p;
    const uint8_t *f = e->r->frame;
    size_t i = r.value;
    unsigned status = 0;
    uint64_t v = 0;
    switch (r.op) {
    case U: case I: v = r.value; break;
    case REG: v = rd64(f + 8 * i); break;
    case OP:
        v = rd64(f + p->operand_offset + 8 * i);
        status = f[p->status_offset + i];
        break;
    case OBS:
        v = rd64(f + p->observation_offset + align8(p->observation_count) + 8 * i);
        status = f[p->observation_offset + i];
        break;
    case STACK:
        for (unsigned j = 0; j < r.width; j++)
            v |= (uint64_t)f[p->stack_offset + i + j] << (8 * j);
        break;
    case ADDR: case SIZE: case ACCESS:
        v = rd64(f + 128 + 24 * i + 8 * (r.op - ADDR));
        break;
    default:
        e->fault = 3;
        return 0;
    }
    if (validity) return (status == 0) == (validity == VALID);
    if (status) e->fault = 2;
    return v;
}

static uint64_t arithmetic(Eval *e, unsigned tag, bool sign, uint64_t a, uint64_t b)
{
    int64_t x, y;
    memcpy(&x, &a, 8);
    memcpy(&y, &b, 8);
    switch (tag) {
    case EQ: return a == b;
    case NE: return a != b;
    case LT: return sign ? x < y : a < b;
    case LE: return sign ? x <= y : a <= b;
    case GT: return sign ? x > y : a > b;
    case GE: return sign ? x >= y : a >= b;
    case AND: case OR: return b;
    case ADD: return a + b;
    case SUB: return a - b;
    case MUL: return a * b;
    case DIV: case REM:
        if (!b || (sign && x == INT64_MIN && y == -1)) {
            e->fault = 2;
            return 0;
        }
        return sign ? (uint64_t)(tag == DIV ? x / y : x % y) : (tag == DIV ? a / b : a % b);
    case SHL: return b < 64 ? a << b : 0;
    case SHR:
        if (b >= 64) return sign && x < 0 ? UINT64_MAX : 0;
        return !b ? a : (a >> b) | (sign && x < 0 ? UINT64_MAX << (64 - b) : 0);
    case BAND: return a & b;
    case XOR: return a ^ b;
    case BOR: return a | b;
    }
    bool overflow;
    union { uint64_t u; int64_t s; } out;
    switch (tag) {
    case CADD: case OADD:
        overflow = sign ? __builtin_add_overflow(x, y, &out.s) : __builtin_add_overflow(a, b, &out.u);
        break;
    case CSUB: case OSUB:
        overflow = sign ? __builtin_sub_overflow(x, y, &out.s) : __builtin_sub_overflow(a, b, &out.u);
        break;
    default:
        overflow = sign ? __builtin_mul_overflow(x, y, &out.s) : __builtin_mul_overflow(a, b, &out.u);
        break;
    }
    if (tag >= OADD) return overflow;
    if (overflow) e->fault = 2;
    return out.u;
}

static uint64_t run(Eval *e, unsigned at, const BrGpeClamp *c)
{
    const BrGpeNode *n = &e->program->nodes[at];
    unsigned tag = n->ref.op;
    const uint8_t *f = e->r->frame;
    if (tag <= T) return tag;
    if (tag <= ACCESS) return scalar(e, n->ref, 0);
    switch (tag) {
    case VALID: case INVALID: return scalar(e, n[1].ref, tag);
    case BEGIN: return c->begin;
    case END: return c->end;
    case HEAP: case DENIED:
        return !!(f[e->p->heap_offset + (tag == DENIED)] & (1u << n->ref.value));
    case FREED: case RANGE: {
        unsigned result = (f[e->p->life_offset + n->fact / 4] >> (2 * (n->fact % 4))) & 3;
        if (result >= 2) e->fault = result;
        return result == 1;
    }
    case ANY: case NONE:
        for (int i = 255; i >= 0; i--) {
            uint64_t match = run(e, at + 1, &e->r->clamps[i]);
            if (e->fault) return 0;
            if (match) return tag == ANY;
        }
        return tag == NONE;
    }
    uint64_t a = run(e, at + 1, c);
    if (e->fault) return 0;
    switch (tag) {
    case NOT: return !a;
    case INV: return ~a;
    case I64: case U64: return a;
    case SEXT: {
        uint64_t s = UINT64_C(1) << (n->ref.value - 1);
        return (a & (s - 1)) - (a & s);
    }
    case AND:
        if (!a) return 0;
        break;
    case OR:
        if (a) return 1;
        break;
    }
    uint64_t b = run(e, n->right, c);
    if (e->fault) return 0;
    if (tag == FITS) return b && a >= c->begin && a < c->end && b <= c->end - a;
    return arithmetic(e, tag, n[1].type == SIGNED, a, b);
}

int brgpe_evaluate(const BrGpePlan *p, const BrGpeProgram *program, const BrGpeRecord *r)
{
    if (!program || !program->count) return 3;
    Eval e = {p, program, r, 0};
    uint64_t result = run(&e, 0, NULL);
    return e.fault ? e.fault : (int)result;
}

char *brgpe_hex(const uint8_t *b, size_t len)
{
    static const char h[] = "0123456789abcdef";
    char *s = g_malloc(len * 2 + 1);
    for (size_t i = 0; i < len; i++) {
        s[2 * i] = h[b[i] >> 4];
        s[2 * i + 1] = h[b[i] & 15];
    }
    s[2 * len] = 0;
    return s;
}

bool brgpe_unhex(const char *s, uint8_t *b, size_t cap, size_t *len)
{
    if (!s) return false;
    size_t n = strlen(s);
    if (n % 2 || n / 2 > cap) return false;
    for (size_t i = 0; i < n; i++) {
        unsigned c = s[i], v;
        if (c >= '0' && c <= '9') v = c - '0';
        else if (c >= 'a' && c <= 'f') v = c - 'a' + 10;
        else return false;
        if (i % 2) b[i / 2] |= v;
        else b[i / 2] = v << 4;
    }
    *len = n / 2;
    return true;
}
