#include <stdio.h>
#include <sys/ipc.h>
#include <sys/shm.h>
#include <sys/uio.h>
#include <time.h>
#include <pthread.h>

#include "qemu/osdep.h"
#include "qemu-common.h"
#include "qemu/bitops.h"

#include "symbolic-struct.h"
#include "symbolic.h"
#include "config.h"
#include "symbolic-instrumentation.h"
#include "symbolic-transport.h"
#include "../../linux-user/snapshot.h"
#include "../../linux-user/provenance.h"
#include "../../linux-user/sem-events.h"
#include "../../linux-user/osprey.h"
#include "../../linux-user/observation-analysis.h"

#define DEBUG_CONSISTENCY_CHECK 0

//#define SYMBOLIC_DEBUG
//#define DISABLE_SOLVER
#define SYMBOLIC_COSTANT_ACCESS 0
#define SYMBOLIC_INPUT_ACCESS   0
#define SYMBOLIC_PC_FINDER      0
#define DEBUG_EXPR_CONSISTENCY  DEBUG_CONSISTENCY_CHECK
#define LINEARIZATION           0
#define VISIT_LINEARIZATION     1
#define VISIT_LINEARIZATION_TR  (1024 * 6)

uint8_t printed[MAX_PRINT_CHECK];

#define printf(...) fprintf(stderr, __VA_ARGS__)

#define QUEUE_OP_MAX_SIZE 128
size_t        op_to_add_size               = 0;
TCGOp*        op_to_add[QUEUE_OP_MAX_SIZE] = {0};
extern TCGOp* tcg_op_alloc(TCGOpcode opc);
extern TCGOp* tcg_op_insert_before_op(TCGContext* s, TCGOp* op, TCGOp* new_op);

uintptr_t symbolic_pc;

TCGOp*              symb_current_gen_op                   = NULL;
int                 symb_restore_pass                     = 0;
ConditionalTempSync conditional_temp_syncs[TCG_MAX_TEMPS] = {0};
uint64_t symbolic_start_code = 0;
uint64_t symbolic_end_code = 0;

// Excluding dynamically linked library
uint64_t last_translation_block;

// symbolic temps
Expr* s_temps[TCG_MAX_TEMPS] = {0};

// symbolic memory
#define L1_PAGE_BITS 16
#define L2_PAGE_BITS 16
#define L3_PAGE_BITS 16

typedef struct l3_page_t {
    Expr* entries[1 << L3_PAGE_BITS];
} l3_page_t;

typedef struct l2_page_t {
    l3_page_t* entries[1 << L2_PAGE_BITS];
} l2_page_t;

typedef struct l1_page_t {
    l2_page_t* entries[1 << L1_PAGE_BITS];
} l1_page_t;

// up to 48 bits addressing
typedef struct s_memory_t {
    l1_page_t table;
} s_memory_t;

s_memory_t s_memory = {0};

static uint8_t  virgin_bitmap[BRANCH_BITMAP_SIZE] = {0};
static uint8_t* bitmap                            = NULL;
static uint16_t prev_loc                          = 0;

#if VISIT_LINEARIZATION
static uint16_t visit_map[BRANCH_BITMAP_SIZE]     = {0};
static uint8_t tb_is_symbolic                     = 0;
#endif

static uintptr_t current_tb_pc = 0;
static uintptr_t last_tb_pc    = 0;

static inline Expr* new_expr(void);
/* Cleared whenever the expression arena is rewound, because a cached
 * entry would otherwise name a recycled node. */
static inline void base_expr_cache_clear(void);

typedef struct {
    Expr*        size_expr;
    target_ulong size;
    target_ulong pc;
} SymbolicPendingAlloc;

typedef struct {
    Expr*        size_expr;
    target_ulong size;
    target_ulong pc;
} SymbolicHeapAlloc;

static GArray*     symbolic_pending_allocs = NULL;
static GHashTable* symbolic_heap_allocs    = NULL;

static inline GArray* get_symbolic_pending_allocs(void)
{
    if (symbolic_pending_allocs == NULL) {
        symbolic_pending_allocs = g_array_new(FALSE, FALSE,
                                              sizeof(SymbolicPendingAlloc));
    }
    return symbolic_pending_allocs;
}

static inline GHashTable* get_symbolic_heap_allocs(void)
{
    if (symbolic_heap_allocs == NULL) {
        symbolic_heap_allocs = g_hash_table_new_full(
            g_direct_hash, g_direct_equal, NULL, g_free);
    }
    return symbolic_heap_allocs;
}

static inline void symbolic_trace_pending_alloc(Expr* size_expr,
                                                target_ulong size,
                                                target_ulong pc)
{
    GArray* stack = get_symbolic_pending_allocs();
    SymbolicPendingAlloc alloc = {
        .size_expr = size_expr,
        .size = size,
        .pc = pc,
    };
    g_array_append_val(stack, alloc);
}

static inline SymbolicPendingAlloc
symbolic_trace_get_pending_alloc(target_ulong pc)
{
    GArray* stack = get_symbolic_pending_allocs();
    SymbolicPendingAlloc result = {0};
    if (stack->len == 0) {
        return result;
    }
    result = g_array_index(stack, SymbolicPendingAlloc, stack->len - 1);
    if (result.pc != pc) {
        return (SymbolicPendingAlloc){0};
    }
    g_array_set_size(stack, stack->len - 1);
    return result;
}

static inline void symbolic_trace_alloc(target_ulong base, Expr* size_expr,
                                        target_ulong size, target_ulong pc)
{
    SymbolicHeapAlloc* alloc;
    GHashTable* ht;

    if (base == 0) {
        return;
    }

    ht = get_symbolic_heap_allocs();
    alloc = g_new(SymbolicHeapAlloc, 1);
    alloc->size_expr = size_expr;
    alloc->size = size;
    alloc->pc = pc;
    g_hash_table_insert(ht, (gpointer)(uintptr_t)base, alloc);
}

static inline void symbolic_trace_free(target_ulong base)
{
    if (symbolic_heap_allocs == NULL || base == 0) {
        return;
    }
    g_hash_table_remove(symbolic_heap_allocs, (gpointer)(uintptr_t)base);
}

static inline SymbolicHeapAlloc* symbolic_lookup_alloc(target_ulong base)
{
    if (symbolic_heap_allocs == NULL || base == 0) {
        return NULL;
    }
    return g_hash_table_lookup(symbolic_heap_allocs, (gpointer)(uintptr_t)base);
}

static int64_t publish_ordinary_query(Expr *expression, uintptr_t address,
                                      uintptr_t pc, const char *message);

static inline void add_symbolic_heap_bounds_query(uintptr_t addr_idx,
                                                   target_ulong base,
                                                   uintptr_t offset,
                                                   size_t access_size)
{
    if (!symbolic_collection_active()) return;
    Expr* addr_expr;
    Expr* offset_expr;
    SymbolicHeapAlloc* alloc;

    if (access_size == 0 || addr_idx >= TCG_MAX_TEMPS) {
        return;
    }

    addr_expr = s_temps[addr_idx];
    if (addr_expr == NULL) {
        return;
    }

    alloc = symbolic_lookup_alloc(base);
    if (alloc == NULL || alloc->size_expr == NULL) {
        return;
    }

    if (offset != 0) {
        Expr* addr_with_offset = new_expr();
        if (addr_with_offset == NULL) return;
        addr_with_offset->opkind = ADD;
        addr_with_offset->op1 = addr_expr;
        SET_EXPR_CONST_OP(addr_with_offset->op2,
                          addr_with_offset->op2_is_const, offset);
        addr_expr = addr_with_offset;
    }

    offset_expr = new_expr();
    if (offset_expr == NULL) return;
    offset_expr->opkind = SUB;
    offset_expr->op1 = addr_expr;
    SET_EXPR_CONST_OP(offset_expr->op2, offset_expr->op2_is_const, base);

    if (access_size > 1) {
        Expr* last_byte_expr = new_expr();
        if (last_byte_expr == NULL) return;
        last_byte_expr->opkind = ADD;
        last_byte_expr->op1 = offset_expr;
        SET_EXPR_CONST_OP(last_byte_expr->op2, last_byte_expr->op2_is_const,
                          access_size - 1);
        offset_expr = last_byte_expr;
    }

    Expr* q = new_expr();
    if (q == NULL) return;
    q->opkind = BINRADAR_HEAP_BOUND_CHECK;
    q->op1 = offset_expr;
    q->op2 = alloc->size_expr;
    publish_ordinary_query(q, 0, current_tb_pc, "heap_bounds");
}

GHashTable* coverage_log_bb_ht = NULL;
GHashTable* coverage_log_edges_ht = NULL;
extern GHashTable *coverage_log_edges_cnt;

// path constraints
Expr* path_constraints = NULL;

#if 0
// const base cache
static GHashTable* const_base_ht = NULL;
#endif

// Expr allocation pool
Expr* pool           = NULL;
Expr* next_free_expr = NULL;
Expr* last_expr      = NULL; // ToDo: unsafe

// query pool
Query* query_queue = NULL;
Query* next_query  = NULL;
static SymbolicTransport symbolic_transport;

static size_t page_size            = 0;
pthread_t     main_thread          = 0;

typedef struct {
    unsigned references;
    off_t offset;
} FileDescriptorStatus;

int symbolic_mode = 0;

#define FD_STDIN 0
static Expr* input_exprs[MAX_INPUT_SIZE] = {0};
/* Only symbolic input descriptors consume entries. Duplicates can be sparse
 * and share one open-file-description offset, including after dup2 rebinding. */
static GHashTable *input_fds;

static void input_fd_release(gpointer value)
{
    FileDescriptorStatus *input = value;
    if (--input->references == 0) g_free(input);
}

static void input_fd_open(int fd)
{
    if (!input_fds) {
        input_fds = g_hash_table_new_full(g_direct_hash, g_direct_equal, NULL,
                                          input_fd_release);
    }
    FileDescriptorStatus *input = g_new0(FileDescriptorStatus, 1);
    input->references = 1;
    g_hash_table_replace(input_fds, GINT_TO_POINTER(fd), input);
}

static FileDescriptorStatus *input_fd_lookup(int fd)
{
    return input_fds ? g_hash_table_lookup(input_fds, GINT_TO_POINTER(fd)) : NULL;
}

#if SYMBOLIC_INPUT_ACCESS
static uintptr_t input_start_addr = 0;
static uintptr_t input_end_addr = 0;
static uintptr_t input_offset = 0;
static uintptr_t input_is_constant = 0;
#endif

// from tcg.c
typedef struct TCGHelperInfo {
    void*       func;
    const char* name;
    unsigned    flags;
    unsigned    sizemask;
} TCGHelperInfo;

// from tcg.c
extern GHashTable* helper_table;
extern const char* tcg_find_helper(TCGContext* s, uintptr_t val);
#define str(s) #s
// FLAGS | dh_callflag(ret),
// dh_sizemask(ret, 0) },
#define DEF_HELPER_INFO(HELPER_FUNC)                                           \
    TCGHelperInfo helper_info_##HELPER_FUNC = {.func     = HELPER_FUNC,        \
                                               .name     = str(HELPER_FUNC),   \
                                               .flags    = 0,                  \
                                               .sizemask = 0};

#if 0
TCGOp * op_macro;
#define ADD_VOID_CALL_0(f, op, tcg_ctx)                                        \
    ({                                                                         \
        do {                                                                   \
            TCGOpcode lopc        = INDEX_op_call;                             \
            op_macro              = tcg_op_insert_after(tcg_ctx, op, lopc);    \
            TCGOP_CALLO(op_macro) = 0;                                         \
            op_macro->args[0]     = (uintptr_t)f;                              \
            op_macro->args[1]     = 0;                                         \
            TCGOP_CALLI(op_macro) = 0;                                         \
        } while (0);                                                           \
        op_macro;                                                              \
    })
#endif

#define MARK_TEMP_AS_ALLOCATED(t)                                              \
    do {                                                                       \
        t->temp_allocated = 1;                                                 \
    } while (0)
#define MARK_TEMP_AS_NOT_ALLOCATED(t)                                          \
    do {                                                                       \
        t->temp_allocated = 0;                                                 \
    } while (0)

#ifdef SYMBOLIC_DEBUG
#define debug_printf(...)                                                      \
    do {                                                                       \
        printf(__VA_ARGS__);                                                   \
    } while (0);
#else
#define debug_printf(...)                                                      \
    do {                                                                       \
    } while (0);
#endif

static inline TCGTemp* tcg_find_temp_arch_reg(TCGContext* tcg_ctx,
                                              const char* reg_name)
{
    for (int i = 0; i < TCG_TARGET_NB_REGS; i++) {
        TCGTemp* t = &tcg_ctx->temps[i];
        if (t->fixed_reg)
            continue; // not a register
        if (strcmp(t->name, reg_name) == 0)
            return t;
    }
    tcg_abort();
}

typedef enum {
    UNKNOWN,
    MALLOC,
    REALLOC,
    CALLOC,
    FREE,
    STRCMP,
    STRNCMP,
    PRINTF,
    FPRINTF,
    STRLEN,
    STRNLEN,
    MEMCHR,
    MEMCMP,
    MEMMOVE,
    MEMSET,
    MEMCPY,
    STRCPY,
    STRNCPY,
    FPUTC,
    ATOI,
    ATOL,
    ATOLL,
    STRTOL,
    STRTOLL,
    STRTOUL,
    STRTOULL,
    STDIO_OUTPUT,
    FGETC,
    GETCHAR,
    FREAD,
    FGETS,
    UNGETC,
    FTELL,
    FSEEK,
} LIB_MODEL;

typedef struct {
    char* image;
    LIB_MODEL model;
    uintptr_t offset;
    bool startup_got, stdin_slot, stdin_indirect;
} PltInfo;

typedef struct StartupSlot {
    target_ulong addr, target;
} StartupSlot;

typedef struct StdinSlot {
    target_ulong addr;
    bool indirect;
} StdinSlot;
static GArray *stdio_stdin_slots;

static GSList* plt_info = NULL;
static GHashTable* plt_addrs = NULL;
static GArray *startup_slots;
static bool startup_entry_seen, startup_captured;

/* PLT_INFO_FILE rows are keyed by the basename of the executable the model
 * table was generated from (binradar/find_models_addrs.py uses
 * os.path.basename(binary)).  BinRadar executes derived artifacts of that
 * same executable - <binary>.brpatched / <binary>.brcached - which differ
 * only by patching: the executable LOAD layout, and therefore every PLT
 * stub offset, is unchanged from the executable the table was built
 * from.  Comparing raw basenames would silently register no model at all
 * for an artifact run (load_image never matches), which disables the
 * allocator hooks and makes provenance findings disappear.  Only the main
 * executable may use an artifact alias; shared libraries must match their
 * table rows exactly, even if their names end with an artifact suffix. */
static const char *const plt_image_suffixes[] = {
    ".orig", ".brpatched", ".brcached", ".brprefilter", ".patched",
};

/* Length of `name` after removing one known pipeline artifact suffix, or
 * the full length when the name carries none.  Rows name the executable the
 * table was generated from (usually the plain `<binary>`); the executed
 * artifact is that same executable plus one suffix, so both sides reduce to
 * the same stem. */
static size_t plt_image_stem_len(const char *name)
{
    size_t len = strlen(name);
    for (size_t i = 0; i < G_N_ELEMENTS(plt_image_suffixes); i++) {
        size_t suffix_len = strlen(plt_image_suffixes[i]);
        if (len > suffix_len &&
            strcmp(name + len - suffix_len, plt_image_suffixes[i]) == 0) {
            return len - suffix_len;
        }
    }
    return len;
}

/* True when a PLT_INFO_FILE row image denotes the loaded image.  Rows are
 * written for the executable the table was generated from; only the main
 * executable may compare equal on the shared stem. */
static bool plt_image_matches(const char *row_image, const char *loaded)
{
    if (strcmp(row_image, loaded) == 0) {
        return true;
    }
    size_t row_len = plt_image_stem_len(row_image);
    size_t loaded_len = plt_image_stem_len(loaded);
    return row_len == loaded_len && strncmp(row_image, loaded, row_len) == 0;
}

inline static void parse_plt_info(char* path) 
{
    /* Unset/empty metadata is the explicit no-model lane. A configured path
     * must be readable: silently running without allocator/libc models changes
     * both checking coverage and symbolic work, invalidating comparisons. */
    if (path[0] == '\0') return;
    FILE* fp = fopen(path, "r");
    if (fp == NULL) {
        fprintf(stderr, "Cannot open PLT_INFO_FILE '%s': %s\n",
                path, strerror(errno));
        exit(EXIT_FAILURE);
    }

    size_t len = 128;
    char* buffer = g_malloc0(len);
    ssize_t read;
    while ((read = getline(&buffer, &len, fp)) != -1) {
        // printf("line: %s\n", buffer);
        PltInfo* plt = g_malloc0(sizeof(PltInfo));
        char* token = strtok(buffer, ",");
        if (!token) continue;
        char* s = g_malloc0(strlen(token) + 1);
        plt->image = strcpy(s, token);
        token = strtok(NULL, ",");
        if (!token) {
            free(plt);
            continue;
        }
        if (strcmp(token, "__libc_start_main_got") == 0) {
            plt->startup_got = true;
        } else if (strcmp(token, "__binradar_stdin") == 0 ||
                   strcmp(token, "__binradar_stdin_got") == 0) {
            plt->stdin_slot = true;
            plt->stdin_indirect = strcmp(token, "__binradar_stdin_got") == 0;
        } else if (strcmp(token, "malloc") == 0) {
            plt->model = MALLOC;
        } else if (strcmp(token, "calloc") == 0) {
            plt->model = CALLOC;
        } else if (strcmp(token, "realloc") == 0) {
            plt->model = REALLOC;
        } else if (strcmp(token, "free") == 0) {
            plt->model = FREE;
        } else if (strcmp(token, "strcmp") == 0) {
            plt->model = STRCMP;
        } else if (strcmp(token, "strncmp") == 0) {
            plt->model = STRNCMP;
        } else if (strcmp(token, "strcpy") == 0) {
            plt->model = STRCPY;
        } else if (strcmp(token, "strncpy") == 0) {
            plt->model = STRNCPY;
        } else if (strcmp(token, "strlen") == 0) {
            plt->model = STRLEN;
        } else if (strcmp(token, "strnlen") == 0) {
            plt->model = STRNLEN;
        }  else if (strcmp(token, "memchr") == 0) {
            plt->model = MEMCHR;
        } else if (strcmp(token, "memcmp") == 0) {
            plt->model = MEMCMP;
        } else if (strcmp(token, "memmove") == 0 ||
                    strcmp(token, "__memmove_chk") == 0) {
            plt->model = MEMMOVE;
        } else if (strcmp(token, "memcpy") == 0 ||
                    strcmp(token, "__memcpy_chk") == 0) {
            plt->model = MEMCPY;
        } else if (strcmp(token, "memset") == 0 ||
                    strcmp(token, "__memset_chk") == 0) {
            plt->model = MEMSET;
        } else if (strcmp(token, "printf") == 0 
                    || strcmp(token, "_IO_printf") == 0) {
            plt->model = PRINTF;
        } else if (strcmp(token, "fprintf") == 0
                    || strcmp(token, "_IO_fprintf") == 0
                    || strcmp(token, "vfprintf") == 0
                    || strcmp(token, "__printf_chk") == 0
                    || strcmp(token, "__fprintf_chk") == 0
                    || strcmp(token, "__vfprintf_chk") == 0
                    ) {
            plt->model = FPRINTF;
        } else if (strcmp(token, "fputc") == 0 || strcmp(token, "putc") == 0 ||
                   strcmp(token, "_IO_putc") == 0) {
            plt->model = FPUTC;
        } else if (strcmp(token, "puts") == 0 ||
                   strcmp(token, "putchar") == 0 ||
                   strcmp(token, "fwrite") == 0 ||
                   strcmp(token, "fflush") == 0 ||
                   strcmp(token, "perror") == 0) {
            plt->model = STDIO_OUTPUT;
        } else if (strcmp(token, "fgetc") == 0 || strcmp(token, "getc") == 0 ||
                   strcmp(token, "_IO_getc") == 0) {
            plt->model = FGETC;
        } else if (strcmp(token, "getchar") == 0) {
            plt->model = GETCHAR;
        } else if (strcmp(token, "fread") == 0) {
            plt->model = FREAD;
        } else if (strcmp(token, "fgets") == 0) {
            plt->model = FGETS;
        } else if (strcmp(token, "ungetc") == 0) {
            plt->model = UNGETC;
        } else if (strcmp(token, "ftell") == 0 || strcmp(token, "ftello") == 0 ||
                   strcmp(token, "ftello64") == 0) {
            plt->model = FTELL;
        } else if (strcmp(token, "fseek") == 0 || strcmp(token, "fseeko") == 0 ||
                   strcmp(token, "fseeko64") == 0) {
            plt->model = FSEEK;
        } else if (strcmp(token, "atoi") == 0) {
            plt->model = ATOI;
        } else if (strcmp(token, "atol") == 0) {
            plt->model = ATOL;
        } else if (strcmp(token, "atoll") == 0) {
            plt->model = ATOLL;
        } else if (strcmp(token, "strtol") == 0) {
            plt->model = STRTOL;
        } else if (strcmp(token, "strtoll") == 0) {
            plt->model = STRTOLL;
        } else if (strcmp(token, "strtoul") == 0) {
            plt->model = STRTOUL;
        } else if (strcmp(token, "strtoull") == 0) {
            plt->model = STRTOULL;
        }
        token = strtok(NULL, ",");
        if (!token || (plt->model == 0 && !plt->startup_got && !plt->stdin_slot)) {
            free(plt);
            continue;
        }
        plt->offset = strtoull(token, NULL, 16);
        plt_info = g_slist_append(plt_info, plt);
    }
    bool read_failed = !feof(fp);
    int read_errno = errno;
    free(buffer);
    if (read_failed) {
        fprintf(stderr, "Cannot read PLT_INFO_FILE '%s': %s\n",
                path, strerror(read_errno ? read_errno : EIO));
        fclose(fp);
        exit(EXIT_FAILURE);
    }

#if 0
    GSList* el = plt_info;
    while (el) {
        PltInfo* plt = el->data;
        printf("PLT: image=%s model=%u offset=%lx\n",
            plt->image, plt->model, plt->offset);
        el = g_slist_next(el);
    }
#endif

    fclose(fp);
}

bool binradar_tracer_debug_enabled(void)
{
    static gsize setting;
    if (g_once_init_enter(&setting)) {
        const char *value = getenv("BINRADAR_TRACER_DEBUG");
        g_once_init_leave(&setting, value && !strcmp(value, "1") ? 2 : 1);
    }
    return setting == 2;
}

static void print_query_loc(Query *query, uint64_t pc, const char *msg) {
    if (!binradar_tracer_debug_enabled()) return;
    if (symbolic_start_code > 0 && pc >= symbolic_start_code && pc < symbolic_end_code) {
        printf("[query] [known] [idx %ld] [pc 0x%lx] [msg %s] [syms 0x%lx] [syme 0x%lx]\n", GET_QUERY_IDX(query), pc, msg, symbolic_start_code, symbolic_end_code);
    } else {
        printf("[query] [unknown] [idx %ld] [pc 0x%lx] [msg %s]\n", GET_QUERY_IDX(query), pc, msg);
    }
}

static void end_symbolic_mode(void);
static SymbolicCollectionStopReason collection_stop_reason;

void symbolic_replay_observation_only(void)
{
    if (collection_stop_reason == SYMBOLIC_COLLECTION_REPLAY_OBSERVATION) return;
    if (!symbolic_transport_retire_baseline(&symbolic_transport)) {
        perror("retiring symbolic baseline");
        exit(EXIT_FAILURE);
    }
    collection_stop_reason = SYMBOLIC_COLLECTION_REPLAY_OBSERVATION;
    memset(s_temps, 0, sizeof(s_temps));
    last_expr = NULL;
}

bool symbolic_collection_active(void)
{
    return collection_stop_reason == SYMBOLIC_COLLECTION_COMPLETE;
}

SymbolicCollectionStopReason symbolic_get_collection_stop_reason(void)
{
    return collection_stop_reason;
}

static void stop_symbolic_collection(SymbolicCollectionStopReason reason)
{
    if (!symbolic_collection_active()) return;
    collection_stop_reason = reason;
    /* Frozen memory DAGs remain available to bounded baseline analysis, but
     * no subsequent runtime operation may propagate their stale shadow. */
    memset(s_temps, 0, sizeof(s_temps));
    last_expr = NULL;
    end_symbolic_mode();
    if (!snapshot_is_binradar()) {
        snapshot_stop_collection(reason);
    }
}

static void stop_expression_collection(void)
{
    stop_symbolic_collection(SYMBOLIC_COLLECTION_EXPR_CAPACITY);
}

static bool check_query_capacity(void)
{
    if (!symbolic_collection_active()) return false;
    /* The handshake and terminal have their own slots.  A bad cursor is an
     * engine error, not an ordinary capacity cutoff. */
    uintptr_t cursor = (uintptr_t)next_query;
    uintptr_t start = (uintptr_t)(query_queue + 1);
    uintptr_t terminal =
        (uintptr_t)(query_queue + EXPR_QUERY_CAPACITY - 1);
    if (cursor < start || cursor > terminal ||
        (cursor - start) % sizeof(Query) != 0) {
        tcg_abort();
    }
    if (cursor == terminal) {
        stop_symbolic_collection(SYMBOLIC_COLLECTION_QUERY_CAPACITY);
        return false;
    }
    return true;
}

/* Reserve and commit are the only ordinary queue cursor mutation.  Typed
 * publishers fill the shared record in place, avoiding a heap wrapper while
 * preserving the exact admitted index needed by S1 observations. */
static Query *query_reserve(void)
{
    if (!check_query_capacity()) return NULL;
    memset(next_query, 0, sizeof(*next_query));
    return next_query;
}

static int64_t query_commit(Query *slot, uintptr_t pc, const char *msg,
                            bool log_location)
{
    if (!check_query_capacity()) return -1;
    if (slot != next_query) tcg_abort();
    int64_t admitted_index = (int64_t)(slot - query_queue);
    if (log_location) print_query_loc(slot, pc, msg);
    next_query++;
    /* Stop immediately after the last complete record, before its caller can
     * allocate expressions for another record that could never be admitted. */
    if (next_query == query_queue + EXPR_QUERY_CAPACITY - 1) {
        stop_symbolic_collection(SYMBOLIC_COLLECTION_QUERY_CAPACITY);
    }
    return admitted_index;
}

static int64_t publish_ordinary_query(Expr *expression, uintptr_t address,
                                      uintptr_t pc, const char *message)
{
    if (expression == NULL) return -1;
    Query *slot = query_reserve();
    if (slot == NULL) return -1;
    slot->query = expression;
    slot->address = address;
    return query_commit(slot, pc, message, true);
}

static int64_t publish_model_query(Expr *expression, uintptr_t address,
                                   MODEL_T model, const char *message)
{
    if (expression == NULL) return -1;
    Query *slot = query_reserve();
    if (slot == NULL) return -1;
    slot->query = expression;
    slot->address = address;
    slot->model = model;
    if (binradar_tracer_debug_enabled()) {
        if (symbolic_start_code > 0 && address >= symbolic_start_code) {
            printf("[query] [mod-k] [idx %ld] [pc 0x%lx] [msg %s] "
                   "[syms 0x%lx] [syme 0x%lx]\n",
                   GET_QUERY_IDX(slot), address, message,
                   symbolic_start_code, symbolic_end_code);
        } else {
            printf("[query] [mod-u] [idx %ld] [pc 0x%lx] [msg %s]\n",
                   GET_QUERY_IDX(slot), address, message);
        }
    }
    return query_commit(slot, address, message, false);
}

static void G_GNUC_UNUSED publish_debug_query_placeholder(void)
{
    Query *slot = query_reserve();
    if (slot != NULL) (void)query_commit(slot, 0, NULL, false);
}

void load_image(char* name, uintptr_t addr)
{
    if (plt_info) {
        if (plt_addrs == NULL) {
            plt_addrs = g_hash_table_new(NULL, NULL);
        }
    } else {
        return;
    }

    // printf("Loading image %s at %lx\n", name, addr);
    GSList* el = plt_info;
    while (el) {
        PltInfo* plt = el->data;
        if (addr == symbolic_start_code
                ? plt_image_matches(plt->image, name)
                : strcmp(plt->image, name) == 0) {
#if 0
            printf("PLT: image=%s model=%u addr=%lx\n",
                        plt->image, plt->model, (addr + plt->offset));
#endif
            if (plt->stdin_slot) {
                if (observation_analysis_enabled && plt->offset <= (target_ulong)-1 - addr) {
                    if (!stdio_stdin_slots) {
                        stdio_stdin_slots = g_array_new(FALSE, FALSE, sizeof(StdinSlot));
                    }
                    StdinSlot slot = {addr + plt->offset, plt->stdin_indirect};
                    /* Main-image COPY/GOT relocations take precedence over
                     * the DSO's original symbol storage after interposition. */
                    if (addr == symbolic_start_code) {
                        g_array_prepend_val(stdio_stdin_slots, slot);
                    } else {
                        g_array_append_val(stdio_stdin_slots, slot);
                    }
                }
            } else if (plt->startup_got) {
                if (observation_analysis_enabled && addr == symbolic_start_code) {
                    if (plt->offset > (target_ulong)-1 - addr) {
                        observation_analysis_unsupported("startup-relocation-overflow");
                    } else {
                        if (!startup_slots) {
                            startup_slots = g_array_new(FALSE, FALSE, sizeof(StartupSlot));
                        }
                        StartupSlot slot = {.addr = addr + plt->offset};
                        g_array_append_val(startup_slots, slot);
                    }
                }
            } else {
                g_hash_table_insert(plt_addrs, (gpointer)(addr + plt->offset),
                                    (gpointer)plt->model);
            }
        }
        el = g_slist_next(el);
    }
#if 0
    GHashTableIter iter;
    gpointer       key, value;
    g_hash_table_iter_init(&iter, plt_addrs);
    while (g_hash_table_iter_next(&iter, &key, &value)) {
        printf("PLT: model=%p addr=%p\n", value, key);
    }
#endif
}

int mode = 0;

static SymbolicConfig s_config = {0};
static inline void    load_configuration(void)
{
    printf("Load config\n");
    char* var = getenv("COVERAGE_TRACER_LOG");
    if (var) {
        s_config.coverage_tracer_log_bb = var;
    }

    var = getenv("COVERAGE_TRACER_LOG_EDGES");
    if (var) {
        s_config.coverage_tracer_log_edges = var;
    }

    var = getenv("COVERAGE_TRACER_FILTER_LIB");
    if (var) {
        s_config.coverage_tracer_filter_lib = (int)strtoll(var, NULL, 16);
    }

    var = getenv("COVERAGE_TRACER");
    if (var) {
        s_config.coverage_tracer = var;
        bitmap = g_malloc0(sizeof(uint8_t) * BRANCH_BITMAP_SIZE);
        return;
    }

    var = getenv("NO_EXTERNAL_SOLVER");
    if (var && strcmp(var, "1") == 0) {
        s_config.no_external_solver = 1;
    }

    var = getenv("EXPR_POOL_SHM_KEY");
    if (var) {
        s_config.expr_pool_shm_key = (uintptr_t)strtoull(var, NULL, 16);
        assert(s_config.expr_pool_shm_key != ULLONG_MAX);
    }
    assert((s_config.no_external_solver || s_config.expr_pool_shm_key != 0) &&
           "Missing EXPR_POOL_SHM_KEY");

    var = getenv("QUERY_SHM_KEY");
    if (var) {
        s_config.query_shm_key = (uintptr_t)strtoull(var, NULL, 16);
        assert(s_config.query_shm_key != ULLONG_MAX);
    }
    assert((s_config.no_external_solver || s_config.query_shm_key != 0) &&
           "Missing QUERY_SHM_KEY");

#if BRANCH_COVERAGE == FUZZOLIC
    var = getenv("BITMAP_SHM_KEY");
    if (var) {
        s_config.bitmap_shm_key = (uintptr_t)strtoull(var, NULL, 16);
        assert(s_config.bitmap_shm_key != ULLONG_MAX);
    }
    assert((s_config.no_external_solver || s_config.bitmap_shm_key != 0) &&
           "Missing BITMAP_SHM_KEY");
#endif

    var = getenv("BINRADAR_PATCH_SHM_KEY");
    if (var) {
        uintptr_t patch_shm_key = strtoull(var, NULL, 16);
        snapshot_init_binradar_patch_shm(patch_shm_key);
    }

    var = getenv("SYMBOLIC_EXEC_START_ADDR");
    if (var) {
        s_config.symbolic_exec_start_addr = (uintptr_t)strtoll(var, NULL, 16);
        assert(s_config.symbolic_exec_start_addr != LONG_MIN &&
               s_config.symbolic_exec_start_addr != LONG_MAX);
    }
#if 0
    assert(s_config.symbolic_exec_start_addr != 0 &&
           "Need to specify symbolic exec start address.");
#endif
    var = getenv("SYMBOLIC_EXEC_STOP_ADDR");
    if (var) {
        s_config.symbolic_exec_stop_addr = (uintptr_t)strtoll(var, NULL, 16);
        assert(s_config.symbolic_exec_stop_addr != LONG_MIN &&
               s_config.symbolic_exec_stop_addr != LONG_MAX);
    }
#if 0
    assert(s_config.symbolic_exec_stop_addr != 0 &&
           "Need to specify symbolic exec stop address.");
#endif
    var = getenv("SYMBOLIC_INJECT_INPUT_MODE");
    printf("SYMBOL_INJECT_INPUT_MODE: %s\n", var);
    if (var) {
        if (strcmp(var, "READ_FD_0") == 0)
            s_config.symbolic_inject_input_mode = READ_FD_0;
        else if (strcmp(var, "REG") == 0)
            s_config.symbolic_inject_input_mode = REG;
        else if (strcmp(var, "BUFFER") == 0)
            s_config.symbolic_inject_input_mode = BUFFER;
        else if (strcmp(var, "FROM_FILE") == 0) {
            s_config.symbolic_inject_input_mode = FROM_FILE;
            s_config.inputfile = getenv("SYMBOLIC_TESTCASE_NAME");
            printf("inputfile: %s\n", s_config.inputfile);
            assert(s_config.inputfile && "Need to specify testcase path.");
        }
    }
    assert(s_config.symbolic_inject_input_mode != NO_INPUT &&
           "Need to specify symbolic exec injection input mode.");

    s_config.symbolic_exec_reg_name = getenv("SYMBOLIC_EXEC_REG_NAME");

    var = getenv("SYMBOLIC_EXEC_REG_INSTR_ADDR");
    if (var) {
        s_config.symbolic_exec_reg_instr_addr =
            (uintptr_t)strtoll(var, NULL, 16);
        assert(s_config.symbolic_exec_reg_instr_addr != LONG_MIN &&
               s_config.symbolic_exec_reg_instr_addr != LONG_MAX);
        assert(s_config.symbolic_exec_reg_name &&
               "Need to specify symbolic exec register name.");
    } else {
        assert(s_config.symbolic_exec_reg_name == NULL &&
               "Need to specify symbolic exec register address.");
    }

    var = getenv("SYMBOLIC_EXEC_PLT_STUB_MALLOC");
    if (var) {
        s_config.plt_stub_malloc = (uintptr_t)strtoll(var, NULL, 16);
    }

    var = getenv("SYMBOLIC_EXEC_PLT_STUB_REALLOC");
    if (var) {
        s_config.plt_stub_realloc = (uintptr_t)strtoll(var, NULL, 16);
    }

    var = getenv("SYMBOLIC_EXEC_PLT_STUB_FREE");
    if (var) {
        s_config.plt_stub_free = (uintptr_t)strtoll(var, NULL, 16);
    }

    var = getenv("SYMBOLIC_EXEC_PLT_STUB_PRINTF");
    if (var) {
        s_config.plt_stub_printf = (uintptr_t)strtoll(var, NULL, 16);
    }

    var = getenv("DEBUG_FUZZ_EXPR");
    if (var) {
        s_config.debug_fuzz_expr = 1;
    }

    var = getenv("DEBUG_FUZZ_EXPR_IDX");
    if (var) {
        s_config.debug_fuzz_expr_idx = strtoull(var, NULL, 10);
        printf("DEBUG_FUZZ_EXPR_IDX = %lu\n", s_config.debug_fuzz_expr_idx);
    }

    var = getenv("DEBUG_FUZZ_EXPR_VALUE");
    if (var) {
        s_config.debug_fuzz_expr_value = strtoull(var, NULL, 10);
    }

    var = getenv("PLT_INFO_FILE");
    if (var) {
        parse_plt_info(var);
    }
}

static InstrumentationMode instrumentation_mode = INSTRUMENT_BEFORE;
static inline void         set_instrumentation_mode(InstrumentationMode mode)
{
    instrumentation_mode = mode;
}

static inline void load_coverage_bitmap(const char* path, uint8_t* data,
                                        size_t size)
{
    printf("[TRACER] Loading bitmap: %s\n", path);
    FILE* fp = fopen(path, "r");
    if (!fp) {
        printf("[TRACER] Bitmap %s does not exist. Initializing it.\n", path);
        return;
    }
    int r = fread(data, 1, size, fp);
    if (r != size) {
        printf("[TRACER] Invalid bitmap %s. Resetting it.\n", path);
        memset(data, 0, size);
    }
    fclose(fp);
}

static inline void load_coverage_log(const char*  path,
                                     GHashTable** coverage_log)
{
    *coverage_log = g_hash_table_new(NULL, NULL);
    printf("[TRACER] Loading coverage log: %s\n", path);
    FILE* fp = fopen(path, "r");
    if (!fp) {
        printf("[TRACER] Log %s does not exist. Initializing it.\n", path);
        return;
    }
    ssize_t res;
    char*   line = NULL;
    size_t  len  = 0;
    while ((res = getline(&line, &len, fp)) != -1) {
        uint64_t address = strtoll(line, NULL, 16);
        g_hash_table_add(*coverage_log, (gpointer)address);
    }
    fclose(fp);
}

static inline void save_coverage_bitmap(const char* path, uint8_t* data,
                                        size_t size)
{
    printf("[TRACER] Saving bitmap: %s\n", path);
    FILE* fp = fopen(path, "w");
    int   r  = fwrite(data, 1, size, fp);
    if (r != size) {
        printf("[TRACER] Failed to save bitmap: %s\n", path);
    }
    fclose(fp);
}

static inline void save_coverage_log(const char*  path,
                                     GHashTable** coverage_log)
{
    printf("[TRACER] Saving coverage log: %s\n", path);
    FILE* fp = fopen(path, "w");

    char           line[16];
    GHashTableIter iter;
    gpointer       key, value;
    g_hash_table_iter_init(&iter, *coverage_log);
    while (g_hash_table_iter_next(&iter, &key, &value)) {
        int size = snprintf(line, sizeof(line), "%p\n", key);
        assert(size < sizeof(line));
        fwrite(line, 1, size, fp);
    }
    g_hash_table_destroy(*coverage_log);
    *coverage_log = NULL;
    fclose(fp);
}

void init_symbolic_mode(void)
{
    // configuration
    load_configuration();

    if (s_config.coverage_tracer) {
        load_coverage_bitmap(s_config.coverage_tracer, bitmap,
                             BRANCH_BITMAP_SIZE);
        if (s_config.coverage_tracer_log_bb) {
            load_coverage_log(s_config.coverage_tracer_log_bb, &coverage_log_bb_ht);
        }
        if (s_config.coverage_tracer_log_edges) {
            load_coverage_log(s_config.coverage_tracer_log_edges, &coverage_log_edges_ht);
        }
        main_thread = pthread_self();
        return;
    }

    /* Match snapshot_load_binradar_env: absent means enabled. DIRECTED
     * also needs to inspect its child's capacity terminal and high water. */
    const char *forkserver = getenv("BINRADAR_FORKSERVER_ENABLE");
    if (!symbolic_transport_open(&symbolic_transport, &s_config,
                                 !forkserver || atoi(forkserver) != 0)) {
        perror("symbolic transport initialization");
        exit(EXIT_FAILURE);
    }
    pool = symbolic_transport.expression_pool;
    query_queue = symbolic_transport.query_queue;
#if BRANCH_COVERAGE == FUZZOLIC
    bitmap = symbolic_transport.branch_bitmap;
#endif
    if (!symbolic_transport.external_solver) {
        printf("\nTRACER in NO_EXTERNAL_SOLVER mode\n");
    }

    // printf("POOL_ADDR=%p\n", pool);

#if 0
    for (size_t i = 0; i < EXPR_POOL_CAPACITY; i++)
        assert(*(queue_query + i) == 0);
#endif

    next_free_expr = pool;
    next_query     = query_queue;
    base_expr_cache_clear();

    /* Match the launcher's startup ceiling even when run standalone. */
    if (!symbolic_transport_wait_ready(&symbolic_transport, 1800u * 1000u)) {
        perror("symbolic transport waiting for SHM_READY");
        exit(EXIT_FAILURE);
    }

    MEM_BARRIER();

    next_query++;

    page_size = sysconf(_SC_PAGESIZE);
#if 0
    const_base_ht = g_hash_table_new(NULL, NULL);
#endif

    if (s_config.symbolic_inject_input_mode == READ_FD_0) {
        input_fd_open(FD_STDIN);
    }

    main_thread = pthread_self();
}

/* Initialize allocator hooks and logical libc memory summaries for the
 * concrete memcheck lane, without initializing any symbolic transport. */
void memcheck_init(void) {
    if (!binradar_memcheck_enabled) return;
    if (plt_info != NULL) return; /* already loaded */
    char *plt_info_file = getenv("PLT_INFO_FILE");
    if (plt_info_file != NULL) {
        parse_plt_info(plt_info_file);
        log_msg("[memcheck-init] [plt-info %s] [entries %d]\n",
                plt_info_file, g_slist_length(plt_info));
    } else {
        log_msg("[memcheck-init] [plt-info not-set] [warning] heap tracking disabled\n");
    }
}

static inline int count_free_temps(TCGContext* tcg_ctx)
{
    int count = 0;
    for (size_t j = 0; j < BITS_TO_LONGS(TCG_MAX_TEMPS); j++)
        for (size_t i = 0; i < BITS_PER_LONG; i++)
            count += test_bit(i, &tcg_ctx->free_temps[TCG_TYPE_I64].l[j]);
    return count;
}

// FixMe: shitty way to hide the variable...
#define SAVE_TEMPS_COUNT(s)                                                    \
    int temps_initial_count = s->nb_temps - count_free_temps(s);
#define CHECK_TEMPS_COUNT_WITH_DELTA(s, delta)                                 \
    assert(temps_initial_count == s->nb_temps - count_free_temps(s) + delta);
#define CHECK_TEMPS_COUNT(s)                                                   \
    assert(temps_initial_count == s->nb_temps - count_free_temps(s));

// since we are asking for new temps after generating and analyzing TCG,
// tcg_temp_new_internal may returns temps that are in use in the TB
// (but are dead at the end of the TB). To avoid conflicts, we call
// tcg_temp_new_internal until we get a non used temp from the
// previous istructions in the TB.
//
// NOTE: temps must be deallocated after generating instrumentation
//       for one instruction otherwise conflicts may emerge!
static uint8_t         used_temps_idxs[TCG_MAX_TEMPS] = {0};
static inline TCGTemp* new_non_conflicting_temp(TCGType type)
{
    assert(type == TCG_TYPE_I64); // ToDo: validate other types
    TCGTemp* r = NULL;
    TCGTemp* conflicting_temps[TCG_MAX_TEMPS];
    size_t   conflicting_temps_count = 0;
    while (!r) {
        TCGTemp* current = tcg_temp_new_internal(type, false);
        size_t   idx     = temp_idx(current);
        assert(idx < TCG_MAX_TEMPS);
        if (used_temps_idxs[idx] != 0) // temp is in use
        {
            conflicting_temps[conflicting_temps_count++] = current;
        } else {
            r = current;
        }
    }

    // deallocate any temp that is in conflict
    while (conflicting_temps_count > 0) {
        tcg_temp_free_internal(conflicting_temps[conflicting_temps_count - 1]);
        conflicting_temps_count--;
    }

    return r;
}

static inline void mark_insn_as_instrumentation(TCGOp* op)
{
    // we use the last op arg, which is usually unused
    // op->args[MAX_OPC_PARAM - 1] = (uint64_t)1;
}

static inline TCGMemOp get_mem_op(uint64_t oi)
{
    return oi >> 32; // ToDo: 32 bit
}

static inline uint32_t get_mem_offset(uint64_t oi)
{
    return oi & 0xFFFFFFFFFFFFFFFF; // ToDo: 32 bit
}

static inline uint64_t make_mem_op_offset(uint32_t op, uint32_t idx)
{
    return (((uint64_t)op) << 32) | idx;
}

#define DISP_VALID_MASK (1ULL << 63)

/* Never save a TCG temp index in an address hint. Its last use may be the
 * address calculation itself, before the instrumented load/store. Keep the
 * exact displacement and recover the base from the actual address instead. */
static inline uint64_t pack_disp(uintptr_t disp)
{
    return disp == (uintptr_t)(int32_t)disp
        ? DISP_VALID_MASK | (uint32_t)disp : 0;
}

static inline int32_t unpack_disp(uint64_t value)
{
    return (int32_t)(value & 0xFFFFFFFFu);
}

static inline int disp_is_valid(uint64_t value)
{
    return (value & DISP_VALID_MASK) != 0;
}

// see tcg_gen_callN in tgc.c
static inline void add_void_call_0(void* f, TCGOp* op_in, TCGOp** op_out,
                                   TCGContext* tcg_ctx)
{
    TCGOpcode opc   = INDEX_op_call;
    TCGOp*    op    = tcg_op_insert_before(tcg_ctx, op_in, opc);
    op->args[0]     = (uintptr_t)f;
    op->args[1]     = 0; // flags
    TCGOP_CALLI(op) = 0; // input args
    TCGOP_CALLO(op) = 0; // ret args

    if (op_out)
        *op_out = op;
}

// see tcg_gen_callN in tgc.c
static inline void add_void_call_1(void* f, TCGTemp* arg, TCGOp* op_in,
                                   TCGOp** op_out, TCGContext* tcg_ctx)
{
    assert(arg->temp_allocated);

    // FixMe: check 32 bit, check other archs
    TCGOpcode opc   = INDEX_op_call;
    TCGOp*    op    = tcg_op_insert_before(tcg_ctx, op_in, opc);
    op->args[0]     = temp_arg(arg);
    op->args[1]     = (uintptr_t)f;
    op->args[2]     = 0; // flags
    TCGOP_CALLI(op) = 1; // input args
    TCGOP_CALLO(op) = 0; // ret args

    if (op_out)
        *op_out = op;
}

// see tcg_gen_callN in tgc.c
static inline void add_void_call_2(void* f, TCGTemp* arg0, TCGTemp* arg1,
                                   TCGOp* op_in, TCGOp** op_out,
                                   TCGContext* tcg_ctx)
{
    assert(arg0->temp_allocated);
    assert(arg1->temp_allocated);

    // FixMe: check 32 bit, check other archs
    TCGOpcode opc   = INDEX_op_call;
    TCGOp*    op    = tcg_op_insert_before(tcg_ctx, op_in, opc);
    op->args[0]     = temp_arg(arg0);
    op->args[1]     = temp_arg(arg1);
    op->args[2]     = (uintptr_t)f;
    op->args[3]     = 0; // flags
    TCGOP_CALLI(op) = 2; // input args
    TCGOP_CALLO(op) = 0; // ret args

    if (op_out)
        *op_out = op;
}

// see tcg_gen_callN in tgc.c
static inline void add_void_call_3(void* f, TCGTemp* arg0, TCGTemp* arg1,
                                   TCGTemp* arg2, TCGOp* op_in, TCGOp** op_out,
                                   TCGContext* tcg_ctx)
{
    assert(arg0->temp_allocated);
    assert(arg1->temp_allocated);
    assert(arg2->temp_allocated);

    // FixMe: check 32 bit, check other archs
    TCGOpcode opc   = INDEX_op_call;
    TCGOp*    op    = tcg_op_insert_before(tcg_ctx, op_in, opc);
    op->args[0]     = temp_arg(arg0);
    op->args[1]     = temp_arg(arg1);
    op->args[2]     = temp_arg(arg2);
    op->args[3]     = (uintptr_t)f;
    op->args[4]     = 0; // flags
    TCGOP_CALLI(op) = 3; // input args
    TCGOP_CALLO(op) = 0; // ret args

    if (op_out)
        *op_out = op;
}

// see tcg_gen_callN in tgc.c
static inline void add_void_call_4(void* f, TCGTemp* arg0, TCGTemp* arg1,
                                   TCGTemp* arg2, TCGTemp* arg3, TCGOp* op_in,
                                   TCGOp** op_out, TCGContext* tcg_ctx)
{
    assert(arg0->temp_allocated);
    assert(arg1->temp_allocated);
    assert(arg2->temp_allocated);
    assert(arg3->temp_allocated);

    // FixMe: check 32 bit, check other archs
    TCGOpcode opc   = INDEX_op_call;
    TCGOp*    op    = tcg_op_insert_before(tcg_ctx, op_in, opc);
    op->args[0]     = temp_arg(arg0);
    op->args[1]     = temp_arg(arg1);
    op->args[2]     = temp_arg(arg2);
    op->args[3]     = temp_arg(arg3);
    op->args[4]     = (uintptr_t)f;
    op->args[5]     = 0; // flags
    TCGOP_CALLI(op) = 4; // input args
    TCGOP_CALLO(op) = 0; // ret args

    if (op_out)
        *op_out = op;
}
// Same argument layout as add_void_call_3, but the call is inserted AFTER
// the anchor op.  Used by the raw memcheck pass so a faulting guest memory
// op raises before any finding can be recorded (§4/§9 exception ordering).
static inline void add_void_call_3_after(void* f, TCGTemp* arg0, TCGTemp* arg1,
                                         TCGTemp* arg2, TCGOp* op_in,
                                         TCGOp** op_out, TCGContext* tcg_ctx)
{
    assert(arg0->temp_allocated);
    assert(arg1->temp_allocated);
    assert(arg2->temp_allocated);

    // FixMe: check 32 bit, check other archs
    TCGOpcode opc   = INDEX_op_call;
    TCGOp*    op    = tcg_op_insert_after(tcg_ctx, op_in, opc);
    op->args[0]     = temp_arg(arg0);
    op->args[1]     = temp_arg(arg1);
    op->args[2]     = temp_arg(arg2);
    op->args[3]     = (uintptr_t)f;
    op->args[4]     = 0; // flags
    TCGOP_CALLI(op) = 3; // input args
    TCGOP_CALLO(op) = 0; // ret args

    if (op_out)
        *op_out = op;
}

// see tcg_gen_callN in tgc.c
static inline void add_void_call_5(void* f, TCGTemp* arg0, TCGTemp* arg1,
                                   TCGTemp* arg2, TCGTemp* arg3, TCGTemp* arg4,
                                   TCGOp* op_in, TCGOp** op_out,
                                   TCGContext* tcg_ctx)
{
    assert(arg0->temp_allocated);
    assert(arg1->temp_allocated);
    assert(arg2->temp_allocated);
    assert(arg3->temp_allocated);
    assert(arg4->temp_allocated);

    // FixMe: check 32 bit, check other archs
    TCGOpcode opc = INDEX_op_call;
    TCGOp*    op  = instrumentation_mode == INSTRUMENT_BEFORE
                    ? tcg_op_insert_before(tcg_ctx, op_in, opc)
                    : tcg_op_alloc(opc);
    op->args[0]     = temp_arg(arg0);
    op->args[1]     = temp_arg(arg1);
    op->args[2]     = temp_arg(arg2);
    op->args[3]     = temp_arg(arg3);
    op->args[4]     = temp_arg(arg4);
    op->args[5]     = (uintptr_t)f;
    op->args[6]     = 0; // flags
    TCGOP_CALLI(op) = 5; // input args
    TCGOP_CALLO(op) = 0; // ret args

    if (op_out)
        *op_out = op;

    if (instrumentation_mode == INSTRUMENT_AFTER) {
        op_to_add[op_to_add_size++] = op;
    }
}

// see tcg_gen_callN in tgc.c
static inline void add_void_call_6(void* f, TCGTemp* arg0, TCGTemp* arg1,
                                   TCGTemp* arg2, TCGTemp* arg3, TCGTemp* arg4,
                                   TCGTemp* arg5, TCGOp* op_in, TCGOp** op_out,
                                   TCGContext* tcg_ctx)
{
    assert(arg0->temp_allocated);
    assert(arg1->temp_allocated);
    assert(arg2->temp_allocated);
    assert(arg3->temp_allocated);
    assert(arg4->temp_allocated);
    assert(arg5->temp_allocated);

    // FixMe: check 32 bit, check other archs
    TCGOpcode opc   = INDEX_op_call;
    TCGOp*    op    = tcg_op_insert_before(tcg_ctx, op_in, opc);
    op->args[0]     = temp_arg(arg0);
    op->args[1]     = temp_arg(arg1);
    op->args[2]     = temp_arg(arg2);
    op->args[3]     = temp_arg(arg3);
    op->args[4]     = temp_arg(arg4);
    op->args[5]     = temp_arg(arg5);
    op->args[6]     = (uintptr_t)f;
    op->args[7]     = 0; // flags
    TCGOP_CALLI(op) = 6; // input args
    TCGOP_CALLO(op) = 0; // ret args

    if (op_out)
        *op_out = op;
}

/* Load observations follow the real access and consume only private copies.
 * A store observation precedes it: the original pointer and value still have
 * users and must keep the deaths assigned to the store by TCG. */
static inline void add_memory_call(void* f, TCGTemp* arg0, TCGTemp* arg1,
                                   TCGTemp* arg2, TCGTemp* arg3, TCGTemp* arg4,
                                   TCGTemp* arg5, TCGTemp* arg6, TCGOp* op_in,
                                   bool load, TCGContext* tcg_ctx)
{
    assert(arg0->temp_allocated);
    assert(arg1->temp_allocated);
    assert(arg2->temp_allocated);
    assert(arg3->temp_allocated);
    assert(arg4->temp_allocated);
    assert(arg5->temp_allocated);
    assert(arg6->temp_allocated);

    TCGOp *op = load ? tcg_op_insert_after(tcg_ctx, op_in, INDEX_op_call)
                     : tcg_op_insert_before(tcg_ctx, op_in, INDEX_op_call);
    op->args[0]     = temp_arg(arg0);
    op->args[1]     = temp_arg(arg1);
    op->args[2]     = temp_arg(arg2);
    op->args[3]     = temp_arg(arg3);
    op->args[4]     = temp_arg(arg4);
    op->args[5]     = temp_arg(arg5);
    op->args[6]     = temp_arg(arg6);
    op->args[7]     = (uintptr_t)f;
    op->args[8]     = 0; // flags
    TCGOP_CALLI(op) = 7; // input args
    TCGOP_CALLO(op) = 0; // ret args
    op->life = DEAD_ARG * ((1u << TCGOP_CALLI(op)) - 1);
    if (!load) {
        op->life &= ~((DEAD_ARG << 1) | (DEAD_ARG << 5));
    }
}

/* Instrumentation runs after liveness. Transfer a dead output's last use to
 * the copy's source, keeping sync and all original input deaths on the load. */
static inline TCGOp *add_loaded_value_after(TCGTemp *dest, TCGTemp *source,
                                            TCGOp *op_in,
                                            TCGContext *tcg_ctx)
{
    assert(dest->temp_allocated);
    assert(source->temp_allocated);
    assert(dest->type == TCG_TYPE_I64);
    assert(source->type == TCG_TYPE_I32 || source->type == TCG_TYPE_I64);

    TCGOpcode opc = source->type == TCG_TYPE_I32
        ? INDEX_op_extu_i32_i64 : INDEX_op_mov_i64;
    TCGOp *op = tcg_op_insert_after(tcg_ctx, op_in, opc);
    op->args[0] = temp_arg(dest);
    op->args[1] = temp_arg(source);
    if (op_in->life & DEAD_ARG) {
        op_in->life &= ~DEAD_ARG;
        op->life |= DEAD_ARG << 1;
    }
    return op;
}

static inline TCGOp *add_movi_after(TCGTemp *dest, uintptr_t value,
                                    TCGOp *op_in, TCGContext *tcg_ctx)
{
    assert(dest->temp_allocated);
    assert(dest->type == TCG_TYPE_I32 || dest->type == TCG_TYPE_I64);

    TCGOpcode opc = dest->type == TCG_TYPE_I32
        ? INDEX_op_movi_i32 : INDEX_op_movi_i64;
    TCGOp *op = tcg_op_insert_after(tcg_ctx, op_in, opc);
    op->args[0] = temp_arg(dest);
    op->args[1] = value;
    return op;
}

static inline bool check_pool_expr_capacity(size_t count)
{
    uintptr_t start = (uintptr_t)pool;
    uintptr_t cursor = (uintptr_t)next_free_expr;
    uintptr_t end = (uintptr_t)(pool + EXPR_POOL_CAPACITY);
    if (cursor < start || cursor > end ||
        (cursor - start) % sizeof(Expr) != 0) {
        tcg_abort();
    }
    if (count == 0) return true; /* Finalization validates a frozen cursor. */
    if (!symbolic_collection_active()) return false;
    if (count > (end - cursor) / sizeof(Expr)) {
        stop_expression_collection();
        return false;
    }
    return true;
}

static inline Expr* new_expr(void)
{
    if (!check_pool_expr_capacity(1)) {
        last_expr = NULL;
        return NULL;
    }
    last_expr = next_free_expr++;
    memset(last_expr, 0, sizeof(*last_expr));
    return last_expr;
}

static inline const char* get_reg_name(TCGContext* tcg_ctx, size_t idx)
{
    TCGTemp* t = &tcg_ctx->temps[idx];
    return t->name;
}

void print_reg(void);
void print_reg(void)
{
    debug_printf("%s is %ssymbolic\n", s_config.symbolic_exec_reg_name,
                 symbolic_collection_active() && s_temps[12] != NULL &&
                 s_temps[12]->opkind == IS_SYMBOLIC ? "" : "not ");
}
DEF_HELPER_INFO(print_reg);

static inline void new_symbolic_expr(void)
{
    Expr* e   = new_expr();
    if (e == NULL) return;
    e->opkind = IS_SYMBOLIC;
    e->op1    = 0; // FixMe: assign id based on the specific symbolic input
    debug_printf("Marking expr%lu as symbolic\n", GET_EXPR_IDX(e));
}

static inline void sync_argo_temp(TCGOp* op, size_t i)
{
    op->life |= SYNC_ARG << i;
}

static inline void mark_dead_arg_temp(TCGOp* op, size_t i)
{
    op->life |= DEAD_ARG << i;
}

// ts <- CONST
static inline void tcg_movi(TCGTemp* ts, uintptr_t const_val,
                            uint8_t is_ts_dead, TCGOp* op_in, TCGOp** op_out,
                            TCGContext* tcg_ctx)
{
    assert(ts->temp_allocated);

    TCGOpcode opc = INDEX_op_movi_i64;
    TCGOp*    op  = tcg_op_insert_before(tcg_ctx, op_in, opc);

    op->args[0] = temp_arg(ts);
    assert(!is_ts_dead);

    op->args[1] = (uintptr_t)const_val;

    if (op_out)
        *op_out = op;
}

// to <- from
static inline void tcg_mov(TCGTemp* ts_to, TCGTemp* ts_from,
                           uint8_t is_ts_to_dead, uint8_t is_ts_from_dead,
                           TCGOp* op_in, TCGOp** op_out, TCGContext* tcg_ctx)
{
    assert(ts_to->temp_allocated);
    assert(ts_from->temp_allocated);

    TCGOpcode opc = INDEX_op_mov_i64;
    TCGOp*    op  = instrumentation_mode == INSTRUMENT_BEFORE
                    ? tcg_op_insert_before(tcg_ctx, op_in, opc)
                    : tcg_op_alloc(opc);

    op->args[0] = temp_arg(ts_to);
    assert(!is_ts_to_dead);

    op->args[1] = temp_arg(ts_from);
    if (is_ts_from_dead) {
        mark_dead_arg_temp(op, 1);
        tcg_temp_free_internal(ts_from);
    }

    if (op_out)
        *op_out = op;

    if (instrumentation_mode == INSTRUMENT_AFTER) {
        op_to_add[op_to_add_size++] = op;
    }
}

static inline void tcg_cmov(TCGTemp* ts_out, TCGTemp* ts_a, TCGTemp* ts_b,
                            TCGTemp* ts_true, TCGTemp* ts_false, TCGCond cond,
                            uint8_t is_ts_out_dead, uint8_t is_ts_a_dead,
                            uint8_t is_ts_b_dead, uint8_t is_ts_true_dead,
                            uint8_t is_ts_false_dead, TCGOp* op_in,
                            TCGOp** op_out, TCGContext* tcg_ctx)
{
    assert(ts_out->temp_allocated);
    assert(ts_a->temp_allocated);
    assert(ts_b->temp_allocated);
    assert(ts_true->temp_allocated);
    assert(ts_false->temp_allocated);

    TCGOpcode opc = INDEX_op_movcond_i64;
    TCGOp*    op  = tcg_op_insert_before(tcg_ctx, op_in, opc);

    // ret, c1, c2, v1, v2, cond

    op->args[0] = temp_arg(ts_out);
    assert(!is_ts_out_dead);

    op->args[1] = temp_arg(ts_a);
    if (is_ts_a_dead) {
        mark_dead_arg_temp(op, 1);
        tcg_temp_free_internal(ts_a);
    }

    op->args[2] = temp_arg(ts_b);
    if (is_ts_a_dead) {
        mark_dead_arg_temp(op, 2);
        tcg_temp_free_internal(ts_b);
    }

    op->args[3] = temp_arg(ts_true);
    if (is_ts_true_dead) {
        mark_dead_arg_temp(op, 3);
        tcg_temp_free_internal(ts_true);
    }

    op->args[4] = temp_arg(ts_false);
    if (is_ts_false_dead) {
        mark_dead_arg_temp(op, 4);
        tcg_temp_free_internal(ts_false);
    }

    op->args[5] = cond;

    if (op_out)
        *op_out = op;
}

// c <- a op b
static inline void tcg_binop(TCGTemp* ts_c, TCGTemp* ts_a, TCGTemp* ts_b,
                             uint8_t is_ts_c_dead, uint8_t is_ts_a_dead,
                             uint8_t is_ts_b_dead, OPKIND opkind, TCGOp* op_in,
                             TCGOp** op_out, TCGContext* tcg_ctx)
{
    assert(ts_a->temp_allocated);
    assert(ts_b->temp_allocated);
    assert(ts_c->temp_allocated);

    TCGOpcode opc;
    switch (opkind) {
        case ADD:
            opc = INDEX_op_add_i64;
            break;
        case SUB:
            opc = INDEX_op_sub_i64;
            break;
        case SHR:
            opc = INDEX_op_shr_i64;
            break;
        case SHL:
            opc = INDEX_op_shl_i64;
            break;
        case AND:
            opc = INDEX_op_and_i64;
            break;
        case OR:
            opc = INDEX_op_or_i64;
            break;
        case XOR:
            opc = INDEX_op_xor_i64;
            break;
        default:
            tcg_abort();
            break;
    }

    TCGOp* op = tcg_op_insert_before(tcg_ctx, op_in, opc);

    op->args[0] = temp_arg(ts_c);
    assert(!is_ts_c_dead);

    op->args[1] = temp_arg(ts_a);
    if (is_ts_a_dead) {
        mark_dead_arg_temp(op, 1);
        tcg_temp_free_internal(ts_a);
    }

    op->args[2] = temp_arg(ts_b);
    if (is_ts_b_dead) {
        mark_dead_arg_temp(op, 2);
        tcg_temp_free_internal(ts_b);
    }

    if (op_out)
        *op_out = op;
}

static inline void tcg_load_n(TCGTemp* ts_from, TCGTemp* ts_to,
                              uintptr_t offset, uint8_t is_ts_from_dead,
                              uint8_t is_ts_to_dead, size_t n_bytes,
                              TCGOp* op_in, TCGOp** op_out, TCGContext* tcg_ctx)
{
    assert(ts_from->temp_allocated);
    assert(ts_to->temp_allocated);

    TCGOpcode opc;
    switch (n_bytes) {
        // ToDo: add _i32 address mode
        case 8:
            opc = INDEX_op_ld_i64;
            break;
        case 4:
            opc = INDEX_op_ld32u_i64;
            break;
        case 1:
            opc = INDEX_op_ld8u_i64;
            break;
        default:
            tcg_abort();
    }

    TCGOp* op = tcg_op_insert_before(tcg_ctx, op_in, opc);

    op->args[0] = temp_arg(ts_to);
    assert(!is_ts_to_dead);

    op->args[1] = temp_arg(ts_from);
    if (is_ts_from_dead) {
        mark_dead_arg_temp(op, 1);
        tcg_temp_free_internal(ts_from);
    }

    op->args[2] = offset;

    if (op_out)
        *op_out = op;
}

static inline void tcg_store_n(TCGTemp* ts_to, TCGTemp* ts_val,
                               uintptr_t offset, uint8_t is_ts_to_dead,
                               uint8_t is_ts_val_dead, size_t n_bytes,
                               TCGOp* op_in, TCGOp** op_out,
                               TCGContext* tcg_ctx)
{
    assert(ts_to->temp_allocated);
    assert(ts_val->temp_allocated);

    TCGOpcode opc;
    switch (n_bytes) {
        case 8:
            opc = INDEX_op_st_i64;
            break;
        case 4:
            opc = INDEX_op_st32_i64;
            break;
        case 2:
            opc = INDEX_op_st16_i64;
            break;
        case 1:
            opc = INDEX_op_st8_i64;
            break;
        default:
            tcg_abort();
    }

    TCGOp* op = tcg_op_insert_before(tcg_ctx, op_in, opc);

    op->args[0] = temp_arg(ts_val);
    if (is_ts_val_dead) {
        mark_dead_arg_temp(op, 0);
        tcg_temp_free_internal(ts_val);
    }

    op->args[1] = temp_arg(ts_to);
    if (is_ts_to_dead) {
        mark_dead_arg_temp(op, 1);
        tcg_temp_free_internal(ts_to);
    }

    op->args[2] = offset;

    if (op_out)
        *op_out = op;
}

// branch to label if a cond b is true
static inline void tcg_brcond(TCGLabel* label, TCGTemp* ts_a, TCGTemp* ts_b,
                              TCGCond cond, uint8_t is_ts_a_dead,
                              uint8_t is_ts_b_dead, TCGOp* op_in,
                              TCGOp** op_out, TCGContext* tcg_ctx)
{
    assert(ts_a->temp_allocated);
    assert(ts_b->temp_allocated);

    label->refs++;
    TCGOpcode opc = INDEX_op_brcond_i64; // ToDo: i32
    TCGOp*    op  = tcg_op_insert_before(tcg_ctx, op_in, opc);

    op->args[0] = temp_arg(ts_a);
    if (is_ts_a_dead) {
        mark_dead_arg_temp(op, 0);
        tcg_temp_free_internal(ts_a);
    }

    op->args[1] = temp_arg(ts_b);
    if (is_ts_b_dead) {
        mark_dead_arg_temp(op, 1);
        tcg_temp_free_internal(ts_b);
    }

    op->args[2] = cond;
    op->args[3] = label_arg(label);

    if (op_out)
        *op_out = op;
}

// branch to label (always)
static inline void tcg_br(TCGLabel* label, TCGOp* op_in, TCGOp** op_out,
                          TCGContext* tcg_ctx)
{
    label->refs++;
    TCGOpcode opc = INDEX_op_br;
    TCGOp*    op  = tcg_op_insert_before(tcg_ctx, op_in, opc);
    op->args[0]   = label_arg(label);

    if (op_out)
        *op_out = op;
}

// add a goto label (referenced by brcond)
static inline void tcg_set_label(TCGLabel* label, TCGOp* op_in, TCGOp** op_out,
                                 TCGContext* tcg_ctx)
{
    label->present = 1;
    TCGOpcode opc  = INDEX_op_set_label;
    TCGOp*    op   = tcg_op_insert_before(tcg_ctx, op_in, opc);
    op->args[0]    = label_arg(label);

    if (op_out)
        *op_out = op;
}

#if SYMBOLIC_CALLSTACK_INSTRUMENTATION

#define CALLSTACK_MAX_SIZE 0x1000

typedef struct {
    uint16_t address; // hash of the address
} CallStackEntry;

typedef struct {
    CallStackEntry entries[CALLSTACK_MAX_SIZE];
    intptr_t       depth;
    uint16_t       hash;
} CallStack;

static CallStack callstack = {.depth = 0};

void helper_instrument_call(target_ulong call_pc, target_ulong ret_pc, target_ulong sp)
{
    snapshot_trace_stack_call(sp, call_pc, ret_pc);
    if (!symbolic_collection_active()) return;

    /* Coverage callstack remains keyed by return PC, independent of frames. */
    target_ulong hash_pc = (ret_pc >> 4) ^ (ret_pc << 8);
    hash_pc &= BRANCH_BITMAP_SIZE - 1;
    callstack.entries[callstack.depth].address = hash_pc;
    callstack.hash ^= hash_pc;
    callstack.depth += 1;
    if (callstack.depth >= CALLSTACK_MAX_SIZE) {
        tcg_abort();
    }
}

void helper_instrument_ret(target_ulong pc, target_ulong sp)
{
    snapshot_trace_stack_ret(sp, pc);
    if (!symbolic_collection_active()) return;

    intptr_t initial_depth          = callstack.depth;
    uint16_t initial_callstack_hash = callstack.hash;

    target_ulong hash_pc = (pc >> 4) ^ (pc << 8);
    hash_pc &= BRANCH_BITMAP_SIZE - 1;

    callstack.depth -= 1;
    while (callstack.depth >= 0 &&
           callstack.entries[callstack.depth].address != hash_pc) {

        callstack.hash ^= callstack.entries[callstack.depth].address;
        callstack.depth -= 1;
    }

    if (callstack.depth >= 0) {
        callstack.hash ^= hash_pc;
    } else { /* not found */
        callstack.depth = initial_depth;
        callstack.hash  = initial_callstack_hash;
    }
}

#endif

#if DEBUG_EXPR_CONSISTENCY
static inline void updatePC(uintptr_t cur_loc)
{
    current_tb_pc = cur_loc;
}
#endif

static inline void visitTB_debug(uintptr_t cur_loc, uintptr_t tb_mode)
{
    if (symbolic_mode == 0) return;
    printf("visiting TB 0x%lx [%d] [%d] [%lu] [DEBUG]\n", cur_loc, symbolic_mode, mode, tb_mode);
    current_tb_pc = cur_loc;
    if (tb_mode != mode) {
        printf("Executing TB in wrong mode\n");
        tcg_abort();
    }
#if 0
    if (GET_QUERY_IDX(next_query) > 9200) {
        if (*((uint8_t*)0x40007ff1a0) == 0x70) {
            printf("[DEBUG] Value at 0x%lx is %x at PC %lx\n", 0x40007ff1a0, 0x70, cur_loc);
        }
    }
#endif
}

static inline void visitTB(uintptr_t cur_loc)
{
#if 0
    if (GET_QUERY_IDX(next_query) > 9200) {
        if (*((uint8_t*)0x40007ff1a0) == 0x70) {
            printf("Value at 0x%lx is %x at PC %lx\n", 0x40007ff1a0, 0x70, cur_loc);
        }
    }
#endif
    current_tb_pc = cur_loc;
    if (collection_stop_reason == SYMBOLIC_COLLECTION_REPLAY_OBSERVATION) return;

#if DEBUG_EXPR_CONSISTENCY
    current_tb_pc = cur_loc;
#if BRANCH_COVERAGE != FUZZOLIC
    return;
#endif
#endif

    if (s_config.coverage_tracer_filter_lib > 0 &&
            (cur_loc > symbolic_end_code || cur_loc < symbolic_start_code)) {
        return;
    }

    if (coverage_log_bb_ht) {
        if (s_config.coverage_tracer_filter_lib >= 0) {
            g_hash_table_add(coverage_log_bb_ht, (gpointer)cur_loc);
        }
    }

    cur_loc = (cur_loc >> 4) ^ (cur_loc << 8);
    cur_loc &= BRANCH_BITMAP_SIZE - 1;

    uintptr_t index = (cur_loc ^ prev_loc
#if SYMBOLIC_CALLSTACK_INSTRUMENTATION
                       ^ callstack.hash
#endif
    );

    // printf("Callstack hash %x\n", callstack.hash);

    index &= BRANCH_BITMAP_SIZE - 1;

    if (coverage_log_edges_ht) {
        if (s_config.coverage_tracer_filter_lib >= 0) {
            g_hash_table_add(coverage_log_edges_ht, (gpointer)index);
        }
    }

    // update bitmap for this run
    if (virgin_bitmap[index] < 255) {
        virgin_bitmap[index]++;
    }

    if (coverage_log_edges_cnt == NULL) {
        coverage_log_edges_cnt = g_hash_table_new_full(coverage_edge_hash, coverage_edge_equal, g_free, g_free);
    }
    CoverageEdge key = { .from = last_tb_pc, .to = current_tb_pc };
    gpointer v = g_hash_table_lookup(coverage_log_edges_cnt, &key);
    if (v == NULL) {
        uint64_t *cnt = g_new(uint64_t, 1);
        *cnt = 1;
        g_hash_table_insert(coverage_log_edges_cnt, coverage_edge_copy(&key), cnt);
    } else {
        uint64_t *cnt = (uint64_t *)v;
        (*cnt)++;
    }

#if VISIT_LINEARIZATION
    tb_is_symbolic = 0;
#endif
    prev_loc = cur_loc >> 1;
    last_tb_pc = current_tb_pc;
}

static inline void print_something(char* str) { printf("%s\n", str); }
DEF_HELPER_INFO(print_something);

void snapshot_maybe_forkserver(CPUState *cpu, CPUArchState *env, target_ulong pc) {
    if (!snapshot_on_entrypoint_hit(pc)) {
        return;
    }
    /* OSPREY: seed the initial stack frame for the main image.  The
     * entrypoint is reached from uninstrumented loader/libc code, so no
     * call hook fired for main; the observed RSP is main's entry SP
     * (offset zero).  Idempotent: fires once per process (parent at the
     * target hit; the child re-executes the entrypoint TB with count
     * target+1 and returns false above). */
    if (osprey_collect_enabled) {
        osprey_on_entrypoint(env, pc, env->regs[R_ESP]);
    }
#ifdef TARGET_X86_64
    #define NUM_ARG_REGS 6
    static const uint8_t arg_regs[NUM_ARG_REGS] = {
        R_EDI,
        R_ESI,
        R_EDX,
        R_ECX,
        R_R8,
        R_R9,
    };
    static const char* arg_names[NUM_ARG_REGS] = {
        "rdi",
        "rsi",
        "rdx",
        "rcx",
        "r8",
        "r9",
    };
    ArgumentInfo arg_info[NUM_ARG_REGS];
#else // Not implemented
    #define NUM_ARG_REGS 0
    static const uint8_t* arg_regs = NULL;
    static const char** arg_names = NULL;
    ArgumentInfo *arg_info = NULL;
#endif
    printf("[snapshot] [args] [pc %lx] [num %d]", pc, NUM_ARG_REGS);
    for (size_t i = 0; i < NUM_ARG_REGS; i++) {
        Expr* e = s_temps[temp_idx(tcg_find_temp_arch_reg(tcg_ctx, arg_names[i]))];
        arg_info[i].reg = arg_regs[i];
        arg_info[i].reg_name = arg_names[i];
        arg_info[i].expr = e;
        arg_info[i].value = env->regs[arg_regs[i]];

        printf(" [%s %s", arg_names[i], e ? "sym" : "con");
        if (e) {
            printf("[idx %lu][op %u]", GET_EXPR_IDX(e), e->opkind);
        }
        printf("]");
    }
    printf("\n");

    snapshot_forkserver(cpu, env, arg_info, NUM_ARG_REGS, GETPC());
}

/* The helper's return PC must resolve to this instruction, not the previous
 * one if the entrypoint lies mid-TB. Emit immediately after insn_start and
 * before any guest effects so an observation-only restart is exact. */
static void emit_forkserver_entry(TCGOp *marker, uintptr_t pc,
                                  TCGContext *tcg_ctx, CPUArchState *env)
{
    TCGTemp *state = new_non_conflicting_temp(TCG_TYPE_PTR);
    TCGTemp *cpu_env = new_non_conflicting_temp(TCG_TYPE_PTR);
    TCGTemp *entry = new_non_conflicting_temp(TCG_TYPE_PTR);
    TCGOp *op = add_movi_after(state, (uintptr_t)env_cpu(env), marker, tcg_ctx);
    op = add_movi_after(cpu_env, (uintptr_t)env, op, tcg_ctx);
    op = add_movi_after(entry, pc, op, tcg_ctx);
    add_void_call_3_after(snapshot_maybe_forkserver, state, cpu_env, entry,
                          op, NULL, tcg_ctx);
    tcg_temp_free_internal(state);
    tcg_temp_free_internal(cpu_env);
    tcg_temp_free_internal(entry);
}

// the string has to be statically allocated, otherwise it will crash!
static inline void tcg_print_const_str(const char* str, TCGOp* op_in,
                                       TCGOp** op, TCGContext* tcg_ctx)
{
    TCGTemp* t_str = new_non_conflicting_temp(TCG_TYPE_PTR);
    tcg_movi(t_str, (uintptr_t)str, 0, op_in, NULL, tcg_ctx);
    add_void_call_1(print_something, t_str, op_in, op, tcg_ctx);
    tcg_temp_free_internal(t_str);
}

static inline void init_reg(size_t reg, TCGOp* op_in, TCGContext* tcg_ctx)
{
    SAVE_TEMPS_COUNT(tcg_ctx);

    assert(reg < TCG_MAX_TEMPS);
    debug_printf("Setting expr of reg %lu\n", reg);

    TCGTemp* t_last_expr = new_non_conflicting_temp(TCG_TYPE_PTR);
    tcg_movi(t_last_expr, (uintptr_t)&last_expr, 0, op_in, NULL, tcg_ctx);
    tcg_load_n(t_last_expr, t_last_expr, 0, 0, 0, sizeof(uintptr_t), op_in,
               NULL, tcg_ctx);
    TCGTemp* t_zero = new_non_conflicting_temp(TCG_TYPE_PTR);
    tcg_movi(t_zero, 0, 0, op_in, NULL, tcg_ctx);
    TCGLabel* label_no_expr = gen_new_label();
    tcg_brcond(label_no_expr, t_last_expr, t_zero, TCG_COND_EQ, 0, 1,
               op_in, NULL, tcg_ctx);

    TCGTemp* t_reg_id = new_non_conflicting_temp(TCG_TYPE_PTR);
    tcg_movi(t_reg_id, (uintptr_t)reg, 0, op_in, NULL, tcg_ctx);
    tcg_store_n(t_last_expr, t_reg_id, offsetof(Expr, op1), 0, 1,
                sizeof(uintptr_t), op_in, NULL, tcg_ctx);

    TCGTemp* t_reg_size = new_non_conflicting_temp(TCG_TYPE_PTR);
    tcg_movi(t_reg_size, (uintptr_t)8, 0, op_in, NULL, tcg_ctx);
    tcg_store_n(t_last_expr, t_reg_size, offsetof(Expr, op2), 0, 1,
                sizeof(uintptr_t), op_in, NULL, tcg_ctx);

    TCGTemp* t_dst = new_non_conflicting_temp(TCG_TYPE_PTR);
    tcg_movi(t_dst, (uintptr_t)&s_temps[reg], 0, op_in, NULL, tcg_ctx);
    tcg_store_n(t_dst, t_last_expr, 0, 1, 1, sizeof(uintptr_t), op_in, NULL,
                tcg_ctx);
    tcg_set_label(label_no_expr, op_in, NULL, tcg_ctx);

    CHECK_TEMPS_COUNT(tcg_ctx);
}

static inline void make_reg_symbolic(const char* reg_name, TCGOp* op,
                                     TCGContext* tcg_ctx)
{
    SAVE_TEMPS_COUNT(tcg_ctx);

    for (int i = 0; i < TCG_TARGET_NB_REGS; i++) {
        TCGTemp* t = &tcg_ctx->temps[i];
        if (t->fixed_reg)
            continue; // not a register
        if (strcmp(t->name, reg_name) == 0) {
            debug_printf("Marking %s (id=%d) as symbolic\n", t->name, i);
            add_void_call_0(new_symbolic_expr, op, NULL, tcg_ctx);
            init_reg(i, op, tcg_ctx);
            add_void_call_0(print_reg, op, NULL, tcg_ctx);
        }
    }

    CHECK_TEMPS_COUNT(tcg_ctx);
}

void print_temp(size_t idx);
void print_temp(size_t idx)
{
    if (s_temps[idx]) {
        printf("t[%lu](%s) is ", idx, get_reg_name(tcg_ctx, idx));
        print_expr(s_temps[idx]);
    }
}

static inline void allocate_new_expr_conditional(TCGTemp* t_out, TCGOp* op_in,
                                                 TCGContext* tcg_ctx,
                                                 TCGLabel*   label)
{
    SAVE_TEMPS_COUNT(tcg_ctx);
    TCGOp* op;
    assert(label != NULL);

    /* Collection state is runtime-local: cached TBs also execute after a
     * cutoff, and a later fork can start from an unfrozen parent snapshot. */
    TCGTemp* t_reason = new_non_conflicting_temp(TCG_TYPE_I64);
    tcg_movi(t_reason, (uintptr_t)&collection_stop_reason, 0, op_in, &op,
             tcg_ctx);
    set_conditional_instrumentation_label(op, label->id);
    tcg_load_n(t_reason, t_reason, 0, 0, 0, sizeof(collection_stop_reason),
               op_in, &op, tcg_ctx);
    set_conditional_instrumentation_label(op, label->id);
    TCGTemp* t_zero = new_non_conflicting_temp(TCG_TYPE_I64);
    tcg_movi(t_zero, 0, 0, op_in, &op, tcg_ctx);
    set_conditional_instrumentation_label(op, label->id);
    tcg_brcond(label, t_reason, t_zero, TCG_COND_NE, 1, 1, op_in, &op,
               tcg_ctx);
    set_conditional_instrumentation_label(op, label->id);

    TCGTemp* t_next_free_expr_addr = new_non_conflicting_temp(TCG_TYPE_PTR);
    tcg_movi(t_next_free_expr_addr, (uintptr_t)&next_free_expr, 0, op_in, &op,
             tcg_ctx);
    if (label) {
        set_conditional_instrumentation_label(op, label->id);
    }

    TCGTemp* t_next_free_expr = new_non_conflicting_temp(TCG_TYPE_PTR);
    tcg_load_n(t_next_free_expr_addr, t_next_free_expr, 0, 0, 0,
               sizeof(uintptr_t), op_in, &op, tcg_ctx);
    if (label) {
        set_conditional_instrumentation_label(op, label->id);
    }

    /* Check before any Expr store or cursor increment. BINRADAR's cold
     * cutoff returns to the caller's concrete path; other modes exit. */
    TCGTemp* t_pool_end = new_non_conflicting_temp(TCG_TYPE_PTR);
    tcg_movi(t_pool_end, (uintptr_t)(pool + EXPR_POOL_CAPACITY), 0,
             op_in, &op, tcg_ctx);
    if (label) set_conditional_instrumentation_label(op, label->id);
    TCGLabel* label_has_room = gen_new_label();
    tcg_brcond(label_has_room, t_next_free_expr, t_pool_end, TCG_COND_LTU,
               0, 1, op_in, &op, tcg_ctx);
    if (label) set_conditional_instrumentation_label(op, label->id);
    add_void_call_0(stop_expression_collection, op_in, &op, tcg_ctx);
    mark_insn_as_instrumentation(op);
    set_conditional_instrumentation_label(op, label->id);
    tcg_br(label, op_in, &op, tcg_ctx);
    set_conditional_instrumentation_label(op, label->id);
    tcg_set_label(label_has_room, op_in, &op, tcg_ctx);
    if (label) set_conditional_instrumentation_label(op, label->id);

    tcg_mov(t_out, t_next_free_expr, 0, 0, op_in, &op, tcg_ctx);
    // required to handle a t_out which already has a reg allocated
    if (label) {
        set_conditional_instrumentation_label(op, label->id);
    }

    /* Every emitter defines op1 and op2 (including the IS_CONST case).
     * Clear the optional operand, all flags and trailing padding together,
     * strictly after both guards and inside the same conditional region. */
    QEMU_BUILD_BUG_ON(sizeof(Expr) != offsetof(Expr, op3) + 2 * sizeof(uint64_t));
    t_zero = new_non_conflicting_temp(TCG_TYPE_I64);
    tcg_movi(t_zero, 0, 0, op_in, &op, tcg_ctx);
    set_conditional_instrumentation_label(op, label->id);
    tcg_store_n(t_out, t_zero, offsetof(Expr, op3), 0, 0, sizeof(uint64_t),
                op_in, &op, tcg_ctx);
    set_conditional_instrumentation_label(op, label->id);
    tcg_store_n(t_out, t_zero, offsetof(Expr, opkind), 0, 1, sizeof(uint64_t),
                op_in, &op, tcg_ctx);
    set_conditional_instrumentation_label(op, label->id);

    TCGTemp* t_expr_size = new_non_conflicting_temp(TCG_TYPE_I64);
    tcg_movi(t_expr_size, sizeof(Expr), 0, op_in, &op, tcg_ctx);
    if (label) {
        set_conditional_instrumentation_label(op, label->id);
    }

    tcg_binop(t_next_free_expr, t_next_free_expr, t_expr_size, 0, 0, 1, ADD,
              op_in, &op, tcg_ctx);
    if (label) {
        set_conditional_instrumentation_label(op, label->id);
    }

    tcg_store_n(t_next_free_expr_addr, t_next_free_expr, 0, 1, 1, sizeof(void*),
                op_in, &op, tcg_ctx);
    if (label) {
        set_conditional_instrumentation_label(op, label->id);
    }

    CHECK_TEMPS_COUNT(tcg_ctx);
}

static inline void allocate_new_expr(TCGTemp* t_out, TCGOp* op_in,
                                     TCGContext* tcg_ctx, TCGLabel* cutoff)
{
    allocate_new_expr_conditional(t_out, op_in, tcg_ctx, cutoff);
}

#if DEBUG_EXPR_CONSISTENCY
static inline Expr** debug_expr_addr(uintptr_t addr, size_t size, uint8_t allocate,
                            size_t* n_overflow_bytes)
{
    uintptr_t  l1_page_idx = addr >> (L1_PAGE_BITS + L2_PAGE_BITS);
    l2_page_t* l2_page     = s_memory.table.entries[l1_page_idx];
    if (l2_page == NULL) {
        if (!allocate) {
            return NULL;
        }
        l2_page                             = g_malloc0(sizeof(l2_page_t));
        s_memory.table.entries[l1_page_idx] = l2_page;
    }

    uintptr_t l2_page_idx = (addr >> L2_PAGE_BITS) & 0xFFFF;
    uintptr_t l3_page_idx = addr & 0xFFFF;

    if ((l3_page_idx + size) > (1 << L3_PAGE_BITS)) {
        // printf("n_overflow_bytes=%p\n", n_overflow_bytes);
        if (n_overflow_bytes) {
            // printf("size=%lu l3_page_idx=%lu\n", size, l3_page_idx);
            *n_overflow_bytes = size - ((1 << L3_PAGE_BITS) - l3_page_idx);
        } else {
            assert(0 && "Cross page access");
        }
    } else {
        if (n_overflow_bytes) {
            *n_overflow_bytes = 0;
        }
    }

    l3_page_t* l3_page = l2_page->entries[l2_page_idx];
    if (l3_page == NULL) {
        if (!allocate) {
            return NULL;
        }
        l3_page                       = g_malloc0(sizeof(l3_page_t));
        l2_page->entries[l2_page_idx] = l3_page;
    }

    return &l3_page->entries[l3_page_idx];
}

int count = 0;
static void add_consistency_check(Expr* e, uintptr_t value, size_t size, OPKIND opkind)
{
    if (!symbolic_collection_active() || e == NULL) return;
#if 0
#if 1
    if (GET_QUERY_IDX(next_query - 1) >= 9700) {
        if (*((uint8_t*)0x40007ff1a0) == 0x70) {
            printf("Value at 0x%lx is %x\n", 0x40007ff1a0, 0x70);
            Expr** exprs = debug_expr_addr(0x40007ff1a0, 1, 0, NULL);
            for (size_t i = 0; i < 1; i++) {
                printf("Expr at 0x%lx\n", 0x40007ff1a0 + i);
                print_expr(exprs[i]);
            }
        }
    }
#endif
    if (GET_QUERY_IDX(next_query - 1) >= 9915) { // && *((uint8_t*)0x8b1ba0) == 0x20) {
        printf("PC: %lx\n", current_tb_pc);
        tcg_abort();
    }
#endif

    printf("VALUE at 0x555557d99806: %x\n", *((uint8_t*)0x555557d99806));

    static int fuzz_expr = -1;
    static uint64_t fuzz_count = 0;
    static uint64_t fuzz_value = 0;
    if (fuzz_expr == -1) {

        char* s = getenv("DEBUG_FUZZ_EXPR");
        if (s == NULL)
            fuzz_expr = 0;
        else if (strcmp(s, "DUMP") == 0)
            fuzz_expr = 1;
        else if (strcmp(s, "CHECK") == 0)
            fuzz_expr = 2;
        else
            abort();

        if (fuzz_expr == 2) {
            if (getenv("DEBUG_FUZZ_EXPR_COUNT"))
                fuzz_count = atoi(getenv("DEBUG_FUZZ_EXPR_COUNT"));
            else
                abort();

            if (getenv("DEBUG_FUZZ_EXPR_VALUE"))
                fuzz_value = strtol(getenv("DEBUG_FUZZ_EXPR_VALUE"), NULL, 16);
            else
                abort();
        }
    }

    static int debug_abort = -1;
    if (debug_abort == -1) {
        if (getenv("DEBUG_ABORT_ON_INCONSISTENCY")) 
            debug_abort = 1;
        else
            debug_abort = 0;
    }

    if (fuzz_expr == 2) {
        // printf("CONSISTENCY_CHECK id=%lu size=%lu type=%s pc=%lx value=%lu\n",
        //            GET_QUERY_IDX(next_query), size, opkind_to_str(opkind), current_tb_pc, value);
        if (fuzz_count == GET_QUERY_IDX(next_query)) {
            printf("CONSISTENCY_CHECK id=%lu size=%lu type=%s pc=%lx value=%lx\n",
                    GET_QUERY_IDX(next_query), size, opkind_to_str(opkind), current_tb_pc, value);
            uint64_t expected = fuzz_value;
            if (value != expected) {
                printf("Expression has wrong value: expected=%lu current=%lu\n", expected, value);
                print_expr(e);
                if (debug_abort) tcg_abort();
                else exit(0);
            } else {
                printf("Expression has expected value!\n");
                exit(0);
            }
        } else if (fuzz_count < GET_QUERY_IDX(next_query)) {
            printf("Expression check has been bypassed\n");
            if (debug_abort) tcg_abort();
            else exit(0);
        }
        publish_debug_query_placeholder();
        return;
    }
#if 0
    if (GET_QUERY_IDX(next_query) > 300) {
        return;
    }
#endif
#if 0
    count++;
    if (count < 40000) {
        return;
    }
#endif

    static int check_expr_consistency = -1;
    if (check_expr_consistency == -1) {
        if (getenv("DEBUG_EXPR_CONSISTENCY"))
            check_expr_consistency = 1;
        else
            check_expr_consistency = 0;
    }
    if (check_expr_consistency == 0 && fuzz_expr != 1)
        return;

    Expr*     consistency_expr = new_expr();
    if (consistency_expr == NULL) return;
    consistency_expr->opkind   = CONSISTENCY_CHECK;
    consistency_expr->op1      = e;
    SET_EXPR_CONST_OP(consistency_expr->op2, consistency_expr->op2_is_const, value);
    //
    publish_ordinary_query(consistency_expr, current_tb_pc, current_tb_pc, "add_consistency_check");
    // next_query[0].query   = consistency_expr;
    // next_query[0].address = current_tb_pc;
    // next_query++;
    //
    if (size == 0) {
        size = 8;
    }
    printf("CONSISTENCY_CHECK id=%lu size=%lu type=%s pc=%lx value=%lx\n",
        GET_QUERY_IDX(next_query - 1), size, opkind_to_str(opkind), current_tb_pc, value);
#if 0
    if (GET_QUERY_IDX(next_query - 1) >= 9915) {
        tcg_abort();
    }
#endif
}

static void add_consistency_check_addr(Expr* e, uintptr_t addr, size_t size, OPKIND opkind) 
{
    if (!symbolic_collection_active() || e == NULL) return;
    assert(size > 0);
    uintptr_t concrete_value = 0;
    for (size_t i = 0; i < size; i++) {
        uintptr_t v = *(((uint8_t*)addr) + i);
        concrete_value |= v << (8 * i);
        // printf("Concrete byte: %lx\n", v);
    }
    //
    if (!s_config.debug_fuzz_expr) {
        // printf("CONSISTENCY CHECK %s for addr=%lx size=%lu\n", opkind_to_str(opkind), addr, size);
    }
    add_consistency_check(e, concrete_value, size, opkind);
}
#endif

#if DEBUG_EXPR_CONSISTENCY
static inline void move_temp_size_helper(size_t from, size_t to, uintptr_t val, size_t size)
#else
static inline void move_temp_size_helper(size_t from, size_t to, size_t size)
#endif
{
    if (!symbolic_collection_active()) return;
#if DEBUG_EXPR_CONSISTENCY
    if (s_temps[from]) {
        add_consistency_check(s_temps[from], val, size, MOV);
    }
#endif
#if 0
    if (s_temps[to] || s_temps[from]) {
        printf("Move: t[%ld] = t[%ld]\n", to, s_temps[from] ? from : -1);
        if (s_temps[from])
            print_temp(from);
        if (s_temps[to])
            print_temp(to);
    }
#endif
    Expr* from_expr = s_temps[from];
    if (from_expr && size < sizeof(uintptr_t)) {
        if (!(from_expr->opkind == ZEXT && CONST(from_expr->op2) == 32)) {
            Expr* e   = new_expr();
            if (e == NULL) return;
            e->opkind = EXTRACT;
            e->op1    = from_expr;
            SET_EXPR_CONST_OP(e->op2, e->op2_is_const, 31);
            SET_EXPR_CONST_OP(e->op3, e->op3_is_const, 0);
            from_expr = e;
        }
    }

    s_temps[to] = from_expr;
}

#if DEBUG_EXPR_CONSISTENCY
static inline void move_temp_helper(size_t from, size_t to, uintptr_t val)
#else
static inline void move_temp_helper(size_t from, size_t to)
#endif
{
    if (!symbolic_collection_active()) return;
#if 0
    if (*((uint64_t*)0x40007ff0b8) == 0x4000e60700) {
        printf("HERE\n");
    }
#endif
#if DEBUG_EXPR_CONSISTENCY
    if (s_temps[from]) {
        add_consistency_check(s_temps[from], val, sizeof(uintptr_t), MOV);
    }
#endif
#if 0
    if (s_temps[to] || s_temps[from]) {
        printf("Move: t[%ld] = t[%ld]\n", to, s_temps[from] ? from : -1);
        if (s_temps[from])
            print_temp(from);
        if (s_temps[to])
            print_temp(to);
    }
#endif
    s_temps[to] = s_temps[from];
}

static inline void move_temp(size_t from, size_t to, size_t size, TCGOp* op_in,
                             TCGContext* tcg_ctx)
{
    SAVE_TEMPS_COUNT(tcg_ctx);

    assert(to < TCG_MAX_TEMPS);
    assert(from < TCG_MAX_TEMPS);

    TCGTemp* t_from = new_non_conflicting_temp(TCG_TYPE_PTR);
    tcg_movi(t_from, (uintptr_t)&s_temps[from], 0, op_in, NULL, tcg_ctx);
    tcg_load_n(t_from, t_from, 0, 0, 0, sizeof(uintptr_t), op_in, NULL,
               tcg_ctx);

    if (size != 0 && size < sizeof(uintptr_t)) {

        TCGOp* op;

        TCGTemp* t_zero = new_non_conflicting_temp(TCG_TYPE_I64);
        tcg_movi(t_zero, 0, 0, op_in, NULL, tcg_ctx); // ToDo: make this smarter

        TCGTemp* t_out = new_non_conflicting_temp(TCG_TYPE_I64);

        tcg_binop(t_out, t_zero, t_zero, 0, 0, 0, XOR, op_in, NULL,
                  tcg_ctx); // force TCG to allocate the temp into a reg

        TCGLabel* label_a_concrete = gen_new_label();
        tcg_brcond(label_a_concrete, t_from, t_zero, TCG_COND_EQ, 0, 0, op_in,
                   NULL, tcg_ctx);

        allocate_new_expr_conditional(t_out, op_in, tcg_ctx, label_a_concrete);

        TCGTemp* t_opkind = new_non_conflicting_temp(TCG_TYPE_I64);
        tcg_movi(t_opkind, EXTRACT, 0, op_in, &op, tcg_ctx);
        set_conditional_instrumentation_label(op, label_a_concrete->id);
        tcg_store_n(t_out, t_opkind, offsetof(Expr, opkind), 0, 1,
                    sizeof(uint8_t), op_in, &op, tcg_ctx);
        set_conditional_instrumentation_label(op, label_a_concrete->id);

        tcg_store_n(t_out, t_from, offsetof(Expr, op1), 0, 1, sizeof(uintptr_t),
                    op_in, &op, tcg_ctx);
        set_conditional_instrumentation_label(op, label_a_concrete->id);

        TCGTemp* t_one = new_non_conflicting_temp(TCG_TYPE_I64);
        tcg_movi(t_one, 1, 0, op_in, &op, tcg_ctx);
        set_conditional_instrumentation_label(op, label_a_concrete->id);

        TCGTemp* t_size = new_non_conflicting_temp(TCG_TYPE_I64);
        tcg_movi(t_size, (size * 8) - 1, 0, op_in, &op, tcg_ctx);
        set_conditional_instrumentation_label(op, label_a_concrete->id);

        tcg_store_n(t_out, t_size, offsetof(Expr, op2), 0, 1, sizeof(uintptr_t),
                    op_in, &op, tcg_ctx);
        set_conditional_instrumentation_label(op, label_a_concrete->id);

        tcg_store_n(t_out, t_one, offsetof(Expr, op2_is_const), 0, 0,
                    sizeof(uint8_t), op_in, &op, tcg_ctx);
        set_conditional_instrumentation_label(op, label_a_concrete->id);

        tcg_store_n(t_out, t_zero, offsetof(Expr, op3), 0, 1, sizeof(uintptr_t),
                    op_in, &op, tcg_ctx);
        set_conditional_instrumentation_label(op, label_a_concrete->id);

        tcg_store_n(t_out, t_one, offsetof(Expr, op3_is_const), 0, 1,
                    sizeof(uint8_t), op_in, &op, tcg_ctx);
        set_conditional_instrumentation_label(op, label_a_concrete->id);

        tcg_set_label(label_a_concrete, op_in, &op, tcg_ctx);

        TCGTemp* t_to = new_non_conflicting_temp(TCG_TYPE_PTR);
        tcg_movi(t_to, (uintptr_t)&s_temps[to], 0, op_in, NULL, tcg_ctx);
        tcg_store_n(t_to, t_out, 0, 1, 1, sizeof(void*), op_in, NULL, tcg_ctx);

    } else {
        TCGTemp* t_to = new_non_conflicting_temp(TCG_TYPE_PTR);
        tcg_movi(t_to, (uintptr_t)&s_temps[to], 0, op_in, NULL, tcg_ctx);
        tcg_store_n(t_to, t_from, 0, 1, 1, sizeof(void*), op_in, NULL, tcg_ctx);
    }

    CHECK_TEMPS_COUNT(tcg_ctx);
}

static inline void clear_temp_helper(uintptr_t temp_idx)
{
#if 0
    if (s_temps[temp_idx]) {
        printf("Clearing temp %lu at %lx\n", temp_idx, current_tb_pc);
    }
#endif
    assert(temp_idx < TCG_MAX_TEMPS);
    s_temps[temp_idx] = 0;
}

static inline void clear_temp(size_t idx, TCGOp* op_in, TCGContext* tcg_ctx)
{
    SAVE_TEMPS_COUNT(tcg_ctx);
    assert(idx < TCG_MAX_TEMPS);

    TCGTemp* t_zero = new_non_conflicting_temp(TCG_TYPE_I64);
    tcg_movi(t_zero, 0, 0, op_in, NULL, tcg_ctx);

    TCGTemp* t = new_non_conflicting_temp(TCG_TYPE_I64);
    tcg_movi(t, (uintptr_t)&s_temps[idx], 0, op_in, NULL, tcg_ctx);
    tcg_store_n(t, t_zero, 0, 1, 1, sizeof(void*), op_in, NULL, tcg_ctx);

    CHECK_TEMPS_COUNT(tcg_ctx);
}

// When adding instrumentation with branches and when accessing
// the operands contents, TCG may move temp loads (i.e., loading
// content of the temp operand from memory) within the branching
// code (which is not always executed), possibly leading to SIGSEGV.
// To avoid this issue, we insert fake uses for each temp operand
// before any branching code, to make temp loads branchless.
static inline void preserve_op_load(TCGTemp* t, TCGOp* op_in,
                                    TCGContext* tcg_ctx)
{
    SAVE_TEMPS_COUNT(tcg_ctx);
    TCGTemp* t_dummy = new_non_conflicting_temp(TCG_TYPE_I64);
    MARK_TEMP_AS_ALLOCATED(t);
    tcg_mov(t_dummy, t, 0, 0, op_in, NULL, tcg_ctx);
    MARK_TEMP_AS_NOT_ALLOCATED(t);
    // this is needed since out temp cannot be marked as dead in tcg_mov
    tcg_temp_free_internal(t_dummy);
    CHECK_TEMPS_COUNT(tcg_ctx);
}

static inline void qemu_binop_helper(uintptr_t opkind, uintptr_t packed_idx,
                                     uintptr_t a, uintptr_t b)
{
    if (!symbolic_collection_active()) return;
    uintptr_t out_idx = UNPACK_0(packed_idx);
    uintptr_t a_idx   = UNPACK_1(packed_idx);
    uintptr_t b_idx   = UNPACK_2(packed_idx);
    uintptr_t size    = UNPACK_3(packed_idx);
#if 0
    if (GET_QUERY_IDX(next_query) >= 116753 && GET_QUERY_IDX(next_query) <= 116773) {
        printf("[0x%lx] bin_op: %lu %s %lu\n", current_tb_pc, a, opkind_to_str(opkind), b);
    }
#endif
    Expr* expr_a = s_temps[a_idx];
    Expr* expr_b = s_temps[b_idx];
    if ((expr_a == NULL && expr_b == NULL)) {
        s_temps[out_idx] = NULL;
        return; // early exit
    }
#if VISIT_LINEARIZATION
    if (prev_loc) {
        if (!tb_is_symbolic) {
            visit_map[prev_loc] += 1;
        }
        if (visit_map[prev_loc] > VISIT_LINEARIZATION_TR) {
            // printf("Concretizing...\n");
            s_temps[out_idx] = NULL;
            return; // early exit
        }
    }
#endif

#if 0
    printf("Binary operation:  %lu = %lu %s %lu\n", t_out_idx, t_op_a_idx,
           opkind_to_str(opkind), t_op_b_idx);
    print_temp(t_op_a_idx);
    print_temp(t_op_b_idx);
#endif

    Expr* binop_expr   = new_expr();
    if (binop_expr == NULL) return;
    binop_expr->opkind = (OPKIND)opkind;

    if (expr_a)
        binop_expr->op1 = expr_a;
    else {
        binop_expr->op1          = (Expr*)(uintptr_t)a;
        binop_expr->op1_is_const = 1;
    }

    if (expr_b)
        binop_expr->op2 = expr_b;
    else {
        binop_expr->op2          = (Expr*)(uintptr_t)b;
        binop_expr->op2_is_const = 1;
    }

    if (size != 0 && size < sizeof(uintptr_t)) {
        binop_expr->op3          = (Expr*)(uintptr_t)size;
        binop_expr->op3_is_const = 1;
    }

    s_temps[out_idx] = binop_expr;

#if DEBUG_EXPR_CONSISTENCY
    if (expr_a) {
        add_consistency_check(expr_a, a, size, opkind);
    }
    if (expr_b) {
        add_consistency_check(expr_b, b, size, opkind);
    }
#endif
}

// Binary operation: t_out = t_a opkind t_b
static inline void qemu_binop(OPKIND opkind, TCGTemp* t_op_out, TCGTemp* t_op_a,
                              TCGTemp* t_op_b, size_t size, TCGOp* op_in,
                              TCGContext* tcg_ctx)
{
    SAVE_TEMPS_COUNT(tcg_ctx);

    TCGOp __attribute__((unused)) * op;

    size_t out = temp_idx(t_op_out);
    size_t a   = temp_idx(t_op_a);
    size_t b   = temp_idx(t_op_b);

    assert(out < TCG_MAX_TEMPS);
    assert(a < TCG_MAX_TEMPS);
    assert(b < TCG_MAX_TEMPS);

    TCGTemp* t_op_a_copy = new_non_conflicting_temp(TCG_TYPE_I64);
    MARK_TEMP_AS_ALLOCATED(t_op_a);
    tcg_mov(t_op_a_copy, t_op_a, 0, 0, op_in, NULL, tcg_ctx);
    MARK_TEMP_AS_NOT_ALLOCATED(t_op_a);

    TCGTemp* t_op_b_copy = new_non_conflicting_temp(TCG_TYPE_I64);
    MARK_TEMP_AS_ALLOCATED(t_op_b);
    tcg_mov(t_op_b_copy, t_op_b, 0, 0, op_in, NULL, tcg_ctx);
    MARK_TEMP_AS_NOT_ALLOCATED(t_op_b);

    // tcg_print_const_str("Binary op:\n", op_in, NULL, tcg_ctx);

    // check if both t_a and t_b are concrete
    // if this is the case, then mark dest as concrete

    TCGTemp* t_a = new_non_conflicting_temp(TCG_TYPE_PTR);
    tcg_movi(t_a, (uintptr_t)&s_temps[a], 0, op_in, NULL, tcg_ctx);
    tcg_load_n(t_a, t_a, 0, 0, 0, sizeof(uintptr_t), op_in, NULL, tcg_ctx);
#if 0
    tcg_print_const_str("Checking binary op", op_in, &op, tcg_ctx);

    add_void_call_1(print_expr, t_a, op_in, &op, tcg_ctx);
    mark_insn_as_instrumentation(op);
#endif
    TCGTemp* t_b = new_non_conflicting_temp(TCG_TYPE_PTR);
    tcg_movi(t_b, (uintptr_t)&s_temps[b], 0, op_in, NULL, tcg_ctx);
    tcg_load_n(t_b, t_b, 0, 0, 0, sizeof(uintptr_t), op_in, NULL, tcg_ctx);
#if 0
    add_void_call_1(print_expr, t_b, op_in, &op, tcg_ctx);
    mark_insn_as_instrumentation(op);

    tcg_print_const_str("Checking binary op: DONE", op_in, &op, tcg_ctx);
#endif
    TCGTemp* t_a_or_b = new_non_conflicting_temp(TCG_TYPE_PTR);
    tcg_binop(t_a_or_b, t_a, t_b, 0, 0, 0, OR, op_in, NULL, tcg_ctx);

    TCGTemp* t_zero = new_non_conflicting_temp(TCG_TYPE_I64);
    tcg_movi(t_zero, 0, 0, op_in, NULL, tcg_ctx); // ToDo: make this smarter

    // allocate expr for t_out
    TCGTemp* t_out = new_non_conflicting_temp(TCG_TYPE_I64);

    tcg_binop(t_out, t_zero, t_zero, 0, 0, 0, XOR, op_in, NULL,
              tcg_ctx); // force TCG to allocate the temp into a reg

    TCGLabel* label_both_concrete = gen_new_label();
    tcg_brcond(label_both_concrete, t_a_or_b, t_zero, TCG_COND_EQ, 1, 0, op_in,
               NULL, tcg_ctx);

    allocate_new_expr_conditional(t_out, op_in, tcg_ctx, label_both_concrete);

    TCGTemp* t_opkind = new_non_conflicting_temp(TCG_TYPE_I64);
    tcg_movi(t_opkind, opkind, 0, op_in, &op, tcg_ctx);
    set_conditional_instrumentation_label(op, label_both_concrete->id);
    tcg_store_n(t_out, t_opkind, offsetof(Expr, opkind), 0, 1, sizeof(uint8_t),
                op_in, &op, tcg_ctx);
    set_conditional_instrumentation_label(op, label_both_concrete->id);

    TCGTemp* t_one = new_non_conflicting_temp(TCG_TYPE_I64);
    tcg_movi(t_one, 1, 0, op_in, &op, tcg_ctx);
    set_conditional_instrumentation_label(op, label_both_concrete->id);

    if (size != 0 && size < sizeof(uintptr_t)) {

        TCGTemp* t_size = new_non_conflicting_temp(TCG_TYPE_I64);
        tcg_movi(t_size, size, 0, op_in, &op, tcg_ctx);
        set_conditional_instrumentation_label(op, label_both_concrete->id);

        tcg_store_n(t_out, t_size, offsetof(Expr, op3), 0, 1, sizeof(uintptr_t),
                    op_in, &op, tcg_ctx);
        set_conditional_instrumentation_label(op, label_both_concrete->id);

        tcg_store_n(t_out, t_one, offsetof(Expr, op3_is_const), 0, 0,
                    sizeof(uint8_t), op_in, &op, tcg_ctx);
        set_conditional_instrumentation_label(op, label_both_concrete->id);
    }

    // if t_a is concrete, then store its concrete value into t_out expr

    TCGLabel* label_ta_not_concrete = gen_new_label();
    tcg_brcond(label_ta_not_concrete, t_a, t_zero, TCG_COND_NE, 0, 0, op_in,
               NULL, tcg_ctx);

    tcg_mov(t_a, t_op_a_copy, 0, 1, op_in, &op, tcg_ctx);
    set_conditional_instrumentation_label(op, label_ta_not_concrete->id);

    tcg_store_n(t_out, t_one, offsetof(Expr, op1_is_const), 0, 0,
                sizeof(uint8_t), op_in, &op, tcg_ctx);
    set_conditional_instrumentation_label(op, label_ta_not_concrete->id);

    tcg_set_label(label_ta_not_concrete, op_in, NULL, tcg_ctx);

    tcg_store_n(t_out, t_a, offsetof(Expr, op1), 0, 1, sizeof(uintptr_t), op_in,
                &op, tcg_ctx);
    set_conditional_instrumentation_label(op, label_both_concrete->id);

    // if t_b is concrete, then store its concrete value into t_out expr

    TCGLabel* label_tb_not_concrete = gen_new_label();
    tcg_brcond(label_tb_not_concrete, t_b, t_zero, TCG_COND_NE, 0, 1, op_in,
               NULL, tcg_ctx);

    tcg_mov(t_b, t_op_b_copy, 0, 1, op_in, &op, tcg_ctx);
    set_conditional_instrumentation_label(op, label_tb_not_concrete->id);

    tcg_store_n(t_out, t_one, offsetof(Expr, op2_is_const), 0, 1,
                sizeof(uint8_t), op_in, &op, tcg_ctx);
    set_conditional_instrumentation_label(op, label_tb_not_concrete->id);

    tcg_set_label(label_tb_not_concrete, op_in, NULL, tcg_ctx);

    tcg_store_n(t_out, t_b, offsetof(Expr, op2), 0, 1, sizeof(uintptr_t), op_in,
                &op, tcg_ctx);
    set_conditional_instrumentation_label(op, label_both_concrete->id);

#if 0
    tcg_print_const_str("Binary op:", op_in, &op, tcg_ctx);
    mark_insn_as_instrumentation(op);
    //add_void_call_1(print_expr, t_out, op_in, &op, tcg_ctx);
    //mark_insn_as_instrumentation(op);
    //tcg_print_const_str("Binary op: DONE", op_in, &op, tcg_ctx);
    //mark_insn_as_instrumentation(op);
#endif

    // add_void_call_1(print_expr, t_out, op_in, &op, tcg_ctx);
    // mark_insn_as_instrumentation(op);

    tcg_set_label(label_both_concrete, op_in, NULL, tcg_ctx);

    // assign expr to t_out
    TCGTemp* t_out_expr = new_non_conflicting_temp(TCG_TYPE_PTR);
    tcg_movi(t_out_expr, (uintptr_t)&s_temps[out], 0, op_in, NULL, tcg_ctx);
    tcg_store_n(t_out_expr, t_out, 0, 1, 1, sizeof(uintptr_t), op_in, NULL,
                tcg_ctx);
#if 0
    tcg_temp_free_internal(t_zero);
    tcg_temp_free_internal(t_a);
    tcg_temp_free_internal(t_b);
    tcg_temp_free_internal(t_op_a_copy);
    tcg_temp_free_internal(t_op_b_copy);
#endif
    CHECK_TEMPS_COUNT(tcg_ctx);
}

static inline void qemu_unop_helper(uintptr_t opkind, uintptr_t t_out_idx,
                                    uintptr_t t_op_a_idx, uintptr_t t_op_a,
                                    uintptr_t size)
{
    if (!symbolic_collection_active()) return;
    Expr* expr_a = s_temps[t_op_a_idx];
    if (expr_a == NULL) {
        s_temps[t_out_idx] = NULL;
        return; // early exit
    }

    Expr* unop_expr   = new_expr();
    if (unop_expr == NULL) return;
    unop_expr->opkind = (OPKIND)opkind;
    unop_expr->op1    = expr_a;
    SET_EXPR_CONST_OP(unop_expr->op2, unop_expr->op2_is_const, size);
    s_temps[t_out_idx] = unop_expr;

#if DEBUG_EXPR_CONSISTENCY
    add_consistency_check(expr_a, t_op_a, size, opkind);
#endif
}

static inline void qemu_unop(OPKIND opkind, TCGTemp* t_op_out, TCGTemp* t_op_a,
                             TCGTemp* t_size, TCGOp* op_in, TCGContext* tcg_ctx)
{
    SAVE_TEMPS_COUNT(tcg_ctx);

    TCGOp* op;

    size_t out = temp_idx(t_op_out);
    size_t a   = temp_idx(t_op_a);

    // check whether t_op_a is concrete

    TCGTemp* t_a = new_non_conflicting_temp(TCG_TYPE_PTR);
    tcg_movi(t_a, (uintptr_t)&s_temps[a], 0, op_in, NULL, tcg_ctx);
    tcg_load_n(t_a, t_a, 0, 0, 0, sizeof(uintptr_t), op_in, NULL, tcg_ctx);

    TCGTemp* t_zero = new_non_conflicting_temp(TCG_TYPE_I64);
    tcg_movi(t_zero, 0, 0, op_in, NULL, tcg_ctx); // ToDo: make this smarter

    TCGTemp* t_out = new_non_conflicting_temp(TCG_TYPE_I64);

    tcg_binop(t_out, t_zero, t_zero, 0, 0, 0, XOR, op_in, NULL,
              tcg_ctx); // force TCG to allocate the temp into a reg

    TCGLabel* label_a_concrete = gen_new_label();
    tcg_brcond(label_a_concrete, t_a, t_zero, TCG_COND_EQ, 0, 1, op_in, NULL,
               tcg_ctx);

    allocate_new_expr_conditional(t_out, op_in, tcg_ctx, label_a_concrete);

    TCGTemp* t_opkind = new_non_conflicting_temp(TCG_TYPE_I64);
    tcg_movi(t_opkind, opkind, 0, op_in, &op, tcg_ctx);
    set_conditional_instrumentation_label(op, label_a_concrete->id);
    tcg_store_n(t_out, t_opkind, offsetof(Expr, opkind), 0, 1, sizeof(uint8_t),
                op_in, &op, tcg_ctx);
    set_conditional_instrumentation_label(op, label_a_concrete->id);

    tcg_store_n(t_out, t_a, offsetof(Expr, op1), 0, 1, sizeof(uintptr_t), op_in,
                &op, tcg_ctx);
    set_conditional_instrumentation_label(op, label_a_concrete->id);

    tcg_store_n(t_out, t_size, offsetof(Expr, op2), 0, 0, sizeof(uintptr_t),
                op_in, &op, tcg_ctx);
    set_conditional_instrumentation_label(op, label_a_concrete->id);

    tcg_set_label(label_a_concrete, op_in, NULL, tcg_ctx);

    // assign expr to t_out
    TCGTemp* t_out_expr = new_non_conflicting_temp(TCG_TYPE_PTR);
    tcg_movi(t_out_expr, (uintptr_t)&s_temps[out], 0, op_in, NULL, tcg_ctx);
    tcg_store_n(t_out_expr, t_out, 0, 1, 1, sizeof(uintptr_t), op_in, NULL,
                tcg_ctx);

    CHECK_TEMPS_COUNT(tcg_ctx);
}

static inline void qemu_pc_write_helper(uintptr_t value)
{
    printf("Jumping to %lx\n", value);
}

static inline void qemu_pc_write(TCGTemp* t_op_a, TCGOp* op_in,
                                 TCGContext* tcg_ctx)
{
    SAVE_TEMPS_COUNT(tcg_ctx);

    size_t a = temp_idx(t_op_a);

    // This is an hack to avoid SIGSEGV :/
    TCGTemp* t_op_a_copy = new_non_conflicting_temp(TCG_TYPE_PTR);
    MARK_TEMP_AS_ALLOCATED(t_op_a);
    tcg_mov(t_op_a_copy, t_op_a, 0, 0, op_in, NULL, tcg_ctx);
    MARK_TEMP_AS_NOT_ALLOCATED(t_op_a);

    TCGTemp* t_a = new_non_conflicting_temp(TCG_TYPE_PTR);
    tcg_movi(t_a, (uintptr_t)&s_temps[a], 0, op_in, NULL, tcg_ctx);
    tcg_load_n(t_a, t_a, 0, 0, 0, sizeof(uintptr_t), op_in, NULL, tcg_ctx);

    TCGTemp* t_zero = new_non_conflicting_temp(TCG_TYPE_I64);
    tcg_movi(t_zero, 0, 0, op_in, NULL, tcg_ctx); // ToDo: make this smarter

    TCGLabel* label_a_concrete = gen_new_label();
    tcg_brcond(label_a_concrete, t_a, t_zero, TCG_COND_EQ, 0, 1, op_in, NULL,
               tcg_ctx);

    TCGTemp* t_out = new_non_conflicting_temp(TCG_TYPE_I64);

    allocate_new_expr(t_out, op_in, tcg_ctx, label_a_concrete);

    TCGTemp* t_opkind = new_non_conflicting_temp(TCG_TYPE_I64);
    tcg_movi(t_opkind, SYMBOLIC_PC, 0, op_in, NULL, tcg_ctx);
    tcg_store_n(t_out, t_opkind, offsetof(Expr, opkind), 0, 1, sizeof(uint8_t),
                op_in, NULL, tcg_ctx);

    tcg_store_n(t_out, t_op_a_copy, offsetof(Expr, op2), 0, 1,
                sizeof(uintptr_t), op_in, NULL, tcg_ctx);

    tcg_store_n(t_out, t_a, offsetof(Expr, op1), 0, 1, sizeof(uintptr_t), op_in,
                NULL, tcg_ctx);

    TCGTemp* t_query_addr = new_non_conflicting_temp(TCG_TYPE_I64);
    tcg_movi(t_query_addr, (uintptr_t)&next_query, 0, op_in, NULL, tcg_ctx);

    TCGTemp* t_query = new_non_conflicting_temp(TCG_TYPE_I64);
    tcg_load_n(t_query_addr, t_query, 0, 0, 0, sizeof(uintptr_t), op_in, NULL,
               tcg_ctx);

    tcg_store_n(t_query, t_out, offsetof(Query, query), 0, 1, sizeof(uintptr_t),
                op_in, NULL, tcg_ctx);

    TCGTemp* t_query_size = new_non_conflicting_temp(TCG_TYPE_I64);
    tcg_movi(t_query_size, sizeof(Query), 0, op_in, NULL, tcg_ctx);
    tcg_binop(t_query, t_query, t_query_size, 0, 0, 1, ADD, op_in, NULL,
              tcg_ctx);

    tcg_store_n(t_query_addr, t_query, 0, 1, 1, sizeof(uintptr_t), op_in, NULL,
                tcg_ctx);

#if 0
    TCGOp* op;
    tcg_print_const_str("\nSymbolic PC\n", op_in, &op, tcg_ctx);
    mark_insn_as_instrumentation(op);
#endif
    tcg_set_label(label_a_concrete, op_in, NULL, tcg_ctx);

    CHECK_TEMPS_COUNT(tcg_ctx);
}

static inline void allocate_l2_page(uintptr_t l1_entry_idx)
{
    assert(l1_entry_idx < 1 << L1_PAGE_BITS);

    debug_printf("Allocating l2 page at idx %lu\n", l1_entry_idx);
    s_memory.table.entries[l1_entry_idx] =
        g_malloc0(sizeof(l2_page_t)); // FixMe: get mmap lock
    debug_printf("Done: l1_entry_idx_addr=%p l2_page_addr=%p\n",
                 &s_memory.table.entries[l1_entry_idx],
                 s_memory.table.entries[l1_entry_idx]);
}

static inline void allocate_l3_page(void** l2_page_idx_addr)
{
    debug_printf("Allocating l3 page at l2_page_idx_addr=%p\n",
                 l2_page_idx_addr);
    *l2_page_idx_addr = g_malloc0(sizeof(l3_page_t)); // FixMe: get mmap lock
    debug_printf("Done: l3_page_addr=%p\n", *l2_page_idx_addr);
}

static inline void print_value(uintptr_t value)
{
    debug_printf("V: %lx\n", value);
}

static inline void print_t_l1_entry_idx_addr(void* l1_entry_addr)
{
    debug_printf("L2 Entry addr: %p\n", l1_entry_addr);
}

static inline void print_t_l3_entry_idx_addr(void* l3_entry_addr)
{
    debug_printf("L3 Entry addr: %p\n", l3_entry_addr);
}

static inline void failure_cross_page_access(void)
{
    printf("A memory access is crossing a L3 page: not yet supported.\n");
    tcg_abort();
}

#define EARLY_EXIT_CONST ((TCGTemp*)1)

static inline void get_expr_addr_for_addr(TCGTemp*  t_addr,
                                          TCGTemp** t_expr_addr,
                                          uintptr_t offset, size_t size,
                                          TCGTemp* early_exit, TCGOp* op_in,
                                          TCGContext* tcg_ctx)
{
    SAVE_TEMPS_COUNT(tcg_ctx);

    TCGOp* op;

    TCGTemp* t_addr_with_offset = new_non_conflicting_temp(TCG_TYPE_PTR);
    tcg_movi(t_addr_with_offset, offset, 0, op_in, NULL, tcg_ctx);

    MARK_TEMP_AS_ALLOCATED(t_addr);
    tcg_binop(t_addr_with_offset, t_addr, t_addr_with_offset, 0, 0, 0, ADD,
              op_in, NULL, tcg_ctx);
    MARK_TEMP_AS_NOT_ALLOCATED(t_addr);

    TCGTemp* t_l3_page_idx_addr = new_non_conflicting_temp(TCG_TYPE_PTR);
    if (early_exit) {
        TCGTemp* t_null = new_non_conflicting_temp(TCG_TYPE_PTR);
        tcg_movi(t_null, (uintptr_t)0, 0, op_in, NULL, tcg_ctx);
        tcg_binop(t_l3_page_idx_addr, t_null, t_null, 0, 1, 0, XOR, op_in, &op,
                  tcg_ctx); // force TCG to allocate the temp into a reg
        // add_void_call_1(print_value, t_l3_page_idx_addr, op_in, NULL,
        // tcg_ctx);
    }
    *t_expr_addr = t_l3_page_idx_addr;

    // compute index for L1 page

    TCGTemp* t_l1_page_idx = new_non_conflicting_temp(TCG_TYPE_PTR);
    tcg_mov(t_l1_page_idx, t_addr_with_offset, 0, 0, op_in, NULL, tcg_ctx);

    TCGTemp* t_l1_shr_bit = new_non_conflicting_temp(TCG_TYPE_PTR);
    tcg_movi(t_l1_shr_bit, L1_PAGE_BITS + L2_PAGE_BITS, 0, op_in, NULL,
             tcg_ctx);

    TCGTemp* t_zero = new_non_conflicting_temp(TCG_TYPE_PTR);
    tcg_movi(t_zero, 0, 0, op_in, NULL, tcg_ctx);

    tcg_binop(t_l1_page_idx, t_l1_page_idx, t_l1_shr_bit, 0, 0, 1, SHR, op_in,
              NULL, tcg_ctx);

    // check whether L2 page is allocated for that index

    TCGTemp* t_l1_page = new_non_conflicting_temp(TCG_TYPE_PTR);
    tcg_movi(t_l1_page, (uintptr_t)&s_memory, 0, op_in, NULL, tcg_ctx);

    TCGTemp* t_l1_page_idx_addr = new_non_conflicting_temp(TCG_TYPE_PTR);
    assert(sizeof(void*) == 8); // 2^3 = 8
    tcg_movi(t_l1_page_idx_addr, (uintptr_t)3, 0, op_in, NULL, tcg_ctx);

    tcg_binop(t_l1_page_idx_addr, t_l1_page_idx, t_l1_page_idx_addr, 0, 0, 0,
              SHL, op_in, NULL, tcg_ctx);

    tcg_binop(t_l1_page_idx_addr, t_l1_page_idx_addr, t_l1_page, 0, 0, 1, ADD,
              op_in, NULL, tcg_ctx);
    tcg_temp_free_internal(t_l1_page);

    TCGTemp* t_l2_page = new_non_conflicting_temp(TCG_TYPE_PTR);
    tcg_load_n(t_l1_page_idx_addr, t_l2_page, 0, 0, 0, sizeof(uintptr_t), op_in,
               NULL, tcg_ctx);

    TCGLabel* label_l2_page_is_allocated = gen_new_label();
    tcg_brcond(label_l2_page_is_allocated, t_l2_page, t_zero, TCG_COND_NE, 0, 0,
               op_in, NULL, tcg_ctx);

    // early_exit?
    TCGLabel* label_early_exit = NULL;
    if (early_exit) {
        label_early_exit = gen_new_label();
        if (early_exit == EARLY_EXIT_CONST)
            tcg_br(label_early_exit, op_in, NULL, tcg_ctx);
        else
            tcg_brcond(label_early_exit, early_exit, t_zero, TCG_COND_EQ, 0, 0,
                       op_in, NULL, tcg_ctx);
    }

    // if not, allocate L2 page
    add_void_call_1(allocate_l2_page, t_l1_page_idx, op_in, &op, tcg_ctx);
    // mark since it will preserve regs, marking temps as TS_VAL_MEM
    // however this is done only when the helper is executed
    // and its execution depends on the branch condiion!
    mark_insn_as_instrumentation(op);
    tcg_temp_free_internal(t_l1_page_idx);

    tcg_load_n(t_l1_page_idx_addr, t_l2_page, 0, 1, 0, sizeof(uintptr_t), op_in,
               &op, tcg_ctx);
    mark_insn_as_instrumentation(op);

    tcg_set_label(label_l2_page_is_allocated, op_in, NULL, tcg_ctx);

    // add_void_call_1(print_t_l1_entry_idx_addr, t_l1_entry, op_in, NULL,
    // tcg_ctx);

    // compute index for L2 page
    TCGTemp* t_l2_page_idx = new_non_conflicting_temp(TCG_TYPE_PTR);
    tcg_mov(t_l2_page_idx, t_addr_with_offset, 0, 0, op_in, NULL, tcg_ctx);

    // FixMe: mask higher bits

    TCGTemp* t_l2_shr_bit = new_non_conflicting_temp(TCG_TYPE_PTR);
    tcg_movi(t_l2_shr_bit, L2_PAGE_BITS, 0, op_in, NULL, tcg_ctx);

    tcg_binop(t_l2_page_idx, t_l2_page_idx, t_l2_shr_bit, 0, 0, 1, SHR, op_in,
              NULL, tcg_ctx);

    TCGTemp* t_l2_and_bit = new_non_conflicting_temp(TCG_TYPE_PTR);
    tcg_movi(t_l2_and_bit, 0xFFFF, 0, op_in, NULL, tcg_ctx);

    tcg_binop(t_l2_page_idx, t_l2_page_idx, t_l2_and_bit, 0, 0, 1, AND, op_in,
              NULL, tcg_ctx);

    // check whether L2 page is allocated for that index

    TCGTemp* t_l2_page_idx_addr = new_non_conflicting_temp(TCG_TYPE_PTR);
    assert(sizeof(void*) == 8); // 2^3 = 8
    tcg_movi(t_l2_page_idx_addr, (uintptr_t)3, 0, op_in, NULL, tcg_ctx);

    tcg_binop(t_l2_page_idx_addr, t_l2_page_idx, t_l2_page_idx_addr, 0, 1, 0,
              SHL, op_in, NULL, tcg_ctx);

    tcg_binop(t_l2_page_idx_addr, t_l2_page_idx_addr, t_l2_page, 0, 0, 1, ADD,
              op_in, NULL, tcg_ctx);

    TCGTemp* t_l3_page = new_non_conflicting_temp(TCG_TYPE_PTR);
    tcg_load_n(t_l2_page_idx_addr, t_l3_page, 0, 0, 0, sizeof(uintptr_t), op_in,
               NULL, tcg_ctx);

    TCGLabel* label_l3_page_is_allocated = gen_new_label();
    tcg_brcond(label_l3_page_is_allocated, t_l3_page, t_zero, TCG_COND_NE, 0, 0,
               op_in, NULL, tcg_ctx);

    // early_exit?
    if (early_exit) {
        if (early_exit == EARLY_EXIT_CONST)
            tcg_br(label_early_exit, op_in, NULL, tcg_ctx);
        else
            tcg_brcond(label_early_exit, early_exit, t_zero, TCG_COND_EQ, 0, 0,
                       op_in, NULL, tcg_ctx);
    }
    tcg_temp_free_internal(t_zero);

    add_void_call_1(allocate_l3_page, t_l2_page_idx_addr, op_in, &op, tcg_ctx);
    mark_insn_as_instrumentation(op);

    tcg_load_n(t_l2_page_idx_addr, t_l3_page, 0, 1, 0, sizeof(uintptr_t), op_in,
               &op, tcg_ctx);
    mark_insn_as_instrumentation(op);

    tcg_set_label(label_l3_page_is_allocated, op_in, NULL, tcg_ctx);

    // compute index for L3 page

    TCGTemp* t_l3_page_idx = new_non_conflicting_temp(TCG_TYPE_PTR);
    tcg_mov(t_l3_page_idx, t_addr_with_offset, 0, 1, op_in, NULL, tcg_ctx);

    TCGTemp* t_l3_and_bit = new_non_conflicting_temp(TCG_TYPE_PTR);
    tcg_movi(t_l3_and_bit, 0xFFFF, 0, op_in, NULL, tcg_ctx);

    tcg_binop(t_l3_page_idx, t_l3_page_idx, t_l3_and_bit, 0, 0, 1, AND, op_in,
              NULL, tcg_ctx);

    // compute the address of the Expr in the page

    assert(sizeof(void*) == 8); // 2^3 = 8
    TCGTemp* t_three = new_non_conflicting_temp(TCG_TYPE_PTR);
    tcg_movi(t_three, (uintptr_t)3, 0, op_in, &op, tcg_ctx);
    tcg_binop(t_l3_page_idx_addr, t_l3_page_idx, t_three, 0, 0, 1, SHL, op_in,
              &op, tcg_ctx);
    mark_insn_as_instrumentation(op);

    // tcg_movi(t_l3_page_idx_addr, (uintptr_t)3, 0, op_in, &op, tcg_ctx);
    // mark_insn_as_instrumentation(op);
    // tcg_binop(t_l3_page_idx_addr, t_l3_page_idx, t_l3_page_idx_addr, 0, 0, 0,
    // SHL, op_in, NULL, tcg_ctx);

    tcg_binop(t_l3_page_idx_addr, t_l3_page_idx_addr, t_l3_page, 0, 0, 1, ADD,
              op_in, &op, tcg_ctx);
    mark_insn_as_instrumentation(op);

    // check that t_l3_page_idx_addr + size is still within the L3 page,
    // otherwise fail FixMe: handle cross page store/loading

    TCGTemp* t_size = new_non_conflicting_temp(TCG_TYPE_PTR);
    tcg_movi(t_size, size, 0, op_in, NULL, tcg_ctx);
    tcg_binop(t_l3_page_idx, t_l3_page_idx, t_size, 0, 0, 1, ADD, op_in, NULL,
              tcg_ctx);
    TCGTemp* t_max_l3_page_idx = new_non_conflicting_temp(TCG_TYPE_PTR);
    tcg_movi(t_max_l3_page_idx, 1 << L3_PAGE_BITS, 0, op_in, NULL, tcg_ctx);
    TCGLabel* label_no_cross_page_access = gen_new_label();
    tcg_brcond(label_no_cross_page_access, t_l3_page_idx, t_max_l3_page_idx,
               TCG_COND_LT, 1, 1, op_in, NULL, tcg_ctx);
    add_void_call_0(failure_cross_page_access, op_in, &op, tcg_ctx);
    mark_insn_as_instrumentation(op);
    tcg_set_label(label_no_cross_page_access, op_in, NULL, tcg_ctx);

    if (early_exit) {
        tcg_set_label(label_early_exit, op_in, NULL, tcg_ctx);
        // add_void_call_1(print_value, t_l3_page_idx_addr, op_in, NULL,
        // tcg_ctx);
    }

    CHECK_TEMPS_COUNT_WITH_DELTA(
        tcg_ctx,
        -1); // t_expr_addr is allocated here, but freed by the caller!
}

static inline size_t get_mem_op_size(TCGMemOp mem_op)
{
    switch (mem_op & MO_SIZE) {
        case MO_8:
            return 1;
        case MO_16:
            return 2;
        case MO_32:
            return 4;
        case MO_64:
            return 8;
        default:
            tcg_abort();
    }
}

static inline size_t get_mem_op_signextend(TCGMemOp mem_op)
{
    return mem_op & MO_SIGN;
}

#define IS_LIKELY_CONST_BASE(c) (c > 0x10000 && c < (0xFFFFFFFFFFFF - 0x10000))

typedef struct {
    Expr*     expr;
    uintptr_t base;
} ConstBaseCache_t;

static unsigned crc32_table[256] = {
    0u,          1996959894u, 3993919788u, 2567524794u, 124634137u,
    1886057615u, 3915621685u, 2657392035u, 249268274u,  2044508324u,
    3772115230u, 2547177864u, 162941995u,  2125561021u, 3887607047u,
    2428444049u, 498536548u,  1789927666u, 4089016648u, 2227061214u,
    450548861u,  1843258603u, 4107580753u, 2211677639u, 325883990u,
    1684777152u, 4251122042u, 2321926636u, 335633487u,  1661365465u,
    4195302755u, 2366115317u, 997073096u,  1281953886u, 3579855332u,
    2724688242u, 1006888145u, 1258607687u, 3524101629u, 2768942443u,
    901097722u,  1119000684u, 3686517206u, 2898065728u, 853044451u,
    1172266101u, 3705015759u, 2882616665u, 651767980u,  1373503546u,
    3369554304u, 3218104598u, 565507253u,  1454621731u, 3485111705u,
    3099436303u, 671266974u,  1594198024u, 3322730930u, 2970347812u,
    795835527u,  1483230225u, 3244367275u, 3060149565u, 1994146192u,
    31158534u,   2563907772u, 4023717930u, 1907459465u, 112637215u,
    2680153253u, 3904427059u, 2013776290u, 251722036u,  2517215374u,
    3775830040u, 2137656763u, 141376813u,  2439277719u, 3865271297u,
    1802195444u, 476864866u,  2238001368u, 4066508878u, 1812370925u,
    453092731u,  2181625025u, 4111451223u, 1706088902u, 314042704u,
    2344532202u, 4240017532u, 1658658271u, 366619977u,  2362670323u,
    4224994405u, 1303535960u, 984961486u,  2747007092u, 3569037538u,
    1256170817u, 1037604311u, 2765210733u, 3554079995u, 1131014506u,
    879679996u,  2909243462u, 3663771856u, 1141124467u, 855842277u,
    2852801631u, 3708648649u, 1342533948u, 654459306u,  3188396048u,
    3373015174u, 1466479909u, 544179635u,  3110523913u, 3462522015u,
    1591671054u, 702138776u,  2966460450u, 3352799412u, 1504918807u,
    783551873u,  3082640443u, 3233442989u, 3988292384u, 2596254646u,
    62317068u,   1957810842u, 3939845945u, 2647816111u, 81470997u,
    1943803523u, 3814918930u, 2489596804u, 225274430u,  2053790376u,
    3826175755u, 2466906013u, 167816743u,  2097651377u, 4027552580u,
    2265490386u, 503444072u,  1762050814u, 4150417245u, 2154129355u,
    426522225u,  1852507879u, 4275313526u, 2312317920u, 282753626u,
    1742555852u, 4189708143u, 2394877945u, 397917763u,  1622183637u,
    3604390888u, 2714866558u, 953729732u,  1340076626u, 3518719985u,
    2797360999u, 1068828381u, 1219638859u, 3624741850u, 2936675148u,
    906185462u,  1090812512u, 3747672003u, 2825379669u, 829329135u,
    1181335161u, 3412177804u, 3160834842u, 628085408u,  1382605366u,
    3423369109u, 3138078467u, 570562233u,  1426400815u, 3317316542u,
    2998733608u, 733239954u,  1555261956u, 3268935591u, 3050360625u,
    752459403u,  1541320221u, 2607071920u, 3965973030u, 1969922972u,
    40735498u,   2617837225u, 3943577151u, 1913087877u, 83908371u,
    2512341634u, 3803740692u, 2075208622u, 213261112u,  2463272603u,
    3855990285u, 2094854071u, 198958881u,  2262029012u, 4057260610u,
    1759359992u, 534414190u,  2176718541u, 4139329115u, 1873836001u,
    414664567u,  2282248934u, 4279200368u, 1711684554u, 285281116u,
    2405801727u, 4167216745u, 1634467795u, 376229701u,  2685067896u,
    3608007406u, 1308918612u, 956543938u,  2808555105u, 3495958263u,
    1231636301u, 1047427035u, 2932959818u, 3654703836u, 1088359270u,
    936918000u,  2847714899u, 3736837829u, 1202900863u, 817233897u,
    3183342108u, 3401237130u, 1404277552u, 615818150u,  3134207493u,
    3453421203u, 1423857449u, 601450431u,  3009837614u, 3294710456u,
    1567103746u, 711928724u,  3020668471u, 3272380065u, 1510334235u,
    755167117u};

#define CONST_BASE_CACHE_SIZE 512
static ConstBaseCache_t const_base_cache[CONST_BASE_CACHE_SIZE];

static inline uintptr_t find_const_base(Expr* e, int depth)
{
#if 0
    printf("Find const base %d %p\n", depth, e);
    print_expr(e);
    if (depth > 10) {
        tcg_abort();
    }
#endif
#if 0
    gpointer key, value;
    if (g_hash_table_lookup_extended(const_base_ht, (gconstpointer) e, &key, &value) == TRUE){
        return (uintptr_t) value;
    }
#endif
    uint8_t hash =
        (crc32_table[((uint8_t)(CONST(e) >> 2))] % CONST_BASE_CACHE_SIZE);
    if (const_base_cache[hash].expr == e) {
        return const_base_cache[hash].base;
    }

    uintptr_t base = 0;
    if (e->opkind == ADD || e->opkind == SUB) {
        if (e->op1_is_const) {
            if (IS_LIKELY_CONST_BASE(CONST(e->op1))) {
                return CONST(e->op1);
            } else {
                base = find_const_base(e->op2, depth + 1);
            }
        } else if (e->op2_is_const) {
            if (IS_LIKELY_CONST_BASE(CONST(e->op2))) {
                return CONST(e->op2);
            } else {
                base = find_const_base(e->op1, depth + 1);
            }
        } else {
            base = find_const_base(e->op1, depth + 1) +
                   find_const_base(e->op2, depth + 1);
        }
    }
#if 0
    g_hash_table_insert(const_base_ht, (gpointer) key, (gpointer) value);
#endif
    const_base_cache[hash].expr = e;
    const_base_cache[hash].base = base;
    return base;
}

#define HASH_ADDR(a)   ((a >> 8) ^ (a << 8))

#if SYMBOLIC_COSTANT_ACCESS
static uintptr_t symbolic_access_id = MAX_INPUT_SIZE;

typedef struct {
    uintptr_t base;
    Expr*     dump;
    uint32_t  used;
    uint8_t   status;
} MemorySlice;

#define CONST_MAP_SIZE 0x1000
static MemorySlice const_mem_map[CONST_MAP_SIZE] = {0};
#endif
static uintptr_t   slices_count                  = 0;

/* Constant-side ADD stripping is pure: the resolved root depends only on the
 * input expression.  Address expressions in a scanline loop grow as
 * ADD(previous, constant), so walking the whole chain on every load is
 * quadratic in the loop iteration count.  Memoize the resolved root for the
 * most recent input node and for the chain being resolved.  A direct-mapped
 * cache keyed by node pointer is not possible without extra storage, so this
 * keeps a single-entry "previous input -> root" edge: a repeated load through
 * an already-resolved chain becomes constant work, while any other shape
 * still walks and then refreshes the entry.
 *
 * Correctness never depends on the cache: it stores only the same root the
 * full walk would produce, and it is cleared whenever the arena is rewound. */
static Expr *base_expr_cache_input = NULL;
static Expr *base_expr_cache_root = NULL;

static inline void base_expr_cache_clear(void)
{
    base_expr_cache_input = NULL;
    base_expr_cache_root = NULL;
}

static inline Expr* get_base_expr(Expr* e)
{
    if (e == NULL) return NULL;

    /* Walk iteratively: an ADD chain is arbitrarily deep, and the previous
     * recursive form could exhaust the host stack before collection froze.
     * Stop as soon as the walk reaches the previously resolved input node and
     * jump straight to its root; a chain that grows by one ADD per iteration
     * then costs constant work instead of re-walking the whole prefix. */
    Expr *node = e;
    Expr *root = NULL;
    for (;;) {
        if (node == base_expr_cache_input) {
            root = base_expr_cache_root;
            break;
        }
        if (node->opkind != ADD) {
            root = node;
            break;
        }
        Expr *next;
        if (node->op1_is_const) {
            next = node->op2;
        } else if (node->op2_is_const) {
            next = node->op1;
        } else {
            root = node;
            break;
        }
        if (next == NULL) {
            root = node;
            break;
        }
        node = next;
    }
    base_expr_cache_input = e;
    base_expr_cache_root = root;
    return root;
}

static Expr*       last_load_concretization = NULL;
static inline void load_concretization(Expr* addr_expr, uintptr_t addr)
{
    if (!symbolic_collection_active()) return;
#if 0
    if (CONST(addr_expr) < 0x500000) {
        tcg_abort();
    }
#endif

    Expr* base_expr = get_base_expr(addr_expr);

    if (last_load_concretization != base_expr) {
        Expr* e   = new_expr();
        if (e == NULL) return;
        e->opkind = SYMBOLIC_LOAD;
        e->op1    = addr_expr;
        SET_EXPR_CONST_OP(e->op2, e->op2_is_const, addr);
        last_load_concretization = base_expr;

        // printf("\nSymbolic Load (base_expr=%lu)\n", GET_EXPR_IDX(base_expr));
        // print_expr(addr_expr);
        publish_ordinary_query(e, 0, current_tb_pc, "load_concretization");
        // next_query[0].query   = e;
        // next_query[0].address = 0;
        // next_query++;

    } else {
        // printf("Symbolic Load (already concretized)\n");
    }
}

static Expr*       last_store_concretization = NULL;
static inline void store_concretization(Expr* addr_expr, uintptr_t addr)
{
    if (!symbolic_collection_active()) return;
    Expr* base_expr = get_base_expr(addr_expr);

    if (last_store_concretization != base_expr) {
        Expr* e   = new_expr();
        if (e == NULL) return;
        e->opkind = SYMBOLIC_STORE;
        e->op1    = addr_expr;
        SET_EXPR_CONST_OP(e->op2, e->op2_is_const, addr);
        last_store_concretization = base_expr;

        // printf("\nSymbolic Store (base_expr=%lu)\n",
        // GET_EXPR_IDX(base_expr)); print_expr(addr_expr);

        publish_ordinary_query(e, 0, current_tb_pc, "store_concretization");
        // next_query[0].query   = e;
        // next_query[0].address = 0;
        // next_query++;

    } else {
        // printf("Symbolic Store (already concretized)\n");
    }
}

#if DEBUG_EXPR_CONSISTENCY
static void add_consistency_check_load(Expr* e, uintptr_t addr, size_t size) 
{
    if (!symbolic_collection_active() || e == NULL) return;
    uintptr_t concrete_value = 0;
    for (size_t i = 0; i < size; i++) {
        uintptr_t v = *(((uint8_t*)addr) + i);
        concrete_value |= v << (8 * i);
        // printf("Concrete byte: %lx\n", v);
    }
    //
    if (!s_config.debug_fuzz_expr) {
        // printf("CONSISTENCY CHECK LOAD for addr=%lx size=%lu value=%lx\n", addr, size, concrete_value);
    }
    add_consistency_check(e, concrete_value, size, SYMBOLIC_LOAD);
#if 0
    if (GET_QUERY_IDX(next_query -1) > 436197) {
        printf("HERE2\n");
        tcg_abort();
    }
#endif
}
#endif

static inline void qemu_load_helper(CPUArchState *env, uintptr_t orig_addr,
                                    uintptr_t mem_op_offset, uintptr_t packed_idx,
                                    uintptr_t load_pc, uintptr_t disp_pack,
                                    uintptr_t loaded_value)
{
    uintptr_t addr_idx = UNPACK_0(packed_idx);
    uintptr_t val_idx = UNPACK_1(packed_idx);
    TCGMemOp  mem_op = get_mem_op(mem_op_offset);
    uintptr_t offset = get_mem_offset(mem_op_offset);

    // number of bytes to load
    size_t    size = get_mem_op_size(mem_op);
    uintptr_t addr = orig_addr + offset;
    /* Undo any load extension or byte swap for physical-byte observations.
     * Never fetch the guest operand again while building expressions. */
    uint64_t memory_value = (mem_op & MO_BSWAP)
        ? bswap64(loaded_value) >> (64 - 8 * size)
        : extract64(loaded_value, 0, 8 * size);
    const uint8_t *concrete = (const uint8_t *)&memory_value;

    if (symbolic_collection_active() &&
        addr_idx < TCG_MAX_TEMPS && s_temps[addr_idx]) {
#if 0
        if (CONST(s_temps[addr_idx]) < 0x500000) {
           printf("\nSymbolic Access: %p\n", s_temps[addr_idx]);
           tcg_abort();
        }
#endif
#if SYMBOLIC_COSTANT_ACCESS
        uintptr_t base = find_const_base(s_temps[addr_idx], 0);
        if (IS_LIKELY_CONST_BASE(base)) {
#if 0
            printf("Detected base: 0x%lx\n", base);
#endif

            Expr*     initial_free_expr = next_free_expr;
            uintptr_t base_addr         = orig_addr;
            size_t    n_slice           = 1;
            if (orig_addr - base < (SLICE_SIZE * MAX_NUM_SLICES)) {
                base_addr = base;
                n_slice   = MAX_NUM_SLICES;
            }

            uint8_t read_from_slice                  = 1;
            Expr*   slices_addrs[MAX_NUM_SLICES + 1] = {0};
            for (size_t i = 0; i < n_slice; i++) {
                uintptr_t norm_addr = (base_addr / SLICE_SIZE) * SLICE_SIZE;
                uintptr_t hash_addr = HASH_ADDR(norm_addr);
                uintptr_t idx       = hash_addr % CONST_MAP_SIZE;
                uint8_t   status    = const_mem_map[idx].status;

                if (status == 0) {

                    void* page_addr =
                        (void*)((norm_addr / page_size) * page_size);
                    if (msync(page_addr, page_size, MS_ASYNC) != 0) {
                        // printf("Page containing %lx is not allocated\n",
                        // norm_addr);
                        break;
                    } else if (norm_addr + SLICE_SIZE - 1 >
                               ((uintptr_t)page_addr) + page_size) {
                        page_addr =
                            (void*)(((norm_addr + SLICE_SIZE - 1) / page_size) *
                                    page_size);
                        if (msync(page_addr, page_size, MS_ASYNC) != 0) {
                            // printf("Page containing %lx is not allocated\n",
                            // norm_addr);
                            break;
                        }
                    }

                    const size_t slice_exprs =
                        (sizeof(uintptr_t) + SLICE_SIZE + sizeof(Expr) - 1) /
                        sizeof(Expr);
                    if (!check_pool_expr_capacity(slice_exprs)) goto load_observation;
                    assert(const_mem_map[idx].base == 0);
                    const_mem_map[idx].status = 1;
                    const_mem_map[idx].used   = 1;
                    const_mem_map[idx].base   = norm_addr;
                    const_mem_map[idx].dump   = next_free_expr;

                    slices_addrs[i] = next_free_expr;

                    memcpy(next_free_expr, &norm_addr, sizeof(uintptr_t));
                    memcpy((uint8_t *)next_free_expr + sizeof(uintptr_t),
                           (void*)norm_addr, SLICE_SIZE);
                    next_free_expr += slice_exprs;
#if 0
                    printf("Taking a memory slice #%lu at 0x%lx\n", idx, norm_addr);
#endif
                    slices_count += 1;
                } else if (status == 1) {
                    // reusing taken snapshot
                    const_mem_map[idx].used += 1;
                    slices_addrs[i] = const_mem_map[idx].dump;
                } else {
                    // memory is not constant
                    read_from_slice = 0;
                    break;
                }

                base_addr += SLICE_SIZE;
            }

            if (read_from_slice && slices_count > 0) {

                Expr* offset_addr = s_temps[addr_idx];
                if (offset > 0) {
                    offset_addr = new_expr();
                    if (offset_addr == NULL) goto load_observation;
                    offset_addr->opkind = ADD;
                    offset_addr->op1 = s_temps[addr_idx];
                    SET_EXPR_CONST_OP(offset_addr->op2, offset_addr->op2_is_const, offset);
                }

                Expr* q   = new_expr();
                if (q == NULL) goto load_observation;
                q->opkind = MEMORY_SLICE_ACCESS;
                q->op1    = offset_addr;
                q->op2    = EXPR_CONST_OP(addr);
                q->op3    = EXPR_CONST_OP(symbolic_access_id);

                Expr* e   = new_expr();
                if (e == NULL) goto load_observation;
                e->opkind = IS_SYMBOLIC;
                e->op1    = EXPR_CONST_OP(symbolic_access_id);
                e->op2    = EXPR_CONST_OP(size);
                e->op3    = EXPR_CONST_OP(memory_value);

                // printf("Generating new symbolic for slice access: %lu\n", symbolic_access_id);

                size_t k = 0;
                while (slices_addrs[k]) {
                    Expr* s   = new_expr();
                    if (s == NULL) goto load_observation;
                    s->opkind = MEMORY_SLICE;
                    s->op1    = slices_addrs[k];
                    s->op2    = EXPR_CONST_OP(symbolic_access_id);
                    k += 1;
                }

                if (size < 8) {
                    Expr*     n_expr = new_expr();
                    if (n_expr == NULL) goto load_observation;
                    uintptr_t opkind = get_mem_op_signextend(mem_op) ? SEXT : ZEXT;
                    n_expr->opkind   = opkind;
                    n_expr->op1      = e;
                    n_expr->op2      = (Expr*)(8 * size);
                    e                = n_expr;
                    // printf("Zero extending on load. %lu\n", (8 * size));
#if 0
                    if (GET_EXPR_IDX(e) == 1028) {
                        tcg_abort();
                    }
#endif
                }

                symbolic_access_id += 1;
                s_temps[val_idx] = symbolic_collection_active() ? e : NULL;
                
                publish_ordinary_query(q, 0, current_tb_pc, "qemu_load_helper_1");
                if (!symbolic_collection_active()) goto load_observation;
                // next_query[0].query   = q;
                // next_query[0].address = 0;
                // next_query++;

#if DEBUG_EXPR_CONSISTENCY
                add_consistency_check_load(e, addr, size);
#endif

                return;
            } else {
                memset(initial_free_expr, 0,
                       ((char*)next_free_expr) - ((char*)initial_free_expr));
                next_free_expr = initial_free_expr;
                /* The arena now reuses node memory for new expressions. */
                base_expr_cache_clear();

#if SYMBOLIC_INPUT_ACCESS
                // address is within input bytes and input bytes are constant
                if (input_is_constant && addr >= input_start_addr && addr <= input_end_addr) {

                    Expr* offset_addr = s_temps[addr_idx];
                    if (offset > 0) {
                        offset_addr = new_expr();
                        if (offset_addr == NULL) goto load_observation;
                        offset_addr->opkind = ADD;
                        offset_addr->op1 = s_temps[addr_idx];
                        SET_EXPR_CONST_OP(offset_addr->op2, offset_addr->op2_is_const, offset);
                    }

                    Expr* q   = new_expr();
                    if (q == NULL) goto load_observation;
                    q->opkind = MEMORY_INPUT_SLICE_ACCESS;
                    q->op1    = offset_addr;
                    q->op2    = EXPR_CONST_OP(addr);
                    q->op3    = EXPR_CONST_OP(symbolic_access_id);

                    Expr* e   = new_expr();
                    if (e == NULL) goto load_observation;
                    e->opkind = IS_SYMBOLIC;
                    e->op1    = EXPR_CONST_OP(symbolic_access_id);
                    e->op2    = EXPR_CONST_OP(size);
                    e->op3    = EXPR_CONST_OP(addr - input_start_addr);

                    Expr* s   = new_expr();
                    if (s == NULL) goto load_observation;
                    s->opkind = INPUT_SLICE;
                    s->op1    = EXPR_CONST_OP(input_start_addr);
                    s->op2    = EXPR_CONST_OP(input_end_addr);
                    s->op3    = EXPR_CONST_OP(input_offset);

                    if (size < 8) {
                        Expr*     n_expr = new_expr();
                        if (n_expr == NULL) goto load_observation;
                        uintptr_t opkind = get_mem_op_signextend(mem_op) ? SEXT : ZEXT;
                        n_expr->opkind   = opkind;
                        n_expr->op1      = e;
                        n_expr->op2      = (Expr*)(8 * size);
                        e                = n_expr;
                    }

                    symbolic_access_id += 1;
                    s_temps[val_idx] = symbolic_collection_active() ? e : NULL;

                    publish_ordinary_query(q, 0, current_tb_pc, "qemu_load_helper_2");
                    if (!symbolic_collection_active()) goto load_observation;
                    // next_query[0].query   = q;
                    // next_query[0].address = 0;
                    // next_query++;

                    return;

                } else {
#endif
                    // printf("Load concretization: expr=%p", s_temps[addr_idx]);
                    load_concretization(s_temps[addr_idx], orig_addr);
#if SYMBOLIC_INPUT_ACCESS
                }
#endif
            }
        } else {
            // printf("Load concretization: expr=%p", s_temps[addr_idx]);
            load_concretization(s_temps[addr_idx], orig_addr);
        }
#else
        load_concretization(s_temps[addr_idx], orig_addr);
#endif
    }

#if SYMBOLIC_COSTANT_ACCESS
load_observation:;
#endif
    uintptr_t  l1_page_idx = addr >> (L1_PAGE_BITS + L2_PAGE_BITS);
    l2_page_t* l2_page = symbolic_collection_active()
        ? s_memory.table.entries[l1_page_idx] : NULL;
    Expr*   exprs[8]         = {NULL};
    uint8_t expr_is_not_null = 0;
    uintptr_t  l2_page_idx = (addr >> L2_PAGE_BITS) & 0xFFFF;
    l3_page_t* l3_page = NULL;
    uintptr_t l3_page_idx = addr & 0xFFFF;
    if (l2_page != NULL) {
        l3_page     = l2_page->entries[l2_page_idx];
        if (l3_page != NULL) {
            assert(l3_page_idx + size <= 1 << L3_PAGE_BITS); // ToDo: cross page access
            assert(size <= 8);
            for (size_t i = 0; i < size; i++) {
                exprs[i]         = l3_page->entries[l3_page_idx + i];
                expr_is_not_null |= exprs[i] != NULL;
            }
        }
    }
    target_ulong val = 0;
    const bool mem_trace = snapshot_mem_trace_enabled();
    bool is_ptr = false;
    /* Event token for the retained read at this address, finalized below once
     * the machine-width root and its concretization query are known. */
    SnapshotReadToken read_token = {0};
    SnapshotRootExtension root_extension = SNAPSHOT_ROOT_IDENTITY;
    if (size <= 8) {
        SnapshotMemAccess mem_access = {
            .symbolic_addr = (addr_idx < TCG_MAX_TEMPS && s_temps[addr_idx] != NULL),
            .symbolic_value = expr_is_not_null != 0,
            .observed_valid = false,
            /* This helper runs after the guest load and receives its result.
             * Only this path consumes lane event IDs; helper-copy reads do
             * not. */
            .successful_load = true,
            .addr = addr,
            /* Instrumented and observation-only TBs may split differently. */
            .pc = load_pc,
            .target = {0},
            .ptr = NULL,
            .size = size
        };
        if (is_valid_address(addr, false)) {
            memcpy(mem_access.target, concrete, size);
            mem_access.observed_valid = true;
        }
        if (is_valid_address(addr, true)) {
            read_token = snapshot_read_access(env, &mem_access);
        }
        if (collection_stop_reason == SYMBOLIC_COLLECTION_REPLAY_OBSERVATION) return;
        if (mem_trace && size == sizeof(target_ulong)) {
            memcpy(&val, mem_access.target, size);
            is_ptr = is_valid_address(val, false);
        }
    }

    bool heap_bounds = symbolic_collection_active() &&
        addr_idx < TCG_MAX_TEMPS && s_temps[addr_idx] != NULL &&
        symbolic_heap_allocs != NULL;
    SnapshotMemRegion *mr = mem_trace || heap_bounds
        ? snapshot_mem_region_search_with_size(addr, size) : NULL;

    if (heap_bounds && mr && mr->is_heap) {
        add_symbolic_heap_bounds_query(addr_idx, mr->base, offset, size);
    }

    if (mem_trace && mr) {
        // size_t len = 0;
        // for (int i = 0; i < CPU_NB_REGS; i++) {
        //     len += snprintf(buf + len, 4096 - len, "[r%d %lx] ", i, env->regs[i]);
        // }
        const char *reg_name = snapshot_mem_region_str(mr);
        if (disp_is_valid(disp_pack)) {
            int32_t disp = unpack_disp(disp_pack);
            uintptr_t base_val = orig_addr - disp;
            trace_mem("[loadh] [val] [reg %s] [pc 0x%lx] [addr 0x%lx] [base 0x%lx] [disp %d] [reg-base 0x%lx] [size 0x%lx] [val %lx] [is-ptr %d]\n",
                      reg_name, current_tb_pc, addr, base_val, disp, mr->base,
                      size, val, is_ptr);
        } else {
            uintptr_t base_fallback = 0;
            int32_t disp_fallback = 0;
            int has_fallback = 0;
            int64_t best_abs = (int64_t)0x1000;
            for (int i = 0; i < CPU_NB_REGS; i++) {
                int64_t disp = (int64_t)addr - (int64_t)env->regs[i];
                int64_t abs_disp = disp < 0 ? -disp : disp;
                if (abs_disp <= best_abs) {
                    best_abs = abs_disp;
                    base_fallback = env->regs[i];
                    disp_fallback = (int32_t)disp;
                    has_fallback = 1;
                }
            }
            if (has_fallback) {
                trace_mem("[loadh] [val-fallback] [reg %s] [pc 0x%lx] [addr 0x%lx] [base 0x%lx] [disp %d] [reg-base 0x%lx] [size 0x%lx] [val %lx] [is-ptr %d]\n",
                          reg_name, current_tb_pc, addr, base_fallback,
                          disp_fallback, mr->base, size, val, is_ptr);
            } else {
                trace_mem("[loadh] [inval] [reg %s] [pc 0x%lx] [addr 0x%lx] [reg-base 0x%lx] [size 0x%lx] [val %lx] [is-ptr %d]\n",
                          reg_name, current_tb_pc, addr, mr->base, size, val, is_ptr);
            }
        }
    } else if (mem_trace) {
        trace_mem("[loadh-error] [pc %lx] [addr %lx] [size %lx] failed to detect memory region\n", current_tb_pc, addr, size);
    }

    if (!symbolic_collection_active() || !expr_is_not_null) {
        s_temps[val_idx] = NULL;
        return;
    }

    Expr* e = NULL;
#if 1
    if (size == 8) {
        for (size_t i = 0; i < size; i++) {
            if (exprs[i] != NULL && exprs[i]->opkind == EXTRACT8 &&
                CONST(exprs[i]->op2) == i) {
                // ToDo: we are assuming that size(op1) == size
                //       which my be not true.
                if (e && e != exprs[i]->op1) {
                    e = NULL;
                    break;
                } else {
                    e = exprs[i]->op1;
                }
            } else {
                e = NULL;
                break;
            }
        }

        if (e) {
            // safety check
            if (l3_page->entries[l3_page_idx + size] != NULL &&
                l3_page->entries[l3_page_idx + size]->opkind == EXTRACT8 &&
                l3_page->entries[l3_page_idx + size]->op1 == e) {

                // the object e is larger than what we are
                // reading!
                e = NULL;
            }
        }
    }
#endif

#if VISIT_LINEARIZATION
    if (prev_loc) {
        if (!tb_is_symbolic) {
            visit_map[prev_loc] += 1;
        }
        if (visit_map[prev_loc] > VISIT_LINEARIZATION_TR) {
            // printf("Concretizing...\n");
            s_temps[val_idx] = NULL;
            return; // early exit
        }
    }
#endif

    if (e == NULL) {
        for (ssize_t i = size - 1; i >= 0; i--) {
            if (i == size - 1) {
                if (exprs[i] == NULL) {
                    // allocate a new expr for the concrete value
                    e                  = new_expr();
                    if (e == NULL) return;
                    e->opkind = IS_CONST;
                    e->op1 = EXPR_CONST_OP(concrete[i]);
                } else {
                    e = exprs[i];
                }
            } else {
                Expr* n_expr   = new_expr();
                if (n_expr == NULL) return;
                n_expr->opkind = CONCAT8R;

                n_expr->op1 = e;

                if (exprs[i] == NULL) {
                    SET_EXPR_CONST_OP(n_expr->op2, n_expr->op2_is_const,
                                      concrete[i]);
                } else {
                    n_expr->op2 = exprs[i];
                }

                e = n_expr;
            }
        }
    }
#if 0
    else {
        for (size_t i = 0; i < size; i++) {
            if (addr + i >= 0x40007ff378 && addr + i <= 0x40007ff378 + 8) {
                printf("\nLoading byte from %lx [OPTIMIZED]\n", addr + i);
                print_expr(e);
            }
        }
    }
#endif

#if DEBUG_EXPR_CONSISTENCY
    add_consistency_check_load(e, addr, size);
#endif

    if (size < 8) {

        uintptr_t opkind = get_mem_op_signextend(mem_op) ? SEXT : ZEXT;

        /* The machine-width root extends the size-byte memory value the way
         * the load's mem_op says.  Record that decision here, where the mem_op
         * is still available, so the parent never infers signedness from an
         * optimized expression shape. */
        root_extension = (opkind == SEXT) ? SNAPSHOT_ROOT_SEXT
                                          : SNAPSHOT_ROOT_ZEXT;

        if (e->opkind == ZEXT && opkind == SEXT && CONST(e->op2) == (8 * size)) {
            e = e->op1;
        }

        if (!(opkind == SEXT && e->opkind == ZEXT && CONST(e->op2) < (8 * size)) &&
            !(opkind == e->opkind && CONST(e->op2) <= (8 * size))) {

            Expr*     n_expr = new_expr();
            if (n_expr == NULL) return;
            n_expr->opkind   = opkind;
            n_expr->op1      = e;
            n_expr->op2      = (Expr*)(8 * size);
            e                = n_expr;
            // printf("Zero extending on load. %lu\n", (8 * size));
#if 0
            if (GET_EXPR_IDX(e) == 1267) {
                printf("\nEXTENDING: Loading %lu bytes from %lx\n", size, addr);
                print_expr(n_expr);
                tcg_abort();
            }
#endif
        }
    }

    if (size <= 8 && e != NULL && is_valid_address(addr, true)) {
        // Add query BINRADAR_CONCRETIZATION
        Expr *binradar_e = new_expr();
        if (binradar_e == NULL) return;
        binradar_e->opkind = BINRADAR_CONCRETIZATION;
        binradar_e->op1 = e;
        SET_EXPR_CONST_OP(binradar_e->op2, binradar_e->op2_is_const,
                          memory_value);
        SET_EXPR_CONST_OP(binradar_e->op3, binradar_e->op3_is_const, size);
        int64_t query_index =
            publish_ordinary_query(binradar_e, addr, current_tb_pc, "BINRADAR_CONCRETIZATION");
        /* Publish the read observation only after the complete wrapper is
         * admitted: the root must precede the wrapper and both indexes must be
         * real pool indexes. */
        if (query_index >= 0 && GET_EXPR_IDX(e) >= 0 &&
            (uint64_t)GET_EXPR_IDX(e) < (uint64_t)GET_EXPR_IDX(binradar_e)) {
            (void)snapshot_finalize_read_token(read_token, GET_EXPR_IDX(e),
                                               query_index, root_extension);
        }
    }
    // if (e != NULL) {
    //     trace_mem("[tmplog] load symbolic [pc 0x%lx] [addr 0x%lx] [size 0x%lx] %p\n", current_tb_pc, addr, size, e);
    // }

    s_temps[val_idx] = symbolic_collection_active() ? e : NULL;
}

static inline void qemu_load(TCGTemp* t_addr, TCGTemp* t_val, uintptr_t offset,
                             TCGMemOp mem_op, TCGOp* op_in, TCGContext* tcg_ctx)
{
    SAVE_TEMPS_COUNT(tcg_ctx);

    assert(t_val->base_type == TCG_TYPE_TL);
    assert(t_val->base_type == TCG_TYPE_I64); // FixMe: support other types
    assert((mem_op & MO_BE) == 0);            // FixMe: extend to BE

    // number of bytes to load
    size_t size = get_mem_op_size(mem_op);

    preserve_op_load(t_addr, op_in, tcg_ctx);
    preserve_op_load(t_val, op_in, tcg_ctx);

    TCGOp* op;

    TCGTemp* t_l3_page_idx_addr;
    get_expr_addr_for_addr(t_addr, &t_l3_page_idx_addr, offset, size,
                           EARLY_EXIT_CONST /* FixMe: hack */, op_in, tcg_ctx);

    TCGTemp* t_zero = new_non_conflicting_temp(TCG_TYPE_PTR);
    tcg_movi(t_zero, 0, 0, op_in, NULL, tcg_ctx);

    TCGLabel* label_end = gen_new_label();

    // early exit
    TCGLabel* label_write_null = gen_new_label();
    tcg_brcond(label_write_null, t_l3_page_idx_addr, t_zero, TCG_COND_EQ, 0, 0,
               op_in, NULL, tcg_ctx);

    // build expr, if all bytes are concrete goto to label_write_null

    TCGTemp* t_expr_is_null = new_non_conflicting_temp(TCG_TYPE_PTR);
    tcg_movi(t_expr_is_null, 0, 0, op_in, NULL, tcg_ctx);

    assert(size <= 8);
    TCGTemp* t_exprs[8] = {NULL};

    for (size_t i = 0; i < size; i++) {
        size_t idx   = (mem_op & MO_BE) ? i : size - i - 1;
        t_exprs[idx] = new_non_conflicting_temp(TCG_TYPE_PTR);
        tcg_load_n(t_l3_page_idx_addr, t_exprs[idx],
                   sizeof(Expr*) *
                       idx /* Why? Different from the helper but it works...*/,
                   i == size - 1, 0, sizeof(uintptr_t), op_in, NULL, tcg_ctx);
        tcg_binop(t_expr_is_null, t_expr_is_null, t_exprs[idx], 0, 0, 0, OR,
                  op_in, NULL, tcg_ctx);
    }

    tcg_brcond(label_write_null, t_expr_is_null, t_zero, TCG_COND_EQ, 1, 0,
               op_in, NULL, tcg_ctx);

    TCGTemp* t_expr = NULL;
    for (size_t i = 0; i < size; i++) {
        if (i == 0) {
            // if expr is NULL, use the concrete value
            TCGLabel* label_expr_is_not_null = gen_new_label();
            tcg_brcond(label_expr_is_not_null, t_exprs[i], t_zero, TCG_COND_NE,
                       0, 0, op_in, NULL, tcg_ctx);

            allocate_new_expr(t_exprs[i], op_in, tcg_ctx, label_write_null);

            TCGTemp* t_mem_value      = new_non_conflicting_temp(TCG_TYPE_I64);
            TCGTemp* t_mem_value_addr = new_non_conflicting_temp(TCG_TYPE_I64);
            MARK_TEMP_AS_ALLOCATED(t_addr);
            tcg_mov(t_mem_value_addr, t_addr, 0, 0, op_in, NULL, tcg_ctx);
            MARK_TEMP_AS_NOT_ALLOCATED(t_addr);
            TCGTemp* t_mem_value_addr_offset =
                new_non_conflicting_temp(TCG_TYPE_I64);
            tcg_movi(t_mem_value_addr_offset, offset + i, 0, op_in, NULL,
                     tcg_ctx);
            tcg_binop(t_mem_value_addr, t_mem_value_addr,
                      t_mem_value_addr_offset, 0, 0, 1, ADD, op_in, NULL,
                      tcg_ctx);
            tcg_load_n(t_mem_value_addr, t_mem_value, 0, 1, 0, sizeof(uint8_t),
                       op_in, NULL, tcg_ctx);

            tcg_store_n(t_exprs[i], t_mem_value, offsetof(Expr, op1), 0, 1,
                        sizeof(Expr*), op_in, NULL, tcg_ctx);
            tcg_store_n(t_exprs[i], t_zero, offsetof(Expr, op2), 0, 0,
                        sizeof(Expr*), op_in, NULL, tcg_ctx);

            TCGTemp* t_opkind = new_non_conflicting_temp(TCG_TYPE_I64);
            tcg_movi(t_opkind, IS_CONST, 0, op_in, NULL, tcg_ctx);
            tcg_store_n(t_exprs[i], t_opkind, offsetof(Expr, opkind), 0, 1,
                        sizeof(uint8_t), op_in, NULL, tcg_ctx);

            tcg_set_label(label_expr_is_not_null, op_in, NULL, tcg_ctx);

            t_expr     = t_exprs[i];
            t_exprs[i] = NULL;
        } else {
            TCGTemp* t_new_expr = new_non_conflicting_temp(TCG_TYPE_PTR);
            // FixMe: pre-allocate size exprs outside the loop
            allocate_new_expr(t_new_expr, op_in, tcg_ctx, label_write_null);

            TCGTemp* t_opkind = new_non_conflicting_temp(TCG_TYPE_I64);
            tcg_movi(t_opkind, CONCAT8R, 0, op_in, NULL, tcg_ctx);
            tcg_store_n(t_new_expr, t_opkind, offsetof(Expr, opkind), 0, 1,
                        sizeof(uint8_t), op_in, NULL, tcg_ctx);

            tcg_store_n(t_new_expr, t_expr, offsetof(Expr, op2), 0, 1,
                        sizeof(Expr*), op_in, NULL, tcg_ctx);

            // if expr is NULL, use the concrete value

            TCGLabel* label_expr_is_not_null = gen_new_label();
            tcg_brcond(label_expr_is_not_null, t_exprs[i], t_zero, TCG_COND_NE,
                       0, 0, op_in, NULL, tcg_ctx);

            TCGTemp* t_mem_value      = new_non_conflicting_temp(TCG_TYPE_I64);
            TCGTemp* t_mem_value_addr = new_non_conflicting_temp(TCG_TYPE_I64);
            MARK_TEMP_AS_ALLOCATED(t_addr);
            tcg_mov(t_mem_value_addr, t_addr, 0, 0, op_in, NULL, tcg_ctx);
            MARK_TEMP_AS_NOT_ALLOCATED(t_addr);
            TCGTemp* t_mem_value_addr_offset =
                new_non_conflicting_temp(TCG_TYPE_I64);
            tcg_movi(t_mem_value_addr_offset, offset + i, 0, op_in, NULL,
                     tcg_ctx);
            tcg_binop(t_mem_value_addr, t_mem_value_addr,
                      t_mem_value_addr_offset, 0, 0, 1, ADD, op_in, NULL,
                      tcg_ctx);
            tcg_load_n(t_mem_value_addr, t_mem_value, 0, 1, 0, sizeof(uint8_t),
                       op_in, NULL, tcg_ctx);
            tcg_store_n(t_exprs[i], t_mem_value, 0, 0, 1, sizeof(Expr*), op_in,
                        NULL, tcg_ctx);

            TCGTemp* t_one = new_non_conflicting_temp(TCG_TYPE_I64);
            tcg_movi(t_one, 1, 0, op_in, NULL, tcg_ctx);
            tcg_store_n(t_new_expr, t_one, offsetof(Expr, op1_is_const), 0, 1,
                        sizeof(uint8_t), op_in, NULL, tcg_ctx);

            tcg_set_label(label_expr_is_not_null, op_in, NULL, tcg_ctx);
            tcg_store_n(t_new_expr, t_exprs[i], offsetof(Expr, op1), 0, 1,
                        sizeof(Expr*), op_in, NULL, tcg_ctx);

            // add_void_call_1(print_expr, t_new_expr, op_in, &op, tcg_ctx);
            // mark_insn_as_instrumentation(op);

            t_expr     = t_new_expr;
            t_exprs[i] = NULL;
        }
    }

    // if size is less than sizeof(TCG_TYPE_TL), we may have to
    // zero-extend or sign-extend
    if (size < 8) // FixMe: other archs
    {
        TCGTemp* t_new_expr = new_non_conflicting_temp(TCG_TYPE_PTR);
        allocate_new_expr(t_new_expr, op_in, tcg_ctx, label_write_null);

        TCGTemp*  t_opkind = new_non_conflicting_temp(TCG_TYPE_I64);
        uintptr_t opkind   = get_mem_op_signextend(mem_op) ? SEXT : ZEXT;
        tcg_movi(t_opkind, opkind, 0, op_in, NULL, tcg_ctx);
        tcg_store_n(t_new_expr, t_opkind, offsetof(Expr, opkind), 0, 1,
                    sizeof(uint8_t), op_in, NULL, tcg_ctx);

        tcg_store_n(t_new_expr, t_expr, offsetof(Expr, op1), 0, 1,
                    sizeof(Expr*), op_in, NULL, tcg_ctx);

        TCGTemp* t_extend_bit = new_non_conflicting_temp(TCG_TYPE_I64);
        tcg_movi(t_extend_bit, 8 * size, 0, op_in, NULL, tcg_ctx);
        tcg_store_n(t_new_expr, t_extend_bit, offsetof(Expr, op2), 0, 1,
                    sizeof(Expr*), op_in, NULL, tcg_ctx);

        TCGTemp* t_one = new_non_conflicting_temp(TCG_TYPE_PTR);
        tcg_movi(t_one, 1, 0, op_in, NULL, tcg_ctx);
        tcg_store_n(t_new_expr, t_one, offsetof(Expr, op2_is_const), 0, 1,
                    sizeof(uint8_t), op_in, NULL, tcg_ctx);

        // add_void_call_1(print_expr, t_new_expr, op_in, &op, tcg_ctx);
        // mark_insn_as_instrumentation(op);

        t_expr = t_new_expr;
    }

    // add_void_call_1(print_expr, t_expr, op_in, &op, tcg_ctx);
    // mark_insn_as_instrumentation(op);

    // write expr to destination temp
    TCGTemp* t_to = new_non_conflicting_temp(TCG_TYPE_PTR);
    tcg_movi(t_to, (uintptr_t)&s_temps[temp_idx(t_val)], 0, op_in, &op,
             tcg_ctx);
    tcg_store_n(t_to, t_expr, 0, 1, 1, sizeof(void*), op_in, &op, tcg_ctx);
    tcg_br(label_end, op_in, NULL, tcg_ctx);

    // store NULL into destination temp
    tcg_set_label(label_write_null, op_in, NULL, tcg_ctx);
    for (size_t i = 0; i < size; i++)
        if (t_exprs[i])
            tcg_temp_free_internal(t_exprs[i]);
    t_to = new_non_conflicting_temp(TCG_TYPE_PTR);
    tcg_movi(t_to, (uintptr_t)&s_temps[temp_idx(t_val)], 0, op_in, &op,
             tcg_ctx);
    tcg_store_n(t_to, t_zero, 0, 1, 1, sizeof(void*), op_in, &op, tcg_ctx);

    tcg_set_label(label_end, op_in, NULL, tcg_ctx);

    CHECK_TEMPS_COUNT(tcg_ctx);
}

static inline void qemu_multi_page_store(l2_page_t* l2_page, uintptr_t l2_page_idx,
                                        l3_page_t* l3_page, uintptr_t l3_page_idx,
                                        uintptr_t size, Expr* v, size_t expr_index)
{
    if (!symbolic_collection_active()) return;
    uintptr_t pa_size  = 1 << L3_PAGE_BITS;
    ssize_t   new_size = (ssize_t)size;

    if (v == NULL) {
        for (size_t i = l3_page_idx; i < pa_size; i++) {
            l3_page->entries[i] = NULL;
            new_size--;
        }
    } else {
        for (size_t i = l3_page_idx; i < pa_size; i++) {
            Expr* e                           = new_expr();
            if (e == NULL) return;
            e->opkind                         = EXTRACT8;
            e->op1                            = v;
            size_t idx                        = expr_index;
            e->op2                            = (Expr*)idx;
            l3_page->entries[l3_page_idx + i] = e;
            new_size--;
            expr_index += 1;
        }
    }

    if(new_size > 0) {
        l2_page_idx += 1;
        assert(l2_page_idx < (1 << L2_PAGE_BITS)); // ToDo: handli this case
        l3_page_t* l3_page = l2_page->entries[l2_page_idx];
        if (l3_page == NULL) return;
        qemu_multi_page_store(l2_page, l2_page_idx, l3_page, 0, new_size, v, expr_index);
    }
}

#if LINEARIZATION
#define MEMORY_BITMAP_SIZE 65536
static uint16_t store_bitmap[MEMORY_BITMAP_SIZE] = { 0 };
#endif

static inline void qemu_store_helper(CPUArchState *env, 
                                     uintptr_t orig_addr,
                                     uintptr_t mem_op_offset,
                                     uintptr_t addr_idx, 
                                     uintptr_t val_idx, 
                                     uintptr_t concrete_val,
                                     uintptr_t disp_pack)
{
    TCGMemOp  mem_op = get_mem_op(mem_op_offset);
    uintptr_t offset = get_mem_offset(mem_op_offset);

    size_t    size = get_mem_op_size(mem_op);
    uintptr_t addr = orig_addr + offset;

    if (collection_stop_reason == SYMBOLIC_COLLECTION_REPLAY_OBSERVATION) return;
    Expr *value_expr = val_idx < TCG_MAX_TEMPS ? s_temps[val_idx] : NULL;
    const bool mem_trace = snapshot_mem_trace_enabled();
    bool is_ptr = false;
    if (size <= 8) {
        SnapshotMemAccess mem_access = {
            .symbolic_addr = (addr_idx < TCG_MAX_TEMPS && s_temps[addr_idx] != NULL),
            .symbolic_value = value_expr != NULL,
            .addr = addr,
            .pc = current_tb_pc,
            .target = {0},
            .ptr = NULL,
            .size = size
        };
        memcpy(mem_access.target, (void *)&concrete_val, size);
        if (is_valid_address(addr, true)) {           
            snapshot_write_access(&mem_access);
        }
        if (mem_trace && size == sizeof(target_ulong)) {
            is_ptr = is_valid_address((target_ulong)concrete_val, false);
        }
    }

    bool heap_bounds = symbolic_collection_active() &&
        addr_idx < TCG_MAX_TEMPS && s_temps[addr_idx] != NULL &&
        symbolic_heap_allocs != NULL;
    SnapshotMemRegion *mr = mem_trace || heap_bounds
        ? snapshot_mem_region_search_with_size(addr, size) : NULL;

    if (heap_bounds && mr && mr->is_heap) {
        add_symbolic_heap_bounds_query(addr_idx, mr->base, offset, size);
    }

    if (mem_trace && mr) {
        // size_t len = 0;
        // for (int i = 0; i < CPU_NB_REGS; i++) {
        //     len += snprintf(buf + len, 4096 - len, "[r%d %lx] ", i, env->regs[i]);
        // }
        const char *reg_name = snapshot_mem_region_str(mr);
        if (disp_is_valid(disp_pack)) {
            int32_t disp = unpack_disp(disp_pack);
            uintptr_t base_val = orig_addr - disp;
            trace_mem("[storeh] [val] [reg %s] [pc 0x%lx] [addr 0x%lx] [base 0x%lx] [disp %d] [reg-base 0x%lx] [size 0x%lx] [val %lx] [is-ptr %d]\n", reg_name, current_tb_pc, addr, base_val, disp, mr->base, size, concrete_val, is_ptr);
        } else {
            uintptr_t base_fallback = 0;
            int32_t disp_fallback = 0;
            int has_fallback = 0;
            int64_t best_abs = (int64_t)0x1000;
            for (int i = 0; i < CPU_NB_REGS; i++) {
                int64_t disp = (int64_t)addr - (int64_t)env->regs[i];
                int64_t abs_disp = disp < 0 ? -disp : disp;
                if (abs_disp <= best_abs) {
                    best_abs = abs_disp;
                    base_fallback = env->regs[i];
                    disp_fallback = (int32_t)disp;
                    has_fallback = 1;
                }
            }
            if (has_fallback) {
                trace_mem("[storeh] [val-fallback] [reg %s] [pc 0x%lx] [addr 0x%lx] [base 0x%lx] [disp %d] [reg-base 0x%lx] [size 0x%lx] [val %lx] [is-ptr %d]\n", reg_name, current_tb_pc,  addr, base_fallback, disp_fallback, mr->base, size, concrete_val, is_ptr);
            } else {
                trace_mem("[storeh] [inval] [reg %s] [pc 0x%lx] [addr 0x%lx] [reg-base 0x%lx] [size 0x%lx] [val %lx] [is-ptr %d]\n", reg_name, current_tb_pc, addr, mr->base, size, concrete_val, is_ptr);
            }
        }
        // trace_mem("[storeh] [reg %s] [pc 0x%lx] [addr 0x%lx] [reg-base 0x%lx] [size 0x%lx] [val %lx] [is-ptr %d]\n", reg_name, current_tb_pc, addr, mr->base, size, concrete_val, is_ptr);
    } else if (mem_trace) {
        trace_mem("[storeh-error] [pc %lx] [addr %lx] [size %lx] failed to detect memory region\n", current_tb_pc, addr, size);
    }

#if 0
    printf("Store %lu bytes at %lx\n", size, addr);
#endif

#if 0
    for (size_t i = 0; i < size; i++) {
        if (addr + i >= 0x8b1ba0 && addr + i < 0x8b1ba0 + 1) {
            printf("\nStoring (size=%lu, val=%lx) at %lx\n", size, concrete_val, addr + i);
        }
    }
#endif

    if (!symbolic_collection_active()) return;

#if SYMBOLIC_COSTANT_ACCESS
    uintptr_t norm_addr = (orig_addr / SLICE_SIZE) * SLICE_SIZE;
    uintptr_t hash_addr = HASH_ADDR(norm_addr);
    uintptr_t idx       = hash_addr % CONST_MAP_SIZE;
    uint8_t   status    = const_mem_map[idx].status;
    if (status == 0 && value_expr) {
        const_mem_map[idx].status = 2;
        const_mem_map[idx].base   = norm_addr;
    } else if (status == 1) {
#if 0
        if (norm_addr != const_mem_map[idx].base) {
            printf("Hash conflict: %lx vs %lx\n", norm_addr, const_mem_map[idx].base);
        }
        printf("Invalidating memory slice #%lu at 0x%lu used %u times\n", idx, norm_addr, const_mem_map[idx].used);
#endif
        const_mem_map[idx].status = 2;
    }
#endif

#if SYMBOLIC_INPUT_ACCESS
    if (addr >= input_start_addr && addr <= input_end_addr) {
        input_is_constant = 0;
    }
#endif

    if (addr_idx < TCG_MAX_TEMPS && s_temps[addr_idx]) {
        store_concretization(s_temps[addr_idx], orig_addr);
        if (!symbolic_collection_active()) return;
    }

    uintptr_t  l1_page_idx = addr >> (L1_PAGE_BITS + L2_PAGE_BITS);
    l2_page_t* l2_page     = s_memory.table.entries[l1_page_idx];
    if (l2_page == NULL) {
        if (value_expr == NULL) // early exit
            return;

        l2_page                             = g_malloc0(sizeof(l2_page_t));
        s_memory.table.entries[l1_page_idx] = l2_page;
    }

    uintptr_t  l2_page_idx = (addr >> L2_PAGE_BITS) & 0xFFFF;
    l3_page_t* l3_page     = l2_page->entries[l2_page_idx];
    if (l3_page == NULL) {
        if (value_expr == NULL) // early exit
            return;

        l3_page                       = g_malloc0(sizeof(l3_page_t));
        l2_page->entries[l2_page_idx] = l3_page;
    }

    uintptr_t l3_page_idx = addr & 0xFFFF;
    if (l3_page_idx + size > 1 << L3_PAGE_BITS) {
        qemu_multi_page_store(l2_page, l2_page_idx, l3_page, l3_page_idx, size, value_expr, 0);
        return;
    }

    if (value_expr == NULL) {
        for (size_t i = 0; i < size; i++) {
            l3_page->entries[l3_page_idx + i] = NULL;
#if 0
            if (addr + i >= 0x8b1ba0 && addr + i <= 0x8b1ba0 + 1) {
                printf("\nStoring concrete (size=%lu, val=%lx) at %lx+%lu\n", size, concrete_val, addr, i);
            }
#endif
        }
    } else {

        Expr* expr_a = value_expr;

        if (expr_a->opkind == DEPOSIT) {
            size_t deposit_len = CONST(expr_a->op3) >> 16;
            size_t deposit_pos = CONST(expr_a->op3) & 0xFFFF;

            if (deposit_pos == 0 && (deposit_len / 8) == size) {

                if (expr_a->op2_is_const) {
                    for (size_t i = 0; i < size; i++) {
                        l3_page->entries[l3_page_idx + i] = NULL;
                    }
                    return;
                } else {
                    if (size == 1 && expr_a->op2->opkind == ZEXT
                            && CONST(expr_a->op2->op2) == 8) {
                        l3_page->entries[l3_page_idx] = expr_a->op2->op1;
                        return;
                    } else {
                        expr_a = expr_a->op2;
                    }
                }
            }
        }

#if DEBUG_EXPR_CONSISTENCY
        if (!s_config.debug_fuzz_expr) {
            // printf("CONSISTENCY CHECK STORE for addr=%lx size=%lu\n", addr, size);
        }
        add_consistency_check(value_expr, concrete_val, size, SYMBOLIC_STORE);
#endif
#if VISIT_LINEARIZATION
    if (prev_loc) {
        if (!tb_is_symbolic) {
            visit_map[prev_loc] += 1;
        }
        if (visit_map[prev_loc] > VISIT_LINEARIZATION_TR) {
            for (size_t i = 0; i < size; i++) {
                l3_page->entries[l3_page_idx + i] = NULL;
            }
            // printf("Concretizing...\n");
            return; // early exit
        }
    }
#endif
#if LINEARIZATION
        uint64_t hash_addr = HASH_ADDR(addr) % MEMORY_BITMAP_SIZE;
        if (store_bitmap[hash_addr] < 10000) {
            store_bitmap[hash_addr] += 1;
#if 0
            if (store_bitmap[hash_addr] % 1000 == 0) {
                printf("Store at addr=%lx count=%u index=%lu\n", addr, store_bitmap[hash_addr], hash_addr);
            }
#endif
        } else {
            // linearization
            // printf("Concretizing store value\n");
            for (size_t i = 0; i < size; i++) {
                l3_page->entries[l3_page_idx + i] = NULL;
            }
            return;
        }
#endif
        for (size_t i = 0; i < size; i++) {
            size_t idx = (mem_op & MO_BE) ? size - i - 1 : i;

            if (expr_a->opkind == CONCAT8R) {
                Expr* e = expr_a;
                ssize_t nesting = i;
                while (nesting > 0) {
                    if (e->opkind != CONCAT8R) {
                        break;
                    }
                    nesting -= 1;
                    if (e->op1_is_const) {
                        e = NULL;
                        break;
                    } else {
                        e = e->op1;
                    }
                }
                if (nesting == 0) {
                    if (e && e->opkind == CONCAT8R) {
                        if (e->op2_is_const) {
                            e = NULL;
                        } else {
                            e = e->op2;
                        }
                    }
                    if(e == NULL || (e->opkind == EXTRACT8 && CONST(e->op2) == idx)) {
                        l3_page->entries[l3_page_idx + i] = e;
                        continue;
                    }
                }
            }

            Expr* e    = new_expr();
            if (e == NULL) return;
            e->opkind  = EXTRACT8;
            e->op1     = expr_a;
            e->op2     = (Expr*)idx;
            l3_page->entries[l3_page_idx + i] = e;
            // trace_mem("[tmplog] store symbolic [pc 0x%lx] [addr 0x%lx] [size 0x%lx] %p\n", current_tb_pc, addr, size, e);
            // printf("Storing byte at index %lu\n", i);
#if 0
            if (addr + i >= 0x8b1ba0 && addr + i < 0x8b1ba0 + 1) {
                printf("\nStoring at %lx (size=%lu) expression:\n", addr + i, size);
                printf("Index: %lu page=%p\n", l3_page_idx + i, l3_page);
                print_expr(e);
            }
#endif
        }
    }
}

static inline void qemu_store(TCGTemp* t_addr, TCGTemp* t_val, uintptr_t offset,
                              TCGMemOp mem_op, TCGOp* op_in,
                              TCGContext* tcg_ctx)
{
    SAVE_TEMPS_COUNT(tcg_ctx);

    assert((mem_op & MO_BE) == 0); // FixMe: extend to BE

    // number of bytes to store
    size_t size = get_mem_op_size(mem_op);

    TCGOp __attribute__((unused)) * op;

    // check whether val is concrete
    size_t   val_idx         = temp_idx(t_val);
    TCGTemp* t_val_expr_addr = new_non_conflicting_temp(TCG_TYPE_PTR);
    tcg_movi(t_val_expr_addr, (uintptr_t)&s_temps[val_idx], 0, op_in, NULL,
             tcg_ctx);

    TCGTemp* t_val_expr = new_non_conflicting_temp(TCG_TYPE_PTR);
    tcg_load_n(t_val_expr_addr, t_val_expr, 0, 1, 0, sizeof(uintptr_t), op_in,
               NULL, tcg_ctx);

    // get location where to store expression
    TCGTemp* t_l3_page_idx_addr;
    get_expr_addr_for_addr(t_addr, &t_l3_page_idx_addr, offset, size,
                           t_val_expr, op_in, tcg_ctx);

    // add_void_call_1(print_expr, t_val_expr, op_in, &op, tcg_ctx);

    TCGTemp* t_zero = new_non_conflicting_temp(TCG_TYPE_PTR);
    tcg_movi(t_zero, 0, 0, op_in, NULL, tcg_ctx);

    TCGLabel* label_end = gen_new_label();
    // early exit
    tcg_brcond(label_end, t_l3_page_idx_addr, t_zero, TCG_COND_EQ, 0, 0, op_in,
               NULL, tcg_ctx);

    TCGLabel* label_expr_is_not_concrete = gen_new_label();
    tcg_brcond(label_expr_is_not_concrete, t_val_expr, t_zero, TCG_COND_NE, 0,
               1, op_in, NULL, tcg_ctx);

    // write NULL expr for each byte to store
    for (size_t i = 0; i < size; i++) {
        // set Expr
        tcg_store_n(t_l3_page_idx_addr, t_val_expr, sizeof(Expr*) * i, 0, 0,
                    sizeof(void*), op_in, NULL, tcg_ctx);
    }

    tcg_br(label_end, op_in, NULL, tcg_ctx);

    tcg_set_label(label_expr_is_not_concrete, op_in, NULL, tcg_ctx);

    // write EXT8(expr, index) for each byte to store
    for (size_t i = 0; i < size; i++) {
        // build EXTRACT expr
        TCGTemp* t_new_expr = new_non_conflicting_temp(TCG_TYPE_PTR);
        // FixMe: pre-allocate size exprs outside the loop
        allocate_new_expr(t_new_expr, op_in, tcg_ctx, label_end);

        TCGTemp* t_opkind = new_non_conflicting_temp(TCG_TYPE_I64);
        tcg_movi(t_opkind, EXTRACT8, 0, op_in, NULL, tcg_ctx);
        tcg_store_n(t_new_expr, t_opkind, offsetof(Expr, opkind), 0, 1,
                    sizeof(uint8_t), op_in, NULL, tcg_ctx);

        tcg_store_n(t_new_expr, t_val_expr, offsetof(Expr, op1), 0,
                    i == size - 1, sizeof(Expr*), op_in, NULL, tcg_ctx);

        TCGTemp* t_index = new_non_conflicting_temp(TCG_TYPE_I64);
        tcg_movi(t_index, size - i - 1, 0, op_in, NULL, tcg_ctx);
        tcg_store_n(t_new_expr, t_index, offsetof(Expr, op2), 0, 1,
                    sizeof(Expr*), op_in, NULL, tcg_ctx);

        // add_void_call_1(print_expr, t_new_expr, op_in, &op, tcg_ctx);
        // mark_insn_as_instrumentation(op);

        // set Expr
        size_t idx = (mem_op & MO_BE) ? i : size - i - 1;
        tcg_store_n(t_l3_page_idx_addr, t_new_expr, sizeof(Expr*) * idx,
                    i == size - 1, 1, sizeof(void*), op_in, NULL, tcg_ctx);
    }

    tcg_set_label(label_end, op_in, NULL, tcg_ctx);

    CHECK_TEMPS_COUNT(tcg_ctx);
}

static inline void qemu_extend_helper(uintptr_t packed_idx
#if DEBUG_EXPR_CONSISTENCY
                                        , uintptr_t val
#endif
                                        )
{
    if (!symbolic_collection_active()) return;
    uintptr_t out_idx = UNPACK_0(packed_idx);
    uintptr_t a_idx   = UNPACK_1(packed_idx);
    uintptr_t extkind = UNPACK_2(packed_idx);

    if (s_temps[a_idx] == NULL) {
        s_temps[out_idx] = NULL;
        return;
    }

    uint8_t   opkind;
    uintptr_t opkind_const_param;
    switch (extkind) {
        case ZEXT_8:
            opkind             = ZEXT;
            opkind_const_param = 8;
            break;
        case ZEXT_16:
            opkind             = ZEXT;
            opkind_const_param = 16;
            break;
        case ZEXT_32:
            opkind             = ZEXT;
            opkind_const_param = 32;
            break;
        case SEXT_8:
            opkind             = SEXT;
            opkind_const_param = 8;
            break;
        case SEXT_16:
            opkind             = SEXT;
            opkind_const_param = 16;
            break;
        case SEXT_32:
            opkind             = SEXT;
            opkind_const_param = 32;
            break;
        default:
            tcg_abort();
    }

#if DEBUG_EXPR_CONSISTENCY
    if (s_temps[a_idx]) {
        add_consistency_check(s_temps[a_idx], val, 8, ZEXT);
    }
#endif

    if (!symbolic_collection_active() || s_temps[a_idx] == NULL) {
        s_temps[out_idx] = NULL;
        return;
    }
    if (s_temps[a_idx]->opkind == opkind
            && CONST(s_temps[a_idx]->op2) <= opkind_const_param) {
        s_temps[out_idx] = s_temps[a_idx];
        return;
    }

    if (opkind == SEXT && s_temps[a_idx]->opkind == ZEXT
            && CONST(s_temps[a_idx]->op2) < opkind_const_param) {
        s_temps[out_idx] = s_temps[a_idx];
        return;
    }

    Expr* expr_a = s_temps[a_idx];
    if (opkind == SEXT && expr_a->opkind == ZEXT
            && CONST(expr_a->op2) == opkind_const_param) {
        expr_a = expr_a->op1;
    }

    if (expr_a->opkind == DEPOSIT &&
            opkind_const_param == 0x8 &&
            CONST(expr_a->op3) == 0x80000) {
        if (expr_a->op2_is_const) {
            s_temps[out_idx] = NULL;
        } else {
            s_temps[out_idx] = expr_a->op2;
        }
        return;
    }

    Expr* e   = new_expr();
    if (e == NULL) return;
    e->opkind = opkind;
    e->op1    = expr_a;
    SET_EXPR_CONST_OP(e->op2, e->op2_is_const, opkind_const_param);
    s_temps[out_idx] = e;
}

static inline void extend(TCGTemp* t_op_to, TCGTemp* t_op_from,
                          EXTENDKIND extkind, TCGOp* op_in, TCGContext* tcg_ctx)
{
    SAVE_TEMPS_COUNT(tcg_ctx);

    size_t to   = temp_idx(t_op_to);
    size_t from = temp_idx(t_op_from);

    TCGOp* op;
#if 0
    tcg_print_const_str("Zero-extending", op_in, &op, tcg_ctx);
    //mark_insn_as_instrumentation(op);
#endif

    // check whether t_op_from is concrete
    TCGTemp* t_from = new_non_conflicting_temp(TCG_TYPE_PTR);
    tcg_movi(t_from, (uintptr_t)&s_temps[from], 0, op_in, NULL, tcg_ctx);
    tcg_load_n(t_from, t_from, 0, 0, 0, sizeof(uintptr_t), op_in, NULL,
               tcg_ctx);

    TCGTemp* t_zero = new_non_conflicting_temp(TCG_TYPE_PTR);
    tcg_movi(t_zero, 0, 0, op_in, NULL, tcg_ctx);

    TCGTemp* t_out = new_non_conflicting_temp(TCG_TYPE_PTR);
    tcg_mov(
        t_out, t_from, 0, 0, op_in, NULL,
        tcg_ctx); // this is needed since we need to always overide t_to expr

    TCGLabel* label_op_is_const = gen_new_label();
    tcg_brcond(label_op_is_const, t_from, t_zero, TCG_COND_EQ, 0, 1, op_in,
               NULL, tcg_ctx);

    // create a ZEXT 32 expr

    allocate_new_expr_conditional(t_out, op_in, tcg_ctx, label_op_is_const);

    tcg_store_n(t_out, t_from, offsetof(Expr, op1), 0, 1, sizeof(uintptr_t),
                op_in, &op, tcg_ctx);
    set_conditional_instrumentation_label(op, label_op_is_const->id);

    uint8_t   opkind;
    uintptr_t opkind_const_param;
    switch (extkind) {
        case ZEXT_8:
            opkind             = ZEXT;
            opkind_const_param = 8;
            break;
        case ZEXT_16:
            opkind             = ZEXT;
            opkind_const_param = 16;
            break;
        case ZEXT_32:
            opkind             = ZEXT;
            opkind_const_param = 32;
            break;
        case SEXT_8:
            opkind             = SEXT;
            opkind_const_param = 8;
            break;
        case SEXT_16:
            opkind             = SEXT;
            opkind_const_param = 16;
            break;
        case SEXT_32:
            opkind             = SEXT;
            opkind_const_param = 32;
            break;
        default:
            tcg_abort();
    }

    TCGTemp* t_opkind = new_non_conflicting_temp(TCG_TYPE_I64);
    tcg_movi(t_opkind, opkind, 0, op_in, &op, tcg_ctx);
    set_conditional_instrumentation_label(op, label_op_is_const->id);
    tcg_store_n(t_out, t_opkind, offsetof(Expr, opkind), 0, 1, sizeof(uint8_t),
                op_in, &op, tcg_ctx);
    set_conditional_instrumentation_label(op, label_op_is_const->id);

    TCGTemp* t_const_param = new_non_conflicting_temp(TCG_TYPE_PTR);
    tcg_movi(t_const_param, opkind_const_param, 0, op_in, &op, tcg_ctx);
    set_conditional_instrumentation_label(op, label_op_is_const->id);
    tcg_store_n(t_out, t_const_param, offsetof(Expr, op2), 0, 1, sizeof(Expr*),
                op_in, &op, tcg_ctx);
    set_conditional_instrumentation_label(op, label_op_is_const->id);

    TCGTemp* t_one = new_non_conflicting_temp(TCG_TYPE_PTR);
    tcg_movi(t_one, 1, 0, op_in, &op, tcg_ctx);
    set_conditional_instrumentation_label(op, label_op_is_const->id);
    tcg_store_n(t_out, t_one, offsetof(Expr, op2_is_const), 0, 1,
                sizeof(uint8_t), op_in, &op, tcg_ctx);
    set_conditional_instrumentation_label(op, label_op_is_const->id);

    // add_void_call_1(print_expr, t_out, op_in, &op, tcg_ctx);
    // mark_insn_as_instrumentation(op);

    tcg_set_label(label_op_is_const, op_in, NULL, tcg_ctx);

    // overide t_op_to expr
    TCGTemp* t_to = new_non_conflicting_temp(TCG_TYPE_PTR);
    tcg_movi(t_to, (uintptr_t)&s_temps[to], 0, op_in, NULL, tcg_ctx);
    tcg_store_n(t_to, t_out, 0, 1, 1, sizeof(uintptr_t), op_in, NULL, tcg_ctx);

    CHECK_TEMPS_COUNT(tcg_ctx);
}

static inline void mark_temp_as_in_use(TCGTemp* t)
{
    size_t idx = temp_idx(t);
    assert(idx < TCG_MAX_TEMPS);
    used_temps_idxs[idx] = 1;
}

static inline void mark_temp_as_free(TCGTemp* t)
{
    size_t idx = temp_idx(t);
    assert(idx < TCG_MAX_TEMPS);
    used_temps_idxs[idx] = 0;
}

static inline OPKIND get_opkind(TCGOpcode opc)
{
    switch (opc) {
        case INDEX_op_add_i64:;
            return ADD;
        case INDEX_op_sub_i32:
        case INDEX_op_sub_i64:
            return SUB;
        case INDEX_op_mul_i32:
        case INDEX_op_mul_i64:
            return MUL;
        case INDEX_op_div_i64:
            return DIV;
        case INDEX_op_divu_i64:
            return DIVU;
        case INDEX_op_rem_i64:
            return REM;
        case INDEX_op_remu_i64:
            return REMU;
        case INDEX_op_and_i64:
            return AND;
        case INDEX_op_or_i32:
        case INDEX_op_or_i64:
            return OR;
        case INDEX_op_xor_i64:
            return XOR;
        case INDEX_op_shl_i64:
            return SHL;
        case INDEX_op_shr_i64:
            return SHR;
        case INDEX_op_sar_i32:
        case INDEX_op_sar_i64:
            return SAR;
        case INDEX_op_rotl_i32:
        case INDEX_op_rotl_i64:
            return ROTL;
        case INDEX_op_rotr_i32:
        case INDEX_op_rotr_i64:
            return ROTR;
        case INDEX_op_ctz_i64:
            return CTZ;
        case INDEX_op_clz_i64:
            return CLZ;
        case INDEX_op_neg_i64:
            return NEG;
        case INDEX_op_not_i64:
            return NOT;
        case INDEX_op_muls2_i64:
        case INDEX_op_muls2_i32:
            return MUL;
        case INDEX_op_mulu2_i64:
        case INDEX_op_mulu2_i32:
            return MULU;
        case INDEX_op_bswap32_i64:
        case INDEX_op_bswap64_i64:
            return BSWAP;
        case INDEX_op_andc_i64:
            return ANDC;
        default:
            tcg_abort();
    }
}

static inline OPKIND get_opkind_from_cond(TCGCond cond)
{
    switch (cond) {
        case TCG_COND_NEVER:;
            tcg_abort();
        case TCG_COND_ALWAYS:
            tcg_abort();

        case TCG_COND_EQ:
            return EQ;
        case TCG_COND_NE:
            return NE;

        case TCG_COND_LT:
            return LT;
        case TCG_COND_LE:
            return LE;
        case TCG_COND_GE:
            return GE;
        case TCG_COND_GT:
            return GT;

        case TCG_COND_LTU:
            return LTU;
        case TCG_COND_LEU:
            return LEU;
        case TCG_COND_GEU:
            return GEU;
        case TCG_COND_GTU:
            return GTU;

        default:
            tcg_abort();
    }
}

static inline OPKIND get_opkind_from_neg_cond(TCGCond cond)
{
    switch (cond) {
        case TCG_COND_NEVER:;
            tcg_abort();
        case TCG_COND_ALWAYS:
            tcg_abort();

        case TCG_COND_EQ:
            return NE;
        case TCG_COND_NE:
            return EQ;

        case TCG_COND_LT:
            return GE;
        case TCG_COND_LE:
            return GT;
        case TCG_COND_GE:
            return LT;
        case TCG_COND_GT:
            return LE;

        case TCG_COND_LTU:
            return GEU;
        case TCG_COND_LEU:
            return GTU;
        case TCG_COND_GEU:
            return LTU;
        case TCG_COND_GTU:
            return LEU;

        default:
            tcg_abort();
    }
}

static inline void print_pi(void)
{
    if (!path_constraints)
        printf("\nPath constraints: true\n\n");
    else {
        printf("\nPath constraints:\n");
        print_expr(path_constraints);
        printf("\n");
    }
}

static TCGCond check_branch_cond_helper(uintptr_t a, uintptr_t b, TCGCond cond)
{
    switch (cond) {
        case TCG_COND_NEVER:;
            tcg_abort();
        case TCG_COND_ALWAYS:
            tcg_abort();
        //
        case TCG_COND_EQ:
            if (a == b)
                return TCG_COND_EQ;
            else
                return TCG_COND_NE;
        case TCG_COND_NE:
            if (a != b)
                return TCG_COND_NE;
            else
                return TCG_COND_EQ;
        //
        case TCG_COND_LT:
            if (((intptr_t)a) < ((intptr_t)b))
                return TCG_COND_LT;
            else
                return TCG_COND_GE;
        case TCG_COND_LE:
            if (((intptr_t)a) <= ((intptr_t)b))
                return TCG_COND_LE;
            else
                return TCG_COND_GT;
        case TCG_COND_GE:
            if (((intptr_t)a) >= ((intptr_t)b))
                return TCG_COND_GE;
            else
                return TCG_COND_LT;
        case TCG_COND_GT:
            if (((intptr_t)a) > ((intptr_t)b))
                return TCG_COND_GT;
            else
                return TCG_COND_LE;
        //
        case TCG_COND_LTU:
            if (a < b)
                return TCG_COND_LTU;
            else
                return TCG_COND_GEU;
        case TCG_COND_LEU:
            if (a <= b)
                return TCG_COND_LEU;
            else
                return TCG_COND_GTU;
        case TCG_COND_GTU:
            if (a > b)
                return TCG_COND_GTU;
            else
                return TCG_COND_LEU;
        case TCG_COND_GEU:
            if (a >= b)
                return TCG_COND_GEU;
            else
                return TCG_COND_LTU;
        //
        default:
            tcg_abort();
    }
}

static void setcond_helper(uintptr_t a, uintptr_t b, uintptr_t cond,
                           uintptr_t out_idx, uintptr_t a_idx, uintptr_t b_idx)
{
    if (!symbolic_collection_active()) return;
    Expr* expr_a = s_temps[a_idx];
    Expr* expr_b = s_temps[b_idx];
    if (expr_a == NULL && expr_b == NULL) {
        s_temps[out_idx] = NULL;
        return; // early exit
    }

    Expr* setcond_expr   = new_expr();
    if (setcond_expr == NULL) return;
    setcond_expr->opkind = get_opkind_from_cond(cond);

    if (expr_a)
        setcond_expr->op1 = expr_a;
    else {
        setcond_expr->op1          = (Expr*)(uintptr_t)a;
        setcond_expr->op1_is_const = 1;
    }

    if (expr_b)
        setcond_expr->op2 = expr_b;
    else {
        setcond_expr->op2          = (Expr*)(uintptr_t)b;
        setcond_expr->op2_is_const = 1;
    }

    s_temps[out_idx] = setcond_expr;
}

#if LINEARIZATION
static uint16_t branch_addr_bitmap[MEMORY_BITMAP_SIZE] = { 0 };
#endif

static inline void branch_helper_internal(uintptr_t a, uintptr_t b,
                                          uintptr_t cond, Expr* expr_a,
                                          Expr* expr_b, size_t size,
                                          uintptr_t pc, uintptr_t addr_to)
{
    if (!symbolic_collection_active()) return;
#if 1
    if (mode > 0) {
        return;
    }
#endif

#if LINEARIZATION
    if (pc > 0) {
        uint64_t hash_pc = HASH_ADDR(pc) % MEMORY_BITMAP_SIZE;
        if (branch_addr_bitmap[hash_pc] < 500) {
            branch_addr_bitmap[hash_pc] += 1;
        } else {
            // linearization
            return;
        }
    }
#endif

    Query *branch_query = query_reserve();
    if (branch_query == NULL) return;

    Expr*   branch_expr = new_expr();
    if (branch_expr == NULL) return;
    TCGCond sat_cond    = check_branch_cond_helper(a, b, cond);
    branch_expr->opkind = get_opkind_from_cond(sat_cond);
    SET_EXPR_OP(branch_expr->op1, branch_expr->op1_is_const, expr_a, a);
    SET_EXPR_OP(branch_expr->op2, branch_expr->op2_is_const, expr_b, b);
    branch_expr->op3 = (Expr*)size;

#if 1
    branch_query->query = branch_expr;
    branch_query->address = pc;
#if BRANCH_COVERAGE == QSYM
    branch_query->args8.arg0 = cond == sat_cond; // taken?
    branch_query->args8.arg1 = (pc > symbolic_end_code || pc < symbolic_start_code); // library?
#elif BRANCH_COVERAGE == AFL
    branch_query->args64 = addr_to;
#elif BRANCH_COVERAGE == FUZZOLIC

    uintptr_t addr_to_jump = cond == sat_cond ? pc : addr_to;
    uint16_t  next_loc     = (addr_to_jump >> 4) ^ (addr_to_jump << 8);
    next_loc &= BRANCH_BITMAP_SIZE - 1;

    uintptr_t index = (next_loc ^ prev_loc
#if SYMBOLIC_CALLSTACK_INSTRUMENTATION
                       ^ callstack.hash
#endif
    );
    index &= BRANCH_BITMAP_SIZE - 1;

    branch_query->args16.index = index;
    branch_query->args16.count = virgin_bitmap[index];

    // inverse branch direction (the one that is taken)

    addr_to_jump = cond == sat_cond ? addr_to : pc;
    next_loc     = (addr_to_jump >> 4) ^ (addr_to_jump << 8);
    next_loc &= BRANCH_BITMAP_SIZE - 1;

    index = (next_loc ^ prev_loc
#if SYMBOLIC_CALLSTACK_INSTRUMENTATION
             ^ callstack.hash
#endif
    );
    index &= BRANCH_BITMAP_SIZE - 1;

    branch_query->args16.index_inv = index;
    branch_query->args16.count_inv = virgin_bitmap[index];
#endif
    (void)query_commit(branch_query, current_tb_pc,
                       "branch_helper_internal", true);
#endif
    assert(next_query < query_queue + EXPR_QUERY_CAPACITY);

    // printf("Submitted a query\n");
    // uintptr_t query_id = next_query - queue_query;
    // if (query_id > 0 && query_id % 1000 == 0)
    //    printf("Submitted %ld queries\n", query_id);
#if 0
    printf("Branch at %lx [%lu]\n", pc, GET_QUERY_IDX(next_query - 1));
    print_expr(branch_expr);
    if (0 && GET_QUERY_IDX(next_query) > 100) {
        tcg_abort();
    }
#endif
}

static void branch_helper(uintptr_t a, uintptr_t b, uintptr_t cond,
                          uintptr_t packed_idx, uintptr_t pc, uintptr_t addr_to)
{
    size_t a_idx = UNPACK_0(packed_idx);
    size_t b_idx = UNPACK_1(packed_idx);
    size_t size  = UNPACK_2(packed_idx);

    Expr* expr_a = s_temps[a_idx];
    Expr* expr_b = s_temps[b_idx];
    if (expr_a == NULL && expr_b == NULL)
        return; // early exit

#if 0
if (0x400127c2b1 == current_tb_pc) {
    printf("Branch at 0x%lx %lu %s %lu\n", pc, a_idx, opkind_to_str(get_opkind_from_cond(cond)), b_idx);
    print_expr(expr_a);
    print_expr(expr_b);
}
    // print_temp(a_idx);
    // print_temp(b_idx);
#endif

#if DEBUG_EXPR_CONSISTENCY
    if (expr_a) {
        add_consistency_check(expr_a, a, size == 0 ? 8 : size, CMP_EQ);
    }
    if (expr_b) {
        add_consistency_check(expr_b, b, size == 0 ? 8 : size, CMP_EQ);
    }
#endif

    branch_helper_internal(a, b, cond, expr_a, expr_b, size, pc, addr_to);

#if 0
    // if (pc == 0x44B557) {
    if (GET_QUERY_IDX(next_query) > 0) {
        tcg_abort();
    }
#endif
}

static void cmov_helper(uintptr_t a, uintptr_t b, uintptr_t cond,
                          uintptr_t packed_idx, uintptr_t pc, uintptr_t addr_to)
{
    size_t a_idx = UNPACK_0(packed_idx);
    size_t b_idx = UNPACK_1(packed_idx);
    size_t size  = UNPACK_2(packed_idx);

    Expr* expr_a = s_temps[a_idx];
    Expr* expr_b = s_temps[b_idx];
    if (expr_a == NULL && expr_b == NULL)
        return; // early exit

    branch_helper_internal(a, b, cond, expr_a, expr_b, size, pc, addr_to);

#if BRANCH_COVERAGE == FUZZOLIC
    TCGCond sat_cond = check_branch_cond_helper(a, b, cond);
    uintptr_t addr_to_jump = cond == sat_cond ? addr_to : pc;
    uint16_t next_loc     = (addr_to_jump >> 4) ^ (addr_to_jump << 8);
    next_loc &= BRANCH_BITMAP_SIZE - 1;

    uintptr_t index = (next_loc ^ prev_loc
#if SYMBOLIC_CALLSTACK_INSTRUMENTATION
             ^ callstack.hash
#endif
    );
    index &= BRANCH_BITMAP_SIZE - 1;
    if (virgin_bitmap[index] < 255) {
        virgin_bitmap[index]++;
    }
    prev_loc = next_loc >> 1;
#endif
}

static inline void branch(TCGTemp* t_op_a, TCGTemp* t_op_b, TCGCond cond,
                          TCGOp* op_in, TCGContext* tcg_ctx)
{
    SAVE_TEMPS_COUNT(tcg_ctx);

    // check if both t_op_a and t_op_b are concrete
    // if this is true, skip any further work

    size_t op_a_idx = temp_idx(t_op_a);
    size_t op_b_idx = temp_idx(t_op_b);

    TCGTemp* t_a = new_non_conflicting_temp(TCG_TYPE_PTR);
    tcg_movi(t_a, (uintptr_t)&s_temps[op_a_idx], 0, op_in, NULL, tcg_ctx);
    tcg_load_n(t_a, t_a, 0, 0, 0, sizeof(uintptr_t), op_in, NULL, tcg_ctx);

    TCGTemp* t_b = new_non_conflicting_temp(TCG_TYPE_PTR);
    tcg_movi(t_b, (uintptr_t)&s_temps[op_b_idx], 0, op_in, NULL, tcg_ctx);
    tcg_load_n(t_b, t_b, 0, 0, 0, sizeof(uintptr_t), op_in, NULL, tcg_ctx);

    TCGTemp* t_a_or_b = new_non_conflicting_temp(TCG_TYPE_PTR);
    tcg_binop(t_a_or_b, t_a, t_b, 0, 0, 0, OR, op_in, NULL, tcg_ctx);

    TCGTemp* t_zero = new_non_conflicting_temp(TCG_TYPE_I64);
    tcg_movi(t_zero, 0, 0, op_in, NULL, tcg_ctx); // ToDo: make this smarter

    TCGLabel* label_both_concrete = gen_new_label();
    tcg_brcond(label_both_concrete, t_a_or_b, t_zero, TCG_COND_EQ, 1, 0, op_in,
               NULL, tcg_ctx);
    tcg_temp_free_internal(t_a_or_b);

#if 0
    add_void_call_0(print_pi, op_in, &op, tcg_ctx);
    mark_insn_as_instrumentation(op);
#endif

    // one of them is symbolic, build the expression

    // allocate expr for t_out
    TCGTemp* t_out = new_non_conflicting_temp(TCG_TYPE_I64);
    allocate_new_expr(
        t_out, op_in,
        tcg_ctx, label_both_concrete);

    // set expr opkind
    TCGTemp* t_opkind = new_non_conflicting_temp(TCG_TYPE_I64);
    OPKIND   opkind   = get_opkind_from_cond(cond);
    tcg_movi(t_opkind, opkind, 0, op_in, NULL, tcg_ctx);
    OPKIND   opkind_neg   = get_opkind_from_neg_cond(cond);
    TCGTemp* t_opkind_neg = new_non_conflicting_temp(TCG_TYPE_I64);
    tcg_movi(t_opkind_neg, opkind_neg, 0, op_in, NULL, tcg_ctx);
    TCGTemp* t_opkind_actual = new_non_conflicting_temp(TCG_TYPE_I64);
    MARK_TEMP_AS_ALLOCATED(t_op_a);
    MARK_TEMP_AS_ALLOCATED(t_op_b);
    tcg_cmov(t_opkind_actual, t_op_a, t_op_b, t_opkind, t_opkind_neg, cond, 0,
             0, 0, 1, 1, op_in, NULL, tcg_ctx);
    MARK_TEMP_AS_NOT_ALLOCATED(t_op_a);
    MARK_TEMP_AS_NOT_ALLOCATED(t_op_b);
    tcg_store_n(t_out, t_opkind_actual, offsetof(Expr, opkind), 0, 1,
                sizeof(uint8_t), op_in, NULL, tcg_ctx);
    tcg_temp_free_internal(t_opkind);

    // if t_a is concrete, then store its concrete value into t_out expr

    TCGTemp* t_one = new_non_conflicting_temp(TCG_TYPE_I64);
    tcg_movi(t_one, 1, 0, op_in, NULL, tcg_ctx);

    TCGLabel* label_ta_not_concrete = gen_new_label();
    tcg_brcond(label_ta_not_concrete, t_a, t_zero, TCG_COND_NE, 0, 0, op_in,
               NULL, tcg_ctx);

    MARK_TEMP_AS_ALLOCATED(t_op_a);
    tcg_mov(t_a, t_op_a, 0, 0, op_in, NULL, tcg_ctx);
    MARK_TEMP_AS_NOT_ALLOCATED(t_op_a);

    tcg_store_n(t_out, t_one, offsetof(Expr, op1_is_const), 0, 0,
                sizeof(uint8_t), op_in, NULL, tcg_ctx);

    tcg_set_label(label_ta_not_concrete, op_in, NULL, tcg_ctx);

    tcg_store_n(t_out, t_a, offsetof(Expr, op1), 0, 1, sizeof(uintptr_t), op_in,
                NULL, tcg_ctx);
    tcg_temp_free_internal(t_a);

    // if t_b is concrete, then store its concrete value into t_out expr

    TCGLabel* label_tb_not_concrete = gen_new_label();
    tcg_brcond(label_tb_not_concrete, t_b, t_zero, TCG_COND_NE, 0, 1, op_in,
               NULL, tcg_ctx);
    tcg_temp_free_internal(t_zero);

    MARK_TEMP_AS_ALLOCATED(t_op_b);
    tcg_mov(t_b, t_op_b, 0, 0, op_in, NULL, tcg_ctx);
    MARK_TEMP_AS_NOT_ALLOCATED(t_op_b);

    tcg_store_n(t_out, t_one, offsetof(Expr, op2_is_const), 0, 1,
                sizeof(uint8_t), op_in, NULL, tcg_ctx);
    tcg_temp_free_internal(t_one);

    tcg_set_label(label_tb_not_concrete, op_in, NULL, tcg_ctx);

    tcg_store_n(t_out, t_b, offsetof(Expr, op2), 0, 1, sizeof(uintptr_t), op_in,
                NULL, tcg_ctx);
    tcg_temp_free_internal(t_b);

#if 0
    tcg_print_const_str("Branch cond expr", op_in, &op, tcg_ctx);
    mark_insn_as_instrumentation(op);
    add_void_call_1(print_expr, t_out, op_in, &op, tcg_ctx);
    mark_insn_as_instrumentation(op);
    tcg_print_const_str("Branch cond DONE", op_in, &op, tcg_ctx);
    mark_insn_as_instrumentation(op);
#endif

    // build the new expr for path_constraints: t_out AND path_constraints

    TCGTemp* t_new_pi_expr = new_non_conflicting_temp(TCG_TYPE_I64);
    allocate_new_expr(
        t_new_pi_expr, op_in,
        tcg_ctx, label_both_concrete);

    t_opkind = new_non_conflicting_temp(TCG_TYPE_I64);
    tcg_movi(t_opkind, AND, 0, op_in, NULL, tcg_ctx);
    tcg_store_n(t_new_pi_expr, t_opkind, offsetof(Expr, opkind), 0, 1,
                sizeof(uint8_t), op_in, NULL, tcg_ctx);
    tcg_temp_free_internal(t_opkind);

    TCGTemp* t_pi_addr = new_non_conflicting_temp(TCG_TYPE_PTR);
    tcg_movi(t_pi_addr, (uintptr_t)&path_constraints, 0, op_in, NULL, tcg_ctx);

    tcg_store_n(t_new_pi_expr, t_out, offsetof(Expr, op1), 0, 1,
                sizeof(uintptr_t), op_in, NULL, tcg_ctx);
    tcg_temp_free_internal(t_out);

    TCGTemp* t_old_pi_expr = new_non_conflicting_temp(TCG_TYPE_PTR);
    tcg_load_n(t_pi_addr, t_old_pi_expr, 0, 0, 0, sizeof(uintptr_t), op_in,
               NULL, tcg_ctx);
    tcg_store_n(t_new_pi_expr, t_old_pi_expr, offsetof(Expr, op2), 0, 1,
                sizeof(uintptr_t), op_in, NULL, tcg_ctx);
    tcg_temp_free_internal(t_old_pi_expr);

    tcg_store_n(t_pi_addr, t_new_pi_expr, 0, 1, 1, sizeof(uintptr_t), op_in,
                NULL, tcg_ctx);
    tcg_temp_free_internal(t_new_pi_expr);
    tcg_temp_free_internal(t_pi_addr);

#ifdef SYMBOLIC_DEBUG
    TCGOp* op;
    add_void_call_0(print_pi, op_in, &op, tcg_ctx);
    mark_insn_as_instrumentation(op);
#endif

    tcg_set_label(label_both_concrete, op_in, NULL, tcg_ctx);

    CHECK_TEMPS_COUNT(tcg_ctx);
}

static Expr** get_expr_addr(uintptr_t addr, size_t size, uint8_t allocate,
                            size_t* n_overflow_bytes);

static void validate_input_span(intptr_t offset, uintptr_t addr, size_t size)
{
    /* The external solver reserves IDs starting at MAX_INPUT_SIZE for
     * symbolic accesses. Reject the entire span before publishing any byte;
     * local collection needs only a representable next file offset. */
    const intptr_t input_limit = s_config.no_external_solver ? INTPTR_MAX : MAX_INPUT_SIZE;
    const uintptr_t shadow_limit = (uintptr_t)1 << (L1_PAGE_BITS + L2_PAGE_BITS + L3_PAGE_BITS);
    if (offset < 0 || offset > input_limit || size > (size_t)(input_limit - offset) ||
        addr >= shadow_limit || size > shadow_limit - addr) {
        fprintf(stderr, "[symbolic] [input-range-error] [offset %ld] "
                "[size %zu] [addr 0x%lx]\n", offset, size, addr);
        exit(EXIT_FAILURE);
    }
}

static inline void read_from_input(intptr_t offset, uintptr_t addr, size_t size)
{
    if (size == 0 || !symbolic_collection_active()) return;
    validate_input_span(offset, addr, size);
    if (symbolic_mode == 0) {
        symbolic_mode = 1;
    }
    if (binradar_tracer_debug_enabled()) {
        printf("Reading %lu bytes from input at 0x%lx. Storing them at addr 0x%lx\n",
               size, offset, addr);
    }

#if SYMBOLIC_INPUT_ACCESS
    input_start_addr = addr;
    input_end_addr = addr + size - 1;
    input_offset = offset;
    input_is_constant = 1;
#endif

    while (size > 0) {
        /* Resolve both upper indexes again even across a 4-GiB boundary. */
        size_t remaining;
        Expr** entries = get_expr_addr(addr, size, 1, &remaining);
        size_t bytes_in_page = size - remaining;
        size = remaining;

        for (size_t i = 0; i < bytes_in_page; i++) {
            /* Large files and nonzero mmap offsets may exceed the hot byte
             * cache. The byte identity remains its actual file offset. */
            Expr* e_byte = (uintptr_t)offset < MAX_INPUT_SIZE ? input_exprs[offset] : NULL;
            if (e_byte == NULL) {
                e_byte              = new_expr();
                if (e_byte == NULL) return;
                e_byte->opkind      = IS_SYMBOLIC;
                e_byte->op1         = (Expr*)(offset); // ID
                e_byte->op2         = (Expr*)1;        // number of bytes
                if ((uintptr_t)offset < MAX_INPUT_SIZE) input_exprs[offset] = e_byte;

                // printf("Input byte %lu: %x\n", offset, *((uint8_t*)addr));
            }
            entries[i] = e_byte;

#if SYMBOLIC_COSTANT_ACCESS
            uintptr_t norm_addr = (addr / SLICE_SIZE) * SLICE_SIZE;
            uintptr_t hash_addr = HASH_ADDR(norm_addr);
            uintptr_t idx       = hash_addr % CONST_MAP_SIZE;
            uint8_t   status    = const_mem_map[idx].status;
            if (status == 0) {
                const_mem_map[idx].status = 2;
                const_mem_map[idx].base   = norm_addr;
            } else if (status == 1) {
                const_mem_map[idx].status = 2;
            }
#endif

            addr += 1;
            offset += 1;
        }
    }
}

void symbolic_publish_collection_status(SymbolicCollectionStopReason reason,
                                        int64_t query_cursor,
                                        int64_t expr_cursor)
{
    if (query_cursor < 1 || query_cursor >= EXPR_QUERY_CAPACITY ||
        expr_cursor < 0 || expr_cursor > EXPR_POOL_CAPACITY ||
        reason > SYMBOLIC_COLLECTION_EXPR_CAPACITY ||
        (reason == SYMBOLIC_COLLECTION_QUERY_CAPACITY &&
         query_cursor != EXPR_QUERY_CAPACITY - 1)) {
        tcg_abort();
    }
    bool complete = reason == SYMBOLIC_COLLECTION_COMPLETE;
    const char *reason_name = symbolic_collection_reason_name(reason);
    size_t queries = (size_t)query_cursor - 1;
    size_t expr_bytes = (size_t)expr_cursor * sizeof(Expr);
    const char *status_path = getenv("SYMBOLIC_COLLECTION_STATUS_FILE");
    if (status_path != NULL && status_path[0] != '\0') {
        char status[512];
        int length = snprintf(status, sizeof(status),
            "{\"version\":1,\"complete\":%s,\"reason\":\"%s\","
            "\"queries\":%zu,\"expr_bytes\":%zu,\"query_capacity\":%u,"
            "\"expr_capacity_bytes\":%zu}\n",
            complete ? "true" : "false", reason_name, queries, expr_bytes,
            EXPR_QUERY_CAPACITY, sizeof(Expr) * (size_t)EXPR_POOL_CAPACITY);
        GError *error = NULL;
        if (length < 0 || (size_t)length >= sizeof(status) ||
            !g_file_set_contents(status_path, status, length, &error)) {
            log_msg("[symbolic] [collection-error] [reason status-publication] "
                    "[detail %s]\n", error != NULL ? error->message : "size");
            g_clear_error(&error);
            exit(EXIT_FAILURE);
        }
    }
    log_msg("[symbolic] [collection] [version 1] [complete %u] [reason %s] "
            "[queries %zu] [expr-bytes %zu] [query-capacity %u] "
            "[expr-capacity-bytes %zu]\n", complete, reason_name, queries,
            expr_bytes, EXPR_QUERY_CAPACITY,
            sizeof(Expr) * (size_t)EXPR_POOL_CAPACITY);
}

static int finalization_done;
static void end_symbolic_mode(void)
{
    if (collection_stop_reason == SYMBOLIC_COLLECTION_REPLAY_OBSERVATION) return;
    if (finalization_done) return;

    uintptr_t cursor = (uintptr_t)next_query;
    uintptr_t start = (uintptr_t)(query_queue + 1);
    uintptr_t terminal =
        (uintptr_t)(query_queue + EXPR_QUERY_CAPACITY - 1);
    if (cursor < start || cursor > terminal ||
        (cursor - start) % sizeof(Query) != 0) {
        tcg_abort();
    }
    check_pool_expr_capacity(0);
    size_t queries = (cursor - start) / sizeof(Query);
    size_t expr_bytes = (uintptr_t)next_free_expr - (uintptr_t)pool;
    bool complete = collection_stop_reason == SYMBOLIC_COLLECTION_COMPLETE;

    /* next_query names the first uncommitted slot.  Overwrite any reservation
     * interrupted by expression exhaustion; never publish that partial query. */
    memset(next_query, 0, sizeof(*next_query));
    next_query->address = expr_bytes;
    next_query->args64 = collection_stop_reason;
    __atomic_store_n(&next_query->query,
                     complete ? FINAL_QUERY : FINAL_QUERY_CAPACITY,
                     __ATOMIC_RELEASE);

    symbolic_publish_collection_status(collection_stop_reason,
                                       next_query - query_queue,
                                       next_free_expr - pool);
    finalization_done = 1;
    __atomic_store_n(&query_queue[0].query, SHM_DONE, __ATOMIC_RELEASE);

    printf("\nNumber of queries: %zu\n", queries);
    printf("Number of expressions: %lu\n", GET_EXPR_IDX(next_free_expr));
    printf("Number of memory slices: %lu\n", slices_count);
}

void symbolic_finish_observation(void)
{
    if (symbolic_mode && query_queue != NULL && next_query != NULL)
        end_symbolic_mode();
}

static Expr** get_expr_addr(uintptr_t addr, size_t size, uint8_t allocate,
                            size_t* n_overflow_bytes)
{
    uintptr_t l3_page_idx = addr & 0xFFFF;
    size_t bytes_in_page = ((size_t)1 << L3_PAGE_BITS) - l3_page_idx;

    /* A missing subtree is concrete only through this leaf boundary.
     * Report the tail even on non-allocating misses: callers must split it
     * before copying/filling a newly allocated leaf or visiting later tags. */
    if (n_overflow_bytes) {
        *n_overflow_bytes = size > bytes_in_page ? size - bytes_in_page : 0;
    } else {
        assert(size <= bytes_in_page && "Cross page access");
    }

    uintptr_t  l1_page_idx = addr >> (L1_PAGE_BITS + L2_PAGE_BITS);
    l2_page_t* l2_page     = s_memory.table.entries[l1_page_idx];
    if (l2_page == NULL) {
        if (!allocate) {
            return NULL;
        }
        l2_page                             = g_malloc0(sizeof(l2_page_t));
        s_memory.table.entries[l1_page_idx] = l2_page;
    }

    uintptr_t l2_page_idx = (addr >> L2_PAGE_BITS) & 0xFFFF;
    l3_page_t* l3_page = l2_page->entries[l2_page_idx];
    if (l3_page == NULL) {
        if (!allocate) {
            return NULL;
        }
        l3_page                       = g_malloc0(sizeof(l3_page_t));
        l2_page->entries[l2_page_idx] = l3_page;
    }

    return &l3_page->entries[l3_page_idx];
}

/* Return a contiguous view of symbolic-byte metadata across the internal
 * 64-KiB pages used by s_memory.  A single-page range borrows its leaf;
 * a crossing range sets `allocated` and returns a copy the caller must free.
 * Library models scan guest strings/ranges whose start and length are not
 * page-aligned; passing such a range directly to get_expr_addr() reads past
 * one leaf in release builds. */
static Expr** get_expr_addr_span(uintptr_t addr, size_t size, bool *allocated)
{
    *allocated = false;
    if (!symbolic_collection_active() || size == 0 ||
        addr > UINTPTR_MAX - (size - 1)) {
        return NULL;
    }

    const size_t page_size = (size_t)1 << L3_PAGE_BITS;
    const uintptr_t page_mask = (uintptr_t)(page_size - 1);
    size_t page_offset = (size_t)(addr & page_mask);
    if (size <= page_size - page_offset) {
        return get_expr_addr(addr, size, 0, NULL);
    }

    Expr** span = g_new0(Expr*, size);
    *allocated = true;
    size_t copied = 0;
    while (copied < size) {
        uintptr_t current = addr + copied;
        size_t page_offset = (size_t)(current & page_mask);
        size_t chunk = MIN(size - copied, page_size - page_offset);
        Expr** page_exprs = get_expr_addr(current, chunk, 0, NULL);
        if (page_exprs != NULL) {
            memcpy(span + copied, page_exprs,
                   chunk * sizeof(*page_exprs));
        }
        copied += chunk;
    }
    return span;
}

__attribute__((unused))
Expr* symbolic_rebuild_load_expr(uintptr_t addr, uint32_t size,
                                 const uint8_t *concrete_bytes,
                                 uint8_t sign_extend)
{
    Expr* exprs[8] = {NULL};
    uint8_t expr_is_not_null = 0;

    if (!symbolic_collection_active() || size == 0 || size > 8) {
        return NULL;
    }

    size_t overflow_n_bytes = 0;
    Expr** addr_exprs = get_expr_addr(addr, size, 0, &overflow_n_bytes);
    if (overflow_n_bytes > 0 || addr_exprs == NULL) {
        // trace_mem("[tmplog] symbolic_rebuild_load_expr: overflow_n_bytes=%lu, addr_exprs=%p\n", overflow_n_bytes, (void*)addr_exprs);
        return NULL;
    }

    for (size_t i = 0; i < size; i++) {
        exprs[i] = addr_exprs[i];
        expr_is_not_null = expr_is_not_null | (exprs[i] != NULL);
    }

    if (expr_is_not_null == 0) {
        // trace_mem("[tmplog] symbolic_rebuild_load_expr: no symbolic expressions found\n");
        return NULL;
    }

    Expr* e = NULL;
    if (size == 8) {
        for (size_t i = 0; i < size; i++) {
            if (exprs[i] != NULL && exprs[i]->opkind == EXTRACT8 &&
                CONST(exprs[i]->op2) == i) {
                if (e && e != exprs[i]->op1) {
                    e = NULL;
                    break;
                }
                e = exprs[i]->op1;
            } else {
                e = NULL;
                break;
            }
        }

        if (e != NULL) {
            size_t overflow_tail = 0;
            Expr** tail_exprs = get_expr_addr(addr + size, 1, 0,
                                              &overflow_tail);
            if (overflow_tail == 0 && tail_exprs != NULL &&
                tail_exprs[0] != NULL &&
                tail_exprs[0]->opkind == EXTRACT8 &&
                tail_exprs[0]->op1 == e) {
                e = NULL;
            }
        }
    }

    if (e == NULL) {
        for (ssize_t i = size - 1; i >= 0; i--) {
            if (i == size - 1) {
                if (exprs[i] == NULL) {
                    Expr* c = new_expr();
                    if (c == NULL) return NULL;
                    c->opkind = IS_CONST;
                    if (concrete_bytes != NULL) {
                        c->op1 = (Expr*)((uintptr_t)concrete_bytes[i]);
                    } else {
                        uint8_t byte = 0;
                        void *addr_h = g2h(addr + i);
                        memcpy(&byte, addr_h, 1);
                        c->op1 = (Expr*)((uintptr_t)byte);
                    }
                    e = c;
                } else {
                    e = exprs[i];
                }
            } else {
                Expr* n_expr = new_expr();
                if (n_expr == NULL) return NULL;
                n_expr->opkind = CONCAT8R;
                n_expr->op1 = e;

                if (exprs[i] == NULL) {
                    uint8_t byte = 0;
                    if (concrete_bytes != NULL) {
                        byte = concrete_bytes[i];
                    } else {
                        void *addr_h = g2h(addr + i);
                        memcpy(&byte, addr_h, 1);
                    }
                    n_expr->op2 = (Expr*)((uintptr_t)byte);
                    n_expr->op2_is_const = 1;
                } else {
                    n_expr->op2 = exprs[i];
                }

                e = n_expr;
            }
        }
    }

    if (size < 8 && e != NULL) {
        uintptr_t opkind = sign_extend ? SEXT : ZEXT;

        if (e->opkind == ZEXT && opkind == SEXT &&
            CONST(e->op2) == (8 * size)) {
            e = e->op1;
        }

        if (!(opkind == SEXT && e->opkind == ZEXT &&
              CONST(e->op2) < (8 * size)) &&
            !(opkind == e->opkind && CONST(e->op2) <= (8 * size))) {
            Expr* n_expr = new_expr();
            if (n_expr == NULL) return NULL;
            n_expr->opkind = opkind;
            n_expr->op1 = e;
            n_expr->op2 = (Expr*)(uintptr_t)(8 * size);
            e = n_expr;
        }
    }

    return e;
}

static inline void clear_mem(uintptr_t addr, uintptr_t size)
{
    if (!symbolic_collection_active()) return;
    /* Fixed mappings can replace large sparse intervals. Skip absent 4-GiB
     * subtrees, but keep walking: a later leaf can still contain old tags. */
    const uintptr_t subtree = (uintptr_t)1 << (L2_PAGE_BITS + L3_PAGE_BITS);
    const uintptr_t leaf = (uintptr_t)1 << L3_PAGE_BITS;
    while (size && addr / subtree < G_N_ELEMENTS(s_memory.table.entries)) {
        l2_page_t *l2 = s_memory.table.entries[addr / subtree];
        uintptr_t step = l2 ? leaf : subtree;
        uintptr_t count = MIN(size, step - addr % step);
        if (l2) {
            Expr **exprs = get_expr_addr(addr, count, 0, NULL);
            if (exprs) memset(exprs, 0, count * sizeof(*exprs));
        }
        addr += count;
        size -= count;
    }
}

// from AFL
static const uint8_t count_class_binary[256] = {
    [0] = 0,          [1] = 1,           [2] = 2,
    [3] = 4,          [4 ... 7] = 8,     [8 ... 15] = 16,
    [16 ... 31] = 32, [32 ... 127] = 64, [128 ... 255] = 128};

void symbolic_readv_result(int fd, const struct iovec *vec,
                           const target_ulong *guest_bases, size_t count,
                           intptr_t result, bool positional, int64_t offset)
{
    if (!symbolic_mode || !symbolic_collection_active() ||
        s_config.coverage_tracer || result <= 0) return;

    FileDescriptorStatus *input = input_fd_lookup(fd);
    if (input) {
        if (!positional) offset = input->offset;
        /* Validate the whole successful result before publishing any byte,
         * including later iovecs that cross the input/shadow limit. */
        validate_input_span(offset, 0, result);
        size_t left = result;
        intptr_t at = offset;
        for (size_t i = 0; i < count && left; ++i) {
            size_t n = MIN(left, vec[i].iov_len);
            if (n) validate_input_span(at, guest_bases[i], n);
            at += n;
            left -= n;
        }
    }

    size_t left = result;
    for (size_t i = 0; i < count && left; ++i) {
        size_t n = MIN(left, vec[i].iov_len);
        if (input) {
            read_from_input(offset, guest_bases[i], n);
            offset += n;
        } else {
            clear_mem(guest_bases[i], n);
        }
        left -= n;
    }
    if (input && !positional) input->offset = offset;
}

static GHashTable *model_image_fds;

/* This lane owns only loader metadata; it never touches symbolic input,
 * scratch, expressions, queries or memory shadow.  Save the guest-opened
 * basename, rather than replacing it with a canonical host symlink name. */
static void model_image_syscall(SyscallNo nr, uintptr_t a0, uintptr_t a1,
                                 uintptr_t a2, uintptr_t a4, uintptr_t result)
{
    if ((nr == SYS_OPEN || nr == SYS_OPENAT) && (intptr_t)result >= 0) {
        const char *name = g2h(nr == SYS_OPEN ? a0 : a1);
        const char *base = strrchr(name, '/');
        if (!model_image_fds) {
            model_image_fds = g_hash_table_new_full(g_direct_hash, g_direct_equal,
                                                   NULL, g_free);
        }
        g_hash_table_replace(model_image_fds, (gpointer)result,
                             g_strdup(base ? base + 1 : name));
    } else if (nr == SYS_MMAP && (intptr_t)result >= 0 && (a2 & PROT_EXEC)) {
        char *name = model_image_fds ?
            g_hash_table_lookup(model_image_fds, GINT_TO_POINTER((int)a4)) : NULL;
        if (name) load_image(name, result);
    } else if (nr == SYS_DUP && (intptr_t)result >= 0 &&
               (int)a0 != (int)result && model_image_fds) {
        const char *name = g_hash_table_lookup(model_image_fds, GINT_TO_POINTER((int)a0));
        if (name) {
            g_hash_table_replace(model_image_fds, (gpointer)result, g_strdup(name));
        } else {
            g_hash_table_remove(model_image_fds, (gpointer)result);
        }
    } else if (nr == SYS_CLOSE && (intptr_t)result == 0 && model_image_fds) {
        g_hash_table_remove(model_image_fds, GINT_TO_POINTER((int)a0));
    }
}

void qemu_syscall_helper(uintptr_t syscall_no, uintptr_t syscall_arg0,
                         uintptr_t syscall_arg1, uintptr_t syscall_arg2,
                         uintptr_t syscall_arg3, uintptr_t syscall_arg4,
                         uintptr_t syscall_arg5, uintptr_t syscall_arg6,
                         uintptr_t ret_val)
{
    if (symbolic_mode || binradar_memcheck_enabled) {
        model_image_syscall((SyscallNo)syscall_no, syscall_arg0, syscall_arg1,
                             syscall_arg2, syscall_arg4, ret_val);
    }
    if (!symbolic_mode || !symbolic_collection_active()) return;
    if (s_config.coverage_tracer) {
        if (syscall_no == SYS_EXIT && ret_val == main_thread) {

            // merge local bitmap e global bitmap
            for (size_t i = 0; i < BRANCH_BITMAP_SIZE; i++) {
                // normalize the hit count
                virgin_bitmap[i] = count_class_binary[virgin_bitmap[i]];
                // new edge?
                if (!bitmap[i] && virgin_bitmap[i]) {
                    if (s_config.coverage_tracer_filter_lib < 0) {
                        g_hash_table_add(coverage_log_bb_ht, (gpointer)i);
                    }
                }
                // merge
                bitmap[i] |= virgin_bitmap[i];
            }

            save_coverage_bitmap(s_config.coverage_tracer, bitmap,
                                 BRANCH_BITMAP_SIZE);
            if (s_config.coverage_tracer_log_bb) {
                save_coverage_log(s_config.coverage_tracer_log_bb,
                                  &coverage_log_bb_ht);
            }
            if (s_config.coverage_tracer_log_edges) {
                save_coverage_log(s_config.coverage_tracer_log_edges,
                                  &coverage_log_edges_ht);
            }
        }
        return;
    }

    SyscallNo nr = (SyscallNo)syscall_no;
    int fd = (int)syscall_arg0;
    FileDescriptorStatus *input;
    switch (nr) {
        case SYS_OPEN:
        case SYS_OPENAT:
            if ((intptr_t)ret_val >= 0 &&
                s_config.symbolic_inject_input_mode == FROM_FILE) {
                const char *name = g2h(nr == SYS_OPEN ? syscall_arg0 : syscall_arg1);
                if (strcmp(name, s_config.inputfile) == 0) {
                    input_fd_open((int)ret_val);
                }
            }
            break;
        case SYS_CLOSE:
            if (ret_val == 0 && input_fds) {
                g_hash_table_remove(input_fds, GINT_TO_POINTER(fd));
            }
            break;
        case SYS_SEEK:
            input = input_fd_lookup(fd);
            if ((intptr_t)ret_val >= 0 && input) input->offset = (off_t)ret_val;
            break;
        case SYS_READ:
            /* Failed/empty reads write no bytes and do not move the offset. */
            if ((intptr_t)ret_val <= 0) break;
            input = input_fd_lookup(fd);
            if (!input) {
                if (binradar_tracer_debug_enabled()) {
                    printf("Not registered file: %d\n", fd);
                }
                clear_mem(syscall_arg1, ret_val);
            } else {
                read_from_input(input->offset, syscall_arg1, ret_val);
                input->offset += ret_val;
            }
            break;
        case SYS_DUP:
            if ((intptr_t)ret_val < 0 || fd == (int)ret_val || !input_fds) break;
            input = input_fd_lookup(fd);
            if (input) {
                ++input->references;
                g_hash_table_replace(input_fds, GINT_TO_POINTER((int)ret_val), input);
            } else {
                g_hash_table_remove(input_fds, GINT_TO_POINTER((int)ret_val));
            }
            break;
        case SYS_MMAP:
            /* Linux returns -errno, not necessarily MAP_FAILED. Anonymous
             * mappings ignore their fd even if it happens to name input. */
            if ((intptr_t)ret_val < 0) break;
            if (syscall_arg3 & MAP_FIXED) {
                clear_mem(ret_val, TARGET_PAGE_ALIGN(syscall_arg1));
            }
            if (!(syscall_arg3 & MAP_ANONYMOUS) && input_fd_lookup((int)syscall_arg4)) {
                /* EOF padding is concrete, not a source of testcase bytes. */
                struct stat st;
                size_t bytes = syscall_arg1;
                if (fstat((int)syscall_arg4, &st) == 0 && S_ISREG(st.st_mode)) {
                    bytes = syscall_arg5 < (uint64_t)st.st_size
                        ? MIN(bytes, (uint64_t)st.st_size - syscall_arg5) : 0;
                }
                read_from_input((off_t)syscall_arg5, ret_val, bytes);
            }
            break;
        //
        case SYS_MUNMAP: {
            break;
        }
        //
        case SYS_EXIT: {
            if (ret_val == main_thread) {
#if 0
#if BRANCH_COVERAGE == FUZZOLIC
                // merge local bitmap e global bitmap
                for (size_t i = 0; i < BRANCH_BITMAP_SIZE; i++) {
                    // normalize the hit count
                    virgin_bitmap[i] = count_class_binary[virgin_bitmap[i]];
                    // merge
                    bitmap[i] |= virgin_bitmap[i];
                }
#endif
#endif
                end_symbolic_mode();
            }
            break;
        }
        //
        default:
            tcg_abort();
    }
}

#if 0
static inline void qemu_movcond_store_helper(TCGTemp* t_op_out, TCGTemp* t_op_a,
                                TCGTemp* t_op_b, TCGTemp* t_op_true,
                                TCGTemp* t_op_false, TCGCond cond, TCGOp* op_in,
                                TCGContext* tcg_ctx)
{

}
#endif

static inline void qemu_movcond(TCGTemp* t_op_out, TCGTemp* t_op_a,
                                TCGTemp* t_op_b, TCGTemp* t_op_true,
                                TCGTemp* t_op_false, TCGCond cond, TCGOp* op_in,
                                TCGContext* tcg_ctx)
{
    SAVE_TEMPS_COUNT(tcg_ctx);

    // tcg_print_const_str("Doing a movcond", op_in, NULL, tcg_ctx);
    // branch(t_op_a, t_op_b, cond, op_in, tcg_ctx);

    size_t op_out_idx   = temp_idx(t_op_out);
    size_t op_true_idx  = temp_idx(t_op_true);
    size_t op_false_idx = temp_idx(t_op_false);

    TCGTemp* t_true = new_non_conflicting_temp(TCG_TYPE_I64);
    tcg_movi(t_true, (uintptr_t)&s_temps[op_true_idx], 0, op_in, NULL, tcg_ctx);
    tcg_load_n(t_true, t_true, 0, 0, 0, sizeof(uintptr_t), op_in, NULL,
               tcg_ctx);

    TCGTemp* t_false = new_non_conflicting_temp(TCG_TYPE_I64);
    tcg_movi(t_false, (uintptr_t)&s_temps[op_false_idx], 0, op_in, NULL,
             tcg_ctx);
    tcg_load_n(t_false, t_false, 0, 0, 0, sizeof(uintptr_t), op_in, NULL,
               tcg_ctx);

    TCGTemp* t_out = new_non_conflicting_temp(TCG_TYPE_I64);
    MARK_TEMP_AS_ALLOCATED(t_op_a);
    MARK_TEMP_AS_ALLOCATED(t_op_b);
    tcg_cmov(t_out, t_op_a, t_op_b, t_true, t_false, cond, 0, 0, 0, 1, 1, op_in,
             NULL, tcg_ctx);
    MARK_TEMP_AS_NOT_ALLOCATED(t_op_a);
    MARK_TEMP_AS_NOT_ALLOCATED(t_op_b);

    TCGTemp* t_out_addr = new_non_conflicting_temp(TCG_TYPE_I64);
    tcg_movi(t_out_addr, (uintptr_t)&s_temps[op_out_idx], 0, op_in, NULL,
             tcg_ctx);
    tcg_store_n(t_out_addr, t_out, 0, 1, 1, sizeof(uintptr_t), op_in, NULL,
                tcg_ctx);

    CHECK_TEMPS_COUNT(tcg_ctx);
}

static inline void qemu_deposit_helper(uintptr_t packed_idx, uintptr_t a,
                                       uintptr_t b,
                                       uintptr_t poslen)
{
    if (!symbolic_collection_active()) return;
    uintptr_t out_idx = UNPACK_0(packed_idx);
    uintptr_t a_idx   = UNPACK_1(packed_idx);
    uintptr_t b_idx   = UNPACK_2(packed_idx);

    if (s_temps[a_idx] == NULL && s_temps[b_idx] == NULL) {
        s_temps[out_idx] = NULL;
        return;
    }

#if DEBUG_EXPR_CONSISTENCY
    if (s_temps[a_idx]) {
        add_consistency_check(s_temps[a_idx], a, 8, DEPOSIT);
    }
    if (s_temps[b_idx]) {
        add_consistency_check(s_temps[b_idx], b, 8, DEPOSIT);
    }
#endif

    Expr* expr_a = s_temps[a_idx];

    if (expr_a && expr_a->opkind == DEPOSIT && CONST(expr_a->op3) == poslen) {
        if (expr_a->op1_is_const) {
            expr_a = NULL;
        } else {
            expr_a = expr_a->op1;
        }
    }

    if (expr_a && expr_a->opkind == ZEXT && poslen == 0x80000 && CONST(expr_a->op2) == 0x8) {
        s_temps[out_idx] = s_temps[b_idx];
        return;
    }

    Expr* e   = new_expr();
    if (e == NULL) return;
    e->opkind = DEPOSIT;
    SET_EXPR_OP(e->op1, e->op1_is_const, expr_a, a);
    SET_EXPR_OP(e->op2, e->op2_is_const, s_temps[b_idx], b);
    SET_EXPR_CONST_OP(e->op3, e->op3_is_const, poslen);
    s_temps[out_idx] = e;
#if 0
    printf("DEPOSIT pc=%lx\n", pc);
    print_expr(e);

    if (s_temps[b_idx] == NULL && b == 0x55) {
        //tcg_abort();
    }
#endif
}

#if 0
static inline void qemu_deposit(TCGTemp* t_op_out, TCGTemp* t_op_a,
                                TCGTemp* t_op_b, uintptr_t pos, uintptr_t len,
                                TCGOp* op_in, TCGContext* tcg_ctx)
{
    SAVE_TEMPS_COUNT(tcg_ctx);

    size_t op_out_idx = temp_idx(t_op_out);
    size_t op_a_idx   = temp_idx(t_op_a);
    size_t op_b_idx   = temp_idx(t_op_b);

    TCGTemp* t_a = new_non_conflicting_temp(TCG_TYPE_PTR);
    tcg_movi(t_a, (uintptr_t)&s_temps[op_a_idx], 0, op_in, NULL, tcg_ctx);
    tcg_load_n(t_a, t_a, 0, 0, 0, sizeof(uintptr_t), op_in, NULL, tcg_ctx);

    TCGTemp* t_b = new_non_conflicting_temp(TCG_TYPE_PTR);
    tcg_movi(t_b, (uintptr_t)&s_temps[op_b_idx], 0, op_in, NULL, tcg_ctx);
    tcg_load_n(t_b, t_b, 0, 0, 0, sizeof(uintptr_t), op_in, NULL, tcg_ctx);

    TCGTemp* t_a_or_b = new_non_conflicting_temp(TCG_TYPE_PTR);
    tcg_binop(t_a_or_b, t_a, t_b, 0, 0, 0, OR, op_in, NULL, tcg_ctx);

    TCGTemp* t_zero = new_non_conflicting_temp(TCG_TYPE_I64);
    tcg_movi(t_zero, 0, 0, op_in, NULL, tcg_ctx); // ToDo: make this smarter

    // allocate expr for t_out
    TCGTemp* t_out = new_non_conflicting_temp(TCG_TYPE_I64);

    tcg_binop(t_out, t_zero, t_zero, 0, 0, 0, XOR, op_in, NULL,
              tcg_ctx); // force TCG to allocate the temp into a reg

    TCGLabel* label_both_concrete = gen_new_label();
    tcg_brcond(label_both_concrete, t_a_or_b, t_zero, TCG_COND_EQ, 1, 0, op_in,
               NULL, tcg_ctx);

    allocate_new_expr(
        t_out, op_in,
        tcg_ctx, label_both_concrete);

    TCGTemp* t_opkind = new_non_conflicting_temp(TCG_TYPE_I64);
    tcg_movi(t_opkind, DEPOSIT, 0, op_in, NULL, tcg_ctx);
    tcg_store_n(t_out, t_opkind, offsetof(Expr, opkind), 0, 1, sizeof(uint8_t),
                op_in, NULL, tcg_ctx);

    uint64_t poslen = 0;
    poslen          = PACK_0(poslen, pos);
    poslen          = PACK_1(poslen, len);

    TCGTemp* t_poslen = new_non_conflicting_temp(TCG_TYPE_I64);
    tcg_movi(t_poslen, poslen, 0, op_in, NULL, tcg_ctx);
    tcg_store_n(t_out, t_poslen, offsetof(Expr, op3), 0, 1, sizeof(uint64_t),
                op_in, NULL, tcg_ctx);

    // if t_a is concrete, then store its concrete value into t_out expr

    TCGTemp* t_one = new_non_conflicting_temp(TCG_TYPE_I64);
    tcg_movi(t_one, 1, 0, op_in, NULL, tcg_ctx);

    TCGLabel* label_ta_not_concrete = gen_new_label();
    tcg_brcond(label_ta_not_concrete, t_a, t_zero, TCG_COND_NE, 0, 0, op_in,
               NULL, tcg_ctx);

    MARK_TEMP_AS_ALLOCATED(t_op_a);
    tcg_mov(t_a, t_op_a, 0, 0, op_in, NULL, tcg_ctx);
    MARK_TEMP_AS_NOT_ALLOCATED(t_op_a);

    tcg_store_n(t_out, t_one, offsetof(Expr, op1_is_const), 0, 0,
                sizeof(uint8_t), op_in, NULL, tcg_ctx);

    tcg_set_label(label_ta_not_concrete, op_in, NULL, tcg_ctx);

    tcg_store_n(t_out, t_a, offsetof(Expr, op1), 0, 1, sizeof(uintptr_t), op_in,
                NULL, tcg_ctx);

    // if t_b is concrete, then store its concrete value into t_out expr

    TCGLabel* label_tb_not_concrete = gen_new_label();
    tcg_brcond(label_tb_not_concrete, t_b, t_zero, TCG_COND_NE, 0, 1, op_in,
               NULL, tcg_ctx);

    MARK_TEMP_AS_ALLOCATED(t_op_b);
    tcg_mov(t_b, t_op_b, 0, 0, op_in, NULL, tcg_ctx);
    MARK_TEMP_AS_NOT_ALLOCATED(t_op_b);

    tcg_store_n(t_out, t_one, offsetof(Expr, op2_is_const), 0, 1,
                sizeof(uint8_t), op_in, NULL, tcg_ctx);

    tcg_set_label(label_tb_not_concrete, op_in, NULL, tcg_ctx);

    tcg_store_n(t_out, t_b, offsetof(Expr, op2), 0, 1, sizeof(uintptr_t), op_in,
                NULL, tcg_ctx);

    tcg_set_label(label_both_concrete, op_in, NULL, tcg_ctx);

    // assign expr to t_out
    TCGTemp* t_out_expr = new_non_conflicting_temp(TCG_TYPE_PTR);
    tcg_movi(t_out_expr, (uintptr_t)&s_temps[op_out_idx], 0, op_in, NULL,
             tcg_ctx);
    tcg_store_n(t_out_expr, t_out, 0, 1, 1, sizeof(uintptr_t), op_in, NULL,
                tcg_ctx);

    CHECK_TEMPS_COUNT(tcg_ctx);
}
#endif

static inline void qemu_extract_helper(uintptr_t packed_idx, uintptr_t a)
{
    if (!symbolic_collection_active()) return;
    uintptr_t out_idx = UNPACK_0(packed_idx);
    uintptr_t a_idx   = UNPACK_1(packed_idx);
    uintptr_t pos     = UNPACK_2(packed_idx);
    uintptr_t len     = UNPACK_2(packed_idx);

    if (s_temps[a_idx] == NULL) {
        s_temps[out_idx] = NULL;
        return;
    }

    Expr* e   = new_expr();
    if (e == NULL) return;
    e->opkind = QZEXTRACT;
    SET_EXPR_OP(e->op1, e->op1_is_const, s_temps[a_idx], a);
    SET_EXPR_CONST_OP(e->op2, e->op2_is_const, pos);
    SET_EXPR_CONST_OP(e->op3, e->op3_is_const, len);
    s_temps[out_idx] = e;
}

static inline void qemu_extract2_helper(uintptr_t packed_idx, uintptr_t a,
                                        uintptr_t b)
{
    if (!symbolic_collection_active()) return;
    uintptr_t out_idx = UNPACK_0(packed_idx);
    uintptr_t a_idx   = UNPACK_1(packed_idx);
    uintptr_t b_idx   = UNPACK_2(packed_idx);
    uintptr_t pos     = UNPACK_3(packed_idx);

    if (s_temps[a_idx] == NULL && s_temps[b_idx] == NULL) {
        s_temps[out_idx] = NULL;
        return;
    }

#if DEBUG_EXPR_CONSISTENCY
    if (s_temps[a_idx]) {
        add_consistency_check(s_temps[a_idx], a, 8, QZEXTRACT2);
    }
    if (s_temps[b_idx]) {
        add_consistency_check(s_temps[b_idx], b, 8, QZEXTRACT2);
    }
#endif

    Expr* e   = new_expr();
    if (e == NULL) return;
    e->opkind = QZEXTRACT2;
    SET_EXPR_OP(e->op1, e->op1_is_const, s_temps[a_idx], a);
    SET_EXPR_OP(e->op2, e->op2_is_const, s_temps[b_idx], b);
    SET_EXPR_CONST_OP(e->op3, e->op3_is_const, pos);
    s_temps[out_idx] = e;
}

static inline void qemu_extract(TCGTemp* t_op_out, TCGTemp* t_op_a,
                                uintptr_t pos, uintptr_t len, TCGOp* op_in,
                                TCGContext* tcg_ctx)
{
    SAVE_TEMPS_COUNT(tcg_ctx);

    TCGOp* op;

    size_t op_out_idx = temp_idx(t_op_out);
    size_t op_a_idx   = temp_idx(t_op_a);

    TCGTemp* t_a = new_non_conflicting_temp(TCG_TYPE_PTR);
    tcg_movi(t_a, (uintptr_t)&s_temps[op_a_idx], 0, op_in, NULL, tcg_ctx);
    tcg_load_n(t_a, t_a, 0, 0, 0, sizeof(uintptr_t), op_in, NULL, tcg_ctx);

    TCGTemp* t_zero = new_non_conflicting_temp(TCG_TYPE_I64);
    tcg_movi(t_zero, 0, 0, op_in, NULL, tcg_ctx); // ToDo: make this smarter

    // allocate expr for t_out
    TCGTemp* t_out = new_non_conflicting_temp(TCG_TYPE_I64);

    tcg_binop(t_out, t_zero, t_zero, 0, 0, 0, XOR, op_in, NULL,
              tcg_ctx); // force TCG to allocate the temp into a reg

    TCGLabel* label_a_concrete = gen_new_label();
    tcg_brcond(label_a_concrete, t_a, t_zero, TCG_COND_EQ, 0, 1, op_in, NULL,
               tcg_ctx);

    allocate_new_expr_conditional(t_out, op_in, tcg_ctx, label_a_concrete);

    TCGTemp* t_opkind = new_non_conflicting_temp(TCG_TYPE_I64);
    tcg_movi(t_opkind, QZEXTRACT, 0, op_in, NULL, tcg_ctx);
    set_conditional_instrumentation_label(op, label_a_concrete->id);
    tcg_store_n(t_out, t_opkind, offsetof(Expr, opkind), 0, 1, sizeof(uint8_t),
                op_in, &op, tcg_ctx);
    set_conditional_instrumentation_label(op, label_a_concrete->id);

    tcg_store_n(t_out, t_a, offsetof(Expr, op1), 0, 1, sizeof(uint64_t), op_in,
                &op, tcg_ctx);
    set_conditional_instrumentation_label(op, label_a_concrete->id);

    TCGTemp* t_pos = new_non_conflicting_temp(TCG_TYPE_I64);
    tcg_movi(t_pos, pos, 0, op_in, &op, tcg_ctx);
    set_conditional_instrumentation_label(op, label_a_concrete->id);
    tcg_store_n(t_out, t_pos, offsetof(Expr, op2), 0, 1, sizeof(uint64_t),
                op_in, &op, tcg_ctx);
    set_conditional_instrumentation_label(op, label_a_concrete->id);

    TCGTemp* t_len = new_non_conflicting_temp(TCG_TYPE_I64);
    tcg_movi(t_len, len, 0, op_in, &op, tcg_ctx);
    set_conditional_instrumentation_label(op, label_a_concrete->id);
    tcg_store_n(t_out, t_len, offsetof(Expr, op3), 0, 1, sizeof(uint64_t),
                op_in, &op, tcg_ctx);
    set_conditional_instrumentation_label(op, label_a_concrete->id);

    tcg_set_label(label_a_concrete, op_in, NULL, tcg_ctx);

    // assign expr to t_out
    TCGTemp* t_out_expr = new_non_conflicting_temp(TCG_TYPE_PTR);
    tcg_movi(t_out_expr, (uintptr_t)&s_temps[op_out_idx], 0, op_in, NULL,
             tcg_ctx);
    tcg_store_n(t_out_expr, t_out, 0, 1, 1, sizeof(uintptr_t), op_in, NULL,
                tcg_ctx);

    CHECK_TEMPS_COUNT(tcg_ctx);
}

static inline OPKIND get_high_opkind(OPKIND opkind)
{
    switch (opkind) {
        case MUL:
            return MUL_HIGH;
        case MULU:
            return MULU_HIGH;

        default:
            tcg_abort();
    }
}

static inline void qemu_binop_low_high_helper(OPKIND    opkind,
                                              uintptr_t packed_idx, uintptr_t a,
                                              uintptr_t b)
{
    if (!symbolic_collection_active()) return;
#if 0
    printf("qemu_binop_low_high_helper\n");
#endif

    uintptr_t out_high_idx = UNPACK_0(packed_idx);
    uintptr_t out_low_idx  = UNPACK_1(packed_idx);
    uintptr_t a_idx        = UNPACK_2(packed_idx);
    uintptr_t b_idx        = UNPACK_3(packed_idx);

    Expr* expr_a = s_temps[a_idx];
    Expr* expr_b = s_temps[b_idx];
    if (expr_a == NULL && expr_b == NULL) {
        s_temps[out_high_idx] = NULL;
        s_temps[out_low_idx]  = NULL;
        return; // early exit
    }

#if 0
    printf("Binary operation:  %lu = %lu %s %lu\n", t_out_idx, t_op_a_idx,
           opkind_to_str(opkind), t_op_b_idx);
    print_temp(t_op_a_idx);
    print_temp(t_op_b_idx);
#endif

    Expr* binop_low_expr   = new_expr();
    if (binop_low_expr == NULL) return;
    binop_low_expr->opkind = (OPKIND)opkind;

    if (expr_a) {
        binop_low_expr->op1 = expr_a;
    } else {
        binop_low_expr->op1          = (Expr*)(uintptr_t)a;
        binop_low_expr->op1_is_const = 1;
    }

    if (expr_b) {
        binop_low_expr->op2 = expr_b;
    } else {
        binop_low_expr->op2          = (Expr*)(uintptr_t)b;
        binop_low_expr->op2_is_const = 1;
    }

    s_temps[out_low_idx] = binop_low_expr;

    Expr* binop_high_expr   = new_expr();
    if (binop_high_expr == NULL) return;
    binop_high_expr->opkind = get_high_opkind(opkind);

    if (expr_a) {
        binop_high_expr->op1 = expr_a;
    } else {
        binop_high_expr->op1          = (Expr*)(uintptr_t)a;
        binop_high_expr->op1_is_const = 1;
    }

    if (expr_b) {
        binop_high_expr->op2 = expr_b;
    } else {
        binop_high_expr->op2          = (Expr*)(uintptr_t)b;
        binop_high_expr->op2_is_const = 1;
    }

    s_temps[out_high_idx] = binop_high_expr;
#if 0
    printf("MULU HIGH LOW\n");
    print_expr(binop_low_expr);
    print_expr(binop_high_expr);
#endif
#if DEBUG_EXPR_CONSISTENCY
    if (expr_a) {
        add_consistency_check(expr_a, a, 8, opkind);
    }
    if (expr_b) {
        add_consistency_check(expr_b, b, 8, opkind);
    }
#endif
}

static inline void qemu_binop_half_helper(OPKIND opkind, uintptr_t packed_idx,
                                          uintptr_t a, uintptr_t b)
{
    if (!symbolic_collection_active()) return;
#if 0
    printf("qemu_binop_half_helper\n");
#endif

    uintptr_t out_high_idx = UNPACK_0(packed_idx);
    uintptr_t out_low_idx  = UNPACK_1(packed_idx);
    uintptr_t a_idx        = UNPACK_2(packed_idx);
    uintptr_t b_idx        = UNPACK_3(packed_idx);

    Expr* expr_a = s_temps[a_idx];
    Expr* expr_b = s_temps[b_idx];
    if (expr_a == NULL && expr_b == NULL) {
        s_temps[out_high_idx] = NULL;
        s_temps[out_low_idx]  = NULL;
        return; // early exit
    }

#if 0
    printf("Binary operation:  %lu = %lu %s %lu\n", t_out_idx, t_op_a_idx,
           opkind_to_str(opkind), t_op_b_idx);
    print_temp(t_op_a_idx);
    print_temp(t_op_b_idx);
#endif

    Expr* binop_low_expr   = new_expr();
    if (binop_low_expr == NULL) return;
    binop_low_expr->opkind = (OPKIND)opkind;

    if (expr_a) {
        binop_low_expr->op1 = expr_a;
    } else {
        binop_low_expr->op1          = (Expr*)(uintptr_t)a;
        binop_low_expr->op1_is_const = 1;
    }

    if (expr_b) {
        binop_low_expr->op2 = expr_b;
    } else {
        binop_low_expr->op2          = (Expr*)(uintptr_t)b;
        binop_low_expr->op2_is_const = 1;
    }

    binop_low_expr->op3 = (Expr*)4; // ToDo

    s_temps[out_low_idx] = binop_low_expr;

    Expr* binop_high_expr   = new_expr();
    if (binop_high_expr == NULL) return;
    binop_high_expr->opkind = get_high_opkind(opkind);

    if (expr_a) {
        binop_high_expr->op1 = expr_a;
    } else {
        binop_high_expr->op1          = (Expr*)(uintptr_t)a;
        binop_high_expr->op1_is_const = 1;
    }

    if (expr_b) {
        binop_high_expr->op2 = expr_b;
    } else {
        binop_high_expr->op2          = (Expr*)(uintptr_t)b;
        binop_high_expr->op2_is_const = 1;
    }

    binop_high_expr->op3 = (Expr*)(-4); // ToDo

    s_temps[out_high_idx] = binop_high_expr;
#if 0
    printf("MUL(U)_HALF HIGH LOW\n");
    print_expr(binop_low_expr);
    print_expr(binop_high_expr);
#endif
#if DEBUG_EXPR_CONSISTENCY
    if (expr_a) {
        add_consistency_check(expr_a, a, 4, opkind);
    }
    if (expr_b) {
        add_consistency_check(expr_b, b, 4, opkind);
    }
#endif
}

static inline EXTENDKIND get_extend_kind(TCGOpcode opkind)
{
    switch (opkind) {
        case INDEX_op_ext8u_i64:
            return ZEXT_8;
        case INDEX_op_ext8s_i64:
            return SEXT_8;

        case INDEX_op_ext16u_i64:
            return ZEXT_16;
        case INDEX_op_ext16s_i64:
            return SEXT_16;

        case INDEX_op_ext32u_i64:
        case INDEX_op_extu_i32_i64:
            return ZEXT_32;
        case INDEX_op_ext32s_i64:
            return SEXT_32;

        default:
            tcg_abort();
    }
}

static void register_helpers(void)
{
    g_hash_table_insert(helper_table, (gpointer)print_reg,
                        (gpointer)&helper_info_print_reg);
    g_hash_table_insert(helper_table, (gpointer)print_something,
                        (gpointer)&helper_info_print_something);
}

/* A shadow leaf outlives the tags it once contained. Its allocation is not
 * evidence that a particular byte range is symbolic. */
static inline bool shadow_has_symbolic_bytes(Expr *const *exprs, size_t len)
{
    if (!exprs) return false;
    for (size_t i = 0; i < len; ++i) {
        if (exprs[i]) return true;
    }
    return false;
}

#include "symbolic-i386.c"

static inline void concretize_mem(uintptr_t addr, uintptr_t size)
{
    if (!symbolic_collection_active()) return;
    size_t overflow_n_bytes = 0;
    // printf("A overflow_n_bytes: %lu\n", overflow_n_bytes);
    Expr** exprs = get_expr_addr((uintptr_t)addr, size, 0, &overflow_n_bytes);
    if (overflow_n_bytes > 0) {
        if (overflow_n_bytes >= size) {
            printf("B overflow_n_bytes: %lu size=%lu\n", overflow_n_bytes,
                   size);
        }
        assert(overflow_n_bytes < size);
        size -= overflow_n_bytes;
        assert(size);
        concretize_mem(addr + size, overflow_n_bytes);
    }

    if (exprs == NULL) {
        return;
    }

    // printf("Memory concretization of %lu bytes at %lx\n", size, addr);

    Expr*     bytes_expr  = NULL;
    uintptr_t bytes_value = 0;
    size_t    bytes_count = 0;
    for (size_t i = 0; i < size; i++) {
        if (exprs[i]) {
            if (bytes_expr == NULL) {
                bytes_expr  = exprs[i];
                bytes_value = *(((uint8_t*)addr) + i);
                bytes_count += 1;
            } else {

                Expr* e_byte   = new_expr();
                if (e_byte == NULL) return;
                e_byte->opkind = CONCAT8L;
                e_byte->op1    = exprs[i];
                e_byte->op2    = bytes_expr;

                bytes_expr = e_byte;

                bytes_value |= ((uint64_t)*(((uint8_t*)addr) + i)) << (bytes_count * 8);
                bytes_count += 1;

                if (bytes_count == sizeof(uintptr_t)) {
                    Expr* e   = new_expr();
                    if (e == NULL) return;
                    e->opkind = MEMORY_CONCRETIZATION;
                    e->op1    = bytes_expr;
                    SET_EXPR_CONST_OP(e->op2, e->op2_is_const, bytes_value);
                    //
                    publish_ordinary_query(e, 0, current_tb_pc, "concretize_mem_1");
                    // next_query[0].query   = e;
                    // next_query[0].address = 0;
                    // next_query++;
                    //
                    bytes_expr  = NULL;
                    bytes_value = 0;
                    bytes_count = 0;
                }
            }
        }
        exprs[i] = NULL;
    }

    if (bytes_count > 0) {
        Expr* e   = new_expr();
        if (e == NULL) return;
        e->opkind = MEMORY_CONCRETIZATION;
        e->op1    = bytes_expr;
        SET_EXPR_CONST_OP(e->op2, e->op2_is_const, bytes_value);
        //
        publish_ordinary_query(e, 0, current_tb_pc, "concretize_mem_2");
        // next_query[0].query   = e;
        // next_query[0].address = 0;
        // next_query++;
    }
}

static void collect_label_targets(TCGContext* tcg_ctx, uintptr_t* targets,
                                  size_t size)
{
    memset(targets, 0, sizeof(uintptr_t) * size);

    int    last_label_id = -1;
    TCGOp* op;
    QTAILQ_FOREACH(op, &tcg_ctx->ops, link)
    {
        if (op->opc == INDEX_op_set_label) {
            last_label_id = (int)((TCGLabel*)op->args[0])->id;
            if (last_label_id >= size) {
                tcg_abort();
            }
        } else if (op->opc == INDEX_op_movi_i64) {
            if (last_label_id >= 0) {
                targets[last_label_id] = CONST(op->args[1]);
            }
        } else if (op->opc == INDEX_op_exit_tb) {
            last_label_id = -1;
        }
    }
}

static void get_brcond_targets(TCGOp* op, uintptr_t* j_true, uintptr_t* j_false,
                               uintptr_t* label_targets, size_t size)
{
    if (op->opc != INDEX_op_brcond_i64) {
        tcg_abort();
    }

    unsigned target_label_id = (int)((TCGLabel*)op->args[3])->id;
    if (target_label_id >= size) {
        tcg_abort();
    }
    *j_true = label_targets[target_label_id];

    while (op) {
        if (op->opc == INDEX_op_movi_i64) {
            *j_false = CONST(op->args[1]);
        }
        if (op->opc == INDEX_op_exit_tb) {
            break;
        }
        op = QTAILQ_NEXT(op, link);
    }

    // printf("j_true=%lx j_false=%lx\n", *j_true, *j_false);
    assert(*j_true > 0x10000 && *j_false > 0x10000);
}

typedef struct {
    uint8_t   is_alive;
    uint8_t   is_const;
    uintptr_t const_value;
} TCGTempStaticState;

static inline int detect_load_loop(TCGContext* tcg_ctx)
{
    uintptr_t first_instr   = 0;
    uintptr_t current_instr = 0;
    uintptr_t base          = 0;
    uintptr_t scale         = 1;
    TCGTemp*  t_offset      = NULL;
    TCGTemp*  t_addr        = NULL;
    uintptr_t is_loop       = 0;
    int       has_done_load = 0;

    TCGTempStaticState temp_static_state[TCG_MAX_TEMPS] = {0};

    TCGOp* op;
    QTAILQ_FOREACH(op, &tcg_ctx->ops, link)
    {
        if (op->opc == INDEX_op_insn_start) {
            current_instr = op->args[0];
            if (!first_instr) {
                first_instr = current_instr;
            }
        }
        if (!current_instr) {
            continue;
        }

        uintptr_t arg0, arg1, arg2;
        switch (op->opc) {
            case INDEX_op_movi_i64:
                arg0 = temp_idx(arg_temp(op->args[0]));
                arg1 = op->args[1];
                temp_static_state[arg0].is_alive    = 1;
                temp_static_state[arg0].is_const    = 1;
                temp_static_state[arg0].const_value = (uintptr_t)arg1;
                break;
            case INDEX_op_mov_i64:
                arg0 = temp_idx(arg_temp(op->args[0]));
                arg1 = temp_idx(arg_temp(op->args[1]));
                temp_static_state[arg0].is_alive = 1;
                temp_static_state[arg0].is_const =
                    temp_static_state[arg1].is_const;
                temp_static_state[arg0].const_value =
                    temp_static_state[arg1].const_value;
                break;
            case INDEX_op_shl_i64:
                arg0 = temp_idx(arg_temp(op->args[0]));
                arg1 = temp_idx(arg_temp(op->args[1]));
                arg2 = temp_idx(arg_temp(op->args[2]));
                if (temp_static_state[arg1].is_alive &&
                    !temp_static_state[arg1].is_const &&
                    temp_static_state[arg2].is_alive &&
                    temp_static_state[arg2].is_const) {

                    scale    = 1 << temp_static_state[arg2].const_value;
                    t_offset = arg_temp(op->args[0]);
                    temp_static_state[arg0].is_alive = 1;
                    temp_static_state[arg0].is_const = 0;
                }
                break;
            case INDEX_op_add_i64:
                arg0 = temp_idx(arg_temp(op->args[0]));
                arg1 = temp_idx(arg_temp(op->args[1]));
                arg2 = temp_idx(arg_temp(op->args[2]));
                if (temp_static_state[arg1].is_alive &&
                    temp_static_state[arg2].is_alive &&
                    temp_static_state[arg1].is_const +
                            temp_static_state[arg2].is_const ==
                        1 &&
                    base == 0) {

                    base = temp_static_state[arg1].is_const
                               ? temp_static_state[arg1].const_value
                               : temp_static_state[arg2].const_value;

                    if (base < 0x1000 || base > (0xFFFFFFFFFFFF - 0x1000)) {
                        base = 0;
                    } else {
                        TCGTemp* t_offset_tmp = temp_static_state[arg1].is_const
                                                    ? arg_temp(op->args[2])
                                                    : arg_temp(op->args[1]);

                        if (t_offset != t_offset_tmp) {
                            scale = 1;
                        }
                        t_offset = t_offset_tmp;

                        temp_static_state[arg0].is_alive = 1;
                        temp_static_state[arg0].is_const = 0;
                        t_addr = arg_temp(op->args[0]);
                        assert(t_addr);
                    }
                }
                break;
            case INDEX_op_qemu_ld_i64:
                arg0 = temp_idx(arg_temp(op->args[0])); // val
                arg1 = temp_idx(arg_temp(op->args[1])); // ptr
                if (t_addr == arg_temp(op->args[1])) {
                    printf("Load from base %lx with scale=%lu\n", base, scale);
                    has_done_load = 1;
                }
                break;
            case INDEX_op_st_i64:
                arg0 = temp_idx(arg_temp(op->args[0])); // val
                arg1 = temp_idx(arg_temp(op->args[1])); // ptr
                arg2 = op->args[2];                     // offset
                if (is_eip_offset(arg2) && temp_static_state[arg0].is_alive &&
                    temp_static_state[arg0].is_const) {

                    uintptr_t addr = temp_static_state[arg0].const_value;
                    if (addr >= first_instr && addr < current_instr) {
                        is_loop = addr;
                        // printf("Detected loop: 0x%lx\n", is_loop);
                    }
                }
                break;
            default:;
                unsigned life = op->life;
                life /= DEAD_ARG;
                if (life) {
                    for (int i = 0; life; ++i, life >>= 1) {
                        if (life & 1) {
                            temp_static_state[temp_idx(arg_temp(op->args[i]))]
                                .is_alive = 0;
                            if (arg_temp(op->args[i]) == t_addr) {
                                t_addr = NULL;
                            }
                            if (arg_temp(op->args[i]) == t_offset) {
                                t_offset = NULL;
                            }
                        } else if (!temp_static_state[temp_idx(arg_temp(
                                                          op->args[i]))]
                                        .is_alive) {
                            temp_static_state[temp_idx(arg_temp(op->args[i]))]
                                .is_alive = 1;
                            temp_static_state[temp_idx(arg_temp(op->args[i]))]
                                .is_const = 0;
                        }
                    }
                }
                break;
        }
    }

    if (base && scale && is_loop && has_done_load) {
        printf("Detected load loop: 0x%lx\n", is_loop);
    }

    return 0;
}

static void update_last_translation_block(uintptr_t pc) {
    last_translation_block = pc;
}

/* Resolve a local constant at its use, not TCGTemp.val (which is register
 * allocator state, not a reaching definition).  Never cross control flow or
 * an instruction boundary.  Calls may precede the access, but cannot define
 * the local value being resolved. */
static bool memcheck_local_constant(TCGOp *use, TCGTemp *temp,
                                    uint64_t *value)
{
    for (TCGOp *op = QTAILQ_PREV(use, link); op;
         op = QTAILQ_PREV(op, link)) {
        if (temp->temp_global || temp->fixed_reg ||
            op->opc == INDEX_op_insn_start ||
            op->opc == INDEX_op_set_label ||
            (tcg_op_defs[op->opc].flags & TCG_OPF_BB_END)) {
            return false;
        }
        unsigned outputs = op->opc == INDEX_op_call ? TCGOP_CALLO(op) :
                           tcg_op_defs[op->opc].nb_oargs;
        for (unsigned i = 0; i < outputs; ++i) {
            if (arg_temp(op->args[i]) != temp) {
                continue;
            }
            if (op->opc == INDEX_op_movi_i32 ||
                op->opc == INDEX_op_movi_i64) {
                *value = op->opc == INDEX_op_movi_i32 ?
                         (uint32_t)op->args[1] : (uint64_t)op->args[1];
                return true;
            }
            if ((op->opc == INDEX_op_mov_i32 ||
                 op->opc == INDEX_op_mov_i64) &&
                arg_temp(op->args[1])->type == temp->type) {
                temp = arg_temp(op->args[1]);
                break;
            }
            return false;
        }
    }
    return false;
}

/* The raw UNKNOWN check may move only into the first post-success semantic
 * event for this very access.  In particular, a PC match alone proves nothing:
 * multipart accesses and self-overwriting load addresses must stay separate.
 * Only local constant/copy preparation is transparent; even a semantic helper
 * or an architectural register write is an ordering boundary. */
static TCGOp *memcheck_fused_event(TCGOp *access, uintptr_t pc, size_t size,
                                  TCGContext *tcg_ctx, uint32_t *flags_out)
{
#if TCG_TARGET_REG_BITS == 64 && TARGET_LONG_BITS == 64
    TCGOp *event = QTAILQ_NEXT(access, link);
    for (; event; event = QTAILQ_NEXT(event, link)) {
        if (event->opc == INDEX_op_call) {
            break;
        }
        if (event->opc != INDEX_op_mov_i32 &&
            event->opc != INDEX_op_mov_i64 &&
            event->opc != INDEX_op_movi_i32 &&
            event->opc != INDEX_op_movi_i64) {
            return NULL;
        }
        TCGTemp *dest = arg_temp(event->args[0]);
        if (dest->temp_global || dest->fixed_reg) {
            return NULL;
        }
    }
    /* Six C arguments on this ABI: env, address, size, PC, flags, class.
     * The helper lookup uses the same variable call layout as the symbolic
     * pass; no assumptions about function-pointer/name table ordering. */
    if (!event || TCGOP_CALLO(event) != 0 || TCGOP_CALLI(event) != 6 ||
        arg_temp(event->args[0]) != tcgv_ptr_temp(cpu_env)) {
        return NULL;
    }
    const char *name = tcg_find_helper(tcg_ctx, event->args[6]);
    if (!name || strcmp(name, "sem_mem_access") != 0) {
        return NULL;
    }
    uint64_t event_size, event_pc, flags, cls;
    if (!memcheck_local_constant(event, arg_temp(event->args[2]), &event_size) ||
        !memcheck_local_constant(event, arg_temp(event->args[3]), &event_pc) ||
        !memcheck_local_constant(event, arg_temp(event->args[4]), &flags) ||
        !memcheck_local_constant(event, arg_temp(event->args[5]), &cls) ||
        event_size != size || event_pc != pc || cls != SEM_OP_INTEGER ||
        !(flags & SEM_MEM_F_PROVENANCE_CHECK) ||
        (flags & (SEM_MEM_F_NO_EA | SEM_MEM_F_RAW_FIRST)) ||
        (flags & SEM_MEM_POLICY_MASK) !=
            (SEM_INTERVAL_EXACT_WIDTH << SEM_MEM_POLICY_SHIFT)) {
        return NULL;
    }
    bool store = access->opc == INDEX_op_qemu_st_i32 ||
                 access->opc == INDEX_op_qemu_st_i64;
    if (!!(flags & SEM_MEM_F_STORE) != store) {
        return NULL;
    }
    /* Trace the event's address back through transparent full-width copies
     * to its value immediately after the memory op.  A load can redefine its
     * own address temp, so compare against the pre-access value separately. */
    TCGTemp *address = arg_temp(event->args[1]);
    for (TCGOp *op = QTAILQ_PREV(event, link); op != access;
         op = QTAILQ_PREV(op, link)) {
        if (arg_temp(op->args[0]) == address) {
            if (op->opc != INDEX_op_mov_i64) {
                return NULL;
            }
            address = arg_temp(op->args[1]);
        }
    }
    if (address != arg_temp(access->args[1]) ||
        (!store && address == arg_temp(access->args[0]))) {
        return NULL;
    }
    *flags_out = (uint32_t)flags | SEM_MEM_F_RAW_FIRST;
    return event;
#else
    return NULL;
#endif
}

/* Raw memcheck pass: check AFTER each eligible qemu_ld/qemu_st succeeds.
 * A proven same-access semantic event can perform the raw UNKNOWN check first
 * instead of a separate call; all unproved shapes retain the original helper.
 * Gated by binradar_memcheck_enabled.  Independent of symbolic_mode.
 *
 * Exception ordering (§4/§9): the check is inserted after the guest
 * memory op, so a faulting access raises before any finding can be
 * recorded.  The helper records a non-fatal pending finding (deferred
 * crash policy); it never _exit()s.
 *
 * Per-instruction PC: the guest instruction PC is tracked from the
 * INDEX_op_insn_start ops (op->args[0] holds the instruction offset),
 * the TB start. */
void memcheck_instrument_tb(TranslationBlock *tb, TCGContext *tcg_ctx,
                            CPUArchState *cpu_env) {
    if (!binradar_memcheck_enabled) return;
    /* Window boundary: record that this process has entered the patch
     * function.  Findings published before it lie in the pre-snapshot prefix
     * and can never be reproduced by a forkserver child, so the publication
     * path excludes them from the reference identity.  The symbolic pass
     * already emits its own entrypoint hook; this covers the memcheck-only
     * whole-run reference pass (PROBE/artifact preflight), which has no
     * symbolic pass.  Emitted before the eligibility gate below: the
     * entrypoint TB must mark the window even when its own start address is
     * not itself checked. */
    if (symbolic_mode == 0 && binradar_entrypoint != (target_ulong)-1 &&
        binradar_entrypoint >= tb->pc &&
        binradar_entrypoint < tb->pc + tb->size) {
        TCGOp *marker_op;
        QTAILQ_FOREACH(marker_op, &tcg_ctx->ops, link) {
            if (marker_op->opc == INDEX_op_insn_start &&
                (target_ulong)marker_op->args[0] == binradar_entrypoint) {
                add_void_call_0(snapshot_mark_entrypoint_reached, marker_op,
                                NULL, tcg_ctx);
            }
        }
    }
    /* An E9 TB can start in inserted code and contain copied original
     * instructions later, or start at a copy and continue into helpers.
     * Eligibility belongs to each instruction, not the whole TB. */
    TCGTemp *t_size = NULL;
    TCGTemp *t_pc = NULL;
    TCGTemp *t_addr_copy = NULL;
    TCGTemp *t_fused_flags = NULL;
    TCGOp *op;
    uintptr_t pc = tb->pc;
    bool eligible = false;
    bool eligibility_known = false;
    /* Check at TB entry (covers a finding from the previous TB's last
     * instruction, a libc model, or a syscall) and after any instruction
     * with an eligible memory op or helper call; skip pure ALU spans. */
    bool need_stop_check = true;

    QTAILQ_FOREACH(op, &tcg_ctx->ops, link) {
        if (op->opc == INDEX_op_insn_start) {
            /* args[0] is the absolute guest instruction PC
             * (tcg_gen_insn_start(dc->base.pc_next, ...)). */
            /* The preceding instruction, including raw/tagged promotion,
             * symbolic roots and collector effects, has finished. Never stop
             * from the raw or semantic memory helper itself. */
            if (need_stop_check) {
                add_void_call_0(snapshot_finding_stop_boundary, op, NULL, tcg_ctx);
                need_stop_check = false;
            }
            pc = (uintptr_t)op->args[0];
            eligibility_known = false;
            continue;
        }
        switch (op->opc) {
        case INDEX_op_call:
            need_stop_check = true;
            break;
        case INDEX_op_qemu_ld_i32:
        case INDEX_op_qemu_ld_i64:
        case INDEX_op_qemu_st_i32:
        case INDEX_op_qemu_st_i64: {
            if (!eligibility_known) {
                eligible = provenance_memcheck_pc_eligible(pc);
                eligibility_known = true;
            }
            if (!eligible) break;
            need_stop_check = true;
            TCGMemOp mem_op = get_memop(op->args[2]);
            size_t size = get_mem_op_size(mem_op);
            uint32_t fused_flags;
            TCGOp *event = memcheck_fused_event(op, pc, size, tcg_ctx,
                                               &fused_flags);
            if (event) {
                if (!t_fused_flags) {
                    /* Do not reuse a guest temp or mutate the reaching flags
                     * constant: it may have other users in this instruction. */
                    TCGTempSet saved_free[TCG_TYPE_COUNT * 2];
                    memcpy(saved_free, tcg_ctx->free_temps, sizeof(saved_free));
                    memset(tcg_ctx->free_temps, 0, sizeof(tcg_ctx->free_temps));
                    t_fused_flags = tcg_temp_new_internal(TCG_TYPE_I32, false);
                    memcpy(tcg_ctx->free_temps, saved_free, sizeof(saved_free));
                }
                TCGOp *flags_op = tcg_op_insert_before(tcg_ctx, event,
                                                       INDEX_op_movi_i32);
                flags_op->args[0] = temp_arg(t_fused_flags);
                flags_op->args[1] = fused_flags;
                event->args[4] = temp_arg(t_fused_flags);
                /* Liveness has already run.  This dedicated input has exactly
                 * one use per definition, independent of the old flags' life. */
                mark_dead_arg_temp(event, 4);
                break;
            }
            if (t_size == NULL) {
                /* Do not allocate temps for helper-only TBs. Allocate past
                 * the high-water mark: reusing a freed guest temp could
                 * clobber an operand still live across the memory op. */
                TCGTempSet saved_free[TCG_TYPE_COUNT * 2];
                memcpy(saved_free, tcg_ctx->free_temps, sizeof(saved_free));
                memset(tcg_ctx->free_temps, 0, sizeof(tcg_ctx->free_temps));
                t_size = tcg_temp_new_internal(TCG_TYPE_I64, false);
                t_pc = tcg_temp_new_internal(TCG_TYPE_I64, false);
                t_addr_copy = tcg_temp_new_internal(TCG_TYPE_I64, false);
                memcpy(tcg_ctx->free_temps, saved_free, sizeof(saved_free));
            }
            /* args[1] is the address temp for both ld and st. */
            TCGTemp *t_addr = arg_temp(op->args[1]);

            tcg_movi(t_size, (uintptr_t)size, 0, op, NULL, tcg_ctx);
            tcg_movi(t_pc, (uintptr_t)pc, 0, op, NULL, tcg_ctx);
            MARK_TEMP_AS_ALLOCATED(t_addr_copy);
            MARK_TEMP_AS_ALLOCATED(t_addr);
            tcg_mov(t_addr_copy, t_addr, 0, 0, op, NULL, tcg_ctx);
            MARK_TEMP_AS_NOT_ALLOCATED(t_addr);

            /* Exception ordering (§4/§9): check AFTER the guest memory op.
             * A faulting access raises before any finding is recorded; the
             * post-op check publishes the candidate only once the access has
             * architecturally succeeded.  t_addr_copy stays live across the
             * op because the op's own address temp is dead after it (TCG
             * liveness). */
            add_void_call_3_after(snapshot_memcheck_helper, t_addr_copy,
                                  t_size, t_pc, op, NULL, tcg_ctx);
            MARK_TEMP_AS_NOT_ALLOCATED(t_addr_copy);
            break;
        }
        default:
            break;
        }
    }
}

/* ------------------------------------------------------------------------
 * XMM load/store pairing by dataflow, not physical adjacency.
 *
 * The symbolic engine models XMM register traffic by matching a guest
 * memory op with the XMM register access that carries its value:
 *
 *     qemu_ld_i64  tmp0, addr, ...   <- guest load
 *     st32_i64     tmp0, env, xmm    <- XMM write   (movss xmm, ea)
 *     ld_i64       tmp1, env, xmm    <- XMM read
 *     qemu_st_i64  tmp1, addr, ...   <- guest store  (movss ea, xmm)
 *
 * Historically these were matched with `QTAILQ_NEXT(op)`/`prev_op`, i.e.
 * assuming the pair is physically adjacent in the TCG stream.  The
 * semantic-event instrumentation (OSPREY `BINRADAR_OSPREY_ENABLE=1` or
 * memcheck `BINRADAR_MEMCHECK_ENABLE=1`, both via `sem_events_active()`)
 * emits helper calls after every guest memory op, so the stream becomes
 *
 *     qemu_ld_i64  tmp0, addr, ...
 *     call         sem_mem_access    <- inserted event helper
 *     st32_i64     tmp0, env, xmm
 *
 * and the adjacency test no longer sees the load.  The store then hits the
 * "unmodeled XMM store" abort path and the tracer dies during translation,
 * before the forkserver handshake (symptom: `EOF while reading from
 * forkserver`).
 *
 * The matcher below finds the pair by *dataflow* within the current guest
 * instruction: it searches the TCG stream for the op that produces (or
 * consumes) the same TCG value temp, skipping helper calls that do not
 * redefine that temp, and never crossing an `INDEX_op_insn_start`
 * boundary.  It is translation-time only (bounded TB traversal, no guest
 * work, no runtime allocation).
 * ------------------------------------------------------------------------ */

/* Number of input args of `opc` in the *current* stream: `call` carries a
 * variable count in TCGOP_CALLI, everything else in its op def. */
static inline size_t tcg_op_nb_iargs(const TCGOp* op)
{
    if (op->opc == INDEX_op_call) {
        return TCGOP_CALLI(op);
    }
    return tcg_op_defs[op->opc].nb_iargs;
}

/* First input arg index of `opc` (outputs come first). */
static inline size_t tcg_op_first_iarg(const TCGOp* op)
{
    if (op->opc == INDEX_op_call) {
        return TCGOP_CALLO(op);
    }
    return tcg_op_defs[op->opc].nb_oargs;
}

/* Does `op` define `t` (write it as an output)?  Calls count: any call
 * output redefines its temp. */
static inline bool tcg_op_defines_temp(const TCGOp* op, const TCGTemp* t)
{
    if (op->opc == INDEX_op_call) {
        for (size_t i = 0; i < TCGOP_CALLO(op); i++) {
            if (arg_temp(op->args[i]) == t) {
                return true;
            }
        }
        return false;
    }
    const TCGOpDef* def = &tcg_op_defs[op->opc];
    for (size_t i = 0; i < def->nb_oargs; i++) {
        if (arg_temp(op->args[i]) == t) {
            return true;
        }
    }
    return false;
}

/* Does `op` read `t` (use it as an input)? */
static inline bool tcg_op_uses_temp(const TCGOp* op, const TCGTemp* t)
{
    size_t first = tcg_op_first_iarg(op);
    size_t count = tcg_op_nb_iargs(op);
    for (size_t i = 0; i < count; i++) {
        TCGArg a = op->args[first + i];
        if (a != TCG_CALL_DUMMY_ARG && arg_temp(a) == t) {
            return true;
        }
    }
    return false;
}

/* Walk forward from `from` (exclusive) and return the first op that uses
 * `t` as an input, or NULL.  Stops at the first redefinition of `t` (the
 * value we are tracking is gone) and never crosses an instruction
 * boundary. */
static TCGOp* find_next_temp_use(TCGOp* from, TCGTemp* t)
{
    for (TCGOp* op = QTAILQ_NEXT(from, link); op != NULL;
         op = QTAILQ_NEXT(op, link)) {
        if (op->opc == INDEX_op_insn_start) {
            return NULL;
        }
        if (tcg_op_defines_temp(op, t)) {
            return NULL;
        }
        if (tcg_op_uses_temp(op, t)) {
            return op;
        }
    }
    return NULL;
}

/* Walk backward from `from` (exclusive) and return the first op that
 * defines `t` as an output, or NULL.  Ops that merely read `t` are
 * traversed.  Stops at the instruction boundary. */
static TCGOp* find_prev_temp_def(TCGOp* from, TCGTemp* t)
{
    for (TCGOp* op = QTAILQ_PREV(from, link); op != NULL;
         op = QTAILQ_PREV(op, link)) {
        if (op->opc == INDEX_op_insn_start) {
            return NULL;
        }
        if (tcg_op_defines_temp(op, t)) {
            return op;
        }
    }
    return NULL;
}

/* Is `op` the XMM register write paired with the memory load `load`?
 * Requires the same value temp and a store into an XMM offset. */
static inline bool is_paired_xmm_store_of(TCGOp* op, TCGOp* load)
{
    return op != NULL && op->opc == INDEX_op_st_i64 &&
           arg_temp(op->args[0]) == arg_temp(load->args[0]) &&
           is_xmm_offset(op->args[2]);
}

/* Is `op` the XMM register read paired with the memory store `store`?
 * Requires the same value temp and a load from an XMM offset. */
static inline bool is_paired_xmm_load_of(TCGOp* op, TCGOp* store)
{
    return op != NULL && op->opc == INDEX_op_ld_i64 &&
           arg_temp(op->args[0]) == arg_temp(store->args[0]) &&
           is_xmm_offset(op->args[2]);
}

/* Was the XMM register write `store` already modelled by one of the load
 * handlers above?  Its value temp must be produced within the same guest
 * instruction by either
 *   - a guest memory load  (`qemu_ld_i64`: `movss/movsd xmm, ea`), whose
 *     `qemu_ld_i64` handler emitted the shadow copy, or
 *   - an XMM register load  (`ld_i64`: `movaps/movss` reg,reg), whose
 *     `ld_i64` handler emitted the register-to-register shadow copy.
 * Those stores are the second half of an already-handled pair and need no
 * further symbolic action; anything else is genuinely unmodelled. */
static inline bool is_modelled_xmm_store(TCGOp* store)
{
    TCGOp* producer =
        find_prev_temp_def(store, arg_temp(store->args[0]));
    return producer != NULL &&
           (producer->opc == INDEX_op_qemu_ld_i64 ||
            producer->opc == INDEX_op_ld_i64);
}

static int instrument = 0;
int        parse_translation_block(TranslationBlock* tb, uintptr_t tb_pc,
                                   uint8_t* tb_code, TCGContext* tcg_ctx, CPUArchState *cpu_env)
{
#if 0
    {
        TCGOp* op;
        QTAILQ_FOREACH(op, &tcg_ctx->ops, link)
        {
            // skip TB prologue
            if (op->opc != INDEX_op_insn_start) {
                continue;
            }

            TCGTemp* t_pc = new_non_conflicting_temp(TCG_TYPE_PTR);
            tcg_movi(t_pc, (uintptr_t)tb_pc, 0, op, NULL, tcg_ctx);
            TCGTemp* t_mode = new_non_conflicting_temp(TCG_TYPE_PTR);
            tcg_movi(t_mode, (uintptr_t)mode, 0, op, NULL, tcg_ctx);
            add_void_call_2(visitTB_debug, t_pc, t_mode, op, NULL, tcg_ctx);
            tcg_temp_free_internal(t_pc);
            tcg_temp_free_internal(t_mode);
            break;
        }
    }
#endif
    if (symbolic_mode == 0)
        return 0;
    memset(used_temps_idxs, 0, sizeof(used_temps_idxs));
    /* The entrypoint itself may be a model/PLT address (e.g. malloc@plt).
     * Its TB is translated while mode == 2 (post-dispatch re-lookup), so the
     * mode-2 gate below would skip the entrypoint instrumentation entirely
     * and collapse the forkserver hit count to zero.  Emit the hit counter
     * here for mode-2 TBs; the main pass emits it for mode 0/1 TBs. */
    if (tb_pc == binradar_entrypoint && mode == 2 &&
        !is_in_e9_exclude_region(tb_pc)) {
        TCGOp *op;
        QTAILQ_FOREACH(op, &tcg_ctx->ops, link) {
            if (op->opc != INDEX_op_insn_start) {
                continue;
            }
            emit_forkserver_entry(op, tb_pc, tcg_ctx, cpu_env);
            break;
        }
    }
#if 1
    if (mode == 2) {
        return 0;
    }
#endif
    if (is_in_e9_exclude_region(tb_pc)) {
        // log_msg("[instrument] [skip] [patch region] [pc %lx]\n", tb_pc);
        return 0;
    }
    int force_flush_cache = 0;
    if (symbolic_mode == 1) {
        instrument = 1;
        force_flush_cache = 1;
        symbolic_mode = 2;
    }

    if (s_config.coverage_tracer) {
        TCGOp* op;
        QTAILQ_FOREACH(op, &tcg_ctx->ops, link)
        {

            // skip TB prologue
            if (op->opc != INDEX_op_insn_start) {
                continue;
            }

            TCGTemp* t_pc = new_non_conflicting_temp(TCG_TYPE_PTR);
            tcg_movi(t_pc, (uintptr_t)tb_pc, 0, op, NULL, tcg_ctx);
            add_void_call_1(visitTB, t_pc, op, NULL, tcg_ctx);
            tcg_temp_free_internal(t_pc);
            break;
        }
        return 0;
    }

    /* Capacity freezes still collect baseline access lanes. Only after
     * baseline analysis may we omit symbolic IR. Keep the original temp
     * lifetime walk, entry/PC hooks and post-success scalar load witnesses;
     * memcheck runs separately on this same TB. */
    const bool observation_only =
        collection_stop_reason == SYMBOLIC_COLLECTION_REPLAY_OBSERVATION;
    if (observation_only) {
        instrument = 0;
    } else {
        register_helpers();
    }

    TCGTempStaticState temp_static_state[TCG_MAX_TEMPS] = {0};
    uint64_t temp_disp[TCG_MAX_TEMPS] = {0};

    if (instrument && 0) {
        detect_load_loop(tcg_ctx);
    }

    size_t    label_targets_size = 16;
    uintptr_t label_targets[label_targets_size];
    if (!observation_only) {
        collect_label_targets(tcg_ctx, label_targets, label_targets_size);
    }

#if 0
    int ops_to_skip = -1;
    if (instrument) {
        ops_to_skip = detect_memmove_xmm(tcg_ctx);
    }
#endif

    TCGOp *op;
    TCGOp *next_original_op;
    int    hit_first_instr = 0;

    uintptr_t pc = 0;
    for (op = QTAILQ_FIRST(&tcg_ctx->ops); op != NULL;
         op = next_original_op)
    {
        /* Instrumentation calls inserted before or after this operation are
         * generated code, not original IR to instrument recursively. */
        next_original_op = QTAILQ_NEXT(op, link);
        /* Scratch tracking walks only original ops. A last use transferred
         * to inserted instrumentation still ends before next_original_op. */
        const unsigned deaths = op->life / DEAD_ARG;
        const size_t outputs = tcg_op_first_iarg(op);
        uint64_t output_disp = 0;
#if 0
        for (size_t idx = 0; idx < op_to_add_size; idx++) {
            tcg_op_insert_before_op(tcg_ctx, op, op_to_add[idx]);
            op_to_add[idx] = NULL;
        }
        op_to_add_size = 0;
#endif


#if 0
        if (ops_to_skip > 0) {
            instrument = 0;
            ops_to_skip--;
        }
#endif

        // skip TB prologue
        if (op->opc != INDEX_op_insn_start && !hit_first_instr) {
            continue;
        }

        switch (op->opc) {

            case INDEX_op_insn_start:

#if BRANCH_COVERAGE == FUZZOLIC || DEBUG_EXPR_CONSISTENCY || VISIT_LINEARIZATION
                if (hit_first_instr == 0
#if DEBUG_EXPR_CONSISTENCY
                    || 1
#endif
                        ) {
                    TCGTemp* t_pc = new_non_conflicting_temp(TCG_TYPE_PTR);
                    tcg_movi(t_pc, (uintptr_t)op->args[0], 0, op, NULL, tcg_ctx);
                    add_void_call_1(visitTB, t_pc, op, NULL, tcg_ctx);
                    tcg_temp_free_internal(t_pc);
                } else {
#if DEBUG_EXPR_CONSISTENCY
                    TCGTemp* t_pc = new_non_conflicting_temp(TCG_TYPE_PTR);
                    tcg_movi(t_pc, (uintptr_t)op->args[0], 0, op, NULL, tcg_ctx);
                    add_void_call_1(updatePC, t_pc, op, NULL, tcg_ctx);
                    tcg_temp_free_internal(t_pc);
#endif
                }
#endif

                hit_first_instr = 1;
                pc              = op->args[0];
                
                if (pc >= symbolic_start_code && pc < symbolic_end_code) {
                    // printf("[sympc] [pc %lx]\n", pc);
                    TCGTemp* t_pc = new_non_conflicting_temp(TCG_TYPE_PTR);
                    tcg_movi(t_pc, (uintptr_t)op->args[0], 0, op, NULL, tcg_ctx);
                    add_void_call_1(update_last_translation_block, t_pc, op, NULL, tcg_ctx);
                    tcg_temp_free_internal(t_pc);
                    if (binradar_entrypoint == pc) {
                        emit_forkserver_entry(op, pc, tcg_ctx, cpu_env);
                    }
                }


                if (observation_only) break;
                if (instrument == 0 &&
                    (s_config.symbolic_exec_start_addr == 0x0 ||
                     pc == s_config.symbolic_exec_start_addr)) {
                    // ToDo: we could start instrumenting when we inject
                    //       for the first time a symbolic data?
                    instrument        = 1;
                    // force_flush_cache = 1;
                } else if (instrument == 1 &&
                           pc == s_config.symbolic_exec_stop_addr) {
                    instrument = 0;
                    end_symbolic_mode();

#if 0
                    for (size_t i = 0; i < CONST_MAP_SIZE; i++) {
                        if (const_mem_map[i].used > 0) {
                            printf("Memory slice #%lu used %u times\n", i, const_mem_map[i].used);
                        }
                    }
#endif
                    force_flush_cache = 1;
                }

                if (instrument) {
                    debug_printf("Instrumenting %lx\n", op->args[0]);
                    if (pc == s_config.symbolic_exec_reg_instr_addr) {
                        make_reg_symbolic(s_config.symbolic_exec_reg_name, op,
                                          tcg_ctx);
                    }
                }

                LIB_MODEL model = 0;
                if (plt_addrs) {
                    model = (LIB_MODEL) g_hash_table_lookup(plt_addrs, (gpointer) pc);
                }
                if (model == REALLOC && 0) {
                    printf("Found model stub %d at %lx\n", model, pc);
#if 0
                if (pc == s_config.plt_stub_malloc ||
                    pc == s_config.plt_stub_realloc ||
                    pc == s_config.plt_stub_free ||
                    pc == s_config.plt_stub_printf) {
#endif
                    TCGTemp* t_rdi = tcg_find_temp_arch_reg(tcg_ctx, "rdi");
                    clear_temp(temp_idx(t_rdi), op, tcg_ctx);
                    TCGTemp* t_rsi = tcg_find_temp_arch_reg(tcg_ctx, "rsi");
                    clear_temp(temp_idx(t_rsi), op, tcg_ctx);
                    TCGTemp* t_rdx = tcg_find_temp_arch_reg(tcg_ctx, "rdx");
                    clear_temp(temp_idx(t_rdx), op, tcg_ctx);
                    TCGTemp* t_rcx = tcg_find_temp_arch_reg(tcg_ctx, "rcx");
                    clear_temp(temp_idx(t_rcx), op, tcg_ctx);
                    TCGTemp* t_r8 = tcg_find_temp_arch_reg(tcg_ctx, "r8");
                    clear_temp(temp_idx(t_r8), op, tcg_ctx);
                    TCGTemp* t_r9 = tcg_find_temp_arch_reg(tcg_ctx, "r9");
                    clear_temp(temp_idx(t_r9), op, tcg_ctx);
                }
                break;

            case INDEX_op_set_label:
                break;

            // moving a constant into a temp does not create symbolic exprs
            case INDEX_op_movi_i64:
            case INDEX_op_movi_i32:
                mark_temp_as_in_use(arg_temp(op->args[0]));
                if (instrument) {
                    TCGTemp* t = arg_temp(op->args[0]);
#if 1
                    clear_temp(temp_idx(t), op, tcg_ctx);
#else
                    TCGTemp* t_idx = new_non_conflicting_temp(TCG_TYPE_PTR);
                    tcg_movi(t_idx, (uintptr_t)temp_idx(t), 0, op, NULL,
                             tcg_ctx);
                    add_void_call_1(clear_temp_helper, t_idx, op, NULL,
                                    tcg_ctx);
                    tcg_temp_free_internal(t_idx);
#endif
                }
                break;

            // we always move exprs between temps, avoiding any check on the
            // source ToDo: branchless but more expensive?
            case INDEX_op_mov_i64:
            case INDEX_op_mov_i32:
                mark_temp_as_in_use(arg_temp(op->args[0]));
                mark_temp_as_in_use(arg_temp(op->args[1]));
                if (instrument) {
                    TCGTemp* from = arg_temp(op->args[1]);
                    TCGTemp* to   = arg_temp(op->args[0]);
                    size_t   size = op->opc == INDEX_op_mov_i64 ? 0 : 4;
#if 1
                    move_temp(temp_idx(from), temp_idx(to), size, op, tcg_ctx);
#else
                    TCGTemp* t_to_idx = new_non_conflicting_temp(TCG_TYPE_PTR);
                    tcg_movi(t_to_idx, (uintptr_t)temp_idx(to), 0, op, NULL,
                             tcg_ctx);
                    TCGTemp* t_from_idx =
                        new_non_conflicting_temp(TCG_TYPE_PTR);
                    tcg_movi(t_from_idx, (uintptr_t)temp_idx(from), 0, op, NULL,
                             tcg_ctx);

                    if (size == sizeof(uintptr_t) || size == 0) {
#if DEBUG_EXPR_CONSISTENCY
                        MARK_TEMP_AS_ALLOCATED(from);
                        add_void_call_3(move_temp_helper, t_from_idx, t_to_idx, from,
                                        op, NULL, tcg_ctx);
                        MARK_TEMP_AS_NOT_ALLOCATED(from);
#else
                        add_void_call_2(move_temp_helper, t_from_idx, t_to_idx,
                                        op, NULL, tcg_ctx);
#endif
                    } else {
                        TCGTemp* t_size =
                            new_non_conflicting_temp(TCG_TYPE_PTR);
                        tcg_movi(t_size, (uintptr_t)size, 0, op, NULL, tcg_ctx);
#if DEBUG_EXPR_CONSISTENCY
                        MARK_TEMP_AS_ALLOCATED(from);
                        add_void_call_4(move_temp_size_helper, t_from_idx,
                                        t_to_idx, from, t_size, op, NULL, tcg_ctx);
                        MARK_TEMP_AS_NOT_ALLOCATED(from);
#else
                        add_void_call_3(move_temp_size_helper, t_from_idx,
                                        t_to_idx, t_size, op, NULL, tcg_ctx);
#endif
                        tcg_temp_free_internal(t_size);
                    }
                    tcg_temp_free_internal(t_to_idx);
                    tcg_temp_free_internal(t_from_idx);
#endif
                    if (op->opc == INDEX_op_mov_i64) {
                        output_disp = temp_disp[temp_idx(from)];
                    }
                }
                break;

            case INDEX_op_add_i64:
            case INDEX_op_sub_i32:
            case INDEX_op_sub_i64:
            case INDEX_op_mul_i64:
            case INDEX_op_mul_i32:
            case INDEX_op_div_i64:
            case INDEX_op_divu_i64:
            case INDEX_op_rem_i64:
            case INDEX_op_remu_i64:
            case INDEX_op_and_i64:
            case INDEX_op_or_i32:
            case INDEX_op_or_i64:
            case INDEX_op_xor_i64:
            case INDEX_op_shl_i64:
            case INDEX_op_shr_i64:
            case INDEX_op_sar_i32:
            case INDEX_op_sar_i64:
            case INDEX_op_rotl_i32:
            case INDEX_op_rotl_i64:
            case INDEX_op_rotr_i32:
            case INDEX_op_rotr_i64:
            case INDEX_op_ctz_i64:
            case INDEX_op_clz_i64:
            case INDEX_op_andc_i64:
                mark_temp_as_in_use(arg_temp(op->args[0]));
                mark_temp_as_in_use(arg_temp(op->args[1]));
                mark_temp_as_in_use(arg_temp(op->args[2]));
                if (instrument) {
                    OPKIND   bin_opkind = get_opkind(op->opc);
                    TCGTemp* t_out      = arg_temp(op->args[0]);
                    TCGTemp* t_a        = arg_temp(op->args[1]);
                    TCGTemp* t_b        = arg_temp(op->args[2]);

                    size_t size;
                    if (t_a->type == TCG_TYPE_I32) {
                        size = 4;
                    } else {
                        size = 0;
                        assert(t_a->type == TCG_TYPE_I64);
                    }

#if !VISIT_LINEARIZATION
                    qemu_binop(bin_opkind, t_out, t_a, t_b, size, op, tcg_ctx);
#else
                    TCGTemp* t_opkind = new_non_conflicting_temp(TCG_TYPE_PTR);
                    tcg_movi(t_opkind, (uintptr_t)bin_opkind, 0, op, NULL,
                             tcg_ctx);

                    uint64_t v = 0;
                    v          = PACK_0(v, temp_idx(t_out));
                    v          = PACK_1(v, temp_idx(t_a));
                    v          = PACK_2(v, temp_idx(t_b));
                    v          = PACK_3(v, size);

                    TCGTemp* t_packed_idx =
                        new_non_conflicting_temp(TCG_TYPE_PTR);
                    tcg_movi(t_packed_idx, v, 0, op, NULL, tcg_ctx);

                    MARK_TEMP_AS_ALLOCATED(t_a);
                    MARK_TEMP_AS_ALLOCATED(t_b);
                    add_void_call_4(qemu_binop_helper, t_opkind, t_packed_idx,
                                    t_a, t_b, op, NULL, tcg_ctx);
                    MARK_TEMP_AS_NOT_ALLOCATED(t_a);
                    MARK_TEMP_AS_NOT_ALLOCATED(t_b);
                    tcg_temp_free_internal(t_opkind);
                    tcg_temp_free_internal(t_packed_idx);
#endif
                    if (op->opc == INDEX_op_add_i64 || op->opc == INDEX_op_sub_i64) {
                        size_t a = temp_idx(t_a), b = temp_idx(t_b);
                        bool a_const = temp_static_state[a].is_alive && temp_static_state[a].is_const;
                        bool b_const = temp_static_state[b].is_alive && temp_static_state[b].is_const;
                        if (a_const != b_const && (b_const || op->opc == INDEX_op_add_i64)) {
                            uintptr_t disp = temp_static_state[a_const ? a : b].const_value;
                            if (op->opc == INDEX_op_sub_i64) disp = -disp;
                            disp += unpack_disp(temp_disp[a_const ? b : a]);
                            output_disp = pack_disp(disp);
                        }
                    }
                }
                break;

            case INDEX_op_discard:
                mark_temp_as_in_use(arg_temp(op->args[0]));
                if (instrument) {
                    TCGTemp* t = arg_temp(op->args[0]);
#if 1
                    clear_temp(temp_idx(t), op, tcg_ctx);
#else
                    TCGTemp* t_idx = new_non_conflicting_temp(TCG_TYPE_PTR);
                    tcg_movi(t_idx, (uintptr_t)temp_idx(t), 0, op, NULL,
                             tcg_ctx);
                    add_void_call_1(clear_temp_helper, t_idx, op, NULL,
                                    tcg_ctx);
                    tcg_temp_free_internal(t_idx);
#endif
                    temp_disp[temp_idx(t)] = 0;
                    temp_static_state[temp_idx(t)].is_alive = 0;
                }
                break;

            case INDEX_op_qemu_ld_i32: // ToDo: check this
            case INDEX_op_qemu_ld_i64:
                mark_temp_as_in_use(arg_temp(op->args[0]));
                mark_temp_as_in_use(arg_temp(op->args[1]));
                if (instrument || observation_only) {

                    TCGOp* xmm_store =
                        find_next_temp_use(op, arg_temp(op->args[0]));
                    bool xmm_load = get_mem_op_size(get_memop(op->args[2])) == 8 &&
                                    is_paired_xmm_store_of(xmm_store, op);
                    if (xmm_load && observation_only) break; /* not a scalar witness */

                    TCGTemp* t_val = arg_temp(op->args[0]);
                    TCGTemp* t_ptr = arg_temp(op->args[1]);
                    TCGTemp* t_addr_copy = new_non_conflicting_temp(t_ptr->type);
                    MARK_TEMP_AS_ALLOCATED(t_ptr);
                    tcg_mov(t_addr_copy, t_ptr, 0, 0, op, NULL, tcg_ctx);
                    MARK_TEMP_AS_NOT_ALLOCATED(t_ptr);

                    if (xmm_load) {
                        /* The address may be overwritten by the load. Save it
                         * above, but only observe and propagate a lane after
                         * the JIT has loaded it without faulting. The paired
                         * store guarantees an original successor. */
                        TCGTemp *t_env = arg_temp(xmm_store->args[1]);
                        TCGTemp *t_offset = new_non_conflicting_temp(TCG_TYPE_PTR);
                        TCGTemp *t_loaded_value = new_non_conflicting_temp(TCG_TYPE_I64);
                        MARK_TEMP_AS_ALLOCATED(t_val);
                        TCGOp *post_op = add_loaded_value_after(
                            t_loaded_value, t_val, op, tcg_ctx);
                        MARK_TEMP_AS_NOT_ALLOCATED(t_val);
                        add_movi_after(t_offset, xmm_store->args[2], post_op, tcg_ctx);
                        MARK_TEMP_AS_ALLOCATED(t_env);
                        add_void_call_4(qemu_xmm_load, t_env, t_addr_copy, t_offset,
                                        t_loaded_value, next_original_op, NULL, tcg_ctx);
                        MARK_TEMP_AS_NOT_ALLOCATED(t_env);
                        tcg_temp_free_internal(t_loaded_value);
                        tcg_temp_free_internal(t_offset);
                        tcg_temp_free_internal(t_addr_copy);
                    } else {
#if 0
                        TCGMemOp  mem_op = get_memop(op->args[2]);
                        uintptr_t offset = (uintptr_t)get_mmuidx(op->args[2]);
                        qemu_load(t_ptr, t_val, offset, mem_op, op,
                                tcg_ctx); // bugged
#else
                        uintptr_t mem_op_value = make_mem_op_offset(
                            get_memop(op->args[2]), get_mmuidx(op->args[2]));
                        uintptr_t packed_idx = PACK_0(0, temp_idx(t_ptr));
                        packed_idx = PACK_1(packed_idx, temp_idx(t_val));
                        uint64_t disp_pack_value = temp_disp[temp_idx(t_ptr)];
                        TCGTemp* t_mem_op =
                            new_non_conflicting_temp(TCG_TYPE_PTR);
                        TCGTemp* t_packed_idx =
                            new_non_conflicting_temp(TCG_TYPE_PTR);
                        TCGTemp* t_load_pc =
                            new_non_conflicting_temp(TCG_TYPE_PTR);
                        TCGTemp* t_disp_pack =
                            new_non_conflicting_temp(TCG_TYPE_PTR);
                        TCGTemp *t_cpu_env =
                            new_non_conflicting_temp(TCG_TYPE_PTR);
                        TCGTemp *t_loaded_value =
                            new_non_conflicting_temp(TCG_TYPE_I64);
                        MARK_TEMP_AS_ALLOCATED(t_val);
                        TCGOp *post_op = add_loaded_value_after(
                            t_loaded_value, t_val, op, tcg_ctx);
                        post_op = add_movi_after(
                            t_cpu_env, (uintptr_t)cpu_env, post_op, tcg_ctx);
                        post_op = add_movi_after(
                            t_mem_op, mem_op_value, post_op, tcg_ctx);
                        post_op = add_movi_after(
                            t_packed_idx, packed_idx, post_op, tcg_ctx);
                        post_op = add_movi_after(t_load_pc, pc, post_op, tcg_ctx);
                        post_op = add_movi_after(
                            t_disp_pack, disp_pack_value, post_op, tcg_ctx);
                        add_memory_call(qemu_load_helper, t_cpu_env, t_addr_copy,
                                        t_mem_op, t_packed_idx, t_load_pc,
                                        t_disp_pack, t_loaded_value, post_op,
                                        true, tcg_ctx);
                        MARK_TEMP_AS_NOT_ALLOCATED(t_val);
                        tcg_temp_free_internal(t_loaded_value);
                        tcg_temp_free_internal(t_addr_copy);
                        tcg_temp_free_internal(t_mem_op);
                        tcg_temp_free_internal(t_packed_idx);
                        tcg_temp_free_internal(t_load_pc);
                        tcg_temp_free_internal(t_disp_pack);
                        tcg_temp_free_internal(t_cpu_env);
#endif
                    }
                }
                break;

            case INDEX_op_qemu_st_i32: // ToDo: check this
            case INDEX_op_qemu_st_i64:
                mark_temp_as_in_use(arg_temp(op->args[0]));
                mark_temp_as_in_use(arg_temp(op->args[1]));
                if (instrument) {

                    TCGOp* xmm_load =
                        find_prev_temp_def(op, arg_temp(op->args[0]));
                    if (get_mem_op_size(get_memop(op->args[2])) == 8 &&
                        is_paired_xmm_load_of(xmm_load, op)) {

                        TCGTemp* t_dst = arg_temp(op->args[1]);

                        TCGTemp* t_size =
                            new_non_conflicting_temp(TCG_TYPE_PTR);
                        tcg_movi(t_size, (uintptr_t)8, 0, op, NULL, tcg_ctx);

                        TCGTemp* t_src = new_non_conflicting_temp(TCG_TYPE_PTR);
                        tcg_movi(t_src, (uintptr_t)xmm_load->args[2], 0, op,
                                 NULL, tcg_ctx);

                        TCGTemp* t_env = arg_temp(xmm_load->args[1]);
                        MARK_TEMP_AS_ALLOCATED(t_env);
                        tcg_binop(t_src, t_src, t_env, 0, 0, 0, ADD, op, NULL,
                                  tcg_ctx);
                        MARK_TEMP_AS_NOT_ALLOCATED(t_env);

                        MARK_TEMP_AS_ALLOCATED(t_dst);
                        TCGTemp *t_cpu_env = new_non_conflicting_temp(TCG_TYPE_PTR);
                        tcg_movi(t_cpu_env, (uintptr_t)cpu_env, 0, op, NULL, tcg_ctx);
                        add_void_call_4(qemu_memmove, t_cpu_env, t_src, t_dst, t_size, op,
                                        NULL, tcg_ctx);
                        MARK_TEMP_AS_NOT_ALLOCATED(t_dst);
                        tcg_temp_free_internal(t_src);
                        tcg_temp_free_internal(t_size);
                        tcg_temp_free_internal(t_cpu_env);

                    } else {
                        TCGTemp* t_val = arg_temp(op->args[0]);
                        TCGTemp* t_ptr = arg_temp(op->args[1]);
#if 0
                        TCGMemOp  mem_op = get_memop(op->args[2]);
                        uintptr_t offset = (uintptr_t)get_mmuidx(op->args[2]);
                        qemu_store(t_ptr, t_val, offset, mem_op, op, tcg_ctx);
#else
                        TCGTemp* t_mem_op =
                            new_non_conflicting_temp(TCG_TYPE_PTR);
                        tcg_movi(t_mem_op,
                                 make_mem_op_offset(get_memop(op->args[2]),
                                                    get_mmuidx(op->args[2])),
                                 0, op, NULL, tcg_ctx);
                        TCGTemp* t_ptr_idx =
                            new_non_conflicting_temp(TCG_TYPE_PTR);
                        tcg_movi(t_ptr_idx, (uintptr_t)temp_idx(t_ptr), 0, op,
                                 NULL, tcg_ctx);
                        TCGTemp* t_val_idx =
                            new_non_conflicting_temp(TCG_TYPE_PTR);
                        tcg_movi(t_val_idx, (uintptr_t)temp_idx(t_val), 0, op,
                                 NULL, tcg_ctx);
                        TCGTemp* t_disp_pack =
                            new_non_conflicting_temp(TCG_TYPE_PTR);
                        tcg_movi(t_disp_pack, temp_disp[temp_idx(t_ptr)], 0,
                                 op, NULL, tcg_ctx);
                        TCGTemp *t_cpu_env = new_non_conflicting_temp(TCG_TYPE_PTR);
                        tcg_movi(t_cpu_env, (uintptr_t)cpu_env, 0, op, NULL, tcg_ctx);
                        MARK_TEMP_AS_ALLOCATED(t_ptr);
                        MARK_TEMP_AS_ALLOCATED(t_val);
                        add_memory_call(qemu_store_helper, t_cpu_env, t_ptr, t_mem_op,
                                        t_ptr_idx, t_val_idx, t_val, t_disp_pack,
                                        op, false, tcg_ctx);
                        MARK_TEMP_AS_NOT_ALLOCATED(t_val);
                        MARK_TEMP_AS_NOT_ALLOCATED(t_ptr);
                        tcg_temp_free_internal(t_mem_op);
                        tcg_temp_free_internal(t_ptr_idx);
                        tcg_temp_free_internal(t_val_idx);
                        tcg_temp_free_internal(t_disp_pack);
                        tcg_temp_free_internal(t_cpu_env);
#endif
                    }
                }
                break;

            case INDEX_op_ld_i32:
            case INDEX_op_ld_i64:
            case INDEX_op_ld32s_i64:
            case INDEX_op_ld32u_i64:
                mark_temp_as_in_use(arg_temp(op->args[0]));
                mark_temp_as_in_use(arg_temp(op->args[1]));
                if (instrument) {
                    uintptr_t offset = (uintptr_t)op->args[2];

                    if (is_xmm_offset(offset)) {

                        TCGOp* xmm_store =
                            find_next_temp_use(op, arg_temp(op->args[0]));
                        if (op->opc == INDEX_op_ld_i64 &&
                            is_paired_xmm_store_of(xmm_store, op)) {

                            // move between two xmm registers

                            TCGTemp* t_size =
                                new_non_conflicting_temp(TCG_TYPE_PTR);
                            tcg_movi(t_size, (uintptr_t)8, 0, op, NULL,
                                     tcg_ctx);

                            TCGTemp* t_src =
                                new_non_conflicting_temp(TCG_TYPE_PTR);
                            tcg_movi(t_src, (uintptr_t)op->args[2], 0, op, NULL,
                                     tcg_ctx);

                            TCGTemp* t_dst =
                                new_non_conflicting_temp(TCG_TYPE_PTR);
                            tcg_movi(t_dst, (uintptr_t)xmm_store->args[2], 0, op,
                                     NULL, tcg_ctx);

                            TCGTemp* t_env = arg_temp(xmm_store->args[1]);

                            MARK_TEMP_AS_ALLOCATED(t_env);
                            tcg_binop(t_src, t_src, t_env, 0, 0, 0, ADD, op,
                                      NULL, tcg_ctx);
                            tcg_binop(t_dst, t_dst, t_env, 0, 0, 0, ADD, op,
                                      NULL, tcg_ctx);
                            MARK_TEMP_AS_NOT_ALLOCATED(t_env);

                            MARK_TEMP_AS_ALLOCATED(t_src);
                            TCGTemp *t_cpu_env = new_non_conflicting_temp(TCG_TYPE_PTR);
                            tcg_movi(t_cpu_env, (uintptr_t)cpu_env, 0, op, NULL, tcg_ctx);
                            add_void_call_4(qemu_memmove, t_cpu_env, t_src, t_dst, t_size,
                                            op, NULL, tcg_ctx);
                            MARK_TEMP_AS_NOT_ALLOCATED(t_src);
                            tcg_temp_free_internal(t_dst);
                            tcg_temp_free_internal(t_src);
                            tcg_temp_free_internal(t_size);
                            tcg_temp_free_internal(t_cpu_env);

                        } else if (op->opc == INDEX_op_ld_i64 ||
                                   op->opc == INDEX_op_ld32u_i64) {

                            // move from xmm register to general purpose
                            // register

                            TCGTemp* t_val = arg_temp(op->args[0]);
                            TCGTemp* t_ptr = arg_temp(op->args[1]);
                            TCGTemp* t_addr_copy =
                                new_non_conflicting_temp(t_ptr->type);
                            MARK_TEMP_AS_ALLOCATED(t_ptr);
                            tcg_mov(t_addr_copy, t_ptr, 0, 0, op, NULL,
                                    tcg_ctx);
                            MARK_TEMP_AS_NOT_ALLOCATED(t_ptr);
                            TCGTemp* t_mem_op =
                                new_non_conflicting_temp(TCG_TYPE_PTR);
                            TCGTemp* t_packed_idx =
                                new_non_conflicting_temp(TCG_TYPE_PTR);
                            TCGTemp* t_load_pc =
                                new_non_conflicting_temp(TCG_TYPE_PTR);
                            TCGTemp* t_disp_pack =
                                new_non_conflicting_temp(TCG_TYPE_PTR);
                            TCGTemp *t_cpu_env =
                                new_non_conflicting_temp(TCG_TYPE_PTR);
                            TCGTemp *t_loaded_value =
                                new_non_conflicting_temp(TCG_TYPE_I64);
                            uint32_t mem_op_kind =
                                op->opc == INDEX_op_ld_i64 ? MO_LEQ : MO_LEUL;
                            MARK_TEMP_AS_ALLOCATED(t_val);
                            TCGOp *post_op = add_loaded_value_after(
                                t_loaded_value, t_val, op, tcg_ctx);
                            post_op = add_movi_after(
                                t_cpu_env, (uintptr_t)cpu_env, post_op, tcg_ctx);
                            post_op = add_movi_after(
                                t_mem_op,
                                make_mem_op_offset(mem_op_kind, offset),
                                post_op, tcg_ctx);
                            post_op = add_movi_after(
                                t_packed_idx, PACK_1(TCG_MAX_TEMPS + 1, temp_idx(t_val)),
                                post_op, tcg_ctx);
                            post_op = add_movi_after(t_load_pc, pc, post_op, tcg_ctx);
                            post_op = add_movi_after(
                                t_disp_pack, 0, post_op, tcg_ctx);
                            add_memory_call(qemu_load_helper, t_cpu_env, t_addr_copy,
                                            t_mem_op, t_packed_idx, t_load_pc,
                                            t_disp_pack, t_loaded_value, post_op,
                                            true, tcg_ctx);
                            MARK_TEMP_AS_NOT_ALLOCATED(t_val);
                            tcg_temp_free_internal(t_loaded_value);
                            tcg_temp_free_internal(t_addr_copy);
                            tcg_temp_free_internal(t_mem_op);
                            tcg_temp_free_internal(t_packed_idx);
                            tcg_temp_free_internal(t_load_pc);
                            tcg_temp_free_internal(t_disp_pack);
                            tcg_temp_free_internal(t_cpu_env);

                        } else if (op->opc == INDEX_op_ld32s_i64) {
                            printf("load from xmm data (offset=%lu) at %lx\n",
                                   offset, pc);
                            tcg_abort();
                        } else {
                            /* Unmodelled XMM read: the only pairing this
                             * engine supports is a guest memory store
                             * consuming the loaded value.  Keep aborting
                             * for anything else rather than dropping the
                             * access silently. */
                            TCGOp* xmm_store_use = find_next_temp_use(
                                op, arg_temp(op->args[0]));
                            if (xmm_store_use == NULL ||
                                xmm_store_use->opc != INDEX_op_qemu_st_i64) {
                                printf(
                                    "load from xmm data (offset=%lu) at %lx\n",
                                    offset, pc);
                                tcg_abort();
                            }
                        }
                    } else {
                        // this is need, e.g., when the DF
                        // flag is loaded: 
                        //      ld32s_i64 tmp0,env,$0xac
                        TCGTemp* t = arg_temp(op->args[0]);
                        clear_temp(temp_idx(t), op, tcg_ctx);
                    }
                }
                break;

            case INDEX_op_st8_i64:
            case INDEX_op_st16_i64:
            case INDEX_op_st32_i64:
            case INDEX_op_st_i32:
            case INDEX_op_st_i64:
                mark_temp_as_in_use(arg_temp(op->args[0]));
                mark_temp_as_in_use(arg_temp(op->args[1]));
                if (instrument) {
                    uintptr_t offset = (uintptr_t)op->args[2];
                    if (is_eip_offset(offset)) {
#if SYMBOLIC_PC_FINDER
                        TCGTemp* t_value = arg_temp(op->args[0]);
#if 1
                        qemu_pc_write(t_value, op, tcg_ctx);
#else
                        MARK_TEMP_AS_ALLOCATED(t_value);
                        add_void_call_1(qemu_pc_write_helper, t_value, op, NULL,
                                        tcg_ctx);
                        MARK_TEMP_AS_NOT_ALLOCATED(t_value);
#endif
#endif
#if 0
                        if (temp_static_state[temp_idx(t_value)].is_alive &&
                            temp_static_state[temp_idx(t_value)].is_const &&
                            (temp_static_state[temp_idx(t_value)].const_value ==
                                 s_config.plt_stub_malloc ||
                             temp_static_state[temp_idx(t_value)].const_value ==
                                 s_config.plt_stub_realloc ||
                             temp_static_state[temp_idx(t_value)].const_value ==
                                 s_config.plt_stub_free)) {
                            // printf("Call to malloc at %lx\n", pc);
                            // tcg_abort();

                            TCGTemp* t_rdi =
                                tcg_find_temp_arch_reg(tcg_ctx, "rdi");
                            TCGTemp* t_rsi =
                                tcg_find_temp_arch_reg(tcg_ctx, "rsi");
#if 1
                            clear_temp(temp_idx(t_rdi), op, tcg_ctx);
                            clear_temp(temp_idx(t_rsi), op, tcg_ctx);
#else
                            TCGTemp* t_idx =
                                new_non_conflicting_temp(TCG_TYPE_PTR);
                            tcg_movi(t_idx, (uintptr_t)temp_idx(t_rdi), 0, op,
                                     NULL, tcg_ctx);
                            add_void_call_1(clear_temp_helper, t_idx, op, NULL,
                                            tcg_ctx);
                            tcg_temp_free_internal(t_idx);
#endif

                            TCGTemp* t_rdx = tcg_find_temp_arch_reg(tcg_ctx, "rdx");
                            clear_temp(temp_idx(t_rdx), op, tcg_ctx);
                            TCGTemp* t_rcx = tcg_find_temp_arch_reg(tcg_ctx, "rcx");
                            clear_temp(temp_idx(t_rcx), op, tcg_ctx);
                            TCGTemp* t_r8 = tcg_find_temp_arch_reg(tcg_ctx, "r8");
                            clear_temp(temp_idx(t_r8), op, tcg_ctx);
                            TCGTemp* t_r9 = tcg_find_temp_arch_reg(tcg_ctx, "r9");
                            clear_temp(temp_idx(t_r9), op, tcg_ctx);
                        }
#endif
                    } else if (is_xmm_offset(offset)) {
                        if (!is_modelled_xmm_store(op)) {

                            TCGTemp* t_value = arg_temp(op->args[0]);
                            bool subword_store =
                                op->opc == INDEX_op_st8_i64 ||
                                op->opc == INDEX_op_st16_i64;
                            if (subword_store ||
                                (temp_static_state[temp_idx(t_value)].is_alive &&
                                 temp_static_state[temp_idx(t_value)].is_const)) {
                                /* Byte/word lane inserts are not modeled by
                                 * the symbolic XMM shadow.  Drop only the
                                 * overwritten lane instead of aborting the
                                 * tracer; retaining it would be unsound. */
                                uintptr_t size;
                                switch (op->opc) {
                                case INDEX_op_st8_i64:
                                    size = 1;
                                    break;
                                case INDEX_op_st16_i64:
                                    size = 2;
                                    break;
                                case INDEX_op_st32_i64:
                                case INDEX_op_st_i32:
                                    size = 4;
                                    break;
                                case INDEX_op_st_i64:
                                    size = 8;
                                    break;
                                default:
                                    g_assert_not_reached();
                                }
                                TCGTemp* t_size =
                                    new_non_conflicting_temp(TCG_TYPE_PTR);
                                tcg_movi(t_size, size, 0, op, NULL, tcg_ctx);

                                TCGTemp* t_dst = new_non_conflicting_temp(TCG_TYPE_PTR);
                                tcg_movi(t_dst, (uintptr_t)op->args[2], 0, op,
                                            NULL, tcg_ctx);

                                TCGTemp* t_env = arg_temp(op->args[1]);
                                MARK_TEMP_AS_ALLOCATED(t_env);
                                tcg_binop(t_dst, t_dst, t_env, 0, 0, 0, ADD, op, NULL,
                                            tcg_ctx);
                                MARK_TEMP_AS_NOT_ALLOCATED(t_env);

                                add_void_call_2(clear_mem, t_dst, t_size, op,
                                                NULL, tcg_ctx);
                                tcg_temp_free_internal(t_size);
                                tcg_temp_free_internal(t_dst);
                            } else {
                                printf(
                                    "store to xmm data (offset=%lu) at %lx\n",
                                    offset, pc);
                                tcg_abort();
                            }
                        }
#if 0
                        TCGTemp* t_val = arg_temp(op->args[0]);
                        TCGTemp* t_ptr = arg_temp(op->args[1]);
                        MARK_TEMP_AS_ALLOCATED(t_ptr);
                        TCGTemp* t_mem_op =
                            new_non_conflicting_temp(TCG_TYPE_PTR);
                        if (op->opc == INDEX_op_st_i64) {
                            tcg_movi(t_mem_op,
                                     make_mem_op_offset(MO_LEQ, offset), 0, op,
                                     NULL, tcg_ctx);
                        } else {
                            tcg_movi(t_mem_op,
                                     make_mem_op_offset(MO_LEUL, offset), 0, op,
                                     NULL, tcg_ctx);
                        }
                        TCGTemp* t_ptr_idx =
                            new_non_conflicting_temp(TCG_TYPE_PTR);
                        tcg_movi(t_ptr_idx, (uintptr_t)temp_idx(t_ptr), 0, op,
                                 NULL, tcg_ctx);
                        TCGTemp* t_val_idx =
                            new_non_conflicting_temp(TCG_TYPE_PTR);
                        tcg_movi(t_val_idx, (uintptr_t)temp_idx(t_val), 0, op,
                                 NULL, tcg_ctx);
                        add_void_call_4(qemu_store_helper, t_ptr, t_mem_op,
                                        t_ptr_idx, t_val_idx, op, NULL,
                                        tcg_ctx);
                        MARK_TEMP_AS_NOT_ALLOCATED(t_ptr);
                        tcg_temp_free_internal(t_mem_op);
                        tcg_temp_free_internal(t_ptr_idx);
                        tcg_temp_free_internal(t_val_idx);
#endif
                    }
                }
                break;

            case INDEX_op_setcond_i64:
                mark_temp_as_in_use(arg_temp(op->args[0]));
                mark_temp_as_in_use(arg_temp(op->args[1]));
                mark_temp_as_in_use(arg_temp(op->args[2]));
                if (instrument) {
                    TCGTemp* t_out = arg_temp(op->args[0]);
                    TCGTemp* t_a   = arg_temp(op->args[1]);
                    TCGTemp* t_b   = arg_temp(op->args[2]);
                    TCGCond  cond  = op->args[3];
#if 0
                    // ToDo
#else
                    TCGTemp* t_cond = new_non_conflicting_temp(TCG_TYPE_PTR);
                    tcg_movi(t_cond, (uintptr_t)cond, 0, op, NULL, tcg_ctx);
                    TCGTemp* t_a_idx = new_non_conflicting_temp(TCG_TYPE_PTR);
                    tcg_movi(t_a_idx, (uintptr_t)temp_idx(t_a), 0, op, NULL,
                             tcg_ctx);
                    TCGTemp* t_b_idx = new_non_conflicting_temp(TCG_TYPE_PTR);
                    tcg_movi(t_b_idx, (uintptr_t)temp_idx(t_b), 0, op, NULL,
                             tcg_ctx);
                    TCGTemp* t_out_idx = new_non_conflicting_temp(TCG_TYPE_PTR);
                    tcg_movi(t_out_idx, (uintptr_t)temp_idx(t_out), 0, op, NULL,
                             tcg_ctx);
                    MARK_TEMP_AS_ALLOCATED(t_a);
                    MARK_TEMP_AS_ALLOCATED(t_b);
                    add_void_call_6(setcond_helper, t_a, t_b, t_cond, t_out_idx,
                                    t_a_idx, t_b_idx, op, NULL, tcg_ctx);
                    MARK_TEMP_AS_NOT_ALLOCATED(t_a);
                    MARK_TEMP_AS_NOT_ALLOCATED(t_b);
                    tcg_temp_free_internal(t_cond);
                    tcg_temp_free_internal(t_a_idx);
                    tcg_temp_free_internal(t_b_idx);
                    tcg_temp_free_internal(t_out_idx);
#endif
                }
                break;

            case INDEX_op_brcond_i64:
                mark_temp_as_in_use(arg_temp(op->args[0]));
                mark_temp_as_in_use(arg_temp(op->args[1]));
                if (instrument) {
                    TCGTemp* t_a  = arg_temp(op->args[0]);
                    TCGTemp* t_b  = arg_temp(op->args[1]);
                    TCGCond  cond = op->args[2];

                    uintptr_t address_false = 0;
                    uintptr_t address_true  = 0;
                    get_brcond_targets(op, &address_true, &address_false,
                                       label_targets, label_targets_size);
#if 0
                    branch(t_a, t_b, cond, op, tcg_ctx);
#else
                    TCGTemp* t_cond = new_non_conflicting_temp(TCG_TYPE_PTR);
                    tcg_movi(t_cond, (uintptr_t)cond, 0, op, NULL, tcg_ctx);

                    uint64_t v = 0;
                    v          = PACK_0(v, temp_idx(t_a));
                    v          = PACK_1(v, temp_idx(t_b));
                    v          = PACK_2(v, 0); // size

                    TCGTemp* t_packed_idx =
                        new_non_conflicting_temp(TCG_TYPE_PTR);
                    tcg_movi(t_packed_idx, v, 0, op, NULL, tcg_ctx);

                    TCGTemp* t_pc = new_non_conflicting_temp(TCG_TYPE_PTR);
#if BRANCH_COVERAGE == QSYM
                    tcg_movi(t_pc, (uintptr_t)pc, 0, op, NULL, tcg_ctx);
#elif BRANCH_COVERAGE == AFL
                    tcg_movi(t_pc, (uintptr_t)tb_pc, 0, op, NULL, tcg_ctx);
#elif BRANCH_COVERAGE == FUZZOLIC
                    tcg_movi(t_pc, (uintptr_t)address_false, 0, op, NULL,
                             tcg_ctx);
#endif
                    TCGTemp* t_addr_to = new_non_conflicting_temp(TCG_TYPE_PTR);
                    tcg_movi(t_addr_to, (uintptr_t)address_true, 0, op, NULL,
                             tcg_ctx);

                    MARK_TEMP_AS_ALLOCATED(t_a);
                    MARK_TEMP_AS_ALLOCATED(t_b);
                    add_void_call_6(branch_helper, t_a, t_b, t_cond,
                                    t_packed_idx, t_pc, t_addr_to, op, NULL,
                                    tcg_ctx);
                    MARK_TEMP_AS_NOT_ALLOCATED(t_a);
                    MARK_TEMP_AS_NOT_ALLOCATED(t_b);
                    tcg_temp_free_internal(t_cond);
                    tcg_temp_free_internal(t_packed_idx);
                    tcg_temp_free_internal(t_pc);
                    tcg_temp_free_internal(t_addr_to);
#endif
                }
                break;

            case INDEX_op_ext8u_i64:
            case INDEX_op_ext8s_i64:
            case INDEX_op_ext16u_i64:
            case INDEX_op_ext16s_i64:
            case INDEX_op_ext32u_i64:
            case INDEX_op_ext32s_i64:
            case INDEX_op_extu_i32_i64:
                mark_temp_as_in_use(arg_temp(op->args[0]));
                mark_temp_as_in_use(arg_temp(op->args[1]));
                if (instrument) {
                    TCGTemp* t_to   = arg_temp(op->args[0]);
                    TCGTemp* t_from = arg_temp(op->args[1]);
#if 1
                    extend(t_to, t_from, get_extend_kind(op->opc), op, tcg_ctx);
#else
                    uint64_t opkind = get_extend_kind(op->opc);

                    uint64_t v1 = 0;
                    v1          = PACK_0(v1, temp_idx(t_to));
                    v1          = PACK_1(v1, temp_idx(t_from));
                    v1          = PACK_2(v1, opkind);

                    TCGTemp* t_packed = new_non_conflicting_temp(TCG_TYPE_PTR);
                    tcg_movi(t_packed, (uintptr_t)v1, 0, op, NULL, tcg_ctx);

#if DEBUG_EXPR_CONSISTENCY
                    MARK_TEMP_AS_ALLOCATED(t_from);
                    add_void_call_2(qemu_extend_helper, t_packed, t_from, op, NULL,
                                    tcg_ctx);
                    MARK_TEMP_AS_NOT_ALLOCATED(t_to);
#else
                    add_void_call_1(qemu_extend_helper, t_packed, op, NULL,
                                    tcg_ctx);
#endif
                    tcg_temp_free_internal(t_packed);
#endif
                }
                break;

            case INDEX_op_br:
            case INDEX_op_goto_ptr:
            case INDEX_op_goto_tb:
            case INDEX_op_exit_tb:
                break;

            case INDEX_op_call:
                for (size_t i = 0; i < TCGOP_CALLO(op); i++)
                    mark_temp_as_in_use(arg_temp(op->args[i]));
                for (size_t i = 0; i < TCGOP_CALLI(op); i++)
                    mark_temp_as_in_use(
                        arg_temp(op->args[TCGOP_CALLO(op) + i]));

                if (instrument) {

                    const char* helper_name = tcg_find_helper(
                        tcg_ctx, op->args[TCGOP_CALLI(op) + TCGOP_CALLO(op)]);

                    if (strcmp(helper_name, "syscall") == 0) {

                        // we directly instrment the syscall handler for x86
                        // see syscall.c in linux-user

                        TCGTemp* t_retval =
                            tcg_find_temp_arch_reg(tcg_ctx, "rax");
                        clear_temp(temp_idx(t_retval), op, tcg_ctx);

                    } else if (strcmp(helper_name, "cc_compute_all") == 0) {

                        // if you allocate it after MARK_TEMP_AS_ALLOCATED(...)
                        // it mark as not allocated the temps "..."
                        TCGTemp* t_packed_idx =
                            new_non_conflicting_temp(TCG_TYPE_PTR);

                        TCGTemp* t_ret = arg_temp(op->args[0]);

                        TCGTemp* t_dst = arg_temp(op->args[1]);
                        MARK_TEMP_AS_ALLOCATED(t_dst);

                        TCGTemp* t_src1 = arg_temp(op->args[2]);
                        MARK_TEMP_AS_ALLOCATED(t_src1);

                        TCGTemp* t_src2 = arg_temp(op->args[3]);
                        MARK_TEMP_AS_ALLOCATED(t_src2);

                        TCGTemp* t_ccop = arg_temp(op->args[4]); // cc_op
                        MARK_TEMP_AS_ALLOCATED(t_ccop);

                        uint64_t v = 0;
                        v          = PACK_0(v, temp_idx(t_ret));
                        v          = PACK_1(v, temp_idx(t_dst));
                        v          = PACK_2(v, temp_idx(t_src1));
                        v          = PACK_3(v, temp_idx(t_src2));

                        tcg_movi(t_packed_idx, (uintptr_t)v, 0, op, NULL,
                                 tcg_ctx);

                        add_void_call_5(qemu_cc_compute_all, t_packed_idx,
                                        t_dst, t_src1, t_src2, t_ccop, op, NULL,
                                        tcg_ctx);

                        MARK_TEMP_AS_NOT_ALLOCATED(t_ccop);
                        MARK_TEMP_AS_NOT_ALLOCATED(t_dst);
                        MARK_TEMP_AS_NOT_ALLOCATED(t_src1);
                        MARK_TEMP_AS_NOT_ALLOCATED(t_src2);
                        tcg_temp_free_internal(t_packed_idx);

                    } else if (strcmp(helper_name, "cc_compute_c") == 0) {

                        // if you allocate it after MARK_TEMP_AS_ALLOCATED(...)
                        // it mark as not allocated the temps "..."
                        TCGTemp* t_packed_idx =
                            new_non_conflicting_temp(TCG_TYPE_PTR);

                        TCGTemp* t_ret = arg_temp(op->args[0]);

                        TCGTemp* t_dst = arg_temp(op->args[1]);
                        MARK_TEMP_AS_ALLOCATED(t_dst);

                        TCGTemp* t_src1 = arg_temp(op->args[2]);
                        MARK_TEMP_AS_ALLOCATED(t_src1);

                        TCGTemp* t_src2 = arg_temp(op->args[3]);
                        MARK_TEMP_AS_ALLOCATED(t_src2);

                        TCGTemp* t_ccop = arg_temp(op->args[4]); // cc_op
                        MARK_TEMP_AS_ALLOCATED(t_ccop);

                        uint64_t v = 0;
                        v          = PACK_0(v, temp_idx(t_ret));
                        v          = PACK_1(v, temp_idx(t_dst));
                        v          = PACK_2(v, temp_idx(t_src1));
                        v          = PACK_3(v, temp_idx(t_src2));

                        tcg_movi(t_packed_idx, (uintptr_t)v, 0, op, NULL,
                                 tcg_ctx);

                        add_void_call_5(qemu_cc_compute_c, t_packed_idx, t_dst,
                                        t_src1, t_src2, t_ccop, op, NULL,
                                        tcg_ctx);

                        MARK_TEMP_AS_NOT_ALLOCATED(t_ccop);
                        MARK_TEMP_AS_NOT_ALLOCATED(t_dst);
                        MARK_TEMP_AS_NOT_ALLOCATED(t_src1);
                        MARK_TEMP_AS_NOT_ALLOCATED(t_src2);
                        tcg_temp_free_internal(t_packed_idx);

                    } else if (strcmp(helper_name, "rclq") == 0) {

                        TCGTemp* t_out = arg_temp(op->args[0]);

                        TCGTemp* t_env = arg_temp(op->args[1]);
                        MARK_TEMP_AS_ALLOCATED(t_env);

                        TCGTemp* t_0 = arg_temp(op->args[2]);
                        MARK_TEMP_AS_ALLOCATED(t_0);

                        TCGTemp* t_1 = arg_temp(op->args[3]);
                        MARK_TEMP_AS_ALLOCATED(t_1);

                        TCGTemp* t_ccsrc =
                            tcg_find_temp_arch_reg(tcg_ctx, "cc_src");

                        uint64_t v = 0;
                        v          = PACK_0(v, temp_idx(t_out));
                        v          = PACK_1(v, temp_idx(t_0));
                        v          = PACK_2(v, temp_idx(t_1));
                        v          = PACK_3(v, temp_idx(t_ccsrc));

                        TCGTemp* t_packed_idx =
                            new_non_conflicting_temp(TCG_TYPE_PTR);
                        tcg_movi(t_packed_idx, (uintptr_t)v, 0, op, NULL,
                                 tcg_ctx);

                        add_void_call_4(qemu_rcl, t_packed_idx, t_env, t_0, t_1,
                                        op, NULL, tcg_ctx);

                        MARK_TEMP_AS_NOT_ALLOCATED(t_env);
                        MARK_TEMP_AS_NOT_ALLOCATED(t_0);
                        MARK_TEMP_AS_NOT_ALLOCATED(t_1);
                        tcg_temp_free_internal(t_packed_idx);

                    } else if (strcmp(helper_name, "divq_EAX") == 0 ||
                               strcmp(helper_name, "idivq_EAX") == 0 ||
                               strcmp(helper_name, "divl_EAX") == 0 ||
                               strcmp(helper_name, "idivl_EAX") == 0 ||
                               strcmp(helper_name, "divw_AX") == 0 ||
                               strcmp(helper_name, "idivw_AX") == 0) {

                        TCGTemp* t_rax = tcg_find_temp_arch_reg(tcg_ctx, "rax");
                        TCGTemp* t_rdx = tcg_find_temp_arch_reg(tcg_ctx, "rdx");
                        TCGTemp* t_0   = arg_temp(op->args[1]);

                        uint64_t size;
                        uint64_t mode; // 0: div, 1: idiv
                        switch (helper_name[0]) {
                            case 'd':
                                mode = 0;
                                size = suffix_to_slice(helper_name[3], 0);
                                break;
                            case 'i':
                                mode = 1;
                                size = suffix_to_slice(helper_name[4], 0);
                                break;
                            default:
                                tcg_abort();
                        }

                        uint64_t size_mode = (size << 1) | mode;

                        uint64_t v = 0;
                        v          = PACK_0(v, temp_idx(t_rax));
                        v          = PACK_1(v, temp_idx(t_rdx));
                        v          = PACK_2(v, temp_idx(t_0));
                        v          = PACK_3(v, size_mode);

                        TCGTemp* t_packed_idx =
                            new_non_conflicting_temp(TCG_TYPE_PTR);
                        tcg_movi(t_packed_idx, (uintptr_t)v, 0, op, NULL,
                                 tcg_ctx);

                        MARK_TEMP_AS_ALLOCATED(t_rax);
                        MARK_TEMP_AS_ALLOCATED(t_rdx);
                        MARK_TEMP_AS_ALLOCATED(t_0);

                        if (size == 8) {
                            add_void_call_4(qemu_divq_EAX, t_packed_idx, t_rax,
                                        t_rdx, t_0, op, NULL, tcg_ctx);
                        } else if (size == 4) {
                            add_void_call_4(qemu_divl_EAX, t_packed_idx, t_rax,
                                        t_rdx, t_0, op, NULL, tcg_ctx);
                        } else if (size == 2) {
                            add_void_call_4(qemu_divw_AX, t_packed_idx, t_rax,
                                        t_rdx, t_0, op, NULL, tcg_ctx);
                        } else {
                            tcg_abort();
                        }

                        MARK_TEMP_AS_NOT_ALLOCATED(t_rax);
                        MARK_TEMP_AS_NOT_ALLOCATED(t_rdx);
                        MARK_TEMP_AS_NOT_ALLOCATED(t_0);
                        tcg_temp_free_internal(t_packed_idx);

                    } else if (strcmp(helper_name, "divb_AL") == 0 ||
                               strcmp(helper_name, "idivb_AL") == 0) {

                        TCGTemp* t_rax = tcg_find_temp_arch_reg(tcg_ctx, "rax");
                        TCGTemp* t_0   = arg_temp(op->args[1]);

                        uint64_t mode; // 0: div, 1: idiv
                        switch (helper_name[0]) {
                            case 'd':
                                mode = 0;
                                break;
                            case 'i':
                                mode = 1;
                                break;
                            default:
                                tcg_abort();
                        }

                        uint64_t v = 0;
                        v          = PACK_0(v, temp_idx(t_rax));
                        v          = PACK_1(v, temp_idx(t_0));
                        v          = PACK_2(v, mode);

                        TCGTemp* t_packed_idx =
                            new_non_conflicting_temp(TCG_TYPE_PTR);
                        tcg_movi(t_packed_idx, (uintptr_t)v, 0, op, NULL,
                                 tcg_ctx);

                        MARK_TEMP_AS_ALLOCATED(t_rax);
                        MARK_TEMP_AS_ALLOCATED(t_0);

                        add_void_call_3(qemu_divb_AL, t_packed_idx, t_rax,
                                    t_0, op, NULL, tcg_ctx);

                        MARK_TEMP_AS_NOT_ALLOCATED(t_rax);
                        MARK_TEMP_AS_NOT_ALLOCATED(t_0);
                        tcg_temp_free_internal(t_packed_idx);

                    } else if (strcmp(helper_name, "pand_xmm") == 0 ||
                               strcmp(helper_name, "pandn_xmm") == 0 ||
                               strcmp(helper_name, "pxor_xmm") == 0 ||
                               strcmp(helper_name, "por_xmm") == 0 ||
                               strcmp(helper_name, "paddb_xmm") == 0 ||
                               strcmp(helper_name, "paddw_xmm") == 0 ||
                               strcmp(helper_name, "paddl_xmm") == 0 ||
                               strcmp(helper_name, "paddq_xmm") == 0 ||
                               strcmp(helper_name, "psubb_xmm") == 0 ||
                               strcmp(helper_name, "psubw_xmm") == 0 ||
                               strcmp(helper_name, "psubl_xmm") == 0 ||
                               strcmp(helper_name, "psubq_xmm") == 0 ||
                               strcmp(helper_name, "pcmpeqb_xmm") == 0 ||
                               strcmp(helper_name, "pcmpeqw_xmm") == 0 ||
                               strcmp(helper_name, "pcmpeql_xmm") == 0 ||
                               strcmp(helper_name, "pcmpeqq_xmm") == 0 ||
                               strcmp(helper_name, "pcmpgtb_xmm") == 0 ||
                               strcmp(helper_name, "pcmpgtw_xmm") == 0 ||
                               strcmp(helper_name, "pcmpgtl_xmm") == 0 ||
                               strcmp(helper_name, "pcmpgtq_xmm") == 0 ||
                               strcmp(helper_name, "pminub_xmm") == 0 ||
                               strcmp(helper_name, "pmaxub_xmm") == 0 ||
                               strcmp(helper_name, "pmullw_xmm") == 0) {

                        OPKIND    opkind;
                        uintptr_t slice;
                        switch (helper_name[1]) {
                            case 'x':
                                opkind = XOR;
                                slice  = 1;
                                break;
                            case 'o':
                                opkind = OR;
                                slice  = 1;
                                break;
                            case 'a': {
                                if (helper_name[2] == 'n') {
                                    if (helper_name[4] == '_') {
                                        opkind = AND;
                                        slice  = 1;
                                    } else {
                                        opkind = NAND;
                                        slice  = 1;
                                    }
                                } else {
                                    opkind = ADD;
                                    slice  = suffix_to_slice(helper_name[4], 0);
                                }
                                break;
                            }
                            case 's':
                                opkind = SUB;
                                slice  = suffix_to_slice(helper_name[4], 0);
                                break;
                            case 'c':
                                if (helper_name[5] == 'q') {
                                    opkind = CMP_EQ;
                                } else if (helper_name[4] == 'g' &&
                                           helper_name[5] == 't') {
                                    opkind = CMP_GT;
                                } else {
                                    tcg_abort();
                                }
                                slice = suffix_to_slice(helper_name[6], 0);
                                break;
                            case 'm': {
                                if (helper_name[2] == 'i') {
                                    opkind = MIN;
                                    slice  = suffix_to_slice(helper_name[5], 0);
                                } else if (helper_name[2] == 'a') {
                                    opkind = MAX;
                                    slice  = suffix_to_slice(helper_name[5], 0);
                                } else if (helper_name[2] == 'u') {
                                    opkind = MUL;
                                    slice  = suffix_to_slice(helper_name[5], 0);
                                } else {
                                    tcg_abort();
                                }
                                break;
                            }
                            default:
                                tcg_abort();
                        }

                        assert(slice > 0);

                        TCGTemp* t_opkind =
                            new_non_conflicting_temp(TCG_TYPE_PTR);
                        tcg_movi(t_opkind, (uintptr_t)opkind, 0, op, NULL,
                                 tcg_ctx);
                        TCGTemp* t_dst_addr = arg_temp(op->args[1]);
                        TCGTemp* t_src_addr = arg_temp(op->args[2]);

                        uint64_t v = slice;
                        v          = v | (pc << 8);

                        TCGTemp* t_slice =
                            new_non_conflicting_temp(TCG_TYPE_PTR);
                        tcg_movi(t_slice, v, 0, op, NULL, tcg_ctx);

                        MARK_TEMP_AS_ALLOCATED(t_dst_addr);
                        MARK_TEMP_AS_ALLOCATED(t_src_addr);
                        add_void_call_4(qemu_xmm_op, t_opkind, t_dst_addr,
                                        t_src_addr, t_slice, op, NULL, tcg_ctx);
                        MARK_TEMP_AS_NOT_ALLOCATED(t_dst_addr);
                        MARK_TEMP_AS_NOT_ALLOCATED(t_src_addr);
                        tcg_temp_free_internal(t_opkind);
                        tcg_temp_free_internal(t_slice);

                    } else if (strcmp(helper_name, "pmovmskb_xmm") == 0) {

                        TCGTemp* t_dst_idx =
                            new_non_conflicting_temp(TCG_TYPE_PTR);
                        tcg_movi(t_dst_idx,
                                 (uintptr_t)temp_idx(arg_temp(op->args[0])), 0,
                                 op, NULL, tcg_ctx);
                        TCGTemp* t_src_addr = arg_temp(op->args[2]);
                        MARK_TEMP_AS_ALLOCATED(t_src_addr);
                        add_void_call_2(qemu_xmm_pmovmskb, t_dst_idx,
                                        t_src_addr, op, NULL, tcg_ctx);
                        MARK_TEMP_AS_NOT_ALLOCATED(t_src_addr);
                        tcg_temp_free_internal(t_dst_idx);

                    } else if (strcmp(helper_name, "psllb_xmm") == 0 ||
                               strcmp(helper_name, "psllw_xmm") == 0 ||
                               strcmp(helper_name, "pslld_xmm") == 0 ||
                               strcmp(helper_name, "psllq_xmm") == 0 ||
                               strcmp(helper_name, "pslldq_xmm") == 0 ||
                               strcmp(helper_name, "psrlb_xmm") == 0 ||
                               strcmp(helper_name, "psrlw_xmm") == 0 ||
                               strcmp(helper_name, "psrld_xmm") == 0 ||
                               strcmp(helper_name, "psrlq_xmm") == 0 ||
                               strcmp(helper_name, "psrldq_xmm") == 0 ||
                               strcmp(helper_name, "psrad_xmm") == 0) {

                        OPKIND    opkind;
                        uintptr_t slice;
                        switch (helper_name[2]) {
                            case 'l':
                                opkind = SHL;
                                slice  = suffix_to_slice(helper_name[4],
                                                        helper_name[5]);
                                break;
                            case 'r':
                                if (helper_name[3] == 'l') {
                                    opkind = SHR;
                                } else {
                                    opkind = SAR;
                                }
                                slice  = suffix_to_slice(helper_name[4],
                                                        helper_name[5]);
                                break;
                            default:
                                tcg_abort();
                        }

                        TCGTemp* t_opkind =
                            new_non_conflicting_temp(TCG_TYPE_PTR);
                        tcg_movi(t_opkind, (uintptr_t)opkind, 0, op, NULL,
                                 tcg_ctx);
                        TCGTemp* t_dst_addr = arg_temp(op->args[1]);
                        TCGTemp* t_src_addr = arg_temp(op->args[2]);
                        TCGTemp* t_slice =
                            new_non_conflicting_temp(TCG_TYPE_PTR);
                        tcg_movi(t_slice, slice, 0, op, NULL, tcg_ctx);
                        MARK_TEMP_AS_ALLOCATED(t_dst_addr);
                        MARK_TEMP_AS_ALLOCATED(t_src_addr);
                        add_void_call_4(qemu_xmm_op, t_opkind, t_dst_addr,
                                        t_src_addr, t_slice, op, NULL, tcg_ctx);
                        MARK_TEMP_AS_NOT_ALLOCATED(t_dst_addr);
                        MARK_TEMP_AS_NOT_ALLOCATED(t_src_addr);
                        tcg_temp_free_internal(t_opkind);
                        tcg_temp_free_internal(t_slice);

                    } else if (strcmp(helper_name, "pshufd_xmm") == 0 ||
                               strcmp(helper_name, "pshuflw_xmm") == 0) {

                        TCGTemp* t_dst_addr = arg_temp(op->args[0]);
                        TCGTemp* t_src_addr = arg_temp(op->args[1]);
                        TCGTemp* t_order =
                            arg_temp(op->args[2]); // this is an immediate

                        uint8_t size;
                        if (helper_name[5] == 'd') {
                            size = 4;
                        } else { // pshuflw
                            size = 2;
                        }

                        TCGTemp* t_size =
                            new_non_conflicting_temp(TCG_TYPE_PTR);
                        tcg_movi(t_size, (uintptr_t)size, 0, op, NULL, tcg_ctx);

                        MARK_TEMP_AS_ALLOCATED(t_dst_addr);
                        MARK_TEMP_AS_ALLOCATED(t_src_addr);
                        MARK_TEMP_AS_ALLOCATED(t_order);
                        add_void_call_4(qemu_xmm_pshuf, t_dst_addr, t_src_addr,
                                        t_order, t_size, op, NULL, tcg_ctx);
                        MARK_TEMP_AS_NOT_ALLOCATED(t_order);
                        MARK_TEMP_AS_NOT_ALLOCATED(t_dst_addr);
                        MARK_TEMP_AS_NOT_ALLOCATED(t_src_addr);
                        tcg_temp_free_internal(t_size);

                    } else if (strcmp(helper_name, "movl_mm_T0_xmm") == 0 ||
                                strcmp(helper_name, "movq_mm_T0_xmm") == 0) {

                        TCGTemp* t_dst_addr = arg_temp(op->args[0]);
                        TCGTemp* t_src =
                            arg_temp(op->args[1]); // this is 32 bit

                        TCGTemp* t_src_idx =
                            new_non_conflicting_temp(TCG_TYPE_PTR);
                        tcg_movi(t_src_idx, (uintptr_t)temp_idx(t_src), 0, op,
                                 NULL, tcg_ctx);

                        size_t size;
                        if (helper_name[3] == 'q') {
                            size = 8;
                        } else if (helper_name[3] == 'l') {
                            size = 4;
                        } else {
                            tcg_abort();
                        }

                        TCGTemp* t_size =
                            new_non_conflicting_temp(TCG_TYPE_PTR);
                        tcg_movi(t_size, size, 0, op,
                                 NULL, tcg_ctx);

                        MARK_TEMP_AS_ALLOCATED(t_dst_addr);
                        add_void_call_3(qemu_xmm_mov_mm_T0, t_dst_addr,
                                        t_src_idx, t_size, op, NULL, tcg_ctx);
                        MARK_TEMP_AS_NOT_ALLOCATED(t_dst_addr);
                        tcg_temp_free_internal(t_src_idx);
                        tcg_temp_free_internal(t_size);

                    } else if (strcmp(helper_name, "punpcklbw_xmm") == 0 ||
                               strcmp(helper_name, "punpcklwd_xmm") == 0 ||
                               strcmp(helper_name, "punpckldq_xmm") == 0 ||
                               strcmp(helper_name, "punpcklqdq_xmm") == 0 ||
                               strcmp(helper_name, "punpckhbw_xmm") == 0 ||
                               strcmp(helper_name, "punpckhwd_xmm") == 0 ||
                               strcmp(helper_name, "punpckhdq_xmm") == 0 ||
                               strcmp(helper_name, "punpckhqdq_xmm") == 0) {
                        TCGTemp* t_dst_addr = arg_temp(op->args[1]);
                        TCGTemp* t_src_addr = arg_temp(op->args[2]);
                        uint8_t slice;
                        switch (helper_name[7]) {
                            case 'b':
                                slice = 1;
                                break;
                            case 'w':
                                slice = 2;
                                break;
                            case 'd':
                                slice = 4;
                                break;
                            case 'q':
                                slice = 8;
                                break;
                            default:
                                tcg_abort();
                        }

                        uint8_t lowbytes;
                        if (helper_name[6] == 'l') {
                            lowbytes = 1;
                        } else if (helper_name[6] == 'h') {
                            lowbytes = 0;
                        } else {
                            tcg_abort();
                        }

                        TCGTemp* t_slice =
                            new_non_conflicting_temp(TCG_TYPE_PTR);
                        tcg_movi(t_slice, (uintptr_t)slice, 0, op, NULL,
                                 tcg_ctx);

                        TCGTemp* t_lowbytes =
                            new_non_conflicting_temp(TCG_TYPE_PTR);
                        tcg_movi(t_lowbytes, lowbytes, 0, op, NULL, tcg_ctx);

                        MARK_TEMP_AS_ALLOCATED(t_dst_addr);
                        MARK_TEMP_AS_ALLOCATED(t_src_addr);
                        add_void_call_4(qemu_xmm_punpck, t_dst_addr, t_src_addr,
                                        t_slice, t_lowbytes, op, NULL, tcg_ctx);
                        MARK_TEMP_AS_NOT_ALLOCATED(t_dst_addr);
                        MARK_TEMP_AS_NOT_ALLOCATED(t_src_addr);
                        tcg_temp_free_internal(t_slice);
                        tcg_temp_free_internal(t_lowbytes);

                    } else if (strcmp(helper_name, "fxsave") == 0) {

                        TCGTemp* t_env = arg_temp(op->args[0]);
                        TCGTemp* t_ptr = arg_temp(op->args[1]);

                        MARK_TEMP_AS_ALLOCATED(t_env);
                        MARK_TEMP_AS_ALLOCATED(t_ptr);
                        add_void_call_2(qemu_fxsave, t_env, t_ptr, op, NULL,
                                        tcg_ctx);

                        MARK_TEMP_AS_NOT_ALLOCATED(t_env);
                        MARK_TEMP_AS_NOT_ALLOCATED(t_ptr);

                    } else if (strcmp(helper_name, "packuswb_xmm") == 0) {

                        TCGTemp* t_dst_addr = arg_temp(op->args[1]);
                        TCGTemp* t_src_addr = arg_temp(op->args[2]);

                        uint8_t sign;
                        if (helper_name[4] == 'u') {
                            sign = 0;
                        } else if (helper_name[4] == 's') {
                            sign = 1;
                        } else {
                            tcg_abort();
                        }

                        uint8_t unpacked_size;
                        switch (helper_name[6]) {
                            case 'w':
                                unpacked_size = 2;
                                break;
                            case 'd':
                                unpacked_size = 4;
                                break;
                            case 'q':
                                unpacked_size = 8;
                                break;
                            default:
                                tcg_abort();
                        }

                        uint8_t packed_size;
                        switch (helper_name[7]) {
                            case 'b':
                                packed_size = 1;
                                break;
                            case 'w':
                                packed_size = 2;
                                break;
                            case 'd':
                                packed_size = 4;
                                break;
                            default:
                                tcg_abort();
                        }

                        uint64_t v = 0;
                        v          = PACK_0(v, unpacked_size);
                        v          = PACK_1(v, packed_size);
                        v          = PACK_2(v, sign);

                        TCGTemp* t_packed_info =
                            new_non_conflicting_temp(TCG_TYPE_PTR);
                        tcg_movi(t_packed_info, v, 0, op, NULL, tcg_ctx);

                        MARK_TEMP_AS_ALLOCATED(t_dst_addr);
                        MARK_TEMP_AS_ALLOCATED(t_src_addr);
                        add_void_call_3(qemu_xmm_pack, t_dst_addr, t_src_addr,
                                        t_packed_info, op, NULL, tcg_ctx);
                        MARK_TEMP_AS_NOT_ALLOCATED(t_dst_addr);
                        MARK_TEMP_AS_NOT_ALLOCATED(t_src_addr);
                        tcg_temp_free_internal(t_packed_info);

                    } else if (strcmp(helper_name, "fxsave") == 0) {

                        TCGTemp* t_env = arg_temp(op->args[0]);
                        TCGTemp* t_ptr = arg_temp(op->args[1]);

                        MARK_TEMP_AS_ALLOCATED(t_env);
                        MARK_TEMP_AS_ALLOCATED(t_ptr);
                        add_void_call_2(qemu_fxsave, t_env, t_ptr, op, NULL,
                                        tcg_ctx);

                        MARK_TEMP_AS_NOT_ALLOCATED(t_env);
                        MARK_TEMP_AS_NOT_ALLOCATED(t_ptr);

                    } else if (strcmp(helper_name, "fxrstor") == 0) {

                        TCGTemp* t_env = arg_temp(op->args[0]);
                        TCGTemp* t_ptr = arg_temp(op->args[1]);

                        MARK_TEMP_AS_ALLOCATED(t_env);
                        MARK_TEMP_AS_ALLOCATED(t_ptr);
                        add_void_call_2(qemu_fxrstor, t_env, t_ptr, op, NULL,
                                        tcg_ctx);

                        MARK_TEMP_AS_NOT_ALLOCATED(t_env);
                        MARK_TEMP_AS_NOT_ALLOCATED(t_ptr);

                    } else if (strcmp(helper_name, "rdtsc") == 0) {

                        TCGTemp* t_rax = tcg_find_temp_arch_reg(tcg_ctx, "rax");
                        clear_temp(temp_idx(t_rax), op, tcg_ctx);
                        TCGTemp* t_rdx = tcg_find_temp_arch_reg(tcg_ctx, "rdx");
                        clear_temp(temp_idx(t_rdx), op, tcg_ctx);

                    } else if (strcmp(helper_name, "cpuid") == 0) {

                        TCGTemp* t_rax = tcg_find_temp_arch_reg(tcg_ctx, "rax");
                        clear_temp(temp_idx(t_rax), op, tcg_ctx);
                        TCGTemp* t_rbx = tcg_find_temp_arch_reg(tcg_ctx, "rbx");
                        clear_temp(temp_idx(t_rbx), op, tcg_ctx);
                        TCGTemp* t_rcx = tcg_find_temp_arch_reg(tcg_ctx, "rcx");
                        clear_temp(temp_idx(t_rcx), op, tcg_ctx);
                        TCGTemp* t_rdx = tcg_find_temp_arch_reg(tcg_ctx, "rdx");
                        clear_temp(temp_idx(t_rdx), op, tcg_ctx);

                        // ToDo:
                        //  QSYM sets RBX to 0x46414b45 to prevent
                        //  that glibc uses optimized libraries
                        //  Should we do the same?

                    } else if (strcmp(helper_name, "cvtsq2sd") == 0 ||
                               strcmp(helper_name, "cvtsq2ss") == 0 ||
                               strcmp(helper_name, "cvtsi2sd") == 0 ||
                               strcmp(helper_name, "cvtsi2ss") == 0 ||
                               strcmp(helper_name, "cvtsi2ssq") == 0 ||
                               strcmp(helper_name, "cvttss2sq") == 0 ||
                               strcmp(helper_name, "cvtdq2pd") == 0
                               ) {

                        // we do not yet support floating point

                        TCGTemp* t_dst = arg_temp(op->args[1]);

                        // ToDo: should we concretize also the src?
                        //       if we do not concretize then we may
                        //       get some false positives.

                        TCGTemp* t_size =
                            new_non_conflicting_temp(TCG_TYPE_PTR);
                        tcg_movi(t_size, XMM_BYTES, 0, op, NULL, tcg_ctx);

                        MARK_TEMP_AS_ALLOCATED(t_dst);
                        add_void_call_2(clear_mem, t_dst, t_size, op, NULL,
                                        tcg_ctx);
                        MARK_TEMP_AS_NOT_ALLOCATED(t_dst);
                        tcg_temp_free_internal(t_size);

                    } else if (strcmp(helper_name, "divsd") == 0 ||
                               strcmp(helper_name, "divss") == 0 ||
                               strcmp(helper_name, "divpd") == 0 ||
                               strcmp(helper_name, "addsd") == 0 ||
                               strcmp(helper_name, "addss") == 0 ||
                               strcmp(helper_name, "subss") == 0 ||
                               strcmp(helper_name, "subsd") == 0 ||
                               strcmp(helper_name, "mulsd") == 0 ||
                               strcmp(helper_name, "mulss") == 0 ||
                               strcmp(helper_name, "minsd") == 0 ||
                               strcmp(helper_name, "minss") == 0 ||
                               strcmp(helper_name, "maxsd") == 0 ||
                               strcmp(helper_name, "maxss") == 0 ||
                               strcmp(helper_name, "sqrtsd") == 0 ||
                               strcmp(helper_name, "sqrtss") == 0 ||
                               strcmp(helper_name, "cvtss2sd") == 0 ||
                               strcmp(helper_name, "comisd") == 0 ||
                               strcmp(helper_name, "ucomiss") == 0 ||
                               strcmp(helper_name, "comiss") == 0 ||
                               strcmp(helper_name, "ucomisd") == 0 ||
                               strcmp(helper_name, "cvtsd2ss") == 0 ||
                               strcmp(helper_name, "cmpnlesd") == 0 ||
                               strcmp(helper_name, "cmplesd") == 0) {

                        // we do not yet support floating point
                        // concretize src and dst

                        TCGTemp* t_dst = arg_temp(op->args[1]);
                        TCGTemp* t_src = arg_temp(op->args[2]);

                        TCGTemp* t_size =
                            new_non_conflicting_temp(TCG_TYPE_PTR);
                        tcg_movi(t_size, XMM_BYTES, 0, op, NULL, tcg_ctx);

                        MARK_TEMP_AS_ALLOCATED(t_dst);
                        add_void_call_2(concretize_mem, t_dst, t_size, op, NULL,
                                        tcg_ctx);
                        add_void_call_2(clear_mem, t_dst, t_size, op,
                                                NULL, tcg_ctx);
                        MARK_TEMP_AS_NOT_ALLOCATED(t_dst);

                        MARK_TEMP_AS_ALLOCATED(t_src);
                        add_void_call_2(concretize_mem, t_src, t_size, op, NULL,
                                        tcg_ctx);
                        add_void_call_2(clear_mem, t_src, t_size, op,
                                                NULL, tcg_ctx);
                        MARK_TEMP_AS_NOT_ALLOCATED(t_src);

                        tcg_temp_free_internal(t_size);

                    } else if (strcmp(helper_name, "movmskpd") == 0) {

                        // we do not yet support floating point

                        TCGTemp* t_reg = arg_temp(op->args[0]);
                        TCGTemp* t_src = arg_temp(op->args[2]);

                        TCGTemp* t_size =
                            new_non_conflicting_temp(TCG_TYPE_PTR);
                        tcg_movi(t_size, XMM_BYTES, 0, op, NULL, tcg_ctx);

                        MARK_TEMP_AS_ALLOCATED(t_src);
                        add_void_call_2(clear_mem, t_src, t_size, op, NULL,
                                        tcg_ctx);
                        MARK_TEMP_AS_NOT_ALLOCATED(t_src);
                        tcg_temp_free_internal(t_size);

                        clear_temp(temp_idx(t_reg), op, tcg_ctx);

                    } else if (strcmp(helper_name, "fnstcw") == 0 ||
                               strcmp(helper_name, "fstl_ST0") == 0 ||
                               strcmp(helper_name, "cvttsd2sq") == 0 ||
                               strcmp(helper_name, "cvttsd2si") == 0 ||
                               strcmp(helper_name, "cvttss2si") == 0) {

                        // we do not yet support floating point

                        TCGTemp* t_reg = arg_temp(op->args[0]);
                        clear_temp(temp_idx(t_reg), op, tcg_ctx);

                    } else if (strcmp(helper_name, "fildl_ST0") == 0 ||
                               strcmp(helper_name, "flds_FT0") == 0 ||
                               strcmp(helper_name, "flds_ST0") == 0 ||
                               strcmp(helper_name, "fildll_ST0") == 0) {

                        // we do not yet support floating point

                        // ToDo: should we concretize the reg src?

                    } else if (strcmp(helper_name, "fmul_ST0_FT0") == 0 ||
                               strcmp(helper_name, "fpop") == 0 ||
                               strcmp(helper_name, "fmov_FT0_STN") == 0 ||
                               strcmp(helper_name, "fdiv_ST0_FT0") == 0 ||
                               strcmp(helper_name, "fcomi_ST0_FT0") == 0 ||
                               strcmp(helper_name, "fxchg_ST0_STN") == 0 ||
                               strcmp(helper_name, "fmov_STN_ST0") == 0) {

                        // we do not yet support floating point

                    } else if (strcmp(helper_name, "fcomi_ST0_FT0") == 0 ||
                               strcmp(helper_name, "fucomi_ST0_FT0") == 0) {

                        // we do not yet support floating point

                        // clear cc_src
                        TCGTemp* t_ccsrc = tcg_find_temp_arch_reg(tcg_ctx, "cc_src");
                        clear_temp(temp_idx(t_ccsrc), op, tcg_ctx);

                    } else if (strcmp(helper_name, "atomic_fetch_addl_le") ==
                                   0 ||
                                strcmp(helper_name, "atomic_fetch_addq_le") ==
                                   0 ||
                               strcmp(helper_name, "atomic_add_fetchl_le") ==
                                   0 ||
                                strcmp(helper_name, "atomic_add_fetchq_le") ==
                                   0 ||
                               strcmp(helper_name, "atomic_or_fetchl_le") ==
                                   0 ||
                               strcmp(helper_name, "atomic_fetch_orl_le") ==
                                   0 ||
                               strcmp(helper_name, "atomic_and_fetchl_le") ==
                                   0 ||
                               strcmp(helper_name, "atomic_fetch_and_le") ==
                                   0) {

                        TCGTemp* t_out   = arg_temp(op->args[0]);
                        TCGTemp* t_ptr_a = arg_temp(op->args[2]);
                        TCGTemp* t_val_b = arg_temp(op->args[3]);

                        uint64_t size = 4;

                        OPKIND opkind;
                        // order:
                        //  - 0: return the fetched value before op
                        //  - 1: return the result of the op
                        uint64_t order;
                        if (helper_name[7] == 'o') {
                            opkind = OR;
                            order  = 1;
                        } else if (helper_name[7] == 'a') {
                            if (helper_name[8] == 'd') {
                                opkind = ADD;
                                if (helper_name[16] == 'q') {
                                    size = 8;
                                }
                            } else if (helper_name[8] == 'n') {
                                opkind = AND;
                            } else {
                                tcg_abort();
                            }
                            order  = 1;
                        } else if (helper_name[7] == 'f') {
                            if (helper_name[13] == 'a') {
                                if (helper_name[14] == 'd') {
                                    opkind = ADD;
                                    if (helper_name[16] == 'q') {
                                        size = 8;
                                    }
                                } else if (helper_name[14] == 'n') {
                                    opkind = AND;
                                } else {
                                    tcg_abort();
                                }
                                order  = 0;
                            } else if (helper_name[13] == 'o') {
                                opkind = OR;
                                order  = 0;
                            } else {
                                tcg_abort();
                            }
                        } else {
                            tcg_abort();
                        }

                        uint64_t v = 0;
                        v          = PACK_0(v, temp_idx(t_out));
                        v          = PACK_1(v, temp_idx(t_ptr_a));
                        v          = PACK_2(v, temp_idx(t_val_b));

                        uintptr_t size_order_opkind = opkind;
                        size_order_opkind |= order << 8;
                        size_order_opkind |= size << 12;
                        v = PACK_3(v, size_order_opkind);

                        TCGTemp* t_packed_info =
                            new_non_conflicting_temp(TCG_TYPE_PTR);
                        tcg_movi(t_packed_info, v, 0, op, NULL, tcg_ctx);

                        MARK_TEMP_AS_ALLOCATED(t_ptr_a);
                        MARK_TEMP_AS_ALLOCATED(t_val_b);
                        add_void_call_3(atomic_fetch_op, t_packed_info, t_ptr_a,
                                        t_val_b, op, NULL, tcg_ctx);
                        MARK_TEMP_AS_NOT_ALLOCATED(t_ptr_a);
                        MARK_TEMP_AS_NOT_ALLOCATED(t_val_b);
                        tcg_temp_free_internal(t_packed_info);

                    } else if (strcmp(helper_name, "atomic_cmpxchgl_le") == 0 ||
                               strcmp(helper_name, "atomic_cmpxchgq_le") == 0) {

                        TCGTemp* t_out   = arg_temp(op->args[0]);
                        TCGTemp* t_ptr_a = arg_temp(op->args[2]);
                        TCGTemp* t_val_b = arg_temp(op->args[3]);
                        TCGTemp* t_val_c = arg_temp(op->args[4]);

                        uint64_t size;
                        if (helper_name[14] == 'l') {
                            size = 4;
                        } else if (helper_name[14] == 'q') {
                            size = 8;
                        } else {
                            tcg_abort();
                        }

                        uint64_t v = 0;
                        v          = PACK_0(v, temp_idx(t_out));
                        v          = PACK_1(v, temp_idx(t_ptr_a));
                        v          = PACK_2(v, temp_idx(t_val_b));

                        uint64_t t_c_idx_size = size;
                        t_c_idx_size |= temp_idx(t_val_c) << 4;
                        v = PACK_3(v, t_c_idx_size);

                        TCGTemp* t_packed_info =
                            new_non_conflicting_temp(TCG_TYPE_PTR);
                        tcg_movi(t_packed_info, v, 0, op, NULL, tcg_ctx);

                        TCGTemp* t_pc = new_non_conflicting_temp(TCG_TYPE_PTR);
                        tcg_movi(t_pc, pc, 0, op, NULL, tcg_ctx);

                        TCGTemp* t_addr_to =
                            new_non_conflicting_temp(TCG_TYPE_PTR);
                        tcg_movi(t_addr_to, pc + 2, 0, op, NULL, tcg_ctx);

                        MARK_TEMP_AS_ALLOCATED(t_ptr_a);
                        MARK_TEMP_AS_ALLOCATED(t_val_b);
                        add_void_call_5(cmpxchg_handler, t_packed_info, t_ptr_a,
                                        t_val_b, t_pc, t_addr_to, op, NULL,
                                        tcg_ctx);
                        MARK_TEMP_AS_NOT_ALLOCATED(t_ptr_a);
                        MARK_TEMP_AS_NOT_ALLOCATED(t_val_b);

                        tcg_temp_free_internal(t_packed_info);
                        tcg_temp_free_internal(t_pc);
                        tcg_temp_free_internal(t_addr_to);

                    } else if (strcmp(helper_name, "atomic_xchgl_le") == 0 ||
                               strcmp(helper_name, "atomic_xchgq_le") == 0) {

                        TCGTemp* t_out   = arg_temp(op->args[0]);
                        TCGTemp* t_ptr_a = arg_temp(op->args[2]);
                        TCGTemp* t_val_b = arg_temp(op->args[3]);

                        uint64_t size;
                        if (helper_name[11] == 'l') {
                            size = 4;
                        } else if (helper_name[11] == 'q') {
                            size = 8;
                        } else {
                            tcg_abort();
                        }

                        uint64_t v = 0;
                        v          = PACK_0(v, temp_idx(t_out));
                        v          = PACK_1(v, temp_idx(t_ptr_a));
                        v          = PACK_2(v, temp_idx(t_val_b));
                        v          = PACK_3(v, size);

                        TCGTemp* t_packed_info =
                            new_non_conflicting_temp(TCG_TYPE_PTR);
                        tcg_movi(t_packed_info, v, 0, op, NULL, tcg_ctx);

                        MARK_TEMP_AS_ALLOCATED(t_ptr_a);
                        add_void_call_2(xchg_handler, t_packed_info, t_ptr_a,
                                        op, NULL, tcg_ctx);
                        MARK_TEMP_AS_NOT_ALLOCATED(t_ptr_a);

                        tcg_temp_free_internal(t_packed_info);

                    } else {

                        const char* helper_whitelist[] = {
                            "lookup_tb_ptr", "rechecking_single_step",
                            "instrument_call", "instrument_ret",
                            "sem_reg_invalidate",
                            "sem_reg_materialize_address",
                            "sem_reg_copy",
                            "sem_reg_lea", "sem_reg_lea_dyn",
                            "sem_reg_addsub_imm", "sem_reg_addsub_reg",
                            "sem_reg_addsub_mem", "sem_xmm_op",
                            "sem_reg_xchg", "sem_clobber_caller_saved",
                            "sem_set_pc", "sem_syscall_pc", "sem_set_ea", "sem_set_ea_vals",
                            "sem_set_ea_mode", "sem_mem_access",
                            "sem_mem_overwrite",
                            "sem_on_load", "sem_on_store", "sem_signal_start", "sem_call",
                            "sem_ret", "sem_rsp_update"};

                        int helper_is_whitelisted = 0;
                        for (size_t i = 0;
                             i < sizeof(helper_whitelist) / sizeof(char*);
                             i++) {
                            if (strcmp(helper_whitelist[i], helper_name) == 0)
                                helper_is_whitelisted = 1;
                        }

                        if (!helper_is_whitelisted) {
                            printf("Helper %s is not instrumented\n",
                                   helper_name);
                            // tcg_abort();
                        }
                    }
                }
                break;

            case INDEX_op_movcond_i64:
            case INDEX_op_movcond_i32:
                mark_temp_as_in_use(arg_temp(op->args[0]));
                mark_temp_as_in_use(arg_temp(op->args[1]));
                mark_temp_as_in_use(arg_temp(op->args[2]));
                mark_temp_as_in_use(arg_temp(op->args[3]));
                if (instrument) {
                    TCGTemp* t_out   = arg_temp(op->args[0]);
                    TCGTemp* t_a     = arg_temp(op->args[1]);
                    TCGTemp* t_b     = arg_temp(op->args[2]);
                    TCGTemp* t_true  = arg_temp(op->args[3]);
                    TCGTemp* t_false = arg_temp(op->args[4]);
                    TCGCond  cond    = op->args[5];
#if 1
                    size_t size = op->opc == INDEX_op_movcond_i64 ? 0 : 4;
#if 0
                    // ToDo
#else
                    TCGTemp* t_cond = new_non_conflicting_temp(TCG_TYPE_PTR);
                    tcg_movi(t_cond, (uintptr_t)cond, 0, op, NULL, tcg_ctx);

                    uint64_t v = 0;
                    v          = PACK_0(v, temp_idx(t_a));
                    v          = PACK_1(v, temp_idx(t_b));
                    v          = PACK_2(v, size);

                    TCGTemp* t_packed_idx =
                        new_non_conflicting_temp(TCG_TYPE_PTR);
                    tcg_movi(t_packed_idx, v, 0, op, NULL, tcg_ctx);

                    TCGTemp* t_pc = new_non_conflicting_temp(TCG_TYPE_PTR);
#if BRANCH_COVERAGE == QSYM
                    tcg_movi(t_pc, (uintptr_t)pc, 0, op, NULL, tcg_ctx);
#elif BRANCH_COVERAGE == AFL
                    tcg_movi(t_pc, (uintptr_t)tb_pc, 0, op, NULL, tcg_ctx);
#elif BRANCH_COVERAGE == FUZZOLIC
                    tcg_movi(t_pc, (uintptr_t)pc + 1, 0, op, NULL, tcg_ctx);
#endif
                    TCGTemp* t_addr_to = new_non_conflicting_temp(TCG_TYPE_PTR);
                    tcg_movi(t_addr_to, (uintptr_t)pc + 2, 0, op, NULL,
                             tcg_ctx);

                    MARK_TEMP_AS_ALLOCATED(t_a);
                    MARK_TEMP_AS_ALLOCATED(t_b);
                    add_void_call_6(cmov_helper, t_a, t_b, t_cond,
                                    t_packed_idx, t_pc, t_addr_to, op, NULL,
                                    tcg_ctx);
                    MARK_TEMP_AS_NOT_ALLOCATED(t_a);
                    MARK_TEMP_AS_NOT_ALLOCATED(t_b);
                    tcg_temp_free_internal(t_cond);
                    tcg_temp_free_internal(t_packed_idx);
                    tcg_temp_free_internal(t_pc);
                    tcg_temp_free_internal(t_addr_to);
#endif
#endif
                    qemu_movcond(t_out, t_a, t_b, t_true, t_false, cond, op,
                                 tcg_ctx);
                }
                break;

            case INDEX_op_neg_i64:
            case INDEX_op_not_i64:
            case INDEX_op_bswap32_i64:
            case INDEX_op_bswap64_i64:
                mark_temp_as_in_use(arg_temp(op->args[0]));
                mark_temp_as_in_use(arg_temp(op->args[1]));
                if (instrument) {
                    TCGTemp* t_out = arg_temp(op->args[0]);
                    TCGTemp* t_a   = arg_temp(op->args[1]);

                    TCGTemp* t_size = new_non_conflicting_temp(TCG_TYPE_PTR);
                    tcg_movi(t_size,
                             (uintptr_t)op->opc == INDEX_op_bswap32_i64 ? 4 : 0,
                             0, op, NULL, tcg_ctx);
#if 1
                    qemu_unop(get_opkind(op->opc), t_out, t_a, t_size, op,
                              tcg_ctx);
#else
                    TCGTemp* t_opkind = new_non_conflicting_temp(TCG_TYPE_PTR);
                    tcg_movi(t_opkind, (uintptr_t)get_opkind(op->opc), 0, op,
                             NULL, tcg_ctx);
                    TCGTemp* t_out_idx = new_non_conflicting_temp(TCG_TYPE_PTR);
                    tcg_movi(t_out_idx, (uintptr_t)temp_idx(t_out), 0, op, NULL,
                             tcg_ctx);
                    TCGTemp* t_a_idx = new_non_conflicting_temp(TCG_TYPE_PTR);
                    tcg_movi(t_a_idx, (uintptr_t)temp_idx(t_a), 0, op, NULL,
                             tcg_ctx);
                    MARK_TEMP_AS_ALLOCATED(t_a);
                    add_void_call_5(qemu_unop_helper, t_opkind, t_out_idx,
                                    t_a_idx, t_a, t_size, op, NULL, tcg_ctx);
                    MARK_TEMP_AS_NOT_ALLOCATED(t_a);
                    tcg_temp_free_internal(t_opkind);
                    tcg_temp_free_internal(t_out_idx);
                    tcg_temp_free_internal(t_a_idx);
#endif
                    tcg_temp_free_internal(t_size);
                }
                break;

            case INDEX_op_deposit_i64:
                mark_temp_as_in_use(arg_temp(op->args[0]));
                mark_temp_as_in_use(arg_temp(op->args[1]));
                mark_temp_as_in_use(arg_temp(op->args[2]));
                if (instrument) {
                    TCGTemp*  t_out = arg_temp(op->args[0]);
                    TCGTemp*  t_a   = arg_temp(op->args[1]);
                    TCGTemp*  t_b   = arg_temp(op->args[2]);
                    uintptr_t pos   = (uintptr_t)op->args[3];
                    uintptr_t len   = (uintptr_t)op->args[4];
                    // printf("Deposit pos=%lu len=%lu\n", pos, len);
#if 0 // Bugged?
                    qemu_deposit(t_out, t_a, t_b, pos, len, op, tcg_ctx);
#else
                    uint64_t v1 = 0;
                    v1          = PACK_0(v1, temp_idx(t_out));
                    v1          = PACK_1(v1, temp_idx(t_a));
                    v1          = PACK_2(v1, temp_idx(t_b));

                    TCGTemp* t_packed_idx =
                        new_non_conflicting_temp(TCG_TYPE_PTR);
                    tcg_movi(t_packed_idx, (uintptr_t)v1, 0, op, NULL, tcg_ctx);

                    uint64_t v2 = 0;
                    v2          = PACK_0(v2, pos);
                    v2          = PACK_1(v2, len);

                    TCGTemp* t_poslen = new_non_conflicting_temp(TCG_TYPE_PTR);
                    tcg_movi(t_poslen, (uintptr_t)v2, 0, op, NULL, tcg_ctx);

                    // TCGTemp* t_pc = new_non_conflicting_temp(TCG_TYPE_PTR);
                    // tcg_movi(t_pc, (uintptr_t)pc, 0, op, NULL, tcg_ctx);

                    MARK_TEMP_AS_ALLOCATED(t_a);
                    MARK_TEMP_AS_ALLOCATED(t_b);
                    add_void_call_4(qemu_deposit_helper, t_packed_idx, t_a, t_b,
                                    t_poslen, op, NULL, tcg_ctx);
                    MARK_TEMP_AS_NOT_ALLOCATED(t_a);
                    MARK_TEMP_AS_NOT_ALLOCATED(t_b);
                    tcg_temp_free_internal(t_packed_idx);
                    tcg_temp_free_internal(t_poslen);
                    //tcg_temp_free_internal(t_pc);
#endif
                }
                break;

            case INDEX_op_extract_i64:
                mark_temp_as_in_use(arg_temp(op->args[0]));
                mark_temp_as_in_use(arg_temp(op->args[1]));
                if (instrument) {
                    TCGTemp* t_out = arg_temp(op->args[0]);
                    TCGTemp* t_a   = arg_temp(op->args[1]);
#if 0 // Bugged on bloaty
                    uintptr_t pos = (uintptr_t)op->args[2];
                    uintptr_t len = (uintptr_t)op->args[3];
                    qemu_extract(t_out, t_a, pos, len, op, tcg_ctx);
#else
                    uint64_t v1 = 0;
                    v1          = PACK_0(v1, temp_idx(t_out));
                    v1          = PACK_1(v1, temp_idx(t_a));
                    v1          = PACK_2(v1, op->args[2]);
                    v1          = PACK_3(v1, op->args[3]);

                    TCGTemp* t_packed_idx =
                        new_non_conflicting_temp(TCG_TYPE_PTR);
                    tcg_movi(t_packed_idx, (uintptr_t)v1, 0, op, NULL, tcg_ctx);

                    MARK_TEMP_AS_ALLOCATED(t_a);
                    add_void_call_2(qemu_extract_helper, t_packed_idx, t_a, op,
                                    NULL, tcg_ctx);
                    MARK_TEMP_AS_NOT_ALLOCATED(t_a);
                    tcg_temp_free_internal(t_packed_idx);
#endif
                }
                break;

            case INDEX_op_extract2_i64:
                mark_temp_as_in_use(arg_temp(op->args[0]));
                mark_temp_as_in_use(arg_temp(op->args[1]));
                if (instrument) {
                    TCGTemp*  t_out = arg_temp(op->args[0]);
                    TCGTemp*  t_a   = arg_temp(op->args[1]);
                    TCGTemp*  t_b   = arg_temp(op->args[2]);
                    uintptr_t pos   = (uintptr_t)op->args[3];
                    uint64_t  v1    = 0;
                    v1              = PACK_0(v1, temp_idx(t_out));
                    v1              = PACK_1(v1, temp_idx(t_a));
                    v1              = PACK_2(v1, temp_idx(t_b));
                    v1              = PACK_3(v1, pos);

                    TCGTemp* t_packed_idx =
                        new_non_conflicting_temp(TCG_TYPE_PTR);
                    tcg_movi(t_packed_idx, (uintptr_t)v1, 0, op, NULL, tcg_ctx);

                    MARK_TEMP_AS_ALLOCATED(t_a);
                    MARK_TEMP_AS_ALLOCATED(t_b);
                    add_void_call_3(qemu_extract2_helper, t_packed_idx, t_a,
                                    t_b, op, NULL, tcg_ctx);
                    MARK_TEMP_AS_NOT_ALLOCATED(t_a);
                    MARK_TEMP_AS_NOT_ALLOCATED(t_b);
                    tcg_temp_free_internal(t_packed_idx);
                }
                break;

            case INDEX_op_muls2_i64:
            case INDEX_op_mulu2_i64:
                mark_temp_as_in_use(arg_temp(op->args[0]));
                mark_temp_as_in_use(arg_temp(op->args[1]));
                mark_temp_as_in_use(arg_temp(op->args[2]));
                mark_temp_as_in_use(arg_temp(op->args[3]));
                if (instrument) {
                    TCGTemp* t_out_low  = arg_temp(op->args[0]);
                    TCGTemp* t_out_high = arg_temp(op->args[1]);
                    TCGTemp* t_a        = arg_temp(op->args[2]);
                    TCGTemp* t_b        = arg_temp(op->args[3]);
#if 0
                    // ToDo
#else
                    TCGTemp* t_opkind = new_non_conflicting_temp(TCG_TYPE_PTR);
                    tcg_movi(t_opkind, get_opkind(op->opc), 0, op, NULL,
                             tcg_ctx);

                    uint64_t v = 0;
                    v          = PACK_0(v, temp_idx(t_out_high));
                    v          = PACK_1(v, temp_idx(t_out_low));
                    v          = PACK_2(v, temp_idx(t_a));
                    v          = PACK_3(v, temp_idx(t_b));

                    TCGTemp* t_packed_idx =
                        new_non_conflicting_temp(TCG_TYPE_PTR);
                    tcg_movi(t_packed_idx, (uintptr_t)v, 0, op, NULL, tcg_ctx);

                    MARK_TEMP_AS_ALLOCATED(t_a);
                    MARK_TEMP_AS_ALLOCATED(t_b);
                    add_void_call_4(qemu_binop_low_high_helper, t_opkind,
                                    t_packed_idx, t_a, t_b, op, NULL, tcg_ctx);
                    MARK_TEMP_AS_NOT_ALLOCATED(t_a);
                    MARK_TEMP_AS_NOT_ALLOCATED(t_b);
                    tcg_temp_free_internal(t_opkind);
                    tcg_temp_free_internal(t_packed_idx);
#endif
                }
                break;

            case INDEX_op_muls2_i32:
            case INDEX_op_mulu2_i32:
                mark_temp_as_in_use(arg_temp(op->args[0]));
                mark_temp_as_in_use(arg_temp(op->args[1]));
                mark_temp_as_in_use(arg_temp(op->args[2]));
                mark_temp_as_in_use(arg_temp(op->args[3]));
                if (instrument) {
                    TCGTemp* t_out_low  = arg_temp(op->args[0]);
                    TCGTemp* t_out_high = arg_temp(op->args[1]);
                    TCGTemp* t_a        = arg_temp(op->args[2]);
                    TCGTemp* t_b        = arg_temp(op->args[3]);
#if 0
                    // ToDo
#else
                    TCGTemp* t_opkind = new_non_conflicting_temp(TCG_TYPE_PTR);
                    tcg_movi(t_opkind, get_opkind(op->opc), 0, op, NULL,
                             tcg_ctx);

                    uint64_t v = 0;
                    v          = PACK_0(v, temp_idx(t_out_high));
                    v          = PACK_1(v, temp_idx(t_out_low));
                    v          = PACK_2(v, temp_idx(t_a));
                    v          = PACK_3(v, temp_idx(t_b));

                    TCGTemp* t_packed_idx =
                        new_non_conflicting_temp(TCG_TYPE_PTR);
                    tcg_movi(t_packed_idx, (uintptr_t)v, 0, op, NULL, tcg_ctx);

                    MARK_TEMP_AS_ALLOCATED(t_a);
                    MARK_TEMP_AS_ALLOCATED(t_b);
                    add_void_call_4(qemu_binop_half_helper, t_opkind,
                                    t_packed_idx, t_a, t_b, op, NULL, tcg_ctx);
                    MARK_TEMP_AS_NOT_ALLOCATED(t_a);
                    MARK_TEMP_AS_NOT_ALLOCATED(t_b);
                    tcg_temp_free_internal(t_opkind);
                    tcg_temp_free_internal(t_packed_idx);
#endif
                }
                break;

            case INDEX_op_mb:
                // memory barrier
                break;

            default:
                if (instrument) {
                    const TCGOpDef* def = &tcg_op_defs[op->opc];
                    printf("Unhandled TCG instruction: %s\n", def->name);
                    // tcg_abort();
                }
        }

        /* An input death kills the old value, not a live output that uses
         * the same temp. Process deaths before installing new definitions,
         * just as the register allocator does. Otherwise the very next
         * helper can take the still-live result as scratch. */
        unsigned life = deaths;
        for (size_t i = 0; life; ++i, life >>= 1) {
            if (life & 1) {
                TCGTemp *t = arg_temp(op->args[i]);
                mark_temp_as_free(t);
                temp_static_state[temp_idx(t)].is_alive = 0;
                temp_disp[temp_idx(t)] = 0;
            }
        }
        for (size_t i = 0; i < outputs; ++i) {
            if (deaths & (1u << i)) continue;
            TCGTemp *t = arg_temp(op->args[i]);
            mark_temp_as_in_use(t);
            if (instrument) {
                size_t idx = temp_idx(t);
                bool constant = op->opc == INDEX_op_movi_i64 || op->opc == INDEX_op_movi_i32;
                temp_static_state[idx].is_alive = constant;
                temp_static_state[idx].is_const = constant;
                if (constant) temp_static_state[idx].const_value = op->args[1];
                temp_disp[idx] = output_disp;
            }
        }

#if 0
        if (ops_to_skip == 0 && instrument == 0) {
            instrument = 1;
            instrument_memmove_xmm(op, tcg_ctx);
        }
#endif
    }

    return force_flush_cache;
}

#include "models.c"

static uintptr_t model_caller_addr = 0;

typedef struct ModelWrite {
    LIB_MODEL kind;
    target_ulong src, dst, copied, size;
} ModelWrite;
static ModelWrite model_write;

typedef struct ModelFrame {
    uintptr_t return_pc, entry_pc;
    target_ulong entry_sp;
    int body_mode;
    Expr *return_expr;
    ProvenancePending pending;
    ModelWrite write;
    ModelRead read;
    ObservationArgs args, numeric_result;
    LIB_MODEL kind;
    bool opaque_seen, observation_declined, stdio_tracked, numeric_saved;
    target_ulong stack_low, old_size, numeric_endptr, stdio_stream;
    PtrTag ret_ptr_tag;
    target_ulong ret_ptr_limit;
    GArray *payload_exprs;
    SemCopySnapshot *payload_origins;
} ModelFrame;
static GArray *model_frames;
static unsigned model_byte_owners;

typedef struct ModelPayloadExpr {
    target_ulong offset;
    Expr *expr;
} ModelPayloadExpr;

static bool model_is_allocator(LIB_MODEL kind)
{
    return kind == MALLOC || kind == CALLOC || kind == REALLOC || kind == FREE;
}

static bool model_is_byte_writer(LIB_MODEL kind)
{
    return kind == MEMCPY || kind == MEMMOVE || kind == MEMSET ||
        kind == STRCPY || kind == STRNCPY;
}

static bool model_is_numeric(LIB_MODEL kind)
{
    return kind == ATOI || kind == ATOL || kind == ATOLL ||
        kind == STRTOL || kind == STRTOLL || kind == STRTOUL || kind == STRTOULL;
}

static bool model_is_strto(LIB_MODEL kind)
{
    return kind == STRTOL || kind == STRTOLL || kind == STRTOUL || kind == STRTOULL;
}

static bool model_is_stdio_input(LIB_MODEL kind)
{
    return kind == FGETC || kind == GETCHAR || kind == FREAD || kind == FGETS ||
        kind == UNGETC;
}

static bool model_is_stdio_output(LIB_MODEL kind)
{
    return kind == PRINTF || kind == FPRINTF || kind == FPUTC || kind == STDIO_OUTPUT;
}

static bool model_observation_supported(LIB_MODEL kind)
{
    return model_is_allocator(kind) || model_is_byte_writer(kind) ||
        model_is_numeric(kind) || model_is_stdio_input(kind) ||
        model_is_stdio_output(kind) || kind == FTELL || kind == FSEEK ||
        kind == STRLEN || kind == STRNLEN ||
        kind == STRCMP || kind == STRNCMP || kind == MEMCMP || kind == MEMCHR;
}

/* Audited x86-64 glibc FILE prefix.  Never cast guest storage to the host's
 * FILE type: inspect the ABI magic and validate each bounded guest interval.
 * Other stream implementations simply retain scoped unresolved effects. */
static bool model_stdio_buffer(target_ulong stream, target_ulong *base,
                                target_ulong *size)
{
    struct {
        uint32_t flags, padding;
        target_ulong read_ptr, read_end, read_base;
    } prefix;
    if (!prov_range_readable(stream, sizeof(prefix))) return false;
    memcpy(&prefix, g2h(stream), sizeof(prefix));
    if ((prefix.flags & 0xffff0000u) != 0xfbad0000u ||
        prefix.read_end < prefix.read_ptr ||
        prefix.read_end - prefix.read_ptr > MODEL_SCAN_MAX_BYTES ||
        !prov_range_readable(prefix.read_ptr, prefix.read_end - prefix.read_ptr)) {
        return false;
    }
    *base = prefix.read_ptr;
    *size = prefix.read_end - prefix.read_ptr;
    return true;
}

static target_ulong model_stdio_stdin(void)
{
    if (!stdio_stdin_slots) return 0;
    for (guint i = 0; i < stdio_stdin_slots->len; i++) {
        const StdinSlot *slot = &g_array_index(stdio_stdin_slots, StdinSlot, i);
        target_ulong ptr = slot->addr, stream, base, size;
        if (!prov_range_readable(ptr, sizeof(ptr))) continue;
        memcpy(&stream, g2h(ptr), sizeof(stream));
        if (slot->indirect) {
            if (!prov_range_readable(stream, sizeof(ptr))) continue;
            memcpy(&stream, g2h(stream), sizeof(stream));
        }
        if (model_stdio_buffer(stream, &base, &size)) return stream;
    }
    return 0;
}

static void model_stdio_start(CPUArchState *env, ModelFrame *frame)
{
    if (!observation_analysis_enabled || !model_is_stdio_input(frame->kind)) return;
    target_ulong stream, dst = 0, capacity = 0, base, size;
    switch (frame->kind) {
    case FREAD:
        stream = env->regs[R_ECX];
        dst = env->regs[R_EDI];
        if (__builtin_mul_overflow(env->regs[R_ESI], env->regs[R_EDX], &capacity)) return;
        break;
    case FGETS:
        stream = env->regs[R_EDX];
        dst = env->regs[R_EDI];
        capacity = (int)env->regs[R_ESI] > 0 ? (int)env->regs[R_ESI] : 0;
        break;
    case UNGETC:
        stream = env->regs[R_ESI];
        break;
    case GETCHAR:
        stream = model_stdio_stdin();
        break;
    default:
        stream = env->regs[R_EDI];
        break;
    }
    if (!model_stdio_buffer(stream, &base, &size) ||
        capacity > MODEL_SCAN_MAX_BYTES ||
        (capacity && !prov_range_writable(dst, capacity))) return;
    frame->stdio_stream = stream;
    frame->stdio_tracked = true;
    observation_analysis_stdio_begin(base, size, dst, capacity);
}

static void model_stdio_complete(CPUArchState *env, ModelFrame *frame)
{
    if (!frame->stdio_tracked) return;
    const unsigned *args = observation_analysis_args(&frame->args);
    bool failed = ((frame->kind == FGETC || frame->kind == GETCHAR ||
                    frame->kind == UNGETC) && (int)env->regs[R_EAX] == EOF) ||
        ((frame->kind == FREAD || frame->kind == FGETS) && env->regs[R_EAX] == 0);
    unsigned mask = frame->kind == GETCHAR ? 0 : frame->kind == FGETC ? 1 :
        frame->kind == UNGETC ? 3 : 7;
    observation_analysis_stdio_end(args, mask, frame->kind != UNGETC);
    if (failed) {
        /* No byte source explains EOF/error or stream status.  Keep only
         * that return unresolved; successful partial destination writes and
         * real syscall inputs have already been published independently. */
        const unsigned result[] = {0};
        observation_analysis_unknown("stdio-eof-or-error-return", result, 1,
                                     0, 0, false, false, false);
    } else if (frame->kind == UNGETC) {
        target_ulong base, size;
        if (model_stdio_buffer(frame->stdio_stream, &base, &size) && size) {
            observation_analysis_result_store(args, 1, 0, 0, 0, 0, base, 1);
            observation_analysis_result(args, 1, 0, 0, 0, 0);
        }
    }
}

static void model_bind_frame(ModelFrame *frame)
{
    observation_analysis_bind_args(observation_analysis_args(&frame->args), frame->pending.kind,
                                   frame->pending.arg_ptr);
}

static void model_allocator_snapshot(CPUArchState *env, ModelFrame *frame)
{
    ProvenancePending *pending = &frame->pending;
    if (frame->kind != REALLOC && frame->kind != FREE) return;
    ProvenanceObject *old = provenance_lookup_object(pending->old_object_id,
                                                     pending->old_generation);
    if (old == NULL || old->state != PROV_OBJ_LIVE) return;
    frame->old_size = old->requested_size;
    if (frame->kind != REALLOC) return;
    target_ulong copied = MIN(frame->old_size, pending->arg_size);
    frame->payload_origins = sem_copy_snapshot(env, old->base, copied);
    if (!symbolic_mode || !symbolic_collection_active()) return;
    /* Only existing symbolic leaves are visited, and storage is allocated
     * only for live expressions.  Guest realloc may unmap the old payload;
     * its expressions must be captured before entering libc. */
    for (target_ulong offset = 0; offset < copied;) {
        target_ulong addr = old->base + offset;
        target_ulong size = MIN(copied - offset, 0x10000 - (addr & 0xffff));
        size_t overflow = 0;
        Expr **exprs = get_expr_addr(addr, size, 0, &overflow);
        if (exprs != NULL) {
            for (target_ulong i = 0; i < size; i++) {
                if (exprs[i] == NULL) continue;
                if (frame->payload_exprs == NULL) {
                    frame->payload_exprs = g_array_new(FALSE, FALSE,
                                                       sizeof(ModelPayloadExpr));
                }
                ModelPayloadExpr saved = {offset + i, exprs[i]};
                g_array_append_val(frame->payload_exprs, saved);
            }
        }
        offset += size;
    }
}

static void model_allocator_clear(CPUArchState *env, target_ulong base,
                                   target_ulong size)
{
    if (size == 0) return;
    sem_mem_allocator_reset(env, base, size);
    if (symbolic_mode && symbolic_collection_active()) {
        /* Avoid recursive whole-allocation clearing across 64-KiB leaves. */
        while (size != 0) {
            target_ulong part = MIN(size, 0x10000 - (base & 0xffff));
            symbolic_clear_mem(base, part);
            base += part;
            size -= part;
        }
    }
}

static void model_allocator_complete(CPUArchState *env, ModelFrame *frame,
                                     target_ulong base)
{
    ProvenancePending *pending = &frame->pending;
    if (frame->kind == FREE ||
        (frame->kind == REALLOC && pending->arg_size == 0)) {
        model_allocator_clear(env, pending->arg_ptr, frame->old_size);
    } else if (base != 0 && !pending->overflowed) {
        if (frame->kind == REALLOC && base == pending->arg_ptr) {
            target_ulong preserved = MIN(frame->old_size, pending->arg_size);
            /* Unchanged payload cells retain their pointer tags; changed
             * extent bytes cannot resurrect tags/expressions on later reuse. */
            model_allocator_clear(env, base + preserved,
                MAX(frame->old_size, pending->arg_size) - preserved);
        } else {
            if (frame->kind == REALLOC) {
                model_allocator_clear(env, pending->arg_ptr, frame->old_size);
            }
            model_allocator_clear(env, base, pending->arg_size);
        }
        if (symbolic_collection_active() && frame->payload_exprs != NULL) {
            for (guint i = 0; i < frame->payload_exprs->len; i++) {
                const ModelPayloadExpr *saved = &g_array_index(
                    frame->payload_exprs, ModelPayloadExpr, i);
                size_t overflow = 0;
                Expr **cell = get_expr_addr(base + saved->offset, 1, 1, &overflow);
                *cell = saved->expr;
            }
        }
        sem_copy_restore(env, frame->payload_origins, base);
    }
    if (frame->payload_exprs != NULL) g_array_free(frame->payload_exprs, TRUE);
    sem_copy_discard(frame->payload_origins);
    if (frame->opaque_seen) {
        target_ulong low = frame->stack_low >= 128 ? frame->stack_low - 128 : 0;
        model_allocator_clear(env, low, frame->entry_sp - low);
    }
}

/* Learn only the loader's actual GOT target after a PLT call completed.
 * IFUNC symbol values are resolver addresses and are never guessed here. */
static void model_register_resolved_plt(const ModelFrame *frame)
{
    target_ulong stub = frame->entry_pc;
    if (!prov_range_readable(stub, 10)) return;
    const unsigned char *code = g2h(stub);
    unsigned int prefix = 0;
    if (code[0] == 0xf3 && code[1] == 0x0f &&
        code[2] == 0x1e && code[3] == 0xfa) prefix = 4;
    if (code[prefix] != 0xff || code[prefix + 1] != 0x25) return;
    int32_t displacement;
    memcpy(&displacement, code + prefix + 2, sizeof(displacement));
    target_ulong slot = stub + prefix + 6 + displacement;
    if (!prov_range_readable(slot, sizeof(target_ulong))) return;
    target_ulong resolved;
    memcpy(&resolved, g2h(slot), sizeof(resolved));
    if (resolved >= stub && resolved < stub + 16) return;
    if ((page_get_flags(resolved) & PAGE_EXEC) == 0) return;
    gpointer kind = g_hash_table_lookup(plt_addrs, (gpointer)stub);
    if (kind) g_hash_table_insert(plt_addrs, (gpointer)resolved, kind);
}

static void model_write_complete(CPUArchState *env, ModelFrame *frame)
{
    const ModelWrite *write = &frame->write;
    if (write->size == 0) return;
    unsigned args[3];
    memcpy(args, observation_analysis_args(&frame->args), sizeof(args));
    if (frame->kind == STRCPY || frame->kind == STRNCPY) {
        /* The actual checked end (including NUL), not a packed symbolic
         * query's length, determines copied/padded intervals.  RAX is a
         * scratch dependency here; the ABI return is installed afterward. */
        observation_analysis_result(observation_analysis_args(&frame->args), frame->read.mask,
            frame->read.a, frame->read.an, frame->read.b, frame->read.bn);
        args[2] = 0;
        observation_analysis_bind_args(args, PROV_OP_NONE, 0);
    }
    if (write->kind == MEMSET) {
        sem_mem_overwrite(env, write->dst, write->size, SEM_OP_LIBC_MODEL);
    } else {
        sem_mem_copy(env, write->src, write->dst, write->copied,
                     SEM_OP_LIBC_MODEL);
        if (write->copied < write->size) {
            observation_analysis_bind_args(args, OBSERVATION_ANALYSIS_ZERO_FILL, 0);
            sem_mem_overwrite(env, write->dst + write->copied,
                              write->size - write->copied, SEM_OP_LIBC_MODEL);
        }
    }
    model_bind_frame(frame);
}

static bool model_memory_copy_preflight(target_ulong src, target_ulong dst,
                                        target_ulong size)
{
    return size == 0 ||
        (prov_range_readable(src, size) && prov_range_writable(dst, size));
}

static bool model_memory_fill_preflight(target_ulong dst, target_ulong size)
{
    return size == 0 || prov_range_writable(dst, size);
}

/* Preflight preserves genuine guest faults.  Symbolic shadow consumes the
 * entry source snapshot; concrete semantic publication waits for the paired
 * return, after the real guest operation has completed. */
static void model_memory_copy_commit(CPUArchState *env, target_ulong src,
                                     target_ulong dst, target_ulong size)
{
    if (size == 0) return;
    if (symbolic_mode && symbolic_collection_active()) qemu_memmove(env, (uintptr_t)src, (uintptr_t)dst, size);
    model_write = (ModelWrite){MEMCPY, src, dst, size, size};
}

static void model_memory_fill_commit(CPUArchState *env, Expr *value,
                                     target_ulong dst, target_ulong size)
{
    if (size == 0) return;
    if (symbolic_mode && symbolic_collection_active()) qemu_memset(value, (uintptr_t)dst, size);
    model_write = (ModelWrite){MEMSET, 0, dst, 0, size};
}

static void model_memory_strncpy_commit(CPUArchState *env, target_ulong src,
                                        target_ulong dst, target_ulong copied,
                                        target_ulong size)
{
    if (symbolic_mode && symbolic_collection_active()) {
        qemu_memmove(env, (uintptr_t)src, (uintptr_t)dst, copied);
        qemu_memset(NULL, (uintptr_t)(dst + copied), size - copied);
    }
    model_write = (ModelWrite){STRNCPY, src, dst, copied, size};
}

static void model_observation_startup(uintptr_t pc, CPUArchState *env)
{
    if (!observation_analysis_enabled || startup_captured || !startup_slots) return;
    if (pc == provenance_main_entry) startup_entry_seen = true;
    if (!startup_entry_seen) return;
    for (guint i = 0; i < startup_slots->len; ++i) {
        StartupSlot *slot = &g_array_index(startup_slots, StartupSlot, i);
        if (!prov_range_readable(slot->addr, sizeof(slot->target))) continue;
        memcpy(&slot->target, g2h(slot->addr), sizeof(slot->target));
        /* A lazy JUMP_SLOT initially points back into the main PLT.  Keep
         * reading until the loader publishes an executable runtime target;
         * neither that stub nor a guessed symbol address is the callee. */
        if (slot->target >= symbolic_start_code &&
            slot->target < symbolic_end_code) continue;
        if (pc != slot->target || !(page_get_flags(pc) & PAGE_EXEC)) continue;
        startup_captured = true;
        observation_analysis_main_entry(env->regs[R_EDI], env->regs[R_ESI],
                                         env->regs[R_EDX]);
        break;
    }
}

int is_symbolic_model(uintptr_t pc, CPUArchState *cpu) {
    model_observation_startup(pc, cpu);
    if ((symbolic_mode == 0 && !binradar_memcheck_enabled) || plt_addrs == NULL) {
        return 0;
    }

    // printf("Lookup PC %lx\n", pc);

    const bool collecting = symbolic_mode && symbolic_collection_active();
    CPUX86State* env = (CPUX86State*) cpu;
    LIB_MODEL model = (LIB_MODEL) g_hash_table_lookup(plt_addrs, (gpointer) pc);
    target_ulong rsp = env->regs[R_ESP];
    ModelFrame *top = model_frames && model_frames->len ?
        &g_array_index(model_frames, ModelFrame, model_frames->len - 1) : NULL;
    bool returning = top && pc == top->return_pc &&
        rsp == top->entry_sp + sizeof(target_ulong);
    bool opaque = top && model_is_allocator(top->kind) && !returning &&
        provenance_runtime_pc(pc);
    sem_allocator_scope(env, opaque ? &top->stack_low : NULL);
    if (opaque) {
        top->opaque_seen = true;
        /* The outer API summary owns lifecycle and payload effects.  A
         * runtime-internal malloc/free/memcpy is not another application call. */
        if (mode != top->body_mode) {
            mode = top->body_mode;
            return 1;
        }
        return 0;
    }
    if (!returning && model > 0 && (!top || rsp < top->entry_sp)) {
        /* A second dispatch at the same stack depth is the PLT's resolved
         * implementation, not a nested call. */
        if (!observation_analysis_enabled &&
            (model_is_stdio_input(model) || model == STDIO_OUTPUT ||
             model == FTELL || model == FSEEK)) return 0;
        if (!collecting && !observation_analysis_enabled &&
            model != MALLOC && model != FREE &&
            model != REALLOC && model != CALLOC && model != STRCMP &&
            model != STRNCMP && model != STRLEN && model != STRNLEN &&
            model != MEMCHR && model != MEMCMP && model != MEMMOVE &&
            model != MEMCPY && model != MEMSET && model != STRCPY &&
            model != STRNCPY) return 0;
        if (!prov_range_readable(rsp, sizeof(target_ulong))) return 0;
        ObservationArgs model_args;
        observation_analysis_save_args(env, &model_args);
        PtrTag entry_rdi_tag = {0};
        target_ulong entry_rdx_limit = 0;
        if (binradar_memcheck_enabled &&
            (model == MEMSET || model == MEMCPY || model == MEMMOVE ||
             model == STRCPY || model == STRNCPY || model == MEMCHR)) {
            PtrTag t = provenance_get_reg_tag(env, R_EDI);
            if (t.valid && t.concrete_value == env->regs[R_EDI]) {
                entry_rdi_tag = t;
                if (model == MEMCHR) {
                    entry_rdx_limit = env->regs[R_EDX];
                }
            }
        }
        /* Model bounds checks can publish before the frame is pushed. Bind
         * this entry's saved operands now; the frame stack rebinds them below
         * and restores the outer frame at return. No guest body runs here. */
        if (observation_analysis_enabled) observation_analysis_active_args(&model_args);
        model_caller_addr = *(target_ulong *)g2h(rsp);
        mode = 0;
        model_write = (ModelWrite){0};
        model_read = (ModelRead){0};
        model_scan_failed = false;
        pending_model_return_expr = NULL;
        provenance_clear_pending(env);
        // printf("Executing LIB MODEL %d at %lx\n", model, pc);
        if (observation_analysis_enabled && model_is_numeric(model)) {
            mode = model_numeric_observation(env, model_is_strto(model));
            clear_call_args_temps();
            clear_xmm_regs(env);
        } else if (model_is_stdio_input(model) || model == STDIO_OUTPUT ||
                   (observation_analysis_enabled &&
                    (model_is_stdio_output(model) || model == FTELL || model == FSEEK))) {
            /* These calls remain real.  FILE, errno and %n mutations are
             * successful bounded body writes, never a whole-memory barrier. */
            clear_call_args_temps();
            clear_xmm_regs(env);
            mode = 2;
        } else if (model == STRCMP) {
            // printf("[0x%lx] strcmp(%s, %s)\n", model_caller_addr, (char *)(uintptr_t)env->regs[R_EDI], (char *)(uintptr_t)env->regs[R_ESI]);
            mode = model_strcmp(env, model_caller_addr, 0, false);
            if (mode != 0) {
                clear_call_args_temps();
                clear_xmm_regs(env);
            }
        } else if (model == STRNCMP) {
            // printf("[0x%lx] strncmp(%s, %s, %lu)\n", model_caller_addr, (char *)(uintptr_t)env->regs[R_EDI], (char *)(uintptr_t)env->regs[R_ESI], (uintptr_t)env->regs[R_EDX]);
            mode = model_strcmp(env, model_caller_addr, env->regs[R_EDX],
                                true);
            if (mode != 0) {
                clear_call_args_temps();
                clear_xmm_regs(env);
            }
        } else if (model == STRLEN) {
            // printf("[0x%lx] strlen(%s)\n", model_caller_addr, (char *)(uintptr_t)env->regs[R_EDI]);
            mode = model_strlen(env, model_caller_addr, 0, false, R_EDI);
            if (mode != 0) {
                clear_call_args_temps();
                clear_xmm_regs(env);
            }
        } else if (model == STRNLEN) {
            // printf("[0x%lx] strnlen(%s, %lu)\n", model_caller_addr, (char *)(uintptr_t)env->regs[R_EDI], (uintptr_t)env->regs[R_ESI]);
            mode = model_strlen(env, model_caller_addr, env->regs[R_ESI],
                                true, R_EDI);
            if (mode != 0) {
                clear_call_args_temps();
                clear_xmm_regs(env);
            }
        } else if (model == MALLOC) {
            if (collecting) {
                model_alloc(env, model_caller_addr, R_EDI,
                            env->regs[R_EDI]);
                clear_call_args_temps();
                clear_xmm_regs(env);
            } else {
                /* memcheck-only: record pending alloc for return hook */
                snapshot_trace_pending_allocs(env->regs[R_EDI], model_caller_addr);
            }
            provenance_set_pending(env, PROV_OP_MALLOC, model_caller_addr,
                                   env->regs[R_EDI], 0);
            /* mode = 2: flush TB cache at dispatch and return-hook so every
             * call re-enters tb_lookup__cpu_state (direct chains would
             * otherwise skip subsequent allocations). */
            mode = 2;
        } else if (model == REALLOC) {
            /* Two-phase realloc: record the old object identity at entry
             * but do NOT retire/free/mutate any state.  The old object
             * must remain LIVE until a successful return (failed realloc
             * preserves it). */
            uint64_t old_id = 0;
            uint32_t old_gen = 0;
            {
                ProvenanceObject *old_obj =
                    provenance_lookup_live_by_base(env->regs[R_EDI]);
                if (old_obj != NULL) {
                    old_id = old_obj->object_id;
                    old_gen = old_obj->generation;
                }
            }
            if (collecting) {
                model_alloc(env, model_caller_addr, R_ESI,
                            env->regs[R_ESI]);
                clear_call_args_temps();
                clear_xmm_regs(env);
            } else {
                /* memcheck-only: record pending alloc for return hook */
                snapshot_trace_pending_allocs(env->regs[R_ESI], model_caller_addr);
            }
            provenance_set_pending(env, PROV_OP_REALLOC, model_caller_addr,
                                   env->regs[R_ESI], env->regs[R_EDI]);
            /* Save the old object identity into the per-CPU pending op so
             * the return hook can retire it only on success. */
            {
                PtrRegShadow *shadow = provenance_get_reg_shadow(env);
                shadow->pending.old_object_id = old_id;
                shadow->pending.old_generation = old_gen;
            }
            mode = 2;
        } else if (model == FREE) {
            provenance_set_pending(env, PROV_OP_FREE, model_caller_addr,
                                   0, env->regs[R_EDI]);
            ProvenanceObject *obj =
                provenance_lookup_live_by_base(env->regs[R_EDI]);
            if (obj != NULL) {
                PtrRegShadow *shadow = provenance_get_reg_shadow(env);
                shadow->pending.old_object_id = obj->object_id;
                shadow->pending.old_generation = obj->generation;
            }
            if (collecting) {
                clear_call_args_temps();
                clear_xmm_regs(env);
            }
            mode = 2;
        } else if (model == CALLOC) {
            /* Snapshot both ABI operands before model setup clears
             * caller-saved state.  One checked target-width product feeds
             * the legacy snapshot tracker and the pending OSPREY event. */
            target_ulong count = env->regs[R_EDI];
            target_ulong element_size = env->regs[R_ESI];
            target_ulong total = 0;
            bool overflowed = __builtin_mul_overflow(count, element_size,
                                                     &total);
            if (collecting) {
                trace_mem("[calloc] [size %lx] [pc %lx]\n]", count,
                          model_caller_addr);
                model_alloc(env, model_caller_addr, R_EDI,
                            overflowed ? 0 : total);
                clear_call_args_temps();
                clear_xmm_regs(env);
            } else {
                /* memcheck-only: preserve the same checked result for the
                 * legacy allocation tracker. */
                snapshot_trace_pending_allocs(overflowed ? 0 : total,
                                              model_caller_addr);
            }
            provenance_set_pending(env, PROV_OP_CALLOC, model_caller_addr,
                                   overflowed ? 0 : total, 0);
            {
                PtrRegShadow *shadow = provenance_get_reg_shadow(env);
                shadow->pending.calloc_count = count;
                shadow->pending.calloc_element_size = element_size;
                shadow->pending.overflowed = overflowed;
            }
            mode = 2;
        } else if (model == PRINTF) {
            // printf("[0x%lx] printf(%s, ...)\n", model_caller_addr, (char *)(uintptr_t)env->regs[R_EDI]);
            clear_call_args_temps();
            clear_xmm_regs(env);
            mode = 1;
        }  else if (model == FPRINTF) {
            // printf("[0x%lx] fprintf(%s, ...)\n", model_caller_addr, (char *)(uintptr_t)env->regs[R_ESI]);
            clear_call_args_temps();
            clear_xmm_regs(env);
            mode = 1;
        } else if (model == MEMCHR) {
            // printf("[0x%lx] memchr(%p, %c, %lu)\n", model_caller_addr, (char *)(uintptr_t)env->regs[R_EDI], (int)(uintptr_t)env->regs[R_ESI], (uintptr_t)env->regs[R_EDX]);
            mode = model_memchr(env, model_caller_addr);
            if (mode != 0) {
                clear_call_args_temps();
                clear_xmm_regs(env);
            }
        } else if (model == MEMCMP) {
            // printf("[0x%lx] memcmp(%p, %p, %lu)\n", model_caller_addr, (char *)(uintptr_t)env->regs[R_EDI], (char*)(uintptr_t)env->regs[R_ESI], (uintptr_t)env->regs[R_EDX]);
            mode = model_memcmp(env, model_caller_addr);
            if (mode != 0) {
                clear_call_args_temps();
                clear_xmm_regs(env);
            }
        } else if (model == MEMMOVE || model == MEMCPY) {
            // printf("[0x%lx] %s(%p, %p, %lu)\n", model_caller_addr, model == MEMMOVE ? "memmove" : "memcpy", (char *)(uintptr_t)env->regs[R_EDI], (char*)(uintptr_t)env->regs[R_ESI], (uintptr_t)env->regs[R_EDX]);
            /* Phase 3 ordering: the real libc call must be able to
             * complete before the model touches guest memory. Only then
             * are the shadow invalidation and access checks legitimate;
             * an unreachable copy keeps the real libc fault instead. */
            target_ulong len = (target_ulong)env->regs[R_EDX];
            target_ulong src = (target_ulong)env->regs[R_ESI];
            target_ulong dst = (target_ulong)env->regs[R_EDI];
            if (model_memory_copy_preflight(src, dst, len)) {
                model_memory_copy_commit(env, src, dst, len);
                /* memcheck: libc bodies are outside the symbolic window,
                 * so per-instruction checks can't see this range. Validate
                 * the full copy interval here (access pc = caller),
                 * carrying the dst/src register tags so tagged
                 * underruns/overruns are detected.  OSPREY (Stage 2.4):
                 * the combined copy event snapshots source shadow before
                 * destination invalidation and records exact F03. */
                model_memory_check(env, dst, len, model_caller_addr, R_EDI, 3, 4);
                model_memory_check(env, src, len, model_caller_addr, R_ESI, 3, 4);
                mode = 2;
                clear_call_args_temps();
                clear_xmm_regs(env);
            }
        } else if (model == MEMSET) {
            // printf("[0x%lx] memset(%p, %lx, %lu)\n", model_caller_addr, (char *)(uintptr_t)env->regs[R_EDI], (uintptr_t)env->regs[R_ESI], (uintptr_t)env->regs[R_EDX]);
            /* Phase 3 ordering: probe the full fill interval first. */
            target_ulong len = (target_ulong)env->regs[R_EDX];
            target_ulong dst = (target_ulong)env->regs[R_EDI];
            if (model_memory_fill_preflight(dst, len)) {
                Expr* value = !collecting || len == 0 ? NULL : s_temps[temp_idx(
                    tcg_find_temp_arch_reg(tcg_ctx, "rsi"))];
                model_memory_fill_commit(env, value, dst, len);
                /* memcheck-only: validate the full fill interval (see
                 * above). Fill value is neither an address nor a count. */
                model_memory_check(env, dst, len, model_caller_addr, R_EDI, 1, 4);
                mode = 2;
                clear_call_args_temps();
                clear_xmm_regs(env);
            }
        } else if (model == STRCPY) {
            // printf("[0x%lx] strcpy(%p, %p)\n", model_caller_addr, (char *)(uintptr_t)env->regs[R_EDI], (char*)(uintptr_t)env->regs[R_ESI]);
            /* Scan the source before changing metadata, then prove the full
             * destination interval writable.  A failed probe leaves mode 0
             * so the real libc call owns the target fault. */
            bool src_ok = false;
            size_t src_len =
                prov_str_scan((const char *)(uintptr_t)env->regs[R_ESI],
                              0, false, &src_ok);
            target_ulong len = (target_ulong)src_len + 1;
            target_ulong src = (target_ulong)env->regs[R_ESI];
            target_ulong dst = (target_ulong)env->regs[R_EDI];
            if (src_ok && model_memory_fill_preflight(dst, len)) {
                mode = model_strlen_scanned(env, model_caller_addr, 0, false,
                                             R_ESI, src_len);
                if (mode != 0) {
                    model_memory_copy_commit(env, src, dst, len);
                    /* The full successful destination write invalidates
                     * stale pointer shadow; the length model checks the
                     * source with its actual RSI provenance.  OSPREY
                     * (Stage 2.4) records the exact
                     * scanned-length-plus-NUL F03. Its count is not a GPR. */
                    model_memory_check(env, dst, len, model_caller_addr, R_EDI, 3, 0);
                    clear_call_args_temps();
                    clear_xmm_regs(env);
                }
            }
        } else if (model == STRNCPY) {
            // printf("[0x%lx] strncpy(%p, %p, %lu)\n", model_caller_addr, (char *)(uintptr_t)env->regs[R_EDI], (char*)(uintptr_t)env->regs[R_ESI], (uintptr_t)env->regs[R_EDX]);
            target_ulong n = (target_ulong)env->regs[R_EDX];
            bool src_ok = n == 0;
            size_t src_len = 0;
            if (n != 0) {
                src_len = prov_str_scan(
                    (const char *)(uintptr_t)env->regs[R_ESI], n, true,
                    &src_ok);
            }
            target_ulong src = (target_ulong)env->regs[R_ESI];
            target_ulong dst = (target_ulong)env->regs[R_EDI];
            if (src_ok && model_memory_fill_preflight(dst, n)) {
                mode = model_strlen_scanned(env, model_caller_addr, n, true,
                                             R_ESI, src_len);
                if (mode != 0 && n != 0) {
                    target_ulong copied = src_len < n ? src_len + 1 : n;
                    model_memory_strncpy_commit(env, src, dst, copied, n);
                    /* strncpy always writes exactly n bytes, including
                     * zero padding after an early source terminator.
                     * OSPREY (Stage 2.4): the copied prefix is one exact
                     * F03 (source_length+1 including NUL when padded);
                     * the zero-padding tail is an overwrite, not a copy,
                     * and invalidates the exact destination bytes. */
                    model_memory_check(env, dst, n, model_caller_addr, R_EDI, 3, 4);
                }
                if (mode != 0) {
                    clear_call_args_temps();
                    clear_xmm_regs(env);
                }
            }
        }  else if (model == FPUTC) {
            // printf("[0x%lx] fputc(%c, ...)\n", model_caller_addr, (char)(uintptr_t)env->regs[R_EDI]);
            mode = 2;
            clear_call_args_temps();
            clear_xmm_regs(env);
        } else if (model == ATOI) {
            mode = model_atoi_like(env, model_caller_addr, MODEL_ATOI);
            clear_call_args_temps();
            clear_xmm_regs(env);
        } else if (model == ATOL) {
            mode = model_atoi_like(env, model_caller_addr, MODEL_ATOL);
            clear_call_args_temps();
            clear_xmm_regs(env);
        } else if (model == ATOLL) {
            mode = model_atoi_like(env, model_caller_addr, MODEL_ATOLL);
            clear_call_args_temps();
            clear_xmm_regs(env);
        } else if (model == STRTOL) {
            mode = model_strtol_like(env, model_caller_addr, MODEL_STRTOL);
            clear_call_args_temps();
            clear_xmm_regs(env);
        } else if (model == STRTOLL) {
            mode = model_strtol_like(env, model_caller_addr, MODEL_STRTOLL);
            clear_call_args_temps();
            clear_xmm_regs(env);
        } else if (model == STRTOUL) {
            mode = model_strtol_like(env, model_caller_addr, MODEL_STRTOUL);
            clear_call_args_temps();
            clear_xmm_regs(env);
        } else if (model == STRTOULL) {
            mode = model_strtol_like(env, model_caller_addr, MODEL_STRTOULL);
            clear_call_args_temps();
            clear_xmm_regs(env);
        } 
        // printf("Return address is %lx [%lx]\n", model_caller_addr, rsp);
        bool observation_declined = mode == 0;
        if (observation_declined) {
            /* A failed/budgeted scan is not a shorter successful summary.
             * Preserve the real execution and explicitly retain its unknown
             * return/effects when it does complete. */
            const unsigned clobbered[] = {0, 1, 2, 6, 7, 8, 9, 10, 11};
            observation_analysis_unknown(model_scan_failed ?
                "libc-scan-incomplete" : "libc-preflight-incomplete",
                clobbered, G_N_ELEMENTS(clobbered), 0, 0, false, false, false);
            if (!observation_analysis_enabled) {
                /* Ordinary symbolic execution keeps its existing fallback. */
                observation_analysis_release_args(&model_args);
                model_caller_addr = top ? top->return_pc : 0;
                mode = top ? top->body_mode : 0;
                pending_model_return_expr = top ? top->return_expr : NULL;
                provenance_get_reg_shadow(env)->pending = top ? top->pending :
                    (ProvenancePending){0};
                return 0;
            }
            /* Keep the frame, not a fabricated successful summary: DSO
             * faults still need the actual entry operands. */
            model_write = (ModelWrite){0};
            model_read = (ModelRead){0};
        }
        if (!model_frames) {
            model_frames = g_array_new(FALSE, FALSE, sizeof(ModelFrame));
        }
        ModelFrame frame = {
            .return_pc = model_caller_addr, .entry_pc = pc, .entry_sp = rsp,
            .body_mode = mode, .return_expr = pending_model_return_expr,
            .pending = provenance_get_reg_shadow(env)->pending,
            .write = model_write, .read = model_read,
            .args = model_args,
            .kind = model, .stack_low = rsp,
            .observation_declined = observation_declined,
            .numeric_endptr = observation_analysis_enabled && model_is_strto(model) &&
                model_read.valid && model_read.mask != 4 ? env->regs[R_ESI] : 0,
            .ret_ptr_tag = entry_rdi_tag,
            .ret_ptr_limit = entry_rdx_limit,
        };
        if (observation_analysis_enabled && model_is_numeric(model) && frame.read.valid) {
            observation_analysis_save_result(&frame.numeric_result,
                observation_analysis_args(&frame.args), frame.read.mask,
                frame.read.a, frame.read.an, frame.read.b, frame.read.bn);
            frame.numeric_saved = true;
        }
        model_stdio_start(env, &frame);
        model_bind_frame(&frame);
        if (model_is_allocator(model)) {
            model_allocator_snapshot(env, &frame);
        }
        g_array_append_val(model_frames, frame);
        observation_analysis_active_args(&g_array_index(model_frames, ModelFrame,
                                                        model_frames->len - 1).args);
        if (model_is_byte_writer(model) && !observation_declined) ++model_byte_owners;
        observation_analysis_model_effects(model_byte_owners == 0);
        observation_analysis_model(true, model_observation_supported(model));
        return 1; /* repeated/nested calls must reenter dispatch */
    }
    if (returning) {
        ModelFrame frame = *top;
        model_register_resolved_plt(&frame);
        model_caller_addr = frame.return_pc;
        pending_model_return_expr = frame.return_expr;
        provenance_get_reg_shadow(env)->pending = frame.pending;
        if (model_is_byte_writer(frame.kind) && !frame.observation_declined) --model_byte_owners;
        /* An outer complete byte summary consumes entry shadow.  Inner
         * summaries must not first mutate that source (notably memmove's
         * overlapping prefix); semantic/provenance consumers still run. */
        observation_analysis_model_effects(model_byte_owners == 0);
        model_bind_frame(&frame);
        model_write_complete(env, &frame);
        g_array_set_size(model_frames, model_frames->len - 1);
        observation_analysis_model(model_frames->len != 0,
                                   model_observation_supported(frame.kind));
        // printf("Switch mode back\n");
        if (collecting) {
            Expr* ret_expr = take_pending_model_return_expr();
            if (ret_expr != NULL) {
                s_temps[temp_idx(tcg_find_temp_arch_reg(tcg_ctx, "rax"))] =
                    ret_expr;
            }
        }
        model_caller_addr = 0;
        mode = 0;
        /* Modeled call boundary: the callee body executed as a model is not
         * fully instrumented, so no transfer/kill was emitted for the real
         * callee instructions.  Invalidate caller-saved registers (RAX,
         * RCX, RDX, RSI, RDI, R8-R11) before installing the modeled
         * return; the pending-alloc return tag (below) re-tags RAX. */
        sem_clobber_caller_saved(env);
        if (binradar_memcheck_enabled && frame.ret_ptr_tag.valid) {
            target_ulong ret_val = env->regs[R_EAX];
            if (frame.kind == MEMSET || frame.kind == MEMCPY ||
                frame.kind == MEMMOVE || frame.kind == STRCPY ||
                frame.kind == STRNCPY) {
                if (ret_val == frame.ret_ptr_tag.concrete_value) {
                    provenance_set_reg_tag(env, R_EAX, frame.ret_ptr_tag);
                    provenance_get_reg_shadow(env)->last_writer_pc[R_EAX] = pc;
                }
            } else if (frame.kind == MEMCHR) {
                target_ulong base_val = frame.ret_ptr_tag.concrete_value;
                if (ret_val != 0 && ret_val >= base_val &&
                    ret_val - base_val < frame.ret_ptr_limit) {
                    target_ulong diff = ret_val - base_val;
                    int64_t new_off;
                    if (diff <= (target_ulong)INT64_MAX &&
                        !__builtin_add_overflow(frame.ret_ptr_tag.concrete_offset,
                                                (int64_t)diff, &new_off)) {
                        PtrTag tag = frame.ret_ptr_tag;
                        tag.concrete_offset = new_off;
                        tag.concrete_value = ret_val;
                        tag.producer_pc = pc;
                        provenance_set_reg_tag(env, R_EAX, tag);
                        provenance_get_reg_shadow(env)->last_writer_pc[R_EAX] = pc;
                    }
                }
            }
        }
        model_stdio_complete(env, &frame);
        if (frame.kind == FTELL || frame.kind == FSEEK) {
            /* A tell may read cached FILE state, and a seek may change it
             * without new payload bytes. Never label these as kernel reads
             * or pretend that the return is a pre-patch scalar constant. */
            bool failed = frame.kind == FTELL ? (int64_t)env->regs[R_EAX] < 0 :
                                              (int)env->regs[R_EAX] != 0;
            if (failed) {
                const unsigned result[] = {0};
                observation_analysis_unknown("stdio-position-error-return", result, 1,
                                             0, 0, false, false, false);
            } else {
                observation_analysis_io_result();
            }
        }
        if (frame.numeric_saved) {
            const unsigned *saved = observation_analysis_args(&frame.numeric_result);
            if (frame.numeric_endptr &&
                prov_range_writable(frame.numeric_endptr, sizeof(target_ulong))) {
                unsigned endptr_args[3] = {saved[0],
                    observation_analysis_args(&frame.args)[1], 0};
                observation_analysis_result_store(endptr_args, 3, 0, 0, 0, 0,
                    frame.numeric_endptr, sizeof(target_ulong));
            }
            observation_analysis_result(saved, 1, 0, 0, 0, 0);
        } else if (!frame.observation_declined && (frame.kind == MEMCPY || frame.kind == MEMMOVE ||
            frame.kind == MEMSET || frame.kind == STRCPY || frame.kind == STRNCPY)) {
            observation_analysis_result(observation_analysis_args(&frame.args), 1, 0, 0, 0, 0);
        } else if (frame.read.valid) {
            observation_analysis_result(observation_analysis_args(&frame.args), frame.read.mask,
                frame.read.a, frame.read.an, frame.read.b, frame.read.bn);
        }
        PendingAlloc alloc = frame.pending.valid && frame.kind != FREE ?
            snapshot_trace_get_pending_allocs(pc) : (PendingAlloc){0};
        target_ulong base = env->regs[R_EAX];
        ProvenancePending pend = provenance_get_pending(env, pc);

        if (pend.valid) {
            if (pend.kind == PROV_OP_FREE) {
                if (pend.arg_ptr != 0) {
                    snapshot_trace_free(pend.arg_ptr, pend.call_pc);
                    if (osprey_collect_enabled && pend.old_object_id != 0) {
                        osprey_on_free_identity(env, pend.old_object_id,
                                                pend.old_generation, pend.call_pc);
                    }
                    provenance_retire_object(pend.arg_ptr);
                    if (collecting) symbolic_trace_free(pend.arg_ptr);
                }
                provenance_clear_pending(env);
            } else if (pend.kind == PROV_OP_REALLOC) {
                if (pend.arg_size == 0) {
                    /* realloc(p, 0): glibc frees p and returns NULL.
                     * Retire the old object; create a zero-size object
                     * only if the guest libc returned a non-NULL pointer. */
                    if (pend.arg_ptr != 0) {
                        snapshot_trace_free(pend.arg_ptr, pend.call_pc);
                        if (osprey_collect_enabled && pend.old_object_id != 0) {
                            osprey_on_free_identity(
                                env, pend.old_object_id,
                                pend.old_generation, pend.call_pc);
                        }
                        provenance_retire_object(pend.arg_ptr);
                        if (collecting) {
                            symbolic_trace_free(pend.arg_ptr);
                        }
                    }
                    if (base != 0) {
                        PtrTag tag = provenance_create_object(
                            base, 0, pend.call_pc,
                            PROV_PRODUCER_REALLOC_RETURN);
                        provenance_set_reg_tag(env, R_EAX, tag);
                        snapshot_trace_alloc(base, 0, pend.call_pc);
                        OspreyAllocatorObservation obs = {
                            .kind = OSPREY_ALLOCATOR_REALLOC,
                            .site_pc = pend.call_pc,
                            .requested_size = 0,
                            .element_count = 0,
                            .element_size = 0,
                            .overflowed = false,
                        };
                        if (osprey_collect_enabled) {
                            osprey_on_alloc_success(env, &obs, base,
                                                    tag.object_id,
                                                    tag.generation);
                        }
                        if (collecting) {
                            SymbolicPendingAlloc sym_alloc =
                                symbolic_trace_get_pending_alloc(pc);
                            if (sym_alloc.size_expr != NULL) {
                                symbolic_trace_alloc(base, sym_alloc.size_expr,
                                                     sym_alloc.size,
                                                     sym_alloc.pc);
                            }
                        }
                    } else {
                        provenance_invalidate_reg(env, R_EAX, pc);
                    }
                    provenance_clear_pending(env);
                } else if (base != 0) {
                    /* Successful realloc: retire the old object (it must
                     * stay LIVE until now) and create the new object, even
                     * when the numeric address is unchanged. */
                    if (pend.arg_ptr != 0) {
                        snapshot_trace_free(pend.arg_ptr, pend.call_pc);
                        if (osprey_collect_enabled && pend.old_object_id != 0) {
                            osprey_on_free_identity(
                                env, pend.old_object_id,
                                pend.old_generation, pend.call_pc);
                        }
                        provenance_retire_object(pend.arg_ptr);
                        if (collecting) {
                            symbolic_trace_free(pend.arg_ptr);
                        }
                    }
                    PtrTag tag = provenance_create_object(
                        base, pend.arg_size, pend.call_pc,
                        PROV_PRODUCER_REALLOC_RETURN);
                    provenance_set_reg_tag(env, R_EAX, tag);
                    snapshot_trace_alloc(base, pend.arg_size, pend.call_pc);
                    OspreyAllocatorObservation obs = {
                        .kind = OSPREY_ALLOCATOR_REALLOC,
                        .site_pc = pend.call_pc,
                        .requested_size = pend.arg_size,
                        .element_count = 0,
                        .element_size = 0,
                        .overflowed = false,
                    };
                    if (osprey_collect_enabled) {
                        osprey_on_alloc_success(env, &obs, base,
                                                tag.object_id,
                                                tag.generation);
                    }
                    if (collecting) {
                        SymbolicPendingAlloc sym_alloc =
                            symbolic_trace_get_pending_alloc(pc);
                        if (sym_alloc.size_expr != NULL) {
                            symbolic_trace_alloc(base, sym_alloc.size_expr,
                                                 sym_alloc.size, sym_alloc.pc);
                        }
                    }
                    provenance_clear_pending(env);
                } else {
                    /* Failed realloc: the old object stays LIVE and the
                     * old pointer remains usable.  RAX is NULL → UNKNOWN. */
                    if (collecting) {
                        symbolic_trace_get_pending_alloc(pc);
                    }
                    provenance_invalidate_reg(env, R_EAX, pc);
                    provenance_clear_pending(env);
                    OspreyAllocatorObservation obs = {
                        .kind = OSPREY_ALLOCATOR_REALLOC,
                        .site_pc = pend.call_pc,
                        .requested_size = pend.arg_size,
                        .element_count = 0,
                        .element_size = 0,
                        .overflowed = false,
                    };
                    if (osprey_collect_enabled) {
                        osprey_on_alloc_failure(&obs);
                    }
                }
            } else if (pend.overflowed || base == 0) {
                /* Failed malloc/calloc, or calloc overflow: no object
                 * (a NULL return creates nothing, and a wrapped size must
                 * never produce a wrapped-size object). */
                if (collecting) {
                    symbolic_trace_get_pending_alloc(pc);
                }
                provenance_invalidate_reg(env, R_EAX, pc);
                provenance_clear_pending(env);
                {
                    OspreyAllocatorObservation obs = {
                        .kind = (pend.kind == PROV_OP_CALLOC)
                            ? OSPREY_ALLOCATOR_CALLOC
                            : OSPREY_ALLOCATOR_MALLOC,
                        .site_pc = pend.call_pc,
                        .requested_size = pend.overflowed ? 0 : pend.arg_size,
                        .element_count = (pend.kind == PROV_OP_CALLOC)
                            ? pend.calloc_count : 0,
                        .element_size = (pend.kind == PROV_OP_CALLOC)
                            ? pend.calloc_element_size : 0,
                        .overflowed = pend.overflowed,
                    };
                    if (osprey_collect_enabled) {
                        osprey_on_alloc_failure(&obs);
                    }
                }
            } else {
                /* Successful malloc/calloc (size may be 0). */
                PtrProducerKind kind = (pend.kind == PROV_OP_CALLOC)
                    ? PROV_PRODUCER_CALLOC_RETURN
                    : PROV_PRODUCER_MALLOC_RETURN;
                PtrTag tag = provenance_create_object(
                    base, pend.arg_size, pend.call_pc, kind);
                provenance_set_reg_tag(env, R_EAX, tag);
                snapshot_trace_alloc(base, pend.arg_size, pend.call_pc);
                {
                    bool is_calloc = pend.kind == PROV_OP_CALLOC;
                    OspreyAllocatorObservation obs = {
                        .kind = is_calloc ? OSPREY_ALLOCATOR_CALLOC
                                          : OSPREY_ALLOCATOR_MALLOC,
                        .site_pc = pend.call_pc,
                        .requested_size = pend.arg_size,
                        .element_count = is_calloc ? pend.calloc_count : 0,
                        .element_size = is_calloc
                            ? pend.calloc_element_size : 0,
                        .overflowed = false,
                    };
                    if (osprey_collect_enabled) {
                        osprey_on_alloc_success(env, &obs, base,
                                                tag.object_id,
                                                tag.generation);
                    }
                }
                if (collecting) {
                    SymbolicPendingAlloc sym_alloc =
                        symbolic_trace_get_pending_alloc(pc);
                    if (sym_alloc.size_expr != NULL) {
                        symbolic_trace_alloc(base, sym_alloc.size_expr,
                                             sym_alloc.size, sym_alloc.pc);
                    }
                }
                provenance_clear_pending(env);
            }
        } else if (alloc.valid && base != 0) {
            /* No provenance pending (legacy path): record the region only. */
            snapshot_trace_alloc(base, alloc.size, alloc.pc);
            if (collecting) {
                SymbolicPendingAlloc sym_alloc =
                    symbolic_trace_get_pending_alloc(pc);
                if (sym_alloc.size_expr != NULL) {
                    symbolic_trace_alloc(base, sym_alloc.size_expr,
                                         sym_alloc.size, sym_alloc.pc);
                }
            }
        }
        if (model_is_allocator(frame.kind)) {
            model_allocator_complete(env, &frame, base);
        }
        if (frame.numeric_saved) observation_analysis_release_args(&frame.numeric_result);
        observation_analysis_release_args(&frame.args);
        top = model_frames->len ?
            &g_array_index(model_frames, ModelFrame, model_frames->len - 1) : NULL;
        observation_analysis_active_args(top ? &top->args : NULL);
        model_caller_addr = top ? top->return_pc : 0;
        pending_model_return_expr = top ? top->return_expr : NULL;
        provenance_get_reg_shadow(env)->pending = top ? top->pending :
            (ProvenancePending){0};
        mode = top ? top->body_mode : 0;
        if (top) {
            model_bind_frame(top);
        } else {
            const unsigned no_args[3] = {0};
            observation_analysis_bind_args(no_args, PROV_OP_NONE, 0);
        }
        return 1;
    }
    /* A callback into main text must not inherit the library model's
     * instrumentation suppression.  Restore it on reentry to the body. */
    int desired_mode = top ? top->body_mode : 0;
    if (pc >= symbolic_start_code && pc < symbolic_end_code &&
        (!top || rsp < top->entry_sp)) desired_mode = 0;
    if (mode != desired_mode) {
        mode = desired_mode;
        return 1;
    }
    return 0;
}
