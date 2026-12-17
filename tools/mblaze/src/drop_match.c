#include "drop_match.h"

#include <limits.h>
#include <stdlib.h>
#include <string.h>

/* =========================================================================
 * Internal Utilities & Arena Allocator (Pure ISO C99)
 * ========================================================================= */

typedef union MbDmAlign {
    uint64_t u64;
    double dbl;
    void *ptr;
} MbDmAlign;

#define MB_DM_ALIGN_SIZE (sizeof(MbDmAlign))
#define MB_DM_ARENA_CHUNK_MIN ((size_t)16384u)
#define MB_DM_MAX_DEPTH ((uint32_t)256u)
#define MB_DM_MAX_NODES ((uint32_t)16384u)

typedef struct MbDmArenaChunk {
    struct MbDmArenaChunk *next;
    size_t used;
    size_t cap;
    MbDmAlign data[];
} MbDmArenaChunk;

typedef struct MbDmArena {
    MbDmArenaChunk *head;
    bool oom;
} MbDmArena;

static void arena_init(MbDmArena *a) {
    a->head = NULL;
    a->oom = false;
}

static void arena_free(MbDmArena *a) {
    MbDmArenaChunk *c = a->head;
    while (c != NULL) {
        MbDmArenaChunk *next = c->next;
        free(c);
        c = next;
    }
    a->head = NULL;
}

static size_t align_up(size_t n) {
    size_t rem = n % MB_DM_ALIGN_SIZE;
    if (rem == 0u) {
        return n;
    }
    return n + (MB_DM_ALIGN_SIZE - rem);
}

static void *arena_alloc(MbDmArena *a, size_t size) {
    size_t aligned;
    MbDmArenaChunk *c;
    unsigned char *base;
    void *res;

    if (size == 0u) {
        size = 1u;
    }
    if (size > SIZE_MAX - (MB_DM_ALIGN_SIZE - 1u) - sizeof(MbDmArenaChunk)) {
        a->oom = true;
        return NULL;
    }
    aligned = align_up(size);
    c = a->head;
    if (c == NULL || aligned > c->cap - c->used) {
        size_t chunk_cap = MB_DM_ARENA_CHUNK_MIN;
        if (aligned > chunk_cap) {
            chunk_cap = aligned;
        }
        c = (MbDmArenaChunk *)malloc(sizeof(MbDmArenaChunk) + chunk_cap);
        if (c == NULL) {
            a->oom = true;
            return NULL;
        }
        c->next = a->head;
        c->used = 0u;
        c->cap = chunk_cap;
        a->head = c;
    }
    base = (unsigned char *)&c->data[0];
    res = (void *)(base + c->used);
    c->used += aligned;
    memset(res, 0, size);
    return res;
}

static void *arena_array(MbDmArena *a, size_t count, size_t width) {
    if (count > SIZE_MAX / width) {
        a->oom = true;
        return NULL;
    }
    return arena_alloc(a, count * width);
}

/* Return zero on overflow so callers never pass a wrapped size to realloc. */
static size_t grow_capacity(size_t cap, size_t initial, size_t width) {
    if (cap == 0u) {
        return initial;
    }
    return cap > SIZE_MAX / width / 2u ? 0u : cap * 2u;
}

static char *arena_strndup(MbDmArena *a, const char *s, size_t n) {
    char *copy;
    if (s == NULL) {
        return NULL;
    }
    if (n == SIZE_MAX) {
        a->oom = true;
        return NULL;
    }
    copy = (char *)arena_alloc(a, n + 1u);
    if (copy == NULL) {
        return NULL;
    }
    if (n > 0u) {
        memcpy(copy, s, n);
    }
    copy[n] = '\0';
    return copy;
}

static char *arena_strdup(MbDmArena *a, const char *s) {
    if (s == NULL) {
        return NULL;
    }
    return arena_strndup(a, s, strlen(s));
}

static char *heap_strdup(const char *s) {
    size_t n;
    char *p;
    if (s == NULL) {
        return NULL;
    }
    n = strlen(s);
    p = (char *)malloc(n + 1u);
    if (p == NULL) {
        return NULL;
    }
    memcpy(p, s, n + 1u);
    return p;
}

static bool cstr_eq(const char *a, const char *b) {
    if (a == b) {
        return true;
    }
    if (a == NULL || b == NULL) {
        return false;
    }
    return strcmp(a, b) == 0;
}

static uint64_t fnv1a_bytes(uint64_t h, const void *data, size_t len) {
    const unsigned char *p = (const unsigned char *)data;
    size_t i;
    for (i = 0u; i < len; i += 1u) {
        h ^= (uint64_t)p[i];
        h *= UINT64_C(1099511628211);
    }
    return h;
}

static uint64_t fnv1a_cstr(uint64_t h, const char *s) {
    if (s == NULL) {
        unsigned char zero = 0u;
        return fnv1a_bytes(h, &zero, 1u);
    }
    return fnv1a_bytes(h, s, strlen(s) + 1u);
}

static uint64_t fnv1a_u64(uint64_t h, uint64_t v) {
    return fnv1a_bytes(h, &v, sizeof(v));
}

/* =========================================================================
 * Growable String Buffer (MbDmBuf)
 * ========================================================================= */

void mb_dm_buf_init(MbDmBuf *buf) {
    buf->data = NULL;
    buf->len = 0u;
    buf->cap = 0u;
    buf->oom = false;
}

void mb_dm_buf_free(MbDmBuf *buf) {
    free(buf->data);
    buf->data = NULL;
    buf->len = 0u;
    buf->cap = 0u;
    buf->oom = false;
}

void mb_dm_buf_clear(MbDmBuf *buf) {
    buf->len = 0u;
    if (buf->data != NULL) {
        buf->data[0] = '\0';
    }
}

void mb_dm_buf_putn(MbDmBuf *buf, const char *s, size_t n) {
    size_t needed;
    size_t new_cap;
    char *new_data;
    if (buf == NULL || buf->oom || s == NULL || n == 0u) {
        return;
    }
    if (n >= SIZE_MAX - buf->len) {
        buf->oom = true;
        return;
    }
    needed = buf->len + n + 1u;
    if (needed <= buf->cap) {
        memmove(buf->data + buf->len, s, n);
        buf->len += n;
        buf->data[buf->len] = '\0';
        return;
    }
    new_cap = (buf->cap == 0u) ? 256u : buf->cap;
    while (new_cap < needed) {
        if (new_cap > SIZE_MAX / 2u) {
            new_cap = needed;
            break;
        }
        new_cap *= 2u;
    }
    /* The appended slice may point into the old buffer. */
    new_data = (char *)malloc(new_cap);
    if (new_data == NULL) {
        buf->oom = true;
        return;
    }
    if (buf->len != 0u) {
        memcpy(new_data, buf->data, buf->len);
    }
    memcpy(new_data + buf->len, s, n);
    free(buf->data);
    buf->data = new_data;
    buf->cap = new_cap;
    buf->len += n;
    buf->data[buf->len] = '\0';
}

void mb_dm_buf_putc(MbDmBuf *buf, char c) {
    mb_dm_buf_putn(buf, &c, 1u);
}

void mb_dm_buf_puts(MbDmBuf *buf, const char *s) {
    if (s == NULL) {
        return;
    }
    mb_dm_buf_putn(buf, s, strlen(s));
}

void mb_dm_buf_put_u64(MbDmBuf *buf, uint64_t v) {
    char tmp[32];
    size_t n = 0u;
    if (v == 0u) {
        mb_dm_buf_putc(buf, '0');
        return;
    }
    while (v > 0u) {
        tmp[n] = (char)('0' + (int)(v % 10u));
        n += 1u;
        v /= 10u;
    }
    while (n > 0u) {
        n -= 1u;
        mb_dm_buf_putc(buf, tmp[n]);
    }
}

void mb_dm_buf_put_i64(MbDmBuf *buf, int64_t v) {
    uint64_t mag;
    if (v < 0) {
        mb_dm_buf_putc(buf, '-');
        /* Avoid UB on INT64_MIN by converting to uint64_t before negating */
        mag = (uint64_t)0u - (uint64_t)v;
        mb_dm_buf_put_u64(buf, mag);
    } else {
        mb_dm_buf_put_u64(buf, (uint64_t)v);
    }
}

void mb_dm_buf_put_indent(MbDmBuf *buf, uint32_t level) {
    uint32_t i;
    for (i = 0u; i < level; i += 1u) {
        mb_dm_buf_putn(buf, "    ", 4u);
    }
}

const char *mb_dm_buf_cstr(const MbDmBuf *buf) {
    if (buf->data == NULL) {
        return "";
    }
    return buf->data;
}

static void buf_put_c_escaped_str(MbDmBuf *buf, const char *s, size_t len) {
    size_t i;
    mb_dm_buf_putc(buf, '"');
    for (i = 0u; i < len; i += 1u) {
        unsigned char c = (unsigned char)s[i];
        switch (c) {
            case (unsigned char)'\\': mb_dm_buf_puts(buf, "\\\\"); break;
            case (unsigned char)'"':  mb_dm_buf_puts(buf, "\\\""); break;
            case (unsigned char)'\n': mb_dm_buf_puts(buf, "\\n"); break;
            case (unsigned char)'\r': mb_dm_buf_puts(buf, "\\r"); break;
            case (unsigned char)'\t': mb_dm_buf_puts(buf, "\\t"); break;
            default:
                if (c < 0x20u || c >= 0x7fu) {
                    char oct[5];
                    oct[0] = '\\';
                    oct[1] = (char)('0' + (int)((c >> 6) & 7u));
                    oct[2] = (char)('0' + (int)((c >> 3) & 7u));
                    oct[3] = (char)('0' + (int)(c & 7u));
                    oct[4] = '\0';
                    mb_dm_buf_putn(buf, oct, 4u);
                } else {
                    mb_dm_buf_putc(buf, (char)c);
                }
                break;
        }
    }
    mb_dm_buf_putc(buf, '"');
}

static void buf_put_c_i64_lit(MbDmBuf *buf, int64_t v) {
    if (v == INT64_MIN) {
        mb_dm_buf_puts(buf, "(-9223372036854775807LL - 1LL)");
    } else {
        mb_dm_buf_put_i64(buf, v);
        mb_dm_buf_puts(buf, "LL");
    }
}

static void buf_put_c_u64_lit(MbDmBuf *buf, uint64_t v) {
    mb_dm_buf_put_u64(buf, v);
    mb_dm_buf_puts(buf, "ULL");
}

static void buf_put_c_char_lit(MbDmBuf *buf, uint32_t ch) {
    mb_dm_buf_puts(buf, "(uint32_t)");
    if (ch >= 0x20u && ch < 0x7fu && ch != '\'' && ch != '\\') {
        mb_dm_buf_putc(buf, '\'');
        mb_dm_buf_putc(buf, (char)ch);
        mb_dm_buf_putc(buf, '\'');
    } else {
        mb_dm_buf_put_u64(buf, (uint64_t)ch);
        mb_dm_buf_putc(buf, 'u');
    }
}

/* =========================================================================
 * PART 1: Pattern-Match Decision-Tree Compiler Implementation
 * ========================================================================= */

typedef struct DmEnumEntry {
    const MbDmEnumDesc *desc;
} DmEnumEntry;

typedef struct DmCol {
    const char *expr;
    MbDmScrutKind kind;
    const MbDmEnumDesc *enum_desc;
    uint32_t total_variants;

    /* Finite integer/char bounds tracking */
    bool has_bounds;
    bool is_unsigned;
    int64_t min_i;
    int64_t max_i;
    uint64_t min_u;
    uint64_t max_u;

    /* Slice length bounds tracking */
    size_t slice_min_len;
    bool slice_has_max;
    size_t slice_max_len;
    size_t *excluded_lens;
    size_t excluded_len_count;
} DmCol;

typedef struct DmRow {
    uint32_t arm_idx;
    const char *guard_expr;
    const MbDmPat **cells;
    MbDmBinding *bindings;
    size_t binding_count;
} DmRow;

typedef struct DmMatrix {
    DmCol *cols;
    size_t col_count;
    DmRow *rows;
    size_t row_count;
    bool after_guard_fail;
    uint32_t last_guard_arm;
} DmMatrix;

typedef struct DmMemoEntry {
    uint64_t hash;
    DmMatrix key;
    MbDecisionNode *node;
    struct DmMemoEntry *next;
} DmMemoEntry;

#define MB_DM_MEMO_BUCKETS 512u

struct MbMatchCompiler {
    MbDmArena arena;

    /* Registered enum descriptors */
    DmEnumEntry *enums;
    size_t enum_count;
    size_t enum_cap;

    /* Diagnostics accumulated during compile */
    MbDmDiag *diags;
    size_t diag_count;
    size_t diag_cap;

    /* Per-compile counters & memo table */
    uint32_t next_node_id;
    uint32_t shared_nodes;
    bool is_exhaustive;
    bool has_error;
    bool *arm_reached;
    size_t arm_reached_count;
    DmMemoEntry *memo[MB_DM_MEMO_BUCKETS];

    /* Singleton wildcard pattern */
    MbDmPat *wildcard_singleton;
};

MbMatchCompiler *mb_match_compiler_new(void) {
    MbMatchCompiler *mc = (MbMatchCompiler *)calloc(1u, sizeof(MbMatchCompiler));
    if (mc == NULL) {
        return NULL;
    }
    arena_init(&mc->arena);
    mc->wildcard_singleton = (MbDmPat *)arena_alloc(&mc->arena, sizeof(MbDmPat));
    if (mc->wildcard_singleton == NULL) {
        mb_match_compiler_free(mc);
        return NULL;
    }
    mc->wildcard_singleton->kind = MB_DM_PAT_WILDCARD;
    return mc;
}

void mb_match_compiler_free(MbMatchCompiler *mc) {
    if (mc == NULL) {
        return;
    }
    free(mc->enums);
    free(mc->diags);
    free(mc->arm_reached);
    arena_free(&mc->arena);
    free(mc);
}

void mb_match_register_enum(MbMatchCompiler *mc, const MbDmEnumDesc *desc) {
    size_t new_cap;
    DmEnumEntry *arr;
    if (mc == NULL || desc == NULL) {
        return;
    }
    if (mc->enum_count >= mc->enum_cap) {
        new_cap = grow_capacity(mc->enum_cap, 8u, sizeof(*arr));
        arr = new_cap == 0u ? NULL : (DmEnumEntry *)realloc(mc->enums, new_cap * sizeof(DmEnumEntry));
        if (arr == NULL) {
            mc->arena.oom = true;
            return;
        }
        mc->enums = arr;
        mc->enum_cap = new_cap;
    }
    mc->enums[mc->enum_count].desc = desc;
    mc->enum_count += 1u;
}

static const MbDmEnumDesc *lookup_enum_desc(const MbMatchCompiler *mc, const char *enum_name) {
    size_t i;
    if (enum_name == NULL) {
        return NULL;
    }
    for (i = 0u; i < mc->enum_count; i += 1u) {
        if (mc->enums[i].desc != NULL && cstr_eq(mc->enums[i].desc->enum_name, enum_name)) {
            return mc->enums[i].desc;
        }
    }
    return NULL;
}

static void add_diag(MbMatchCompiler *mc, MbDmDiagKind kind, uint32_t arm_idx, const char *msg) {
    size_t new_cap;
    MbDmDiag *arr;
    if (mc->diag_count >= mc->diag_cap) {
        new_cap = grow_capacity(mc->diag_cap, 16u, sizeof(*arr));
        arr = new_cap == 0u ? NULL : (MbDmDiag *)realloc(mc->diags, new_cap * sizeof(MbDmDiag));
        if (arr == NULL) {
            mc->arena.oom = true;
            return;
        }
        mc->diags = arr;
        mc->diag_cap = new_cap;
    }
    mc->diags[mc->diag_count].kind = kind;
    mc->diags[mc->diag_count].arm_idx = arm_idx;
    mc->diags[mc->diag_count].message = arena_strdup(&mc->arena, msg);
    mc->diag_count += 1u;
}

/* --- Pattern Constructors --- */

static MbDmPat *alloc_pat(MbMatchCompiler *mc, MbDmPatKind kind) {
    if (mc == NULL || mc->arena.oom) {
        return NULL;
    }
    MbDmPat *p = (MbDmPat *)arena_alloc(&mc->arena, sizeof(MbDmPat));
    if (p != NULL) {
        p->kind = kind;
    }
    return p;
}

MbDmPat *mb_pat_wildcard(MbMatchCompiler *mc) {
    return mc != NULL ? mc->wildcard_singleton : NULL;
}

MbDmPat *mb_pat_bind(MbMatchCompiler *mc, const char *name, const char *c_type,
                     MbDmBindMode mode, const MbDmPat *subpat) {
    MbDmPat *p = alloc_pat(mc, MB_DM_PAT_BIND);
    if (p == NULL) {
        return NULL;
    }
    p->bind_name = arena_strdup(&mc->arena, name);
    p->bind_c_type = arena_strdup(&mc->arena, c_type);
    p->bind_mode = mode;
    p->subpat = subpat;
    return mc->arena.oom ? NULL : p;
}

MbDmPat *mb_pat_int(MbMatchCompiler *mc, int64_t val) {
    MbDmPat *p = alloc_pat(mc, MB_DM_PAT_INT);
    if (p == NULL) {
        return NULL;
    }
    p->int_val = val;
    p->is_unsigned = false;
    return p;
}

MbDmPat *mb_pat_uint(MbMatchCompiler *mc, uint64_t val) {
    MbDmPat *p = alloc_pat(mc, MB_DM_PAT_INT);
    if (p == NULL) {
        return NULL;
    }
    p->uint_val = val;
    p->is_unsigned = true;
    return p;
}

MbDmPat *mb_pat_bool(MbMatchCompiler *mc, bool val) {
    MbDmPat *p = alloc_pat(mc, MB_DM_PAT_BOOL);
    if (p == NULL) {
        return NULL;
    }
    p->bool_val = val;
    return p;
}

MbDmPat *mb_pat_char(MbMatchCompiler *mc, uint32_t ch) {
    MbDmPat *p = alloc_pat(mc, MB_DM_PAT_CHAR);
    if (p == NULL) {
        return NULL;
    }
    p->char_val = ch;
    return p;
}

MbDmPat *mb_pat_str(MbMatchCompiler *mc, const char *s, size_t len) {
    MbDmPat *p = alloc_pat(mc, MB_DM_PAT_STR);
    if (p == NULL) {
        return NULL;
    }
    if (s == NULL && len != 0u) { return NULL; }
    p->str_val = arena_strndup(&mc->arena, s != NULL ? s : "", len);
    p->str_len = len;
    return mc->arena.oom ? NULL : p;
}

MbDmPat *mb_pat_range_i64(MbMatchCompiler *mc, int64_t lo, int64_t hi, bool inclusive) {
    MbDmPat *p = alloc_pat(mc, MB_DM_PAT_RANGE);
    if (p == NULL) {
        return NULL;
    }
    p->range_lo_i = lo;
    p->range_hi_i = hi;
    p->range_inclusive = inclusive;
    p->range_is_char = false;
    p->range_is_unsigned = false;
    return p;
}

MbDmPat *mb_pat_range_u64(MbMatchCompiler *mc, uint64_t lo, uint64_t hi, bool inclusive) {
    MbDmPat *p = alloc_pat(mc, MB_DM_PAT_RANGE);
    if (p == NULL) {
        return NULL;
    }
    p->range_lo_u = lo;
    p->range_hi_u = hi;
    p->range_inclusive = inclusive;
    p->range_is_char = false;
    p->range_is_unsigned = true;
    return p;
}

MbDmPat *mb_pat_range_char(MbMatchCompiler *mc, uint32_t lo, uint32_t hi, bool inclusive) {
    MbDmPat *p = alloc_pat(mc, MB_DM_PAT_RANGE);
    if (p == NULL) {
        return NULL;
    }
    p->range_lo_u = (uint64_t)lo;
    p->range_hi_u = (uint64_t)hi;
    p->range_inclusive = inclusive;
    p->range_is_char = true;
    p->range_is_unsigned = true;
    return p;
}

static const MbDmPat *const *copy_pat_array(MbMatchCompiler *mc,
                                            const MbDmPat *const *src,
                                            size_t count) {
    const MbDmPat **dst;
    if (count == 0u || src == NULL) {
        return NULL;
    }
    dst = (const MbDmPat **)arena_array(&mc->arena, count, sizeof(const MbDmPat *));
    if (dst == NULL) {
        return NULL;
    }
    memcpy(dst, src, count * sizeof(const MbDmPat *));
    return (const MbDmPat *const *)dst;
}

static const MbDmFieldPat *copy_field_array(MbMatchCompiler *mc,
                                            const MbDmFieldPat *src,
                                            size_t count) {
    MbDmFieldPat *dst;
    size_t i;
    if (count == 0u || src == NULL) {
        return NULL;
    }
    dst = (MbDmFieldPat *)arena_array(&mc->arena, count, sizeof(MbDmFieldPat));
    if (dst == NULL) {
        return NULL;
    }
    for (i = 0u; i < count; i += 1u) {
        dst[i].field_name = arena_strdup(&mc->arena, src[i].field_name);
        dst[i].pat = src[i].pat;
    }
    return dst;
}

MbDmPat *mb_pat_variant_unit(MbMatchCompiler *mc, const char *enum_name,
                             const char *variant_name, uint32_t tag_val,
                             uint32_t total_variants, const char *tag_c_expr) {
    MbDmPat *p = alloc_pat(mc, MB_DM_PAT_VARIANT);
    if (p == NULL) {
        return NULL;
    }
    p->enum_name = arena_strdup(&mc->arena, enum_name);
    p->variant_name = arena_strdup(&mc->arena, variant_name);
    p->tag_val = tag_val;
    p->total_variants = total_variants;
    p->tag_c_expr = arena_strdup(&mc->arena, tag_c_expr);
    p->variant_kind = MB_DM_VAR_UNIT;
    return mc->arena.oom ? NULL : p;
}

MbDmPat *mb_pat_variant_tuple(MbMatchCompiler *mc, const char *enum_name,
                              const char *variant_name, uint32_t tag_val,
                              uint32_t total_variants, const char *tag_c_expr,
                              const MbDmPat *const *subs, size_t sub_count) {
    MbDmPat *p = alloc_pat(mc, MB_DM_PAT_VARIANT);
    if (p == NULL) {
        return NULL;
    }
    p->enum_name = arena_strdup(&mc->arena, enum_name);
    p->variant_name = arena_strdup(&mc->arena, variant_name);
    p->tag_val = tag_val;
    p->total_variants = total_variants;
    p->tag_c_expr = arena_strdup(&mc->arena, tag_c_expr);
    p->variant_kind = MB_DM_VAR_TUPLE;
    p->sub_pats = copy_pat_array(mc, subs, sub_count);
    if (sub_count != 0u && p->sub_pats == NULL) { return NULL; }
    p->sub_pat_count = sub_count;
    return mc->arena.oom ? NULL : p;
}

MbDmPat *mb_pat_variant_struct(MbMatchCompiler *mc, const char *enum_name,
                               const char *variant_name, uint32_t tag_val,
                               uint32_t total_variants, const char *tag_c_expr,
                               const MbDmFieldPat *fields, size_t field_count) {
    MbDmPat *p = alloc_pat(mc, MB_DM_PAT_VARIANT);
    if (p == NULL) {
        return NULL;
    }
    p->enum_name = arena_strdup(&mc->arena, enum_name);
    p->variant_name = arena_strdup(&mc->arena, variant_name);
    p->tag_val = tag_val;
    p->total_variants = total_variants;
    p->tag_c_expr = arena_strdup(&mc->arena, tag_c_expr);
    p->variant_kind = MB_DM_VAR_STRUCT;
    p->field_pats = copy_field_array(mc, fields, field_count);
    if (field_count != 0u && p->field_pats == NULL) { return NULL; }
    p->field_pat_count = field_count;
    return mc->arena.oom ? NULL : p;
}

MbDmPat *mb_pat_struct(MbMatchCompiler *mc, const char *struct_name,
                       const MbDmFieldPat *fields, size_t field_count, bool has_rest) {
    MbDmPat *p = alloc_pat(mc, MB_DM_PAT_STRUCT);
    if (p == NULL) {
        return NULL;
    }
    p->struct_name = arena_strdup(&mc->arena, struct_name);
    p->field_pats = copy_field_array(mc, fields, field_count);
    if (field_count != 0u && p->field_pats == NULL) { return NULL; }
    p->field_pat_count = field_count;
    p->struct_has_rest = has_rest;
    return mc->arena.oom ? NULL : p;
}

MbDmPat *mb_pat_tuple(MbMatchCompiler *mc, const MbDmPat *const *subs, size_t sub_count) {
    MbDmPat *p = alloc_pat(mc, MB_DM_PAT_TUPLE);
    if (p == NULL) {
        return NULL;
    }
    p->sub_pats = copy_pat_array(mc, subs, sub_count);
    if (sub_count != 0u && p->sub_pats == NULL) { return NULL; }
    p->sub_pat_count = sub_count;
    return mc->arena.oom ? NULL : p;
}

MbDmPat *mb_pat_slice(MbMatchCompiler *mc,
                      const MbDmPat *const *prefix, size_t prefix_count,
                      bool has_rest, const char *rest_name, const char *rest_c_type,
                      MbDmBindMode rest_mode,
                      const MbDmPat *const *suffix, size_t suffix_count) {
    MbDmPat *p = alloc_pat(mc, MB_DM_PAT_SLICE);
    if (p == NULL) {
        return NULL;
    }
    p->slice_prefix = copy_pat_array(mc, prefix, prefix_count);
    if (prefix_count != 0u && p->slice_prefix == NULL) { return NULL; }
    p->slice_prefix_count = prefix_count;
    p->slice_has_rest = has_rest;
    p->slice_rest_name = arena_strdup(&mc->arena, rest_name);
    p->slice_rest_c_type = arena_strdup(&mc->arena, rest_c_type);
    p->slice_rest_mode = rest_mode;
    p->slice_suffix = copy_pat_array(mc, suffix, suffix_count);
    if (suffix_count != 0u && p->slice_suffix == NULL) { return NULL; }
    p->slice_suffix_count = suffix_count;
    return mc->arena.oom ? NULL : p;
}

MbDmPat *mb_pat_or(MbMatchCompiler *mc, const MbDmPat *const *alts, size_t alt_count) {
    MbDmPat *p = alloc_pat(mc, MB_DM_PAT_OR);
    if (p == NULL) {
        return NULL;
    }
    p->sub_pats = copy_pat_array(mc, alts, alt_count);
    if (alt_count != 0u && p->sub_pats == NULL) { return NULL; }
    p->sub_pat_count = alt_count;
    return mc->arena.oom ? NULL : p;
}

/* --- Or-pattern binding consistency validator --- */

typedef struct DmNameSet {
    const char **names;
    size_t count;
    size_t cap;
} DmNameSet;

static void nameset_free(DmNameSet *ns) {
    free(ns->names);
    ns->names = NULL;
    ns->count = 0u;
    ns->cap = 0u;
}

static bool nameset_contains(const DmNameSet *ns, const char *name) {
    size_t i;
    for (i = 0u; i < ns->count; i += 1u) {
        if (cstr_eq(ns->names[i], name)) {
            return true;
        }
    }
    return false;
}

static void nameset_add(MbMatchCompiler *mc, DmNameSet *ns, const char *name) {
    size_t new_cap;
    const char **arr;
    if (name == NULL || nameset_contains(ns, name)) {
        return;
    }
    if (ns->count >= ns->cap) {
        new_cap = grow_capacity(ns->cap, 8u, sizeof(*arr));
        arr = new_cap == 0u ? NULL : (const char **)realloc(ns->names, new_cap * sizeof(const char *));
        if (arr == NULL) {
            mc->arena.oom = true;
            return;
        }
        ns->names = arr;
        ns->cap = new_cap;
    }
    ns->names[ns->count] = name;
    ns->count += 1u;
}

static bool nameset_equal(const DmNameSet *a, const DmNameSet *b) {
    size_t i;
    if (a->count != b->count) {
        return false;
    }
    for (i = 0u; i < a->count; i += 1u) {
        if (!nameset_contains(b, a->names[i])) {
            return false;
        }
    }
    return true;
}

static bool collect_and_validate_bindings(MbMatchCompiler *mc,
                                          uint32_t arm_idx,
                                          const MbDmPat *pat,
                                          DmNameSet *out_names) {
    size_t i;
    bool ok = true;

    if (pat == NULL) {
        return true;
    }
    switch (pat->kind) {
        case MB_DM_PAT_WILDCARD:
        case MB_DM_PAT_INT:
        case MB_DM_PAT_BOOL:
        case MB_DM_PAT_CHAR:
        case MB_DM_PAT_STR:
        case MB_DM_PAT_RANGE:
            return true;
        case MB_DM_PAT_BIND:
            if (pat->bind_name != NULL && !cstr_eq(pat->bind_name, "_")) {
                nameset_add(mc, out_names, pat->bind_name);
            }
            if (pat->subpat != NULL) {
                return collect_and_validate_bindings(mc, arm_idx, pat->subpat, out_names);
            }
            return true;
        case MB_DM_PAT_TUPLE:
            for (i = 0u; i < pat->sub_pat_count; i += 1u) {
                if (!collect_and_validate_bindings(mc, arm_idx, pat->sub_pats[i], out_names)) {
                    ok = false;
                }
            }
            return ok;
        case MB_DM_PAT_STRUCT:
            for (i = 0u; i < pat->field_pat_count; i += 1u) {
                if (!collect_and_validate_bindings(mc, arm_idx, pat->field_pats[i].pat, out_names)) {
                    ok = false;
                }
            }
            return ok;
        case MB_DM_PAT_VARIANT:
            if (pat->variant_kind == MB_DM_VAR_TUPLE) {
                for (i = 0u; i < pat->sub_pat_count; i += 1u) {
                    if (!collect_and_validate_bindings(mc, arm_idx, pat->sub_pats[i], out_names)) {
                        ok = false;
                    }
                }
            } else if (pat->variant_kind == MB_DM_VAR_STRUCT) {
                for (i = 0u; i < pat->field_pat_count; i += 1u) {
                    if (!collect_and_validate_bindings(mc, arm_idx, pat->field_pats[i].pat, out_names)) {
                        ok = false;
                    }
                }
            }
            return ok;
        case MB_DM_PAT_SLICE:
            for (i = 0u; i < pat->slice_prefix_count; i += 1u) {
                if (!collect_and_validate_bindings(mc, arm_idx, pat->slice_prefix[i], out_names)) {
                    ok = false;
                }
            }
            if (pat->slice_has_rest && pat->slice_rest_name != NULL &&
                !cstr_eq(pat->slice_rest_name, "_")) {
                nameset_add(mc, out_names, pat->slice_rest_name);
            }
            for (i = 0u; i < pat->slice_suffix_count; i += 1u) {
                if (!collect_and_validate_bindings(mc, arm_idx, pat->slice_suffix[i], out_names)) {
                    ok = false;
                }
            }
            return ok;
        case MB_DM_PAT_OR: {
            DmNameSet first = { NULL, 0u, 0u };
            if (pat->sub_pat_count == 0u) {
                return true;
            }
            if (!collect_and_validate_bindings(mc, arm_idx, pat->sub_pats[0], &first)) {
                ok = false;
            }
            for (i = 1u; i < pat->sub_pat_count; i += 1u) {
                DmNameSet alt = { NULL, 0u, 0u };
                if (!collect_and_validate_bindings(mc, arm_idx, pat->sub_pats[i], &alt)) {
                    ok = false;
                }
                if (!nameset_equal(&first, &alt)) {
                    add_diag(mc, MB_DM_DIAG_OR_BINDING_MISMATCH, arm_idx,
                             "or-pattern alternatives bind inconsistent variable sets");
                    mc->has_error = true;
                    ok = false;
                }
                nameset_free(&alt);
            }
            for (i = 0u; i < first.count; i += 1u) {
                nameset_add(mc, out_names, first.names[i]);
            }
            nameset_free(&first);
            return ok;
        }
    }
    return true;
}

/* --- Range normalization helpers (overflow-free ISO C99) --- */

static bool norm_range_i64(const MbDmPat *p, int64_t *out_lo, int64_t *out_hi) {
    if (p->range_inclusive) {
        if (p->range_lo_i > p->range_hi_i) {
            return false;
        }
        *out_lo = p->range_lo_i;
        *out_hi = p->range_hi_i;
        return true;
    }
    if (p->range_lo_i >= p->range_hi_i) {
        return false;
    }
    *out_lo = p->range_lo_i;
    *out_hi = p->range_hi_i - 1;
    return true;
}

static bool norm_range_u64(const MbDmPat *p, uint64_t *out_lo, uint64_t *out_hi) {
    if (p->range_inclusive) {
        if (p->range_lo_u > p->range_hi_u) {
            return false;
        }
        *out_lo = p->range_lo_u;
        *out_hi = p->range_hi_u;
        return true;
    }
    if (p->range_lo_u >= p->range_hi_u) {
        return false;
    }
    *out_lo = p->range_lo_u;
    *out_hi = p->range_hi_u - 1u;
    return true;
}

/* --- Matrix Helpers --- */

static MbDmBinding *append_binding(MbMatchCompiler *mc,
                                   const MbDmBinding *old_bindings,
                                   size_t old_count,
                                   const MbDmBinding *b) {
    MbDmBinding *nb = (MbDmBinding *)arena_array(&mc->arena,
                                                 (old_count + 1u), sizeof(MbDmBinding));
    if (nb == NULL) {
        return NULL;
    }
    if (old_count > 0u) {
        memcpy(nb, old_bindings, old_count * sizeof(MbDmBinding));
    }
    nb[old_count] = *b;
    return nb;
}

static void peel_row_binds(MbMatchCompiler *mc, DmRow *row, const DmCol *cols, size_t col_count) {
    size_t c;
    for (c = 0u; c < col_count; c += 1u) {
        const MbDmPat *cell = row->cells[c];
        while (cell != NULL && cell->kind == MB_DM_PAT_BIND) {
            if (cell->bind_name != NULL && !cstr_eq(cell->bind_name, "_")) {
                MbDmBinding b;
                memset(&b, 0, sizeof(b));
                b.name = cell->bind_name;
                b.c_type = cell->bind_c_type;
                b.access_expr = cols[c].expr;
                b.mode = cell->bind_mode;
                b.is_subslice = false;
                row->bindings = append_binding(mc, row->bindings, row->binding_count, &b);
                if (row->bindings == NULL) { return; }
                row->binding_count += 1u;
            }
            cell = (cell->subpat != NULL) ? cell->subpat : mc->wildcard_singleton;
        }
        row->cells[c] = (cell != NULL) ? cell : mc->wildcard_singleton;
    }
}

static const char *fmt_member_expr(MbMatchCompiler *mc, const char *base,
                                   const char *mid, const char *field) {
    MbDmBuf sb;
    const char *res;
    mb_dm_buf_init(&sb);
    mb_dm_buf_putc(&sb, '(');
    mb_dm_buf_puts(&sb, base);
    mb_dm_buf_putc(&sb, ')');
    if (mid != NULL) {
        mb_dm_buf_puts(&sb, mid);
    }
    mb_dm_buf_puts(&sb, field);
    if (sb.oom) { mc->arena.oom = true; }
    res = arena_strndup(&mc->arena, mb_dm_buf_cstr(&sb), sb.len);
    mb_dm_buf_free(&sb);
    return res;
}

static const char *fmt_tuple_elem_expr(MbMatchCompiler *mc, const char *base,
                                       const char *mid, size_t idx) {
    MbDmBuf sb;
    const char *res;
    mb_dm_buf_init(&sb);
    mb_dm_buf_putc(&sb, '(');
    mb_dm_buf_puts(&sb, base);
    mb_dm_buf_putc(&sb, ')');
    if (mid != NULL) {
        mb_dm_buf_puts(&sb, mid);
    }
    mb_dm_buf_puts(&sb, "._");
    mb_dm_buf_put_u64(&sb, (uint64_t)idx);
    if (sb.oom) { mc->arena.oom = true; }
    res = arena_strndup(&mc->arena, mb_dm_buf_cstr(&sb), sb.len);
    mb_dm_buf_free(&sb);
    return res;
}

static const char *fmt_slice_prefix_expr(MbMatchCompiler *mc, const char *base, size_t idx) {
    MbDmBuf sb;
    const char *res;
    mb_dm_buf_init(&sb);
    mb_dm_buf_putc(&sb, '(');
    mb_dm_buf_puts(&sb, base);
    mb_dm_buf_puts(&sb, ").ptr[");
    mb_dm_buf_put_u64(&sb, (uint64_t)idx);
    mb_dm_buf_puts(&sb, "u]");
    if (sb.oom) { mc->arena.oom = true; }
    res = arena_strndup(&mc->arena, mb_dm_buf_cstr(&sb), sb.len);
    mb_dm_buf_free(&sb);
    return res;
}

static const char *fmt_slice_suffix_expr(MbMatchCompiler *mc, const char *base,
                                         bool has_exact, size_t exact_len,
                                         size_t suffix_from_end) {
    MbDmBuf sb;
    const char *res;
    mb_dm_buf_init(&sb);
    mb_dm_buf_putc(&sb, '(');
    mb_dm_buf_puts(&sb, base);
    mb_dm_buf_puts(&sb, ").ptr[");
    if (has_exact) {
        mb_dm_buf_put_u64(&sb, (uint64_t)(exact_len - suffix_from_end));
        mb_dm_buf_putc( &sb, 'u');
    } else {
        mb_dm_buf_putc(&sb, '(');
        mb_dm_buf_puts(&sb, base);
        mb_dm_buf_puts(&sb, ").len - ");
        mb_dm_buf_put_u64(&sb, (uint64_t)suffix_from_end);
        mb_dm_buf_putc(&sb, 'u');
    }
    mb_dm_buf_putc(&sb, ']');
    if (sb.oom) { mc->arena.oom = true; }
    res = arena_strndup(&mc->arena, mb_dm_buf_cstr(&sb), sb.len);
    mb_dm_buf_free(&sb);
    return res;
}

static bool col_slice_len_excluded(const DmCol *col, size_t len) {
    size_t i;
    if (len < col->slice_min_len) {
        return true;
    }
    if (col->slice_has_max && len > col->slice_max_len) {
        return true;
    }
    for (i = 0u; i < col->excluded_len_count; i += 1u) {
        if (col->excluded_lens[i] == len) {
            return true;
        }
    }
    return false;
}

/* Deep copy matrix into arena for memoization key */
static DmMatrix clone_matrix_arena(MbMatchCompiler *mc, const DmMatrix *m) {
    DmMatrix dst;
    size_t i;
    memset(&dst, 0, sizeof(dst));
    dst.col_count = m->col_count;
    dst.row_count = m->row_count;
    dst.after_guard_fail = m->after_guard_fail;
    dst.last_guard_arm = m->last_guard_arm;
    if (m->col_count > 0u) {
        dst.cols = (DmCol *)arena_array(&mc->arena, m->col_count, sizeof(DmCol));
        if (dst.cols != NULL) {
            memcpy(dst.cols, m->cols, m->col_count * sizeof(DmCol));
            for (i = 0u; i < m->col_count; i += 1u) {
                if (m->cols[i].excluded_len_count > 0u) {
                    dst.cols[i].excluded_lens = (size_t *)arena_array(
                        &mc->arena, m->cols[i].excluded_len_count, sizeof(size_t));
                    if (dst.cols[i].excluded_lens != NULL) {
                        memcpy(dst.cols[i].excluded_lens, m->cols[i].excluded_lens,
                               m->cols[i].excluded_len_count * sizeof(size_t));
                    }
                }
            }
        }
    }
    if (m->row_count > 0u) {
        dst.rows = (DmRow *)arena_array(&mc->arena, m->row_count, sizeof(DmRow));
        if (dst.rows != NULL) {
            for (i = 0u; i < m->row_count; i += 1u) {
                dst.rows[i] = m->rows[i];
                if (m->col_count > 0u) {
                    dst.rows[i].cells = (const MbDmPat **)arena_array(
                        &mc->arena, m->col_count, sizeof(const MbDmPat *));
                    if (dst.rows[i].cells != NULL) {
                        memcpy(dst.rows[i].cells, m->rows[i].cells,
                               m->col_count * sizeof(const MbDmPat *));
                    }
                }
                if (m->rows[i].binding_count > 0u) {
                    dst.rows[i].bindings = (MbDmBinding *)arena_array(
                        &mc->arena, m->rows[i].binding_count, sizeof(MbDmBinding));
                    if (dst.rows[i].bindings != NULL) {
                        memcpy(dst.rows[i].bindings, m->rows[i].bindings,
                               m->rows[i].binding_count * sizeof(MbDmBinding));
                    }
                }
            }
        }
    }
    return dst;
}

static bool pat_struct_eq(const MbDmPat *a, const MbDmPat *b) {
    size_t i;
    if (a == b) {
        return true;
    }
    if (a == NULL || b == NULL || a->kind != b->kind) {
        return false;
    }
    switch (a->kind) {
        case MB_DM_PAT_WILDCARD:
            return true;
        case MB_DM_PAT_BIND:
            return a->bind_mode == b->bind_mode &&
                   cstr_eq(a->bind_name, b->bind_name) &&
                   cstr_eq(a->bind_c_type, b->bind_c_type) &&
                   pat_struct_eq(a->subpat, b->subpat);
        case MB_DM_PAT_INT:
            return a->is_unsigned == b->is_unsigned &&
                   (a->is_unsigned ? (a->uint_val == b->uint_val) : (a->int_val == b->int_val));
        case MB_DM_PAT_BOOL:
            return a->bool_val == b->bool_val;
        case MB_DM_PAT_CHAR:
            return a->char_val == b->char_val;
        case MB_DM_PAT_STR:
            return a->str_len == b->str_len &&
                   (a->str_len == 0u || memcmp(a->str_val, b->str_val, a->str_len) == 0);
        case MB_DM_PAT_RANGE:
            return a->range_inclusive == b->range_inclusive &&
                   a->range_is_char == b->range_is_char &&
                   a->range_is_unsigned == b->range_is_unsigned &&
                   (a->range_is_unsigned
                        ? (a->range_lo_u == b->range_lo_u && a->range_hi_u == b->range_hi_u)
                        : (a->range_lo_i == b->range_lo_i && a->range_hi_i == b->range_hi_i));
        case MB_DM_PAT_VARIANT:
            if (a->tag_val != b->tag_val || a->variant_kind != b->variant_kind ||
                a->total_variants != b->total_variants ||
                !cstr_eq(a->enum_name, b->enum_name) ||
                !cstr_eq(a->variant_name, b->variant_name)) {
                return false;
            }
            if (a->variant_kind == MB_DM_VAR_TUPLE) {
                if (a->sub_pat_count != b->sub_pat_count) {
                    return false;
                }
                for (i = 0u; i < a->sub_pat_count; i += 1u) {
                    if (!pat_struct_eq(a->sub_pats[i], b->sub_pats[i])) {
                        return false;
                    }
                }
            } else if (a->variant_kind == MB_DM_VAR_STRUCT) {
                if (a->field_pat_count != b->field_pat_count) {
                    return false;
                }
                for (i = 0u; i < a->field_pat_count; i += 1u) {
                    if (!cstr_eq(a->field_pats[i].field_name, b->field_pats[i].field_name) ||
                        !pat_struct_eq(a->field_pats[i].pat, b->field_pats[i].pat)) {
                        return false;
                    }
                }
            }
            return true;
        case MB_DM_PAT_STRUCT:
            if (a->field_pat_count != b->field_pat_count ||
                !cstr_eq(a->struct_name, b->struct_name)) {
                return false;
            }
            for (i = 0u; i < a->field_pat_count; i += 1u) {
                if (!cstr_eq(a->field_pats[i].field_name, b->field_pats[i].field_name) ||
                    !pat_struct_eq(a->field_pats[i].pat, b->field_pats[i].pat)) {
                    return false;
                }
            }
            return true;
        case MB_DM_PAT_TUPLE:
        case MB_DM_PAT_OR:
            if (a->sub_pat_count != b->sub_pat_count) {
                return false;
            }
            for (i = 0u; i < a->sub_pat_count; i += 1u) {
                if (!pat_struct_eq(a->sub_pats[i], b->sub_pats[i])) {
                    return false;
                }
            }
            return true;
        case MB_DM_PAT_SLICE:
            if (a->slice_prefix_count != b->slice_prefix_count ||
                a->slice_suffix_count != b->slice_suffix_count ||
                a->slice_has_rest != b->slice_has_rest ||
                !cstr_eq(a->slice_rest_name, b->slice_rest_name) ||
                a->slice_rest_mode != b->slice_rest_mode) {
                return false;
            }
            for (i = 0u; i < a->slice_prefix_count; i += 1u) {
                if (!pat_struct_eq(a->slice_prefix[i], b->slice_prefix[i])) {
                    return false;
                }
            }
            for (i = 0u; i < a->slice_suffix_count; i += 1u) {
                if (!pat_struct_eq(a->slice_suffix[i], b->slice_suffix[i])) {
                    return false;
                }
            }
            return true;
    }
    return false;
}

static uint64_t hash_pat(uint64_t h, const MbDmPat *p) {
    size_t i;
    if (p == NULL) {
        return fnv1a_u64(h, 0xFFu);
    }
    h = fnv1a_u64(h, (uint64_t)p->kind);
    switch (p->kind) {
        case MB_DM_PAT_WILDCARD:
            break;
        case MB_DM_PAT_BIND:
            h = fnv1a_cstr(h, p->bind_name);
            h = fnv1a_u64(h, (uint64_t)p->bind_mode);
            h = hash_pat(h, p->subpat);
            break;
        case MB_DM_PAT_INT:
            h = fnv1a_u64(h, p->is_unsigned ? 1u : 0u);
            h = fnv1a_u64(h, p->is_unsigned ? p->uint_val : (uint64_t)p->int_val);
            break;
        case MB_DM_PAT_BOOL:
            h = fnv1a_u64(h, p->bool_val ? 1u : 0u);
            break;
        case MB_DM_PAT_CHAR:
            h = fnv1a_u64(h, (uint64_t)p->char_val);
            break;
        case MB_DM_PAT_STR:
            h = fnv1a_u64(h, (uint64_t)p->str_len);
            if (p->str_len > 0u) {
                h = fnv1a_bytes(h, p->str_val, p->str_len);
            }
            break;
        case MB_DM_PAT_RANGE:
            h = fnv1a_u64(h, (uint64_t)(p->range_inclusive ? 1u : 0u) |
                             ((uint64_t)(p->range_is_unsigned ? 2u : 0u)) |
                             ((uint64_t)(p->range_is_char ? 4u : 0u)));
            if (p->range_is_unsigned) {
                h = fnv1a_u64(h, p->range_lo_u);
                h = fnv1a_u64(h, p->range_hi_u);
            } else {
                h = fnv1a_u64(h, (uint64_t)p->range_lo_i);
                h = fnv1a_u64(h, (uint64_t)p->range_hi_i);
            }
            break;
        case MB_DM_PAT_VARIANT:
            h = fnv1a_u64(h, (uint64_t)p->tag_val);
            h = fnv1a_u64(h, (uint64_t)p->variant_kind);
            h = fnv1a_cstr(h, p->variant_name);
            for (i = 0u; i < p->sub_pat_count; i += 1u) {
                h = hash_pat(h, p->sub_pats[i]);
            }
            for (i = 0u; i < p->field_pat_count; i += 1u) {
                h = fnv1a_cstr(h, p->field_pats[i].field_name);
                h = hash_pat(h, p->field_pats[i].pat);
            }
            break;
        case MB_DM_PAT_STRUCT:
            h = fnv1a_cstr(h, p->struct_name);
            for (i = 0u; i < p->field_pat_count; i += 1u) {
                h = fnv1a_cstr(h, p->field_pats[i].field_name);
                h = hash_pat(h, p->field_pats[i].pat);
            }
            break;
        case MB_DM_PAT_TUPLE:
        case MB_DM_PAT_OR:
            h = fnv1a_u64(h, (uint64_t)p->sub_pat_count);
            for (i = 0u; i < p->sub_pat_count; i += 1u) {
                h = hash_pat(h, p->sub_pats[i]);
            }
            break;
        case MB_DM_PAT_SLICE:
            h = fnv1a_u64(h, (uint64_t)p->slice_prefix_count);
            h = fnv1a_u64(h, (uint64_t)p->slice_suffix_count);
            h = fnv1a_u64(h, p->slice_has_rest ? 1u : 0u);
            h = fnv1a_cstr(h, p->slice_rest_name);
            for (i = 0u; i < p->slice_prefix_count; i += 1u) {
                h = hash_pat(h, p->slice_prefix[i]);
            }
            for (i = 0u; i < p->slice_suffix_count; i += 1u) {
                h = hash_pat(h, p->slice_suffix[i]);
            }
            break;
    }
    return h;
}

static uint64_t hash_matrix(const DmMatrix *m) {
    uint64_t h = UINT64_C(14695981039346656037);
    size_t i, j;
    h = fnv1a_u64(h, (uint64_t)m->col_count);
    h = fnv1a_u64(h, (uint64_t)m->row_count);
    for (i = 0u; i < m->col_count; i += 1u) {
        const DmCol *c = &m->cols[i];
        h = fnv1a_cstr(h, c->expr);
        h = fnv1a_u64(h, (uint64_t)c->kind);
        h = fnv1a_u64(h, (uint64_t)c->total_variants);
        h = fnv1a_u64(h, c->has_bounds ? 1u : 0u);
        if (c->has_bounds) {
            h = fnv1a_u64(h, c->is_unsigned ? c->min_u : (uint64_t)c->min_i);
            h = fnv1a_u64(h, c->is_unsigned ? c->max_u : (uint64_t)c->max_i);
        }
        h = fnv1a_u64(h, (uint64_t)c->slice_min_len);
        h = fnv1a_u64(h, c->slice_has_max ? 1u : 0u);
        h = fnv1a_u64(h, (uint64_t)c->slice_max_len);
        h = fnv1a_u64(h, (uint64_t)c->excluded_len_count);
        for (j = 0u; j < c->excluded_len_count; j += 1u) {
            h = fnv1a_u64(h, (uint64_t)c->excluded_lens[j]);
        }
    }
    for (i = 0u; i < m->row_count; i += 1u) {
        const DmRow *r = &m->rows[i];
        h = fnv1a_u64(h, (uint64_t)r->arm_idx);
        h = fnv1a_cstr(h, r->guard_expr);
        h = fnv1a_u64(h, (uint64_t)r->binding_count);
        for (j = 0u; j < r->binding_count; j += 1u) {
            h = fnv1a_cstr(h, r->bindings[j].name);
            h = fnv1a_cstr(h, r->bindings[j].access_expr);
            h = fnv1a_u64(h, (uint64_t)r->bindings[j].mode);
            h = fnv1a_u64(h, r->bindings[j].is_subslice ? 1u : 0u);
            h = fnv1a_u64(h, (uint64_t)r->bindings[j].subslice_prefix);
            h = fnv1a_u64(h, (uint64_t)r->bindings[j].subslice_suffix);
        }
        for (j = 0u; j < m->col_count; j += 1u) {
            h = hash_pat(h, r->cells[j]);
        }
    }
    return h;
}

static bool matrix_eq(const DmMatrix *a, const DmMatrix *b) {
    size_t i, j;
    if (a->col_count != b->col_count || a->row_count != b->row_count) {
        return false;
    }
    for (i = 0u; i < a->col_count; i += 1u) {
        const DmCol *ca = &a->cols[i];
        const DmCol *cb = &b->cols[i];
        if (!cstr_eq(ca->expr, cb->expr) || ca->kind != cb->kind ||
            ca->enum_desc != cb->enum_desc || ca->total_variants != cb->total_variants ||
            ca->has_bounds != cb->has_bounds || ca->is_unsigned != cb->is_unsigned ||
            ca->slice_min_len != cb->slice_min_len ||
            ca->slice_has_max != cb->slice_has_max ||
            ca->slice_max_len != cb->slice_max_len ||
            ca->excluded_len_count != cb->excluded_len_count) {
            return false;
        }
        if (ca->has_bounds) {
            if (ca->is_unsigned) {
                if (ca->min_u != cb->min_u || ca->max_u != cb->max_u) {
                    return false;
                }
            } else {
                if (ca->min_i != cb->min_i || ca->max_i != cb->max_i) {
                    return false;
                }
            }
        }
        for (j = 0u; j < ca->excluded_len_count; j += 1u) {
            if (ca->excluded_lens[j] != cb->excluded_lens[j]) {
                return false;
            }
        }
    }
    for (i = 0u; i < a->row_count; i += 1u) {
        const DmRow *ra = &a->rows[i];
        const DmRow *rb = &b->rows[i];
        if (ra->arm_idx != rb->arm_idx || !cstr_eq(ra->guard_expr, rb->guard_expr) ||
            ra->binding_count != rb->binding_count) {
            return false;
        }
        for (j = 0u; j < ra->binding_count; j += 1u) {
            if (!cstr_eq(ra->bindings[j].name, rb->bindings[j].name) ||
                !cstr_eq(ra->bindings[j].access_expr, rb->bindings[j].access_expr) ||
                !cstr_eq(ra->bindings[j].c_type, rb->bindings[j].c_type) ||
                ra->bindings[j].mode != rb->bindings[j].mode ||
                ra->bindings[j].is_subslice != rb->bindings[j].is_subslice ||
                ra->bindings[j].subslice_prefix != rb->bindings[j].subslice_prefix ||
                ra->bindings[j].subslice_suffix != rb->bindings[j].subslice_suffix) {
                return false;
            }
        }
        for (j = 0u; j < a->col_count; j += 1u) {
            if (!pat_struct_eq(ra->cells[j], rb->cells[j])) {
                return false;
            }
        }
    }
    return true;
}

static MbDecisionNode *alloc_node(MbMatchCompiler *mc, MbDecisionNodeKind kind) {
    MbDecisionNode *n = (MbDecisionNode *)arena_alloc(&mc->arena, sizeof(MbDecisionNode));
    if (n == NULL) {
        return NULL;
    }
    n->kind = kind;
    n->node_id = mc->next_node_id;
    mc->next_node_id += 1u;
    n->ref_count = 1u;
    return n;
}

static MbDecisionNode *make_fail_node(MbMatchCompiler *mc, const char *witness) {
    MbDecisionNode *n = alloc_node(mc, MB_DN_FAIL);
    mc->is_exhaustive = false;
    add_diag(mc, MB_DM_DIAG_NON_EXHAUSTIVE, UINT32_MAX, witness);
    if (n != NULL) {
        n->fail_witness = arena_strdup(&mc->arena, witness);
    }
    return n;
}

static MbDecisionNode *make_leaf_node(MbMatchCompiler *mc, const DmRow *r) {
    MbDecisionNode *n = alloc_node(mc, MB_DN_LEAF);
    if (n == NULL) {
        return NULL;
    }
    n->arm_idx = r->arm_idx;
    if (r->binding_count > 0u) {
        n->bindings = (MbDmBinding *)arena_array(&mc->arena,
                                                 r->binding_count, sizeof(MbDmBinding));
        if (n->bindings != NULL) {
            memcpy(n->bindings, r->bindings, r->binding_count * sizeof(MbDmBinding));
            n->binding_count = r->binding_count;
        }
    }
    if (r->arm_idx < mc->arm_reached_count) {
        mc->arm_reached[r->arm_idx] = true;
    }
    return n;
}

/* Remove columns where EVERY row has a wildcard (improves DAG sharing & shrinks tree) */
static DmMatrix prune_dead_cols(MbMatchCompiler *mc, const DmMatrix *m) {
    size_t c, r, keep_count = 0u;
    bool *keep;
    DmMatrix out;

    if (m->col_count == 0u || m->row_count == 0u) {
        return *m;
    }
    keep = (bool *)arena_array(&mc->arena, m->col_count, sizeof(bool));
    if (keep == NULL) {
        return *m;
    }
    for (c = 0u; c < m->col_count; c += 1u) {
        bool any_non_wild = false;
        for (r = 0u; r < m->row_count; r += 1u) {
            if (m->rows[r].cells[c]->kind != MB_DM_PAT_WILDCARD) {
                any_non_wild = true;
                break;
            }
        }
        keep[c] = any_non_wild;
        if (any_non_wild) {
            keep_count += 1u;
        }
    }
    if (keep_count == m->col_count) {
        return *m;
    }
    memset(&out, 0, sizeof(out));
    out.col_count = keep_count;
    out.row_count = m->row_count;
    out.after_guard_fail = m->after_guard_fail;
    out.last_guard_arm = m->last_guard_arm;
    if (keep_count > 0u) {
        size_t idx = 0u;
        out.cols = (DmCol *)arena_array(&mc->arena, keep_count, sizeof(DmCol));
        if (out.cols == NULL) { return *m; }
        for (c = 0u; c < m->col_count; c += 1u) {
            if (keep[c]) {
                out.cols[idx] = m->cols[c];
                idx += 1u;
            }
        }
    }
    out.rows = (DmRow *)arena_array(&mc->arena, m->row_count, sizeof(DmRow));
    if (out.rows == NULL) { return *m; }
    for (r = 0u; r < m->row_count; r += 1u) {
        out.rows[r] = m->rows[r];
        if (keep_count > 0u) {
            size_t idx = 0u;
            out.rows[r].cells = (const MbDmPat **)arena_array(
                &mc->arena, keep_count, sizeof(const MbDmPat *));
            if (out.rows[r].cells == NULL) { return *m; }
            for (c = 0u; c < m->col_count; c += 1u) {
                if (keep[c]) {
                    out.rows[r].cells[idx] = m->rows[r].cells[c];
                    idx += 1u;
                }
            }
        } else {
            out.rows[r].cells = NULL;
        }
    }
    return out;
}

/* Recursively count flattened alternatives in an OR-pattern (peeling binds) */
static size_t count_or_alts(const MbDmPat *p) {
    size_t i, total = 0u;
    if (p == NULL) {
        return 1u;
    }
    if (p->kind == MB_DM_PAT_BIND) {
        return (p->subpat != NULL) ? count_or_alts(p->subpat) : 1u;
    }
    if (p->kind == MB_DM_PAT_OR) {
        for (i = 0u; i < p->sub_pat_count; i += 1u) {
            size_t count = count_or_alts(p->sub_pats[i]);
            if (count > SIZE_MAX - total) { return SIZE_MAX; }
            total += count;
        }
        return total;
    }
    return 1u;
}

static void emit_expanded_or_rows(MbMatchCompiler *mc, const DmMatrix *m,
                                  size_t r_idx, size_t col_idx,
                                  const MbDmPat *pat,
                                  MbDmBinding *cur_binds, size_t cur_bind_count,
                                  DmRow *dst_rows, size_t *dst_pos) {
    size_t i;
    if (pat != NULL && pat->kind == MB_DM_PAT_BIND) {
        MbDmBinding *next_binds = cur_binds;
        size_t next_count = cur_bind_count;
        if (pat->bind_name != NULL && !cstr_eq(pat->bind_name, "_")) {
            MbDmBinding b;
            memset(&b, 0, sizeof(b));
            b.name = pat->bind_name;
            b.c_type = pat->bind_c_type;
            b.access_expr = m->cols[col_idx].expr;
            b.mode = pat->bind_mode;
            next_binds = append_binding(mc, cur_binds, cur_bind_count, &b);
            if (next_binds == NULL) { return; }
            next_count = cur_bind_count + 1u;
        }
        emit_expanded_or_rows(mc, m, r_idx, col_idx,
                              pat->subpat != NULL ? pat->subpat : mc->wildcard_singleton,
                              next_binds, next_count, dst_rows, dst_pos);
        return;
    }
    if (pat != NULL && pat->kind == MB_DM_PAT_OR) {
        for (i = 0u; i < pat->sub_pat_count; i += 1u) {
            emit_expanded_or_rows(mc, m, r_idx, col_idx, pat->sub_pats[i],
                                  cur_binds, cur_bind_count, dst_rows, dst_pos);
        }
        return;
    }
    {
        DmRow nr;
        nr.arm_idx = m->rows[r_idx].arm_idx;
        nr.guard_expr = m->rows[r_idx].guard_expr;
        nr.bindings = cur_binds;
        nr.binding_count = cur_bind_count;
        nr.cells = (const MbDmPat **)arena_array(&mc->arena,
                                                 m->col_count, sizeof(const MbDmPat *));
        if (nr.cells == NULL) { return; }
        memcpy(nr.cells, m->rows[r_idx].cells, m->col_count * sizeof(const MbDmPat *));
        nr.cells[col_idx] = (pat != NULL) ? pat : mc->wildcard_singleton;
        peel_row_binds(mc, &nr, m->cols, m->col_count);
        dst_rows[*dst_pos] = nr;
        *dst_pos += 1u;
    }
}

/* Expand all MB_DM_PAT_OR cells in column `col_idx` in-place */
static DmMatrix expand_or_in_col(MbMatchCompiler *mc, const DmMatrix *m, size_t col_idx) {
    size_t r, total_rows = 0u;
    bool has_or = false;
    DmMatrix out;
    size_t pos = 0u;

    for (r = 0u; r < m->row_count; r += 1u) {
        if (m->rows[r].cells[col_idx]->kind == MB_DM_PAT_OR) {
            has_or = true;
        }
        size_t count = count_or_alts(m->rows[r].cells[col_idx]);
        if (count > SIZE_MAX - total_rows) {
            mc->arena.oom = true;
            return *m;
        }
        total_rows += count;
    }
    if (!has_or) {
        return *m;
    }
    out = *m;
    out.row_count = total_rows;
    out.rows = (DmRow *)arena_array(&mc->arena, total_rows, sizeof(DmRow));
    if (out.rows == NULL) { return *m; }
    for (r = 0u; r < m->row_count; r += 1u) {
        emit_expanded_or_rows(mc, m, r, col_idx, m->rows[r].cells[col_idx],
                              m->rows[r].bindings, m->rows[r].binding_count,
                              out.rows, &pos);
    }
    out.row_count = pos;
    return out;
}

/* Maranget column selection heuristic:
 * 1. Prefer 0-branch structural unpack (STRUCT / TUPLE) when row 0 is one.
 * 2. Otherwise among columns where row 0 is non-wildcard, pick column with
 *    maximum number of non-wildcard rows (necessity score).
 */
static size_t select_column(const DmMatrix *m) {
    size_t c, r;
    size_t best_col = 0u;
    size_t best_score = 0u;
    bool found = false;

    for (c = 0u; c < m->col_count; c += 1u) {
        MbDmPatKind k0 = m->rows[0].cells[c]->kind;
        if (k0 == MB_DM_PAT_TUPLE || k0 == MB_DM_PAT_STRUCT) {
            return c;
        }
    }
    for (c = 0u; c < m->col_count; c += 1u) {
        size_t score = 0u;
        if (m->rows[0].cells[c]->kind == MB_DM_PAT_WILDCARD) {
            continue;
        }
        for (r = 0u; r < m->row_count; r += 1u) {
            if (m->rows[r].cells[c]->kind != MB_DM_PAT_WILDCARD) {
                score += 1u;
            }
        }
        if (!found || score > best_score) {
            best_score = score;
            best_col = c;
            found = true;
        }
    }
    return best_col;
}

static MbDecisionNode *compile_matrix(MbMatchCompiler *mc, const DmMatrix *in_m, uint32_t depth);

static MbDecisionNode *compile_matrix_uncached(MbMatchCompiler *mc,
                                               const DmMatrix *m,
                                               uint32_t depth) {
    size_t c, r;
    bool row0_all_wild = true;
    const MbDmPat *p0;

    if (depth >= MB_DM_MAX_DEPTH || mc->next_node_id >= MB_DM_MAX_NODES) {
        add_diag(mc, MB_DM_DIAG_INTERNAL_LIMIT, UINT32_MAX,
                 "decision-tree compiler exceeded depth or node limit");
        mc->has_error = true;
        return make_fail_node(mc, "internal compiler limit exceeded");
    }

    if (m->row_count == 0u) {
        if (m->after_guard_fail) {
            MbDmBuf sb;
            const char *msg;
            mb_dm_buf_init(&sb);
            mb_dm_buf_puts(&sb, "non-exhaustive match: guard on arm ");
            mb_dm_buf_put_u64(&sb, (uint64_t)m->last_guard_arm);
            mb_dm_buf_puts(&sb, " may evaluate to false with no fallback");
            if (sb.oom) { mc->arena.oom = true; }
            msg = arena_strndup(&mc->arena, mb_dm_buf_cstr(&sb), sb.len);
            mb_dm_buf_free(&sb);
            return make_fail_node(mc, msg);
        }
        return make_fail_node(mc, "non-exhaustive match: uncovered pattern");
    }

    /* Check if row 0 is all wildcards */
    for (c = 0u; c < m->col_count; c += 1u) {
        if (m->rows[0].cells[c]->kind != MB_DM_PAT_WILDCARD) {
            row0_all_wild = false;
            break;
        }
    }
    if (row0_all_wild) {
        const DmRow *r0 = &m->rows[0];
        if (r0->guard_expr == NULL) {
            return make_leaf_node(mc, r0);
        }
        /* Guard node: evaluate guard; on false fall through to rows[1..] */
        {
            MbDecisionNode *gn = alloc_node(mc, MB_DN_GUARD);
            DmMatrix rest;
            if (gn == NULL) {
                return NULL;
            }
            gn->arm_idx = r0->arm_idx;
            gn->guard_expr = r0->guard_expr;
            if (r0->binding_count > 0u) {
                gn->bindings = (MbDmBinding *)arena_array(
                    &mc->arena, r0->binding_count, sizeof(MbDmBinding));
                if (gn->bindings == NULL) { return NULL; }
                memcpy(gn->bindings, r0->bindings, r0->binding_count * sizeof(MbDmBinding));
                gn->binding_count = r0->binding_count;
            }
            gn->on_true = make_leaf_node(mc, r0);
            rest = *m;
            rest.rows = (m->row_count > 1u) ? &m->rows[1] : NULL;
            rest.row_count = m->row_count - 1u;
            rest.after_guard_fail = true;
            rest.last_guard_arm = r0->arm_idx;
            gn->on_false = compile_matrix(mc, &rest, depth + 1u);
            return gn;
        }
    }

    /* Select column and expand OR-patterns in that column */
    c = select_column(m);
    {
        DmMatrix em = expand_or_in_col(mc, m, c);
        if (mc->arena.oom) { return NULL; }
        if (em.row_count == 0u) {
            return make_fail_node(mc, "non-exhaustive match: empty or-pattern");
        }
        /* Re-check if row 0 became wildcard after OR expansion */
        p0 = em.rows[0].cells[c];
        if (p0->kind == MB_DM_PAT_WILDCARD) {
            return compile_matrix(mc, &em, depth + 1u);
        }

        /* --- 1. TUPLE (single constructor, zero branch) --- */
        if (p0->kind == MB_DM_PAT_TUPLE) {
            size_t arity = p0->sub_pat_count;
            DmMatrix sub;
            size_t k;
            memset(&sub, 0, sizeof(sub));
            sub.col_count = (em.col_count - 1u) + arity;
            sub.row_count = em.row_count;
            sub.after_guard_fail = em.after_guard_fail;
            sub.last_guard_arm = em.last_guard_arm;
            sub.cols = (DmCol *)arena_array(&mc->arena, sub.col_count, sizeof(DmCol));
            if (sub.cols == NULL) { return NULL; }
            for (k = 0u; k < arity; k += 1u) {
                memset(&sub.cols[k], 0, sizeof(DmCol));
                sub.cols[k].expr = fmt_tuple_elem_expr(mc, em.cols[c].expr, NULL, k);
            }
            {
                size_t dst_c = arity;
                size_t src_c;
                for (src_c = 0u; src_c < em.col_count; src_c += 1u) {
                    if (src_c != c) {
                        sub.cols[dst_c] = em.cols[src_c];
                        dst_c += 1u;
                    }
                }
            }
            sub.rows = (DmRow *)arena_array(&mc->arena, em.row_count, sizeof(DmRow));
            if (sub.rows == NULL) { return NULL; }
            for (r = 0u; r < em.row_count; r += 1u) {
                const MbDmPat *cell = em.rows[r].cells[c];
                size_t dst_c = arity;
                size_t src_c;
                sub.rows[r] = em.rows[r];
                sub.rows[r].cells = (const MbDmPat **)arena_array(
                    &mc->arena, sub.col_count, sizeof(const MbDmPat *));
                if (sub.rows[r].cells == NULL) { return NULL; }
                for (k = 0u; k < arity; k += 1u) {
                    if (cell->kind == MB_DM_PAT_TUPLE && k < cell->sub_pat_count) {
                        sub.rows[r].cells[k] = cell->sub_pats[k];
                    } else {
                        sub.rows[r].cells[k] = mc->wildcard_singleton;
                    }
                }
                for (src_c = 0u; src_c < em.col_count; src_c += 1u) {
                    if (src_c != c) {
                        sub.rows[r].cells[dst_c] = em.rows[r].cells[src_c];
                        dst_c += 1u;
                    }
                }
                peel_row_binds(mc, &sub.rows[r], sub.cols, sub.col_count);
            }
            return compile_matrix(mc, &sub, depth + 1u);
        }

        /* --- 2. STRUCT (single constructor, zero branch) --- */
        if (p0->kind == MB_DM_PAT_STRUCT) {
            const char **fnames = NULL;
            size_t fname_count = 0u, fname_cap = 0u;
            size_t i, f;
            DmMatrix sub;

            for (r = 0u; r < em.row_count; r += 1u) {
                const MbDmPat *cell = em.rows[r].cells[c];
                if (cell->kind != MB_DM_PAT_STRUCT) {
                    continue;
                }
                for (f = 0u; f < cell->field_pat_count; f += 1u) {
                    bool seen = false;
                    for (i = 0u; i < fname_count; i += 1u) {
                        if (cstr_eq(fnames[i], cell->field_pats[f].field_name)) {
                            seen = true;
                            break;
                        }
                    }
                    if (!seen) {
                        if (fname_count >= fname_cap) {
                            size_t ncap = grow_capacity(fname_cap, 8u, sizeof(const char *));
                            const char **arr = ncap == 0u ? NULL : (const char **)realloc(
                                fnames, ncap * sizeof(const char *));
                            if (arr == NULL) {
                                free(fnames);
                                mc->arena.oom = true;
                                return NULL;
                            }
                            fnames = arr;
                            fname_cap = ncap;
                        }
                        fnames[fname_count] = cell->field_pats[f].field_name;
                        fname_count += 1u;
                    }
                }
            }

            memset(&sub, 0, sizeof(sub));
            sub.col_count = (em.col_count - 1u) + fname_count;
            sub.row_count = em.row_count;
            sub.after_guard_fail = em.after_guard_fail;
            sub.last_guard_arm = em.last_guard_arm;
            sub.cols = (DmCol *)arena_array(&mc->arena, sub.col_count, sizeof(DmCol));
            if (sub.cols == NULL) { free(fnames); return NULL; }
            for (i = 0u; i < fname_count; i += 1u) {
                memset(&sub.cols[i], 0, sizeof(DmCol));
                sub.cols[i].expr = fmt_member_expr(mc, em.cols[c].expr, ".", fnames[i]);
            }
            {
                size_t dst_c = fname_count;
                size_t src_c;
                for (src_c = 0u; src_c < em.col_count; src_c += 1u) {
                    if (src_c != c) {
                        sub.cols[dst_c] = em.cols[src_c];
                        dst_c += 1u;
                    }
                }
            }
            sub.rows = (DmRow *)arena_array(&mc->arena, em.row_count, sizeof(DmRow));
            if (sub.rows == NULL) { free(fnames); return NULL; }
            for (r = 0u; r < em.row_count; r += 1u) {
                const MbDmPat *cell = em.rows[r].cells[c];
                size_t dst_c = fname_count;
                size_t src_c;
                sub.rows[r] = em.rows[r];
                sub.rows[r].cells = (const MbDmPat **)arena_array(
                    &mc->arena, sub.col_count, sizeof(const MbDmPat *));
                if (sub.rows[r].cells == NULL) { free(fnames); return NULL; }
                for (i = 0u; i < fname_count; i += 1u) {
                    const MbDmPat *fp = mc->wildcard_singleton;
                    if (cell->kind == MB_DM_PAT_STRUCT) {
                        for (f = 0u; f < cell->field_pat_count; f += 1u) {
                            if (cstr_eq(cell->field_pats[f].field_name, fnames[i])) {
                                fp = cell->field_pats[f].pat;
                                break;
                            }
                        }
                    }
                    sub.rows[r].cells[i] = fp;
                }
                for (src_c = 0u; src_c < em.col_count; src_c += 1u) {
                    if (src_c != c) {
                        sub.rows[r].cells[dst_c] = em.rows[r].cells[src_c];
                        dst_c += 1u;
                    }
                }
                peel_row_binds(mc, &sub.rows[r], sub.cols, sub.col_count);
            }
            free(fnames);
            return compile_matrix(mc, &sub, depth + 1u);
        }

        /* --- 3. ENUM VARIANT (MB_DN_SWITCH_TAG) --- */
        if (p0->kind == MB_DM_PAT_VARIANT) {
            typedef struct VarInfo {
                uint32_t tag_val;
                const char *variant_name;
                const char *tag_c_expr;
                MbDmVariantKind vkind;
                size_t tuple_arity;
            } VarInfo;

            VarInfo *vars = NULL;
            size_t var_count = 0u, var_cap = 0u;
            const char *enum_name = p0->enum_name;
            const MbDmEnumDesc *edesc = em.cols[c].enum_desc;
            uint32_t total_variants = em.cols[c].total_variants;
            size_t v_idx;
            MbDecisionNode *sw;

            if (edesc == NULL && enum_name != NULL) {
                edesc = lookup_enum_desc(mc, enum_name);
            }
            if (edesc != NULL && edesc->variant_count != 0u && edesc->variants == NULL) {
                mc->has_error = true;
                return NULL;
            }
            if (edesc != NULL && edesc->variant_count > 0u) {
                total_variants = (uint32_t)edesc->variant_count;
            }

            for (r = 0u; r < em.row_count; r += 1u) {
                const MbDmPat *cell = em.rows[r].cells[c];
                bool seen = false;
                if (cell->kind != MB_DM_PAT_VARIANT) {
                    continue;
                }
                if (cell->total_variants > total_variants) {
                    total_variants = cell->total_variants;
                }
                for (v_idx = 0u; v_idx < var_count; v_idx += 1u) {
                    if (vars[v_idx].tag_val == cell->tag_val) {
                        seen = true;
                        if (cell->variant_kind == MB_DM_VAR_TUPLE &&
                            cell->sub_pat_count > vars[v_idx].tuple_arity) {
                            vars[v_idx].tuple_arity = cell->sub_pat_count;
                        }
                        break;
                    }
                }
                if (!seen) {
                    if (var_count >= var_cap) {
                        size_t ncap = grow_capacity(var_cap, 8u, sizeof(VarInfo));
                        VarInfo *arr = ncap == 0u ? NULL : (VarInfo *)realloc(vars, ncap * sizeof(VarInfo));
                        if (arr == NULL) {
                            free(vars);
                            mc->arena.oom = true;
                            return NULL;
                        }
                        vars = arr;
                        var_cap = ncap;
                    }
                    vars[var_count].tag_val = cell->tag_val;
                    vars[var_count].variant_name = cell->variant_name;
                    vars[var_count].tag_c_expr = cell->tag_c_expr;
                    vars[var_count].vkind = cell->variant_kind;
                    vars[var_count].tuple_arity = cell->sub_pat_count;
                    var_count += 1u;
                }
            }

            sw = alloc_node(mc, MB_DN_SWITCH_TAG);
            if (sw == NULL) { free(vars); return NULL; }
            sw->scrut_expr = em.cols[c].expr;
            sw->enum_name = enum_name;
            sw->tag_case_count = var_count;
            sw->tag_cases = (MbDnTagCase *)arena_array(&mc->arena,
                                                       var_count, sizeof(MbDnTagCase));
            if (sw->tag_cases == NULL) { free(vars); return NULL; }

            for (v_idx = 0u; v_idx < var_count; v_idx += 1u) {
                const VarInfo *vi = &vars[v_idx];
                const char **fnames = NULL;
                size_t fname_count = 0u, fname_cap = 0u;
                size_t sub_arity = 0u;
                size_t match_rows = 0u;
                DmMatrix sub;
                size_t i, f, dst_r = 0u;
                MbDmBuf mid_sb;
                const char *mid_str = NULL;

                /* Collect field names if struct variant */
                if (vi->vkind == MB_DM_VAR_STRUCT) {
                    for (r = 0u; r < em.row_count; r += 1u) {
                        const MbDmPat *cell = em.rows[r].cells[c];
                        if (cell->kind != MB_DM_PAT_VARIANT || cell->tag_val != vi->tag_val) {
                            continue;
                        }
                        for (f = 0u; f < cell->field_pat_count; f += 1u) {
                            bool fseen = false;
                            for (i = 0u; i < fname_count; i += 1u) {
                                if (cstr_eq(fnames[i], cell->field_pats[f].field_name)) {
                                    fseen = true;
                                    break;
                                }
                            }
                            if (!fseen) {
                                if (fname_count >= fname_cap) {
                                    size_t ncap = grow_capacity(fname_cap, 8u, sizeof(const char *));
                                    const char **arr = ncap == 0u ? NULL : (const char **)realloc(
                                        fnames, ncap * sizeof(const char *));
                                    if (arr == NULL) {
                                        free(fnames);
                                        free(vars);
                                        mc->arena.oom = true;
                                        return NULL;
                                    }
                                    fnames = arr;
                                    fname_cap = ncap;
                                }
                                fnames[fname_count] = cell->field_pats[f].field_name;
                                fname_count += 1u;
                            }
                        }
                    }
                    sub_arity = fname_count;
                } else if (vi->vkind == MB_DM_VAR_TUPLE) {
                    sub_arity = vi->tuple_arity;
                }

                mb_dm_buf_init(&mid_sb);
                mb_dm_buf_puts(&mid_sb, ".data.");
                mb_dm_buf_puts(&mid_sb, vi->variant_name != NULL ? vi->variant_name : "v");
                if (mid_sb.oom) { mc->arena.oom = true; }
                mid_str = arena_strndup(&mc->arena, mb_dm_buf_cstr(&mid_sb), mid_sb.len);
                mb_dm_buf_free(&mid_sb);

                for (r = 0u; r < em.row_count; r += 1u) {
                    const MbDmPat *cell = em.rows[r].cells[c];
                    if (cell->kind == MB_DM_PAT_WILDCARD ||
                        (cell->kind == MB_DM_PAT_VARIANT && cell->tag_val == vi->tag_val)) {
                        match_rows += 1u;
                    }
                }

                memset(&sub, 0, sizeof(sub));
                sub.col_count = (em.col_count - 1u) + sub_arity;
                sub.row_count = match_rows;
                sub.after_guard_fail = em.after_guard_fail;
                sub.last_guard_arm = em.last_guard_arm;
                if (sub.col_count > 0u) {
                    size_t dst_c = sub_arity;
                    size_t src_c;
                    sub.cols = (DmCol *)arena_array(&mc->arena, sub.col_count, sizeof(DmCol));
                    if (sub.cols == NULL) { free(fnames); free(vars); return NULL; }
                    for (i = 0u; i < sub_arity; i += 1u) {
                        memset(&sub.cols[i], 0, sizeof(DmCol));
                        if (vi->vkind == MB_DM_VAR_TUPLE) {
                            sub.cols[i].expr = fmt_tuple_elem_expr(
                                mc, em.cols[c].expr, mid_str, i);
                        } else {
                            MbDmBuf fsb;
                            const char *dot_mid;
                            mb_dm_buf_init(&fsb);
                            mb_dm_buf_puts(&fsb, mid_str);
                            mb_dm_buf_putc(&fsb, '.');
                            if (fsb.oom) { mc->arena.oom = true; }
                            dot_mid = arena_strndup(&mc->arena, mb_dm_buf_cstr(&fsb), fsb.len);
                            mb_dm_buf_free(&fsb);
                            sub.cols[i].expr = fmt_member_expr(
                                mc, em.cols[c].expr, dot_mid, fnames[i]);
                        }
                    }
                    for (src_c = 0u; src_c < em.col_count; src_c += 1u) {
                        if (src_c != c) {
                            sub.cols[dst_c] = em.cols[src_c];
                            dst_c += 1u;
                        }
                    }
                }

                sub.rows = (DmRow *)arena_array(&mc->arena, match_rows, sizeof(DmRow));
                if (sub.rows == NULL) { free(fnames); free(vars); return NULL; }
                for (r = 0u; r < em.row_count; r += 1u) {
                    const MbDmPat *cell = em.rows[r].cells[c];
                    size_t dst_c = sub_arity;
                    size_t src_c;
                    if (cell->kind != MB_DM_PAT_WILDCARD &&
                        !(cell->kind == MB_DM_PAT_VARIANT && cell->tag_val == vi->tag_val)) {
                        continue;
                    }
                    sub.rows[dst_r] = em.rows[r];
                    if (sub.col_count > 0u) {
                        sub.rows[dst_r].cells = (const MbDmPat **)arena_array(
                            &mc->arena, sub.col_count, sizeof(const MbDmPat *));
                        if (sub.rows[dst_r].cells == NULL) { free(fnames); free(vars); return NULL; }
                        for (i = 0u; i < sub_arity; i += 1u) {
                            const MbDmPat *sp = mc->wildcard_singleton;
                            if (cell->kind == MB_DM_PAT_VARIANT) {
                                if (vi->vkind == MB_DM_VAR_TUPLE && i < cell->sub_pat_count) {
                                    sp = cell->sub_pats[i];
                                } else if (vi->vkind == MB_DM_VAR_STRUCT) {
                                    for (f = 0u; f < cell->field_pat_count; f += 1u) {
                                        if (cstr_eq(cell->field_pats[f].field_name, fnames[i])) {
                                            sp = cell->field_pats[f].pat;
                                            break;
                                        }
                                    }
                                }
                            }
                            sub.rows[dst_r].cells[i] = sp;
                        }
                        for (src_c = 0u; src_c < em.col_count; src_c += 1u) {
                            if (src_c != c) {
                                sub.rows[dst_r].cells[dst_c] = em.rows[r].cells[src_c];
                                dst_c += 1u;
                            }
                        }
                        peel_row_binds(mc, &sub.rows[dst_r], sub.cols, sub.col_count);
                    }
                    dst_r += 1u;
                }
                free(fnames);

                sw->tag_cases[v_idx].tag_val = vi->tag_val;
                sw->tag_cases[v_idx].variant_name = vi->variant_name;
                sw->tag_cases[v_idx].tag_c_expr = vi->tag_c_expr;
                sw->tag_cases[v_idx].target = compile_matrix(mc, &sub, depth + 1u);
            }

            /* Default branch if enum signature is incomplete */
            if (total_variants > 0u && var_count == (size_t)total_variants) {
                sw->default_target = NULL;
            } else {
                size_t wild_rows = 0u;
                for (r = 0u; r < em.row_count; r += 1u) {
                    if (em.rows[r].cells[c]->kind == MB_DM_PAT_WILDCARD) {
                        wild_rows += 1u;
                    }
                }
                if (wild_rows == 0u) {
                    MbDmBuf wsb;
                    const char *wmsg;
                    bool first_missing = true;
                    mb_dm_buf_init(&wsb);
                    mb_dm_buf_puts(&wsb, "non-exhaustive match: missing enum variant");
                    if (edesc != NULL) {
                        size_t ei;
                        mb_dm_buf_puts(&wsb, " ");
                        for (ei = 0u; ei < edesc->variant_count; ei += 1u) {
                            bool covered = false;
                            for (v_idx = 0u; v_idx < var_count; v_idx += 1u) {
                                if (vars[v_idx].tag_val == edesc->variants[ei].tag_val) {
                                    covered = true;
                                    break;
                                }
                            }
                            if (!covered) {
                                if (!first_missing) {
                                    mb_dm_buf_puts(&wsb, ", ");
                                }
                                first_missing = false;
                                mb_dm_buf_putc(&wsb, '\'');
                                if (edesc->enum_name != NULL) {
                                    mb_dm_buf_puts(&wsb, edesc->enum_name);
                                    mb_dm_buf_puts(&wsb, "::");
                                }
                                mb_dm_buf_puts(&wsb, edesc->variants[ei].name);
                                mb_dm_buf_putc(&wsb, '\'');
                            }
                        }
                    } else if (total_variants > 0u) {
                        uint32_t t;
                        mb_dm_buf_puts(&wsb, " tag ");
                        for (t = 0u; t < total_variants; t += 1u) {
                            bool covered = false;
                            for (v_idx = 0u; v_idx < var_count; v_idx += 1u) {
                                if (vars[v_idx].tag_val == t) {
                                    covered = true;
                                    break;
                                }
                            }
                            if (!covered) {
                                if (!first_missing) {
                                    mb_dm_buf_puts(&wsb, ", ");
                                }
                                first_missing = false;
                                mb_dm_buf_put_u64(&wsb, (uint64_t)t);
                            }
                        }
                    } else {
                        mb_dm_buf_puts(&wsb, " (wildcard '_' required)");
                    }
                    if (wsb.oom) { mc->arena.oom = true; }
                    wmsg = arena_strndup(&mc->arena, mb_dm_buf_cstr(&wsb), wsb.len);
                    mb_dm_buf_free(&wsb);
                    sw->default_target = make_fail_node(mc, wmsg);
                } else {
                    DmMatrix defm;
                    size_t dst_r = 0u, src_c, dst_c;
                    memset(&defm, 0, sizeof(defm));
                    defm.col_count = em.col_count - 1u;
                    defm.row_count = wild_rows;
                    defm.after_guard_fail = em.after_guard_fail;
                    defm.last_guard_arm = em.last_guard_arm;
                    if (defm.col_count > 0u) {
                        defm.cols = (DmCol *)arena_array(&mc->arena,
                                                         defm.col_count, sizeof(DmCol));
                        if (defm.cols == NULL) { free(vars); return NULL; }
                        dst_c = 0u;
                        for (src_c = 0u; src_c < em.col_count; src_c += 1u) {
                            if (src_c != c) {
                                defm.cols[dst_c] = em.cols[src_c];
                                dst_c += 1u;
                            }
                        }
                    }
                    defm.rows = (DmRow *)arena_array(&mc->arena, wild_rows, sizeof(DmRow));
                    if (defm.rows == NULL) { free(vars); return NULL; }
                    for (r = 0u; r < em.row_count; r += 1u) {
                        if (em.rows[r].cells[c]->kind != MB_DM_PAT_WILDCARD) {
                            continue;
                        }
                        defm.rows[dst_r] = em.rows[r];
                        if (defm.col_count > 0u) {
                            defm.rows[dst_r].cells = (const MbDmPat **)arena_array(
                                &mc->arena, defm.col_count, sizeof(const MbDmPat *));
                            if (defm.rows[dst_r].cells == NULL) { free(vars); return NULL; }
                            dst_c = 0u;
                            for (src_c = 0u; src_c < em.col_count; src_c += 1u) {
                                if (src_c != c) {
                                    defm.rows[dst_r].cells[dst_c] = em.rows[r].cells[src_c];
                                    dst_c += 1u;
                                }
                            }
                        } else {
                            defm.rows[dst_r].cells = NULL;
                        }
                        dst_r += 1u;
                    }
                    sw->default_target = compile_matrix(mc, &defm, depth + 1u);
                }
            }

            free(vars);
            return sw;
        }

        /* --- 4. BOOL (MB_DN_SWITCH_INT with int_is_bool=true) --- */
        if (p0->kind == MB_DM_PAT_BOOL) {
            bool seen_false = false, seen_true = false;
            bool order[2];
            size_t cnt = 0u, ci;
            MbDecisionNode *sw;

            for (r = 0u; r < em.row_count; r += 1u) {
                const MbDmPat *cell = em.rows[r].cells[c];
                if (cell->kind == MB_DM_PAT_BOOL) {
                    if (!cell->bool_val && !seen_false) {
                        seen_false = true;
                        order[cnt++] = false;
                    } else if (cell->bool_val && !seen_true) {
                        seen_true = true;
                        order[cnt++] = true;
                    }
                }
            }

            sw = alloc_node(mc, MB_DN_SWITCH_INT);
            if (sw == NULL) { return NULL; }
            sw->scrut_expr = em.cols[c].expr;
            sw->int_is_bool = true;
            sw->int_case_count = cnt;
            sw->int_cases = (MbDnIntCase *)arena_array(&mc->arena, cnt, sizeof(MbDnIntCase));
            if (sw->int_cases == NULL) { return NULL; }

            for (ci = 0u; ci < cnt; ci += 1u) {
                bool bv = order[ci];
                size_t match_rows = 0u, dst_r = 0u, src_c, dst_c;
                DmMatrix sub;
                for (r = 0u; r < em.row_count; r += 1u) {
                    const MbDmPat *cell = em.rows[r].cells[c];
                    if (cell->kind == MB_DM_PAT_WILDCARD ||
                        (cell->kind == MB_DM_PAT_BOOL && cell->bool_val == bv)) {
                        match_rows += 1u;
                    }
                }
                memset(&sub, 0, sizeof(sub));
                sub.col_count = em.col_count - 1u;
                sub.row_count = match_rows;
                sub.after_guard_fail = em.after_guard_fail;
                sub.last_guard_arm = em.last_guard_arm;
                if (sub.col_count > 0u) {
                    sub.cols = (DmCol *)arena_array(&mc->arena, sub.col_count, sizeof(DmCol));
                    if (sub.cols == NULL) { return NULL; }
                    dst_c = 0u;
                    for (src_c = 0u; src_c < em.col_count; src_c += 1u) {
                        if (src_c != c) {
                            sub.cols[dst_c++] = em.cols[src_c];
                        }
                    }
                }
                sub.rows = (DmRow *)arena_array(&mc->arena, match_rows, sizeof(DmRow));
                if (sub.rows == NULL) { return NULL; }
                for (r = 0u; r < em.row_count; r += 1u) {
                    const MbDmPat *cell = em.rows[r].cells[c];
                    if (cell->kind != MB_DM_PAT_WILDCARD &&
                        !(cell->kind == MB_DM_PAT_BOOL && cell->bool_val == bv)) {
                        continue;
                    }
                    sub.rows[dst_r] = em.rows[r];
                    if (sub.col_count > 0u) {
                        sub.rows[dst_r].cells = (const MbDmPat **)arena_array(
                            &mc->arena, sub.col_count, sizeof(const MbDmPat *));
                        if (sub.rows[dst_r].cells == NULL) { return NULL; }
                        dst_c = 0u;
                        for (src_c = 0u; src_c < em.col_count; src_c += 1u) {
                            if (src_c != c) {
                                sub.rows[dst_r].cells[dst_c++] = em.rows[r].cells[src_c];
                            }
                        }
                    } else {
                        sub.rows[dst_r].cells = NULL;
                    }
                    dst_r += 1u;
                }
                sw->int_cases[ci].int_val = bv ? 1 : 0;
                sw->int_cases[ci].is_bool = true;
                sw->int_cases[ci].target = compile_matrix(mc, &sub, depth + 1u);
            }

            if (seen_false && seen_true) {
                sw->default_target = NULL;
            } else {
                size_t wild_rows = 0u;
                for (r = 0u; r < em.row_count; r += 1u) {
                    if (em.rows[r].cells[c]->kind == MB_DM_PAT_WILDCARD) {
                        wild_rows += 1u;
                    }
                }
                if (wild_rows == 0u) {
                    sw->default_target = make_fail_node(
                        mc, seen_false
                                ? "non-exhaustive match: missing bool value 'true'"
                                : "non-exhaustive match: missing bool value 'false'");
                } else {
                    DmMatrix defm;
                    size_t dst_r = 0u, src_c, dst_c;
                    memset(&defm, 0, sizeof(defm));
                    defm.col_count = em.col_count - 1u;
                    defm.row_count = wild_rows;
                    defm.after_guard_fail = em.after_guard_fail;
                    defm.last_guard_arm = em.last_guard_arm;
                    if (defm.col_count > 0u) {
                        defm.cols = (DmCol *)arena_array(&mc->arena,
                                                         defm.col_count, sizeof(DmCol));
                        if (defm.cols == NULL) { return NULL; }
                        dst_c = 0u;
                        for (src_c = 0u; src_c < em.col_count; src_c += 1u) {
                            if (src_c != c) {
                                defm.cols[dst_c++] = em.cols[src_c];
                            }
                        }
                    }
                    defm.rows = (DmRow *)arena_array(&mc->arena, wild_rows, sizeof(DmRow));
                    if (defm.rows == NULL) { return NULL; }
                    for (r = 0u; r < em.row_count; r += 1u) {
                        if (em.rows[r].cells[c]->kind != MB_DM_PAT_WILDCARD) {
                            continue;
                        }
                        defm.rows[dst_r] = em.rows[r];
                        if (defm.col_count > 0u) {
                            defm.rows[dst_r].cells = (const MbDmPat **)arena_array(
                                &mc->arena, defm.col_count, sizeof(const MbDmPat *));
                            if (defm.rows[dst_r].cells == NULL) { return NULL; }
                            dst_c = 0u;
                            for (src_c = 0u; src_c < em.col_count; src_c += 1u) {
                                if (src_c != c) {
                                    defm.rows[dst_r].cells[dst_c++] = em.rows[r].cells[src_c];
                                }
                            }
                        } else {
                            defm.rows[dst_r].cells = NULL;
                        }
                        dst_r += 1u;
                    }
                    sw->default_target = compile_matrix(mc, &defm, depth + 1u);
                }
            }
            return sw;
        }

        /* --- 5. RANGE (MB_DN_RANGE_CHECK) --- */
        if (p0->kind == MB_DM_PAT_RANGE) {
            bool is_u = p0->range_is_unsigned || p0->range_is_char;
            bool is_ch = p0->range_is_char;
            int64_t lo_i = 0, hi_i = 0;
            uint64_t lo_u = 0u, hi_u = 0u;
            bool valid;

            if (is_u) {
                valid = norm_range_u64(p0, &lo_u, &hi_u);
            } else {
                valid = norm_range_i64(p0, &lo_i, &hi_i);
            }
            if (!valid) {
                /* Empty range: diagnose & drop row 0 */
                DmMatrix rest = em;
                add_diag(mc, MB_DM_DIAG_EMPTY_RANGE, em.rows[0].arm_idx,
                         "empty range pattern matches no values");
                rest.rows = (em.row_count > 1u) ? &em.rows[1] : NULL;
                rest.row_count = em.row_count - 1u;
                return compile_matrix(mc, &rest, depth + 1u);
            }

            /* Check if range covers entire known finite domain of column `c` */
            if (em.cols[c].has_bounds && em.cols[c].is_unsigned == is_u) {
                bool covers_all = is_u
                    ? (lo_u <= em.cols[c].min_u && hi_u >= em.cols[c].max_u)
                    : (lo_i <= em.cols[c].min_i && hi_i >= em.cols[c].max_i);
                if (covers_all) {
                    /* Unconditionally matches row 0 on column `c`! */
                    DmMatrix uncond = clone_matrix_arena(mc, &em);
                    if (mc->arena.oom) { return NULL; }
                    uncond.rows[0].cells[c] = mc->wildcard_singleton;
                    return compile_matrix(mc, &uncond, depth + 1u);
                }
                /* Clamp range to current finite domain */
                if (is_u) {
                    if (hi_u < em.cols[c].min_u || lo_u > em.cols[c].max_u) {
                        DmMatrix rest = em;
                        rest.rows = (em.row_count > 1u) ? &em.rows[1] : NULL;
                        rest.row_count = em.row_count - 1u;
                        return compile_matrix(mc, &rest, depth + 1u);
                    }
                    if (lo_u < em.cols[c].min_u) { lo_u = em.cols[c].min_u; }
                    if (hi_u > em.cols[c].max_u) { hi_u = em.cols[c].max_u; }
                } else {
                    if (hi_i < em.cols[c].min_i || lo_i > em.cols[c].max_i) {
                        DmMatrix rest = em;
                        rest.rows = (em.row_count > 1u) ? &em.rows[1] : NULL;
                        rest.row_count = em.row_count - 1u;
                        return compile_matrix(mc, &rest, depth + 1u);
                    }
                    if (lo_i < em.cols[c].min_i) { lo_i = em.cols[c].min_i; }
                    if (hi_i > em.cols[c].max_i) { hi_i = em.cols[c].max_i; }
                }
            }

            {
                MbDecisionNode *rc = alloc_node(mc, MB_DN_RANGE_CHECK);
                if (rc == NULL) { return NULL; }
                DmMatrix in_m, out_m;
                DmRow *in_rows = (DmRow *)arena_array(&mc->arena, em.row_count, sizeof(DmRow));
                if (in_rows == NULL) { return NULL; }
                size_t in_cnt = 0u;
                /* out_rows can have up to 2*row_count if a range splits around a hole */
                DmRow *out_rows = (DmRow *)arena_array(&mc->arena,
                                                       em.row_count, sizeof(DmRow[2]));
                if (out_rows == NULL) { return NULL; }
                size_t out_cnt = 0u;

                rc->scrut_expr = em.cols[c].expr;
                rc->range_lo_i = lo_i;
                rc->range_hi_i = hi_i;
                rc->range_lo_u = lo_u;
                rc->range_hi_u = hi_u;
                rc->range_is_unsigned = is_u;
                rc->range_is_char = is_ch;

                for (r = 0u; r < em.row_count; r += 1u) {
                    const MbDmPat *cell = em.rows[r].cells[c];
                    if (cell->kind == MB_DM_PAT_WILDCARD) {
                        in_rows[in_cnt++] = em.rows[r];
                        out_rows[out_cnt++] = em.rows[r];
                    } else if (cell->kind == MB_DM_PAT_INT || cell->kind == MB_DM_PAT_CHAR) {
                        bool inside;
                        if (is_u) {
                            uint64_t v = (cell->kind == MB_DM_PAT_CHAR)
                                ? (uint64_t)cell->char_val
                                : (cell->is_unsigned ? cell->uint_val : (uint64_t)cell->int_val);
                            inside = (v >= lo_u && v <= hi_u);
                        } else {
                            int64_t v = (cell->kind == MB_DM_PAT_CHAR)
                                ? (int64_t)cell->char_val
                                : cell->int_val;
                            inside = (v >= lo_i && v <= hi_i);
                        }
                        if (inside) {
                            DmRow nr = em.rows[r];
                            bool single = is_u ? (lo_u == hi_u) : (lo_i == hi_i);
                            if (single) {
                                nr.cells = (const MbDmPat **)arena_array(
                                    &mc->arena, em.col_count, sizeof(const MbDmPat *));
                                if (nr.cells == NULL) { return NULL; }
                                memcpy(nr.cells, em.rows[r].cells,
                                       em.col_count * sizeof(const MbDmPat *));
                                nr.cells[c] = mc->wildcard_singleton;
                            }
                            in_rows[in_cnt++] = nr;
                        } else {
                            out_rows[out_cnt++] = em.rows[r];
                        }
                    } else if (cell->kind == MB_DM_PAT_RANGE) {
                        if (is_u) {
                            uint64_t rlo = 0u, rhi = 0u;
                            if (!norm_range_u64(cell, &rlo, &rhi)) {
                                continue;
                            }
                            /* Intersection with [lo_u, hi_u] */
                            if (rlo <= hi_u && rhi >= lo_u) {
                                uint64_t ilo = rlo > lo_u ? rlo : lo_u;
                                uint64_t ihi = rhi < hi_u ? rhi : hi_u;
                                DmRow nr = em.rows[r];
                                nr.cells = (const MbDmPat **)arena_array(
                                    &mc->arena, em.col_count, sizeof(const MbDmPat *));
                                if (nr.cells == NULL) { return NULL; }
                                memcpy(nr.cells, em.rows[r].cells,
                                       em.col_count * sizeof(const MbDmPat *));
                                if (ilo == lo_u && ihi == hi_u) {
                                    nr.cells[c] = mc->wildcard_singleton;
                                } else {
                                    nr.cells[c] = is_ch
                                        ? mb_pat_range_char(mc, (uint32_t)ilo, (uint32_t)ihi, true)
                                        : mb_pat_range_u64(mc, ilo, ihi, true);
                                }
                                in_rows[in_cnt++] = nr;
                            }
                            /* Difference [rlo, rhi] \ [lo_u, hi_u] */
                            if (rlo < lo_u) {
                                uint64_t lhi = (rhi < lo_u) ? rhi : (lo_u - 1u);
                                DmRow nr = em.rows[r];
                                nr.cells = (const MbDmPat **)arena_array(
                                    &mc->arena, em.col_count, sizeof(const MbDmPat *));
                                if (nr.cells == NULL) { return NULL; }
                                memcpy(nr.cells, em.rows[r].cells,
                                       em.col_count * sizeof(const MbDmPat *));
                                nr.cells[c] = is_ch
                                    ? mb_pat_range_char(mc, (uint32_t)rlo, (uint32_t)lhi, true)
                                    : mb_pat_range_u64(mc, rlo, lhi, true);
                                out_rows[out_cnt++] = nr;
                            }
                            if (rhi > hi_u) {
                                uint64_t rlo2 = (rlo > hi_u) ? rlo : (hi_u + 1u);
                                DmRow nr = em.rows[r];
                                nr.cells = (const MbDmPat **)arena_array(
                                    &mc->arena, em.col_count, sizeof(const MbDmPat *));
                                if (nr.cells == NULL) { return NULL; }
                                memcpy(nr.cells, em.rows[r].cells,
                                       em.col_count * sizeof(const MbDmPat *));
                                nr.cells[c] = is_ch
                                    ? mb_pat_range_char(mc, (uint32_t)rlo2, (uint32_t)rhi, true)
                                    : mb_pat_range_u64(mc, rlo2, rhi, true);
                                out_rows[out_cnt++] = nr;
                            }
                        } else {
                            int64_t rlo = 0, rhi = 0;
                            if (!norm_range_i64(cell, &rlo, &rhi)) {
                                continue;
                            }
                            if (rlo <= hi_i && rhi >= lo_i) {
                                int64_t ilo = rlo > lo_i ? rlo : lo_i;
                                int64_t ihi = rhi < hi_i ? rhi : hi_i;
                                DmRow nr = em.rows[r];
                                nr.cells = (const MbDmPat **)arena_array(
                                    &mc->arena, em.col_count, sizeof(const MbDmPat *));
                                if (nr.cells == NULL) { return NULL; }
                                memcpy(nr.cells, em.rows[r].cells,
                                       em.col_count * sizeof(const MbDmPat *));
                                if (ilo == lo_i && ihi == hi_i) {
                                    nr.cells[c] = mc->wildcard_singleton;
                                } else {
                                    nr.cells[c] = mb_pat_range_i64(mc, ilo, ihi, true);
                                }
                                in_rows[in_cnt++] = nr;
                            }
                            if (rlo < lo_i) {
                                int64_t lhi = (rhi < lo_i) ? rhi : (lo_i - 1);
                                DmRow nr = em.rows[r];
                                nr.cells = (const MbDmPat **)arena_array(
                                    &mc->arena, em.col_count, sizeof(const MbDmPat *));
                                if (nr.cells == NULL) { return NULL; }
                                memcpy(nr.cells, em.rows[r].cells,
                                       em.col_count * sizeof(const MbDmPat *));
                                nr.cells[c] = mb_pat_range_i64(mc, rlo, lhi, true);
                                out_rows[out_cnt++] = nr;
                            }
                            if (rhi > hi_i) {
                                int64_t rlo2 = (rlo > hi_i) ? rlo : (hi_i + 1);
                                DmRow nr = em.rows[r];
                                nr.cells = (const MbDmPat **)arena_array(
                                    &mc->arena, em.col_count, sizeof(const MbDmPat *));
                                if (nr.cells == NULL) { return NULL; }
                                memcpy(nr.cells, em.rows[r].cells,
                                       em.col_count * sizeof(const MbDmPat *));
                                nr.cells[c] = mb_pat_range_i64(mc, rlo2, rhi, true);
                                out_rows[out_cnt++] = nr;
                            }
                        }
                    }
                }

                /* Build in_range matrix with tightened finite bounds */
                in_m = em;
                in_m.cols = (DmCol *)arena_array(&mc->arena, em.col_count, sizeof(DmCol));
                if (in_m.cols == NULL) { return NULL; }
                memcpy(in_m.cols, em.cols, em.col_count * sizeof(DmCol));
                in_m.cols[c].has_bounds = true;
                in_m.cols[c].is_unsigned = is_u;
                in_m.cols[c].min_i = lo_i;
                in_m.cols[c].max_i = hi_i;
                in_m.cols[c].min_u = lo_u;
                in_m.cols[c].max_u = hi_u;
                in_m.rows = in_rows;
                in_m.row_count = in_cnt;
                rc->in_range = compile_matrix(mc, &in_m, depth + 1u);

                /* Build out_of_range matrix, narrowing finite bounds if range touches an edge */
                out_m = em;
                out_m.cols = (DmCol *)arena_array(&mc->arena, em.col_count, sizeof(DmCol));
                if (out_m.cols == NULL) { return NULL; }
                memcpy(out_m.cols, em.cols, em.col_count * sizeof(DmCol));
                if (out_m.cols[c].has_bounds && out_m.cols[c].is_unsigned == is_u) {
                    if (is_u) {
                        if (lo_u == out_m.cols[c].min_u && hi_u < out_m.cols[c].max_u) {
                            out_m.cols[c].min_u = hi_u + 1u;
                        } else if (hi_u == out_m.cols[c].max_u && lo_u > out_m.cols[c].min_u) {
                            out_m.cols[c].max_u = lo_u - 1u;
                        }
                    } else {
                        if (lo_i == out_m.cols[c].min_i && hi_i < out_m.cols[c].max_i) {
                            out_m.cols[c].min_i = hi_i + 1;
                        } else if (hi_i == out_m.cols[c].max_i && lo_i > out_m.cols[c].min_i) {
                            out_m.cols[c].max_i = lo_i - 1;
                        }
                    }
                }
                out_m.rows = out_rows;
                out_m.row_count = out_cnt;
                if (out_cnt == 0u) {
                    rc->out_of_range = make_fail_node(
                        mc, is_ch
                                ? "non-exhaustive match: uncovered char values (wildcard '_' required)"
                                : "non-exhaustive match: uncovered integer/range values (wildcard '_' required)");
                } else {
                    rc->out_of_range = compile_matrix(mc, &out_m, depth + 1u);
                }
                return rc;
            }
        }

        /* --- 6. INT / CHAR LITERAL (MB_DN_SWITCH_INT) --- */
        if (p0->kind == MB_DM_PAT_INT || p0->kind == MB_DM_PAT_CHAR) {
            bool is_ch = (p0->kind == MB_DM_PAT_CHAR);
            bool is_u = is_ch || p0->is_unsigned;
            typedef struct IntKey {
                int64_t iv;
                uint64_t uv;
            } IntKey;
            IntKey *keys = NULL;
            size_t key_count = 0u, key_cap = 0u, ki;
            MbDecisionNode *sw;

            /* Collect distinct literals appearing before the first RANGE row */
            for (r = 0u; r < em.row_count; r += 1u) {
                const MbDmPat *cell = em.rows[r].cells[c];
                if (cell->kind == MB_DM_PAT_RANGE) {
                    break;
                }
                if (cell->kind != MB_DM_PAT_INT && cell->kind != MB_DM_PAT_CHAR) {
                    continue;
                }
                {
                    int64_t iv = (cell->kind == MB_DM_PAT_CHAR) ? (int64_t)cell->char_val : cell->int_val;
                    uint64_t uv = (cell->kind == MB_DM_PAT_CHAR)
                        ? (uint64_t)cell->char_val
                        : (cell->is_unsigned ? cell->uint_val : (uint64_t)cell->int_val);
                    bool seen = false;
                    for (ki = 0u; ki < key_count; ki += 1u) {
                        if (is_u ? (keys[ki].uv == uv) : (keys[ki].iv == iv)) {
                            seen = true;
                            break;
                        }
                    }
                    if (!seen) {
                        if (key_count >= key_cap) {
                            size_t ncap = grow_capacity(key_cap, 8u, sizeof(IntKey));
                            IntKey *arr = ncap == 0u ? NULL : (IntKey *)realloc(keys, ncap * sizeof(IntKey));
                            if (arr == NULL) {
                                free(keys);
                                mc->arena.oom = true;
                                return NULL;
                            }
                            keys = arr;
                            key_cap = ncap;
                        }
                        keys[key_count].iv = iv;
                        keys[key_count].uv = uv;
                        key_count += 1u;
                    }
                }
            }

            sw = alloc_node(mc, MB_DN_SWITCH_INT);
            if (sw == NULL) { free(keys); return NULL; }
            sw->scrut_expr = em.cols[c].expr;
            sw->int_is_unsigned = is_u;
            sw->int_is_char = is_ch;
            sw->int_case_count = key_count;
            sw->int_cases = (MbDnIntCase *)arena_array(&mc->arena,
                                                       key_count, sizeof(MbDnIntCase));
            if (sw->int_cases == NULL) { free(keys); return NULL; }

            for (ki = 0u; ki < key_count; ki += 1u) {
                size_t match_rows = 0u, dst_r = 0u, src_c, dst_c;
                DmMatrix sub;
                for (r = 0u; r < em.row_count; r += 1u) {
                    const MbDmPat *cell = em.rows[r].cells[c];
                    bool hit = false;
                    if (cell->kind == MB_DM_PAT_WILDCARD) {
                        hit = true;
                    } else if (cell->kind == MB_DM_PAT_INT || cell->kind == MB_DM_PAT_CHAR) {
                        if (is_u) {
                            uint64_t uv = (cell->kind == MB_DM_PAT_CHAR)
                                ? (uint64_t)cell->char_val
                                : (cell->is_unsigned ? cell->uint_val : (uint64_t)cell->int_val);
                            hit = (uv == keys[ki].uv);
                        } else {
                            hit = (cell->int_val == keys[ki].iv);
                        }
                    } else if (cell->kind == MB_DM_PAT_RANGE) {
                        if (is_u) {
                            uint64_t rlo = 0u, rhi = 0u;
                            if (norm_range_u64(cell, &rlo, &rhi) &&
                                keys[ki].uv >= rlo && keys[ki].uv <= rhi) {
                                hit = true;
                            }
                        } else {
                            int64_t rlo = 0, rhi = 0;
                            if (norm_range_i64(cell, &rlo, &rhi) &&
                                keys[ki].iv >= rlo && keys[ki].iv <= rhi) {
                                hit = true;
                            }
                        }
                    }
                    if (hit) {
                        match_rows += 1u;
                    }
                }

                memset(&sub, 0, sizeof(sub));
                sub.col_count = em.col_count - 1u;
                sub.row_count = match_rows;
                sub.after_guard_fail = em.after_guard_fail;
                sub.last_guard_arm = em.last_guard_arm;
                if (sub.col_count > 0u) {
                    sub.cols = (DmCol *)arena_array(&mc->arena, sub.col_count, sizeof(DmCol));
                    if (sub.cols == NULL) { free(keys); return NULL; }
                    dst_c = 0u;
                    for (src_c = 0u; src_c < em.col_count; src_c += 1u) {
                        if (src_c != c) {
                            sub.cols[dst_c++] = em.cols[src_c];
                        }
                    }
                }
                sub.rows = (DmRow *)arena_array(&mc->arena, match_rows, sizeof(DmRow));
                if (sub.rows == NULL) { free(keys); return NULL; }
                for (r = 0u; r < em.row_count; r += 1u) {
                    const MbDmPat *cell = em.rows[r].cells[c];
                    bool hit = false;
                    if (cell->kind == MB_DM_PAT_WILDCARD) {
                        hit = true;
                    } else if (cell->kind == MB_DM_PAT_INT || cell->kind == MB_DM_PAT_CHAR) {
                        if (is_u) {
                            uint64_t uv = (cell->kind == MB_DM_PAT_CHAR)
                                ? (uint64_t)cell->char_val
                                : (cell->is_unsigned ? cell->uint_val : (uint64_t)cell->int_val);
                            hit = (uv == keys[ki].uv);
                        } else {
                            hit = (cell->int_val == keys[ki].iv);
                        }
                    } else if (cell->kind == MB_DM_PAT_RANGE) {
                        if (is_u) {
                            uint64_t rlo = 0u, rhi = 0u;
                            if (norm_range_u64(cell, &rlo, &rhi) &&
                                keys[ki].uv >= rlo && keys[ki].uv <= rhi) {
                                hit = true;
                            }
                        } else {
                            int64_t rlo = 0, rhi = 0;
                            if (norm_range_i64(cell, &rlo, &rhi) &&
                                keys[ki].iv >= rlo && keys[ki].iv <= rhi) {
                                hit = true;
                            }
                        }
                    }
                    if (!hit) {
                        continue;
                    }
                    sub.rows[dst_r] = em.rows[r];
                    if (sub.col_count > 0u) {
                        sub.rows[dst_r].cells = (const MbDmPat **)arena_array(
                            &mc->arena, sub.col_count, sizeof(const MbDmPat *));
                        if (sub.rows[dst_r].cells == NULL) { free(keys); return NULL; }
                        dst_c = 0u;
                        for (src_c = 0u; src_c < em.col_count; src_c += 1u) {
                            if (src_c != c) {
                                sub.rows[dst_r].cells[dst_c++] = em.rows[r].cells[src_c];
                            }
                        }
                    } else {
                        sub.rows[dst_r].cells = NULL;
                    }
                    dst_r += 1u;
                }

                sw->int_cases[ki].int_val = keys[ki].iv;
                sw->int_cases[ki].uint_val = keys[ki].uv;
                sw->int_cases[ki].is_unsigned = is_u;
                sw->int_cases[ki].is_char = is_ch;
                sw->int_cases[ki].target = compile_matrix(mc, &sub, depth + 1u);
            }

            /* Build default matrix (keeping rows NOT solely matching switched keys) */
            {
                bool domain_covered = false;
                if (em.cols[c].has_bounds && em.cols[c].is_unsigned == is_u) {
                    if (is_u) {
                        uint64_t span = em.cols[c].max_u - em.cols[c].min_u;
                        if (span < UINT64_MAX && (uint64_t)key_count >= span + 1u) {
                            /* Verify every value in [min_u, max_u] is in keys */
                            uint64_t v;
                            domain_covered = true;
                            for (v = em.cols[c].min_u; ; v += 1u) {
                                bool found_v = false;
                                for (ki = 0u; ki < key_count; ki += 1u) {
                                    if (keys[ki].uv == v) {
                                        found_v = true;
                                        break;
                                    }
                                }
                                if (!found_v) {
                                    domain_covered = false;
                                    break;
                                }
                                if (v == em.cols[c].max_u) {
                                    break;
                                }
                            }
                        }
                    } else {
                        uint64_t span = (uint64_t)em.cols[c].max_i - (uint64_t)em.cols[c].min_i;
                        if (span < UINT64_MAX && (uint64_t)key_count >= span + 1u) {
                            int64_t v;
                            domain_covered = true;
                            for (v = em.cols[c].min_i; ; v += 1) {
                                bool found_v = false;
                                for (ki = 0u; ki < key_count; ki += 1u) {
                                    if (keys[ki].iv == v) {
                                        found_v = true;
                                        break;
                                    }
                                }
                                if (!found_v) {
                                    domain_covered = false;
                                    break;
                                }
                                if (v == em.cols[c].max_i) {
                                    break;
                                }
                            }
                        }
                    }
                }

                if (domain_covered) {
                    sw->default_target = NULL;
                } else {
                    DmRow *def_rows = (DmRow *)arena_array(&mc->arena,
                                                           em.row_count, sizeof(DmRow));
                    if (def_rows == NULL) { free(keys); return NULL; }
                    size_t def_cnt = 0u;
                    for (r = 0u; r < em.row_count; r += 1u) {
                        const MbDmPat *cell = em.rows[r].cells[c];
                        if (cell->kind == MB_DM_PAT_INT || cell->kind == MB_DM_PAT_CHAR) {
                            bool in_keys = false;
                            for (ki = 0u; ki < key_count; ki += 1u) {
                                if (is_u) {
                                    uint64_t uv = (cell->kind == MB_DM_PAT_CHAR)
                                        ? (uint64_t)cell->char_val
                                        : (cell->is_unsigned ? cell->uint_val : (uint64_t)cell->int_val);
                                    if (keys[ki].uv == uv) {
                                        in_keys = true;
                                        break;
                                    }
                                } else if (keys[ki].iv == cell->int_val) {
                                    in_keys = true;
                                    break;
                                }
                            }
                            if (in_keys) {
                                continue;
                            }
                        }
                        def_rows[def_cnt++] = em.rows[r];
                    }
                    if (def_cnt == 0u) {
                        sw->default_target = make_fail_node(
                            mc, is_ch
                                    ? "non-exhaustive match: uncovered char values (wildcard '_' required)"
                                    : "non-exhaustive match: uncovered integer values (wildcard '_' required)");
                    } else {
                        DmMatrix defm = em;
                        defm.cols = (DmCol *)arena_array(&mc->arena, em.col_count, sizeof(DmCol));
                        if (defm.cols == NULL) { free(keys); return NULL; }
                        memcpy(defm.cols, em.cols, em.col_count * sizeof(DmCol));
                        if (defm.cols[c].has_bounds && defm.cols[c].is_unsigned == is_u) {
                            bool shrunk;
                            do {
                                shrunk = false;
                                for (ki = 0u; ki < key_count; ki += 1u) {
                                    if (is_u) {
                                        if (keys[ki].uv == defm.cols[c].min_u &&
                                            defm.cols[c].min_u < defm.cols[c].max_u) {
                                            defm.cols[c].min_u += 1u;
                                            shrunk = true;
                                        } else if (keys[ki].uv == defm.cols[c].max_u &&
                                                   defm.cols[c].max_u > defm.cols[c].min_u) {
                                            defm.cols[c].max_u -= 1u;
                                            shrunk = true;
                                        }
                                    } else {
                                        if (keys[ki].iv == defm.cols[c].min_i &&
                                            defm.cols[c].min_i < defm.cols[c].max_i) {
                                            defm.cols[c].min_i += 1;
                                            shrunk = true;
                                        } else if (keys[ki].iv == defm.cols[c].max_i &&
                                                   defm.cols[c].max_i > defm.cols[c].min_i) {
                                            defm.cols[c].max_i -= 1;
                                            shrunk = true;
                                        }
                                    }
                                }
                            } while (shrunk);
                        }
                        defm.rows = def_rows;
                        defm.row_count = def_cnt;
                        sw->default_target = compile_matrix(mc, &defm, depth + 1u);
                    }
                }
            }
            free(keys);
            return sw;
        }

        /* --- 7. STRING LITERAL (MB_DN_SWITCH_STR) --- */
        if (p0->kind == MB_DM_PAT_STR) {
            typedef struct StrKey {
                const char *s;
                size_t len;
            } StrKey;
            StrKey *keys = NULL;
            size_t key_count = 0u, key_cap = 0u, ki;
            MbDecisionNode *sw;

            for (r = 0u; r < em.row_count; r += 1u) {
                const MbDmPat *cell = em.rows[r].cells[c];
                bool seen = false;
                if (cell->kind != MB_DM_PAT_STR) {
                    continue;
                }
                for (ki = 0u; ki < key_count; ki += 1u) {
                    if (keys[ki].len == cell->str_len &&
                        (keys[ki].len == 0u || memcmp(keys[ki].s, cell->str_val, keys[ki].len) == 0)) {
                        seen = true;
                        break;
                    }
                }
                if (!seen) {
                    if (key_count >= key_cap) {
                        size_t ncap = grow_capacity(key_cap, 8u, sizeof(StrKey));
                        StrKey *arr = ncap == 0u ? NULL : (StrKey *)realloc(keys, ncap * sizeof(StrKey));
                        if (arr == NULL) {
                            free(keys);
                            mc->arena.oom = true;
                            return NULL;
                        }
                        keys = arr;
                        key_cap = ncap;
                    }
                    keys[key_count].s = cell->str_val;
                    keys[key_count].len = cell->str_len;
                    key_count += 1u;
                }
            }

            sw = alloc_node(mc, MB_DN_SWITCH_STR);
            if (sw == NULL) { free(keys); return NULL; }
            sw->scrut_expr = em.cols[c].expr;
            sw->str_case_count = key_count;
            sw->str_cases = (MbDnStrCase *)arena_array(&mc->arena,
                                                       key_count, sizeof(MbDnStrCase));
            if (sw->str_cases == NULL) { free(keys); return NULL; }

            for (ki = 0u; ki < key_count; ki += 1u) {
                size_t match_rows = 0u, dst_r = 0u, src_c, dst_c;
                DmMatrix sub;
                for (r = 0u; r < em.row_count; r += 1u) {
                    const MbDmPat *cell = em.rows[r].cells[c];
                    if (cell->kind == MB_DM_PAT_WILDCARD ||
                        (cell->kind == MB_DM_PAT_STR && cell->str_len == keys[ki].len &&
                         (keys[ki].len == 0u ||
                          memcmp(cell->str_val, keys[ki].s, keys[ki].len) == 0))) {
                        match_rows += 1u;
                    }
                }
                memset(&sub, 0, sizeof(sub));
                sub.col_count = em.col_count - 1u;
                sub.row_count = match_rows;
                sub.after_guard_fail = em.after_guard_fail;
                sub.last_guard_arm = em.last_guard_arm;
                if (sub.col_count > 0u) {
                    sub.cols = (DmCol *)arena_array(&mc->arena, sub.col_count, sizeof(DmCol));
                    if (sub.cols == NULL) { free(keys); return NULL; }
                    dst_c = 0u;
                    for (src_c = 0u; src_c < em.col_count; src_c += 1u) {
                        if (src_c != c) {
                            sub.cols[dst_c++] = em.cols[src_c];
                        }
                    }
                }
                sub.rows = (DmRow *)arena_array(&mc->arena, match_rows, sizeof(DmRow));
                if (sub.rows == NULL) { free(keys); return NULL; }
                for (r = 0u; r < em.row_count; r += 1u) {
                    const MbDmPat *cell = em.rows[r].cells[c];
                    if (cell->kind != MB_DM_PAT_WILDCARD &&
                        !(cell->kind == MB_DM_PAT_STR && cell->str_len == keys[ki].len &&
                          (keys[ki].len == 0u ||
                           memcmp(cell->str_val, keys[ki].s, keys[ki].len) == 0))) {
                        continue;
                    }
                    sub.rows[dst_r] = em.rows[r];
                    if (sub.col_count > 0u) {
                        sub.rows[dst_r].cells = (const MbDmPat **)arena_array(
                            &mc->arena, sub.col_count, sizeof(const MbDmPat *));
                        if (sub.rows[dst_r].cells == NULL) { free(keys); return NULL; }
                        dst_c = 0u;
                        for (src_c = 0u; src_c < em.col_count; src_c += 1u) {
                            if (src_c != c) {
                                sub.rows[dst_r].cells[dst_c++] = em.rows[r].cells[src_c];
                            }
                        }
                    } else {
                        sub.rows[dst_r].cells = NULL;
                    }
                    dst_r += 1u;
                }
                sw->str_cases[ki].str_val = keys[ki].s;
                sw->str_cases[ki].str_len = keys[ki].len;
                sw->str_cases[ki].target = compile_matrix(mc, &sub, depth + 1u);
            }

            /* Default branch for strings */
            {
                size_t wild_rows = 0u;
                for (r = 0u; r < em.row_count; r += 1u) {
                    if (em.rows[r].cells[c]->kind == MB_DM_PAT_WILDCARD) {
                        wild_rows += 1u;
                    }
                }
                if (wild_rows == 0u) {
                    sw->default_target = make_fail_node(
                        mc, "non-exhaustive match: uncovered string values (wildcard '_' required)");
                } else {
                    DmMatrix defm;
                    size_t dst_r = 0u, src_c, dst_c;
                    memset(&defm, 0, sizeof(defm));
                    defm.col_count = em.col_count - 1u;
                    defm.row_count = wild_rows;
                    defm.after_guard_fail = em.after_guard_fail;
                    defm.last_guard_arm = em.last_guard_arm;
                    if (defm.col_count > 0u) {
                        defm.cols = (DmCol *)arena_array(&mc->arena,
                                                         defm.col_count, sizeof(DmCol));
                        if (defm.cols == NULL) { free(keys); return NULL; }
                        dst_c = 0u;
                        for (src_c = 0u; src_c < em.col_count; src_c += 1u) {
                            if (src_c != c) {
                                defm.cols[dst_c++] = em.cols[src_c];
                            }
                        }
                    }
                    defm.rows = (DmRow *)arena_array(&mc->arena, wild_rows, sizeof(DmRow));
                    if (defm.rows == NULL) { free(keys); return NULL; }
                    for (r = 0u; r < em.row_count; r += 1u) {
                        if (em.rows[r].cells[c]->kind != MB_DM_PAT_WILDCARD) {
                            continue;
                        }
                        defm.rows[dst_r] = em.rows[r];
                        if (defm.col_count > 0u) {
                            defm.rows[dst_r].cells = (const MbDmPat **)arena_array(
                                &mc->arena, defm.col_count, sizeof(const MbDmPat *));
                            if (defm.rows[dst_r].cells == NULL) { free(keys); return NULL; }
                            dst_c = 0u;
                            for (src_c = 0u; src_c < em.col_count; src_c += 1u) {
                                if (src_c != c) {
                                    defm.rows[dst_r].cells[dst_c++] = em.rows[r].cells[src_c];
                                }
                            }
                        } else {
                            defm.rows[dst_r].cells = NULL;
                        }
                        dst_r += 1u;
                    }
                    sw->default_target = compile_matrix(mc, &defm, depth + 1u);
                }
            }
            free(keys);
            return sw;
        }

        /* --- 8. SLICE PATTERNS (MB_DN_SLICE_LEN) --- */
        if (p0->kind == MB_DM_PAT_SLICE) {
            const DmCol *scol = &em.cols[c];
            size_t min_req = p0->slice_prefix_count + p0->slice_suffix_count;
            bool exact_known = scol->slice_has_max && (scol->slice_min_len == scol->slice_max_len);
            bool already_satisfied = false;

            if (!p0->slice_has_rest) {
                if (col_slice_len_excluded(scol, min_req)) {
                    /* Impossible given current slice bounds -> drop row 0 */
                    DmMatrix rest = em;
                    rest.rows = (em.row_count > 1u) ? &em.rows[1] : NULL;
                    rest.row_count = em.row_count - 1u;
                    return compile_matrix(mc, &rest, depth + 1u);
                }
                if (exact_known && scol->slice_min_len == min_req) {
                    already_satisfied = true;
                }
            } else {
                if (scol->slice_has_max && min_req > scol->slice_max_len) {
                    DmMatrix rest = em;
                    rest.rows = (em.row_count > 1u) ? &em.rows[1] : NULL;
                    rest.row_count = em.row_count - 1u;
                    return compile_matrix(mc, &rest, depth + 1u);
                }
                if (min_req <= scol->slice_min_len) {
                    already_satisfied = true;
                }
            }

            if (already_satisfied) {
                /* Expand row 0's slice pattern into prefix/suffix element columns + rest binding */
                size_t extra_cols = p0->slice_prefix_count + p0->slice_suffix_count;
                DmMatrix sub;
                size_t k;

                memset(&sub, 0, sizeof(sub));
                sub.col_count = em.col_count + extra_cols;
                sub.row_count = em.row_count;
                sub.after_guard_fail = em.after_guard_fail;
                sub.last_guard_arm = em.last_guard_arm;
                sub.cols = (DmCol *)arena_array(&mc->arena, sub.col_count, sizeof(DmCol));
                if (sub.cols == NULL) { return NULL; }

                for (k = 0u; k < p0->slice_prefix_count; k += 1u) {
                    memset(&sub.cols[k], 0, sizeof(DmCol));
                    sub.cols[k].expr = fmt_slice_prefix_expr(mc, scol->expr, k);
                }
                for (k = 0u; k < p0->slice_suffix_count; k += 1u) {
                    size_t from_end = p0->slice_suffix_count - k;
                    memset(&sub.cols[p0->slice_prefix_count + k], 0, sizeof(DmCol));
                    sub.cols[p0->slice_prefix_count + k].expr = fmt_slice_suffix_expr(
                        mc, scol->expr, exact_known, scol->slice_min_len, from_end);
                }
                for (k = 0u; k < em.col_count; k += 1u) {
                    sub.cols[extra_cols + k] = em.cols[k];
                }

                sub.rows = (DmRow *)arena_array(&mc->arena, em.row_count, sizeof(DmRow));
                if (sub.rows == NULL) { return NULL; }
                for (r = 0u; r < em.row_count; r += 1u) {
                    sub.rows[r] = em.rows[r];
                    sub.rows[r].cells = (const MbDmPat **)arena_array(
                        &mc->arena, sub.col_count, sizeof(const MbDmPat *));
                    if (sub.rows[r].cells == NULL) { return NULL; }
                    if (r == 0u) {
                        for (k = 0u; k < p0->slice_prefix_count; k += 1u) {
                            sub.rows[r].cells[k] = p0->slice_prefix[k];
                        }
                        for (k = 0u; k < p0->slice_suffix_count; k += 1u) {
                            sub.rows[r].cells[p0->slice_prefix_count + k] = p0->slice_suffix[k];
                        }
                        for (k = 0u; k < em.col_count; k += 1u) {
                            sub.rows[r].cells[extra_cols + k] =
                                (k == c) ? mc->wildcard_singleton : em.rows[r].cells[k];
                        }
                        if (p0->slice_has_rest && p0->slice_rest_name != NULL &&
                            !cstr_eq(p0->slice_rest_name, "_")) {
                            MbDmBinding b;
                            memset(&b, 0, sizeof(b));
                            b.name = p0->slice_rest_name;
                            b.c_type = p0->slice_rest_c_type;
                            b.access_expr = scol->expr;
                            b.mode = p0->slice_rest_mode;
                            b.is_subslice = true;
                            b.subslice_prefix = p0->slice_prefix_count;
                            b.subslice_suffix = p0->slice_suffix_count;
                            sub.rows[r].bindings = append_binding(
                                mc, sub.rows[r].bindings, sub.rows[r].binding_count, &b);
                            if (sub.rows[r].bindings == NULL) { return NULL; }
                            sub.rows[r].binding_count += 1u;
                        }
                    } else {
                        for (k = 0u; k < extra_cols; k += 1u) {
                            sub.rows[r].cells[k] = mc->wildcard_singleton;
                        }
                        for (k = 0u; k < em.col_count; k += 1u) {
                            sub.rows[r].cells[extra_cols + k] = em.rows[r].cells[k];
                        }
                    }
                    peel_row_binds(mc, &sub.rows[r], sub.cols, sub.col_count);
                }
                return compile_matrix(mc, &sub, depth + 1u);
            }

            if (p0->slice_has_rest) {
                /* Emit SLICE_LEN >= min_req */
                MbDecisionNode *sn = alloc_node(mc, MB_DN_SLICE_LEN);
                if (sn == NULL) { return NULL; }
                DmMatrix ge_m, lt_m;
                DmRow *ge_rows = (DmRow *)arena_array(&mc->arena, em.row_count, sizeof(DmRow));
                if (ge_rows == NULL) { return NULL; }
                DmRow *lt_rows = (DmRow *)arena_array(&mc->arena, em.row_count, sizeof(DmRow));
                if (lt_rows == NULL) { return NULL; }
                size_t ge_cnt = 0u, lt_cnt = 0u;

                sn->scrut_expr = scol->expr;
                sn->slice_is_ge = true;
                sn->slice_min_len = min_req;

                for (r = 0u; r < em.row_count; r += 1u) {
                    const MbDmPat *cell = em.rows[r].cells[c];
                    if (cell->kind == MB_DM_PAT_WILDCARD) {
                        ge_rows[ge_cnt++] = em.rows[r];
                        lt_rows[lt_cnt++] = em.rows[r];
                    } else if (cell->kind == MB_DM_PAT_SLICE) {
                        size_t rmin = cell->slice_prefix_count + cell->slice_suffix_count;
                        if (cell->slice_has_rest) {
                            ge_rows[ge_cnt++] = em.rows[r];
                            if (rmin < min_req) {
                                lt_rows[lt_cnt++] = em.rows[r];
                            }
                        } else {
                            if (rmin >= min_req) {
                                ge_rows[ge_cnt++] = em.rows[r];
                            } else {
                                lt_rows[lt_cnt++] = em.rows[r];
                            }
                        }
                    }
                }

                ge_m = em;
                ge_m.cols = (DmCol *)arena_array(&mc->arena, em.col_count, sizeof(DmCol));
                if (ge_m.cols == NULL) { return NULL; }
                memcpy(ge_m.cols, em.cols, em.col_count * sizeof(DmCol));
                ge_m.cols[c].slice_min_len = min_req;
                ge_m.rows = ge_rows;
                ge_m.row_count = ge_cnt;
                sn->slice_ge_target = compile_matrix(mc, &ge_m, depth + 1u);

                if (min_req == 0u || scol->slice_min_len >= min_req) {
                    sn->slice_lt_target = NULL;
                } else {
                    /* Check if any non-excluded length exists in [scol->slice_min_len, min_req - 1] */
                    size_t first_uncovered = min_req;
                    size_t lv;
                    for (lv = scol->slice_min_len; lv < min_req; lv += 1u) {
                        if (!col_slice_len_excluded(scol, lv)) {
                            first_uncovered = lv;
                            break;
                        }
                    }
                    if (first_uncovered >= min_req) {
                        sn->slice_lt_target = NULL;
                    } else if (lt_cnt == 0u) {
                        MbDmBuf wsb;
                        const char *wmsg;
                        mb_dm_buf_init(&wsb);
                        mb_dm_buf_puts(&wsb, "non-exhaustive match: missing slice length ");
                        mb_dm_buf_put_u64(&wsb, (uint64_t)first_uncovered);
                        if (wsb.oom) { mc->arena.oom = true; }
                        wmsg = arena_strndup(&mc->arena, mb_dm_buf_cstr(&wsb), wsb.len);
                        mb_dm_buf_free(&wsb);
                        sn->slice_lt_target = make_fail_node(mc, wmsg);
                    } else {
                        lt_m = em;
                        lt_m.cols = (DmCol *)arena_array(&mc->arena, em.col_count, sizeof(DmCol));
                        if (lt_m.cols == NULL) { return NULL; }
                        memcpy(lt_m.cols, em.cols, em.col_count * sizeof(DmCol));
                        lt_m.cols[c].slice_has_max = true;
                        lt_m.cols[c].slice_max_len = min_req - 1u;
                        lt_m.rows = lt_rows;
                        lt_m.row_count = lt_cnt;
                        sn->slice_lt_target = compile_matrix(mc, &lt_m, depth + 1u);
                    }
                }
                return sn;
            }

            /* Exact-length slice switch for leading exact-length rows */
            {
                size_t *lens = NULL;
                size_t len_count = 0u, len_cap = 0u, li;
                MbDecisionNode *sn;

                for (r = 0u; r < em.row_count; r += 1u) {
                    const MbDmPat *cell = em.rows[r].cells[c];
                    size_t req;
                    bool seen = false;
                    if (cell->kind != MB_DM_PAT_SLICE) {
                        continue;
                    }
                    if (cell->slice_has_rest) {
                        break;
                    }
                    req = cell->slice_prefix_count;
                    if (col_slice_len_excluded(scol, req)) {
                        continue;
                    }
                    for (li = 0u; li < len_count; li += 1u) {
                        if (lens[li] == req) {
                            seen = true;
                            break;
                        }
                    }
                    if (!seen) {
                        if (len_count >= len_cap) {
                            size_t ncap = grow_capacity(len_cap, 8u, sizeof(size_t));
                            size_t *arr = ncap == 0u ? NULL : (size_t *)realloc(lens, ncap * sizeof(size_t));
                            if (arr == NULL) {
                                free(lens);
                                mc->arena.oom = true;
                                return NULL;
                            }
                            lens = arr;
                            len_cap = ncap;
                        }
                        lens[len_count++] = req;
                    }
                }

                sn = alloc_node(mc, MB_DN_SLICE_LEN);
                if (sn == NULL) { free(lens); return NULL; }
                sn->scrut_expr = scol->expr;
                sn->slice_is_ge = false;
                sn->slice_case_count = len_count;
                sn->slice_cases = (MbDnSliceCase *)arena_array(
                    &mc->arena, len_count, sizeof(MbDnSliceCase));
                if (sn->slice_cases == NULL) { free(lens); return NULL; }

                for (li = 0u; li < len_count; li += 1u) {
                    size_t klen = lens[li];
                    DmMatrix sub = em;
                    DmRow *sub_rows = (DmRow *)arena_array(&mc->arena, em.row_count, sizeof(DmRow));
                    if (sub_rows == NULL) { free(lens); return NULL; }
                    size_t sub_cnt = 0u;

                    for (r = 0u; r < em.row_count; r += 1u) {
                        const MbDmPat *cell = em.rows[r].cells[c];
                        if (cell->kind == MB_DM_PAT_WILDCARD) {
                            sub_rows[sub_cnt++] = em.rows[r];
                        } else if (cell->kind == MB_DM_PAT_SLICE) {
                            size_t rmin = cell->slice_prefix_count + cell->slice_suffix_count;
                            if (cell->slice_has_rest ? (rmin <= klen) : (rmin == klen)) {
                                sub_rows[sub_cnt++] = em.rows[r];
                            }
                        }
                    }
                    sub.cols = (DmCol *)arena_array(&mc->arena, em.col_count, sizeof(DmCol));
                    if (sub.cols == NULL) { free(lens); return NULL; }
                    memcpy(sub.cols, em.cols, em.col_count * sizeof(DmCol));
                    sub.cols[c].slice_min_len = klen;
                    sub.cols[c].slice_has_max = true;
                    sub.cols[c].slice_max_len = klen;
                    sub.rows = sub_rows;
                    sub.row_count = sub_cnt;
                    sn->slice_cases[li].exact_len = klen;
                    sn->slice_cases[li].target = compile_matrix(mc, &sub, depth + 1u);
                }

                /* Default branch: add switched lens to excluded_lens & advance slice_min_len */
                {
                    DmMatrix defm = em;
                    DmRow *def_rows = (DmRow *)arena_array(&mc->arena, em.row_count, sizeof(DmRow));
                    if (def_rows == NULL) { free(lens); return NULL; }
                    size_t def_cnt = 0u;
                    size_t new_excl_cnt = scol->excluded_len_count + len_count;
                    size_t *new_excl = (size_t *)arena_array(&mc->arena,
                                                             new_excl_cnt, sizeof(size_t));
                    if (new_excl == NULL) { free(lens); return NULL; }
                    size_t new_min = scol->slice_min_len;
                    bool advanced;

                    if (scol->excluded_len_count > 0u) {
                        memcpy(new_excl, scol->excluded_lens,
                               scol->excluded_len_count * sizeof(size_t));
                    }
                    for (li = 0u; li < len_count; li += 1u) {
                        new_excl[scol->excluded_len_count + li] = lens[li];
                    }
                    do {
                        size_t ei;
                        advanced = false;
                        for (ei = 0u; ei < new_excl_cnt; ei += 1u) {
                            if (new_excl[ei] == new_min) {
                                new_min += 1u;
                                advanced = true;
                                break;
                            }
                        }
                    } while (advanced);

                    defm.cols = (DmCol *)arena_array(&mc->arena, em.col_count, sizeof(DmCol));
                    if (defm.cols == NULL) { free(lens); return NULL; }
                    memcpy(defm.cols, em.cols, em.col_count * sizeof(DmCol));
                    defm.cols[c].slice_min_len = new_min;
                    defm.cols[c].excluded_lens = new_excl;
                    defm.cols[c].excluded_len_count = new_excl_cnt;

                    if (defm.cols[c].slice_has_max && new_min > defm.cols[c].slice_max_len) {
                        sn->default_target = NULL;
                    } else {
                        for (r = 0u; r < em.row_count; r += 1u) {
                            const MbDmPat *cell = em.rows[r].cells[c];
                            if (cell->kind == MB_DM_PAT_SLICE && !cell->slice_has_rest &&
                                col_slice_len_excluded(&defm.cols[c], cell->slice_prefix_count)) {
                                continue;
                            }
                            def_rows[def_cnt++] = em.rows[r];
                        }
                        if (def_cnt == 0u) {
                            MbDmBuf wsb;
                            const char *wmsg;
                            mb_dm_buf_init(&wsb);
                            mb_dm_buf_puts(&wsb, "non-exhaustive match: missing slice length ");
                            mb_dm_buf_put_u64(&wsb, (uint64_t)new_min);
                            if (wsb.oom) { mc->arena.oom = true; }
                            wmsg = arena_strndup(&mc->arena, mb_dm_buf_cstr(&wsb), wsb.len);
                            mb_dm_buf_free(&wsb);
                            sn->default_target = make_fail_node(mc, wmsg);
                        } else {
                            defm.rows = def_rows;
                            defm.row_count = def_cnt;
                            sn->default_target = compile_matrix(mc, &defm, depth + 1u);
                        }
                    }
                }
                free(lens);
                return sn;
            }
        }
    }

    return make_fail_node(mc, "non-exhaustive match: unsupported pattern combination");
}

static MbDecisionNode *compile_matrix(MbMatchCompiler *mc, const DmMatrix *in_m, uint32_t depth) {
    if (mc->arena.oom) { return NULL; }
    DmMatrix pruned = prune_dead_cols(mc, in_m);
    if (mc->arena.oom) { return NULL; }
    uint64_t h;
    size_t bucket;
    DmMemoEntry *ent;
    MbDecisionNode *node;

    /* Only memoize non-empty matrices (so distinct non-exhaustive witnesses stay distinct) */
    if (pruned.row_count > 0u) {
        h = hash_matrix(&pruned);
        bucket = (size_t)(h % MB_DM_MEMO_BUCKETS);
        for (ent = mc->memo[bucket]; ent != NULL; ent = ent->next) {
            if (ent->hash == h && matrix_eq(&ent->key, &pruned)) {
                if (ent->node->ref_count == 1u) {
                    mc->shared_nodes += 1u;
                }
                ent->node->ref_count += 1u;
                return ent->node;
            }
        }
    } else {
        h = 0u;
        bucket = 0u;
    }

    node = compile_matrix_uncached(mc, &pruned, depth);
    if (node != NULL && pruned.row_count > 0u) {
        ent = (DmMemoEntry *)arena_alloc(&mc->arena, sizeof(DmMemoEntry));
        if (ent != NULL) {
            ent->hash = h;
            ent->key = clone_matrix_arena(mc, &pruned);
            if (mc->arena.oom) { return NULL; }
            ent->node = node;
            ent->next = mc->memo[bucket];
            mc->memo[bucket] = ent;
        }
    }
    return node;
}

MbMatchResult mb_match_compile(MbMatchCompiler *mc,
                               const char *scrut_expr,
                               const MbDmScrutDesc *scrut_desc,
                               const MbDmMatchArm *arms,
                               size_t arm_count) {
    MbMatchResult res;
    DmMatrix init_m;
    size_t i;

    memset(&res, 0, sizeof(res));
    if (mc == NULL || mc->arena.oom || (arm_count > 0u && arms == NULL) ||
        arm_count > SIZE_MAX / sizeof(DmRow)) {
        res.has_error = true;
        return res;
    }

    /* Reset per-compile state */
    mc->diag_count = 0u;
    mc->next_node_id = 0u;
    mc->shared_nodes = 0u;
    mc->is_exhaustive = true;
    mc->has_error = false;
    memset(mc->memo, 0, sizeof(mc->memo));
    free(mc->arm_reached);
    mc->arm_reached = NULL;
    mc->arm_reached_count = arm_count;
    if (arm_count > 0u) {
        mc->arm_reached = (bool *)calloc(arm_count, sizeof(bool));
        if (mc->arm_reached == NULL) {
            res.has_error = true;
            return res;
        }
    }

    /* Validate or-pattern binding consistency on every arm */
    for (i = 0u; i < arm_count; i += 1u) {
        DmNameSet ns = { NULL, 0u, 0u };
        collect_and_validate_bindings(mc, arms[i].arm_idx, arms[i].pat, &ns);
        nameset_free(&ns);
    }

    memset(&init_m, 0, sizeof(init_m));
    init_m.col_count = 1u;
    init_m.row_count = arm_count;
    init_m.cols = (DmCol *)arena_alloc(&mc->arena, sizeof(DmCol));
    if (init_m.cols == NULL) { res.has_error = true; return res; }
    memset(&init_m.cols[0], 0, sizeof(DmCol));
    init_m.cols[0].expr = arena_strdup(&mc->arena, scrut_expr != NULL ? scrut_expr : "__scrut");
    if (scrut_desc != NULL) {
        init_m.cols[0].kind = scrut_desc->kind;
        init_m.cols[0].enum_desc = scrut_desc->enum_desc;
        if (scrut_desc->enum_desc != NULL) {
            init_m.cols[0].total_variants = (uint32_t)scrut_desc->enum_desc->variant_count;
        }
        if (scrut_desc->has_finite_bounds) {
            init_m.cols[0].has_bounds = true;
            init_m.cols[0].is_unsigned =
                (scrut_desc->kind == MB_DM_SCRUT_UINT || scrut_desc->kind == MB_DM_SCRUT_CHAR);
            init_m.cols[0].min_i = scrut_desc->min_i;
            init_m.cols[0].max_i = scrut_desc->max_i;
            init_m.cols[0].min_u = scrut_desc->min_u;
            init_m.cols[0].max_u = scrut_desc->max_u;
        }
    }

    if (arm_count > 0u) {
        init_m.rows = (DmRow *)arena_array(&mc->arena, arm_count, sizeof(DmRow));
        if (init_m.rows == NULL) { res.has_error = true; return res; }
        for (i = 0u; i < arm_count; i += 1u) {
            init_m.rows[i].arm_idx = arms[i].arm_idx;
            init_m.rows[i].guard_expr = arena_strdup(&mc->arena, arms[i].guard_expr);
            init_m.rows[i].bindings = NULL;
            init_m.rows[i].binding_count = 0u;
            init_m.rows[i].cells = (const MbDmPat **)arena_alloc(&mc->arena,
                                                                 sizeof(const MbDmPat *));
            if (init_m.rows[i].cells == NULL) { res.has_error = true; return res; }
            init_m.rows[i].cells[0] = (arms[i].pat != NULL) ? arms[i].pat : mc->wildcard_singleton;
            peel_row_binds(mc, &init_m.rows[i], init_m.cols, 1u);
        }
    }

    res.root = compile_matrix(mc, &init_m, 0u);
    if (mc->arena.oom) { res.has_error = true; res.root = NULL; return res; }

    /* Report unreachable arms */
    for (i = 0u; i < arm_count; i += 1u) {
        if (arms[i].arm_idx < mc->arm_reached_count && !mc->arm_reached[arms[i].arm_idx]) {
            add_diag(mc, MB_DM_DIAG_UNREACHABLE_ARM, arms[i].arm_idx,
                     "unreachable match arm");
        }
    }

    res.is_exhaustive = mc->is_exhaustive;
    res.has_error = mc->has_error || mc->arena.oom;
    res.total_nodes = mc->next_node_id;
    res.shared_nodes = mc->shared_nodes;
    res.diags = mc->diags;
    res.diag_count = mc->diag_count;
    return res;
}

/* =========================================================================
 * PART 1B: Strict ISO C99 Decision-Tree Pretty-Printer
 * ========================================================================= */

typedef struct DmEmitState {
    const MbDmMatchArm *arms;
    size_t arm_count;
    MbMatchEmitOpts opts;
    MbDmBuf *out;
    bool has_shared;
    bool used_end_label;
    uint32_t next_guard_tmp;

    /* BFS worklist of DAG-shared nodes to emit once at end of match block */
    const MbDecisionNode **shared_queue;
    size_t shared_len;
    size_t shared_cap;
} DmEmitState;

static const MbDmMatchArm *find_arm(const DmEmitState *es, uint32_t arm_idx) {
    size_t i;
    for (i = 0u; i < es->arm_count; i += 1u) {
        if (es->arms[i].arm_idx == arm_idx) {
            return &es->arms[i];
        }
    }
    return NULL;
}

static void enqueue_shared_node(DmEmitState *es, const MbDecisionNode *n) {
    size_t i;
    for (i = 0u; i < es->shared_len; i += 1u) {
        if (es->shared_queue[i] == n) {
            return;
        }
    }
    if (es->shared_len >= es->shared_cap) {
        size_t ncap = grow_capacity(es->shared_cap, 16u, sizeof(const MbDecisionNode *));
        const MbDecisionNode **arr = ncap == 0u ? NULL : (const MbDecisionNode **)realloc(
            es->shared_queue, ncap * sizeof(const MbDecisionNode *));
        if (arr == NULL) {
            es->out->oom = true;
            return;
        }
        es->shared_queue = arr;
        es->shared_cap = ncap;
    }
    es->shared_queue[es->shared_len++] = n;
}

static void emit_goto_end(DmEmitState *es, uint32_t indent) {
    if (!es->has_shared) {
        return;
    }
    es->used_end_label = true;
    mb_dm_buf_put_indent(es->out, indent);
    mb_dm_buf_puts(es->out, "goto __mb_m");
    mb_dm_buf_put_u64(es->out, (uint64_t)es->opts.match_id);
    mb_dm_buf_puts(es->out, "_end;\n");
}

static void emit_bindings(DmEmitState *es, const MbDmBinding *bindings,
                          size_t count, uint32_t indent) {
    size_t i;
    for (i = 0u; i < count; i += 1u) {
        const MbDmBinding *b = &bindings[i];
        const char *cty = (b->c_type != NULL && b->c_type[0] != '\0') ? b->c_type : "int64_t";
        mb_dm_buf_put_indent(es->out, indent);
        if (b->is_subslice) {
            if (b->mode == MB_DM_BIND_REF || b->mode == MB_DM_BIND_REF_MUT) {
                /* Materialize subslice lvalue first so we can take its address */
                mb_dm_buf_puts(es->out, cty);
                mb_dm_buf_puts(es->out, " __mb_ss_");
                mb_dm_buf_puts(es->out, b->name);
                mb_dm_buf_puts(es->out, " = { (");
                mb_dm_buf_puts(es->out, b->access_expr);
                mb_dm_buf_puts(es->out, ").ptr + (size_t)");
                mb_dm_buf_put_u64(es->out, (uint64_t)b->subslice_prefix);
                mb_dm_buf_puts(es->out, "u, (");
                mb_dm_buf_puts(es->out, b->access_expr);
                mb_dm_buf_puts(es->out, ").len - (size_t)");
                mb_dm_buf_put_u64(es->out, (uint64_t)(b->subslice_prefix + b->subslice_suffix));
                mb_dm_buf_puts(es->out, "u };\n");
                mb_dm_buf_put_indent(es->out, indent);
                if (b->mode == MB_DM_BIND_REF) {
                    mb_dm_buf_puts(es->out, "const ");
                }
                mb_dm_buf_puts(es->out, cty);
                mb_dm_buf_puts(es->out, " *");
                mb_dm_buf_puts(es->out, b->name);
                mb_dm_buf_puts(es->out, " = &__mb_ss_");
                mb_dm_buf_puts(es->out, b->name);
                mb_dm_buf_puts(es->out, ";\n");
            } else {
                mb_dm_buf_puts(es->out, cty);
                mb_dm_buf_putc(es->out, ' ');
                mb_dm_buf_puts(es->out, b->name);
                mb_dm_buf_puts(es->out, " = { (");
                mb_dm_buf_puts(es->out, b->access_expr);
                mb_dm_buf_puts(es->out, ").ptr + (size_t)");
                mb_dm_buf_put_u64(es->out, (uint64_t)b->subslice_prefix);
                mb_dm_buf_puts(es->out, "u, (");
                mb_dm_buf_puts(es->out, b->access_expr);
                mb_dm_buf_puts(es->out, ").len - (size_t)");
                mb_dm_buf_put_u64(es->out, (uint64_t)(b->subslice_prefix + b->subslice_suffix));
                mb_dm_buf_puts(es->out, "u };\n");
            }
        } else {
            if (b->mode == MB_DM_BIND_REF) {
                mb_dm_buf_puts(es->out, "const ");
                mb_dm_buf_puts(es->out, cty);
                mb_dm_buf_puts(es->out, " *");
                mb_dm_buf_puts(es->out, b->name);
                mb_dm_buf_puts(es->out, " = &(");
                mb_dm_buf_puts(es->out, b->access_expr);
                mb_dm_buf_puts(es->out, ");\n");
            } else if (b->mode == MB_DM_BIND_REF_MUT) {
                mb_dm_buf_puts(es->out, cty);
                mb_dm_buf_puts(es->out, " *");
                mb_dm_buf_puts(es->out, b->name);
                mb_dm_buf_puts(es->out, " = &(");
                mb_dm_buf_puts(es->out, b->access_expr);
                mb_dm_buf_puts(es->out, ");\n");
            } else {
                mb_dm_buf_puts(es->out, cty);
                mb_dm_buf_putc(es->out, ' ');
                mb_dm_buf_puts(es->out, b->name);
                mb_dm_buf_puts(es->out, " = (");
                mb_dm_buf_puts(es->out, b->access_expr);
                mb_dm_buf_puts(es->out, ");\n");
            }
        }
        if (es->opts.emit_unused_void_casts) {
            mb_dm_buf_put_indent(es->out, indent);
            mb_dm_buf_puts(es->out, "(void)");
            mb_dm_buf_puts(es->out, b->name);
            mb_dm_buf_puts(es->out, ";\n");
        }
    }
}

static void emit_arm_body(DmEmitState *es, uint32_t arm_idx, uint32_t indent) {
    const MbDmMatchArm *arm = find_arm(es, arm_idx);
    if (arm != NULL && arm->body_code != NULL && arm->body_code[0] != '\0') {
        mb_dm_buf_put_indent(es->out, indent);
        if (es->opts.result_var != NULL && es->opts.result_var[0] != '\0') {
            mb_dm_buf_puts(es->out, es->opts.result_var);
            mb_dm_buf_puts(es->out, " = (");
            mb_dm_buf_puts(es->out, arm->body_code);
            mb_dm_buf_puts(es->out, ");\n");
        } else {
            mb_dm_buf_puts(es->out, arm->body_code);
            mb_dm_buf_putc(es->out, '\n');
        }
    } else {
        mb_dm_buf_put_indent(es->out, indent);
        mb_dm_buf_puts(es->out, "(void)0;\n");
    }
}

static void emit_node_body(DmEmitState *es, const MbDecisionNode *n, uint32_t indent);

static void emit_node_ref(DmEmitState *es, const MbDecisionNode *n, uint32_t indent) {
    if (n == NULL) {
        return;
    }
    if (n->ref_count > 1u) {
        enqueue_shared_node(es, n);
        mb_dm_buf_put_indent(es->out, indent);
        mb_dm_buf_puts(es->out, "goto __mb_m");
        mb_dm_buf_put_u64(es->out, (uint64_t)es->opts.match_id);
        mb_dm_buf_puts(es->out, "_n");
        mb_dm_buf_put_u64(es->out, (uint64_t)n->node_id);
        mb_dm_buf_puts(es->out, ";\n");
        return;
    }
    emit_node_body(es, n, indent);
}

static void emit_node_body(DmEmitState *es, const MbDecisionNode *n, uint32_t indent) {
    size_t i;
    if (n == NULL) {
        return;
    }

    switch (n->kind) {
        case MB_DN_LEAF:
            if (n->binding_count > 0u) {
                mb_dm_buf_put_indent(es->out, indent);
                mb_dm_buf_puts(es->out, "{\n");
                emit_bindings(es, n->bindings, n->binding_count, indent + 1u);
                emit_arm_body(es, n->arm_idx, indent + 1u);
                mb_dm_buf_put_indent(es->out, indent);
                mb_dm_buf_puts(es->out, "}\n");
            } else {
                emit_arm_body(es, n->arm_idx, indent);
            }
            emit_goto_end(es, indent);
            break;

        case MB_DN_FAIL:
            mb_dm_buf_put_indent(es->out, indent);
            mb_dm_buf_puts(es->out,
                           (es->opts.fail_stmt != NULL && es->opts.fail_stmt[0] != '\0')
                               ? es->opts.fail_stmt
                               : "abort();");
            mb_dm_buf_putc(es->out, '\n');
            emit_goto_end(es, indent);
            break;

        case MB_DN_GUARD: {
            uint32_t gid = es->next_guard_tmp;
            es->next_guard_tmp += 1u;
            mb_dm_buf_put_indent(es->out, indent);
            mb_dm_buf_puts(es->out, "{\n");
            mb_dm_buf_put_indent(es->out, indent + 1u);
            mb_dm_buf_puts(es->out, "bool __mb_g_");
            mb_dm_buf_put_u64(es->out, (uint64_t)gid);
            mb_dm_buf_puts(es->out, " = false;\n");
            mb_dm_buf_put_indent(es->out, indent + 1u);
            mb_dm_buf_puts(es->out, "{\n");
            emit_bindings(es, n->bindings, n->binding_count, indent + 2u);
            mb_dm_buf_put_indent(es->out, indent + 2u);
            mb_dm_buf_puts(es->out, "if (");
            mb_dm_buf_puts(es->out, n->guard_expr != NULL ? n->guard_expr : "false");
            mb_dm_buf_puts(es->out, ") {\n");
            mb_dm_buf_put_indent(es->out, indent + 3u);
            mb_dm_buf_puts(es->out, "__mb_g_");
            mb_dm_buf_put_u64(es->out, (uint64_t)gid);
            mb_dm_buf_puts(es->out, " = true;\n");
            emit_arm_body(es, n->arm_idx, indent + 3u);
            mb_dm_buf_put_indent(es->out, indent + 2u);
            mb_dm_buf_puts(es->out, "}\n");
            mb_dm_buf_put_indent(es->out, indent + 1u);
            mb_dm_buf_puts(es->out, "}\n");
            if (n->on_false != NULL) {
                mb_dm_buf_put_indent(es->out, indent + 1u);
                mb_dm_buf_puts(es->out, "if (!__mb_g_");
                mb_dm_buf_put_u64(es->out, (uint64_t)gid);
                mb_dm_buf_puts(es->out, ") {\n");
                emit_node_ref(es, n->on_false, indent + 2u);
                mb_dm_buf_put_indent(es->out, indent + 1u);
                mb_dm_buf_puts(es->out, "}\n");
            }
            mb_dm_buf_put_indent(es->out, indent);
            mb_dm_buf_puts(es->out, "}\n");
            emit_goto_end(es, indent);
            break;
        }

        case MB_DN_SWITCH_TAG:
            mb_dm_buf_put_indent(es->out, indent);
            mb_dm_buf_puts(es->out, "switch ((uint32_t)(");
            mb_dm_buf_puts(es->out, n->scrut_expr);
            mb_dm_buf_puts(es->out, ").tag) {\n");
            for (i = 0u; i < n->tag_case_count; i += 1u) {
                const MbDnTagCase *tc = &n->tag_cases[i];
                mb_dm_buf_put_indent(es->out, indent + 1u);
                mb_dm_buf_puts(es->out, "case (uint32_t)");
                if (tc->tag_c_expr != NULL && tc->tag_c_expr[0] != '\0') {
                    mb_dm_buf_puts(es->out, tc->tag_c_expr);
                } else {
                    mb_dm_buf_put_u64(es->out, (uint64_t)tc->tag_val);
                    mb_dm_buf_putc(es->out, 'u');
                }
                mb_dm_buf_puts(es->out, ": {\n");
                emit_node_ref(es, tc->target, indent + 2u);
                mb_dm_buf_put_indent(es->out, indent + 2u);
                mb_dm_buf_puts(es->out, "break;\n");
                mb_dm_buf_put_indent(es->out, indent + 1u);
                mb_dm_buf_puts(es->out, "}\n");
            }
            mb_dm_buf_put_indent(es->out, indent + 1u);
            mb_dm_buf_puts(es->out, "default: {\n");
            if (n->default_target != NULL) {
                emit_node_ref(es, n->default_target, indent + 2u);
            } else {
                mb_dm_buf_put_indent(es->out, indent + 2u);
                mb_dm_buf_puts(es->out, "break;\n");
            }
            if (n->default_target != NULL) {
                mb_dm_buf_put_indent(es->out, indent + 2u);
                mb_dm_buf_puts(es->out, "break;\n");
            }
            mb_dm_buf_put_indent(es->out, indent + 1u);
            mb_dm_buf_puts(es->out, "}\n");
            mb_dm_buf_put_indent(es->out, indent);
            mb_dm_buf_puts(es->out, "}\n");
            break;

        case MB_DN_SWITCH_INT:
            if (n->int_is_bool) {
                /* Emit clean if/else for bool rather than switch(bool) warnings */
                bool handled_first = false;
                for (i = 0u; i < n->int_case_count; i += 1u) {
                    const MbDnIntCase *ic = &n->int_cases[i];
                    mb_dm_buf_put_indent(es->out, indent);
                    if (handled_first && i + 1u == n->int_case_count && n->default_target == NULL &&
                        n->int_case_count == 2u) {
                        mb_dm_buf_puts(es->out, "} else {\n");
                        emit_node_ref(es, ic->target, indent + 1u);
                        continue;
                    }
                    if (handled_first) {
                        mb_dm_buf_puts(es->out, "} else if (");
                    } else {
                        mb_dm_buf_puts(es->out, "if (");
                        handled_first = true;
                    }
                    if (ic->int_val == 0) {
                        mb_dm_buf_puts(es->out, "!(");
                        mb_dm_buf_puts(es->out, n->scrut_expr);
                        mb_dm_buf_puts(es->out, ")");
                    } else {
                        mb_dm_buf_puts(es->out, "(");
                        mb_dm_buf_puts(es->out, n->scrut_expr);
                        mb_dm_buf_puts(es->out, ")");
                    }
                    mb_dm_buf_puts(es->out, ") {\n");
                    emit_node_ref(es, ic->target, indent + 1u);
                }
                if (n->default_target != NULL) {
                    mb_dm_buf_put_indent(es->out, indent);
                    mb_dm_buf_puts(es->out, "} else {\n");
                    emit_node_ref(es, n->default_target, indent + 1u);
                }
                if (handled_first) {
                    mb_dm_buf_put_indent(es->out, indent);
                    mb_dm_buf_puts(es->out, "}\n");
                }
                break;
            }

            mb_dm_buf_put_indent(es->out, indent);
            mb_dm_buf_puts(es->out, "switch (");
            mb_dm_buf_puts(es->out, n->scrut_expr);
            mb_dm_buf_puts(es->out, ") {\n");
            for (i = 0u; i < n->int_case_count; i += 1u) {
                const MbDnIntCase *ic = &n->int_cases[i];
                mb_dm_buf_put_indent(es->out, indent + 1u);
                mb_dm_buf_puts(es->out, "case ");
                if (ic->is_char) {
                    buf_put_c_char_lit(es->out, (uint32_t)ic->uint_val);
                } else if (ic->is_unsigned) {
                    buf_put_c_u64_lit(es->out, ic->uint_val);
                } else {
                    buf_put_c_i64_lit(es->out, ic->int_val);
                }
                mb_dm_buf_puts(es->out, ": {\n");
                emit_node_ref(es, ic->target, indent + 2u);
                mb_dm_buf_put_indent(es->out, indent + 2u);
                mb_dm_buf_puts(es->out, "break;\n");
                mb_dm_buf_put_indent(es->out, indent + 1u);
                mb_dm_buf_puts(es->out, "}\n");
            }
            mb_dm_buf_put_indent(es->out, indent + 1u);
            mb_dm_buf_puts(es->out, "default: {\n");
            if (n->default_target != NULL) {
                emit_node_ref(es, n->default_target, indent + 2u);
            }
            mb_dm_buf_put_indent(es->out, indent + 2u);
            mb_dm_buf_puts(es->out, "break;\n");
            mb_dm_buf_put_indent(es->out, indent + 1u);
            mb_dm_buf_puts(es->out, "}\n");
            mb_dm_buf_put_indent(es->out, indent);
            mb_dm_buf_puts(es->out, "}\n");
            break;

        case MB_DN_SWITCH_STR:
            for (i = 0u; i < n->str_case_count; i += 1u) {
                const MbDnStrCase *sc = &n->str_cases[i];
                mb_dm_buf_put_indent(es->out, indent);
                mb_dm_buf_puts(es->out, i == 0u ? "if (" : "} else if (");
                if (es->opts.scrut_is_cstr) {
                    mb_dm_buf_puts(es->out, "strcmp(");
                    mb_dm_buf_puts(es->out, n->scrut_expr);
                    mb_dm_buf_puts(es->out, ", ");
                    buf_put_c_escaped_str(es->out, sc->str_val, sc->str_len);
                    mb_dm_buf_puts(es->out, ") == 0");
                } else {
                    mb_dm_buf_puts(es->out, "(");
                    mb_dm_buf_puts(es->out, n->scrut_expr);
                    mb_dm_buf_puts(es->out, ").len == (size_t)");
                    mb_dm_buf_put_u64(es->out, (uint64_t)sc->str_len);
                    mb_dm_buf_putc(es->out, 'u');
                    if (sc->str_len > 0u) {
                        mb_dm_buf_puts(es->out, " && memcmp((");
                        mb_dm_buf_puts(es->out, n->scrut_expr);
                        mb_dm_buf_puts(es->out, ").ptr, ");
                        buf_put_c_escaped_str(es->out, sc->str_val, sc->str_len);
                        mb_dm_buf_puts(es->out, ", (size_t)");
                        mb_dm_buf_put_u64(es->out, (uint64_t)sc->str_len);
                        mb_dm_buf_puts(es->out, "u) == 0");
                    }
                }
                mb_dm_buf_puts(es->out, ") {\n");
                emit_node_ref(es, sc->target, indent + 1u);
            }
            if (n->default_target != NULL) {
                mb_dm_buf_put_indent(es->out, indent);
                mb_dm_buf_puts(es->out, "} else {\n");
                emit_node_ref(es, n->default_target, indent + 1u);
            }
            if (n->str_case_count > 0u) {
                mb_dm_buf_put_indent(es->out, indent);
                mb_dm_buf_puts(es->out, "}\n");
            }
            break;

        case MB_DN_RANGE_CHECK: {
            bool omit_lo = n->range_is_unsigned && (n->range_lo_u == 0u);
            bool omit_hi = n->range_is_unsigned && (n->range_hi_u == UINT64_MAX);
            mb_dm_buf_put_indent(es->out, indent);
            mb_dm_buf_puts(es->out, "if (");
            if (omit_lo && omit_hi) {
                mb_dm_buf_puts(es->out, "true");
            } else {
                if (!omit_lo) {
                    mb_dm_buf_puts(es->out, "(");
                    mb_dm_buf_puts(es->out, n->scrut_expr);
                    mb_dm_buf_puts(es->out, ") >= ");
                    if (n->range_is_char) {
                        buf_put_c_char_lit(es->out, (uint32_t)n->range_lo_u);
                    } else if (n->range_is_unsigned) {
                        buf_put_c_u64_lit(es->out, n->range_lo_u);
                    } else {
                        buf_put_c_i64_lit(es->out, n->range_lo_i);
                    }
                }
                if (!omit_lo && !omit_hi) {
                    mb_dm_buf_puts(es->out, " && ");
                }
                if (!omit_hi) {
                    mb_dm_buf_puts(es->out, "(");
                    mb_dm_buf_puts(es->out, n->scrut_expr);
                    mb_dm_buf_puts(es->out, ") <= ");
                    if (n->range_is_char) {
                        buf_put_c_char_lit(es->out, (uint32_t)n->range_hi_u);
                    } else if (n->range_is_unsigned) {
                        buf_put_c_u64_lit(es->out, n->range_hi_u);
                    } else {
                        buf_put_c_i64_lit(es->out, n->range_hi_i);
                    }
                }
            }
            mb_dm_buf_puts(es->out, ") {\n");
            emit_node_ref(es, n->in_range, indent + 1u);
            if (n->out_of_range != NULL) {
                mb_dm_buf_put_indent(es->out, indent);
                mb_dm_buf_puts(es->out, "} else {\n");
                emit_node_ref(es, n->out_of_range, indent + 1u);
            }
            mb_dm_buf_put_indent(es->out, indent);
            mb_dm_buf_puts(es->out, "}\n");
            break;
        }

        case MB_DN_SLICE_LEN:
            if (n->slice_is_ge) {
                mb_dm_buf_put_indent(es->out, indent);
                mb_dm_buf_puts(es->out, "if ((");
                mb_dm_buf_puts(es->out, n->scrut_expr);
                mb_dm_buf_puts(es->out, ").len >= (size_t)");
                mb_dm_buf_put_u64(es->out, (uint64_t)n->slice_min_len);
                mb_dm_buf_puts(es->out, "u) {\n");
                emit_node_ref(es, n->slice_ge_target, indent + 1u);
                if (n->slice_lt_target != NULL) {
                    mb_dm_buf_put_indent(es->out, indent);
                    mb_dm_buf_puts(es->out, "} else {\n");
                    emit_node_ref(es, n->slice_lt_target, indent + 1u);
                }
                mb_dm_buf_put_indent(es->out, indent);
                mb_dm_buf_puts(es->out, "}\n");
            } else {
                mb_dm_buf_put_indent(es->out, indent);
                mb_dm_buf_puts(es->out, "switch ((");
                mb_dm_buf_puts(es->out, n->scrut_expr);
                mb_dm_buf_puts(es->out, ").len) {\n");
                for (i = 0u; i < n->slice_case_count; i += 1u) {
                    const MbDnSliceCase *sc = &n->slice_cases[i];
                    mb_dm_buf_put_indent(es->out, indent + 1u);
                    mb_dm_buf_puts(es->out, "case (size_t)");
                    mb_dm_buf_put_u64(es->out, (uint64_t)sc->exact_len);
                    mb_dm_buf_puts(es->out, "u: {\n");
                    emit_node_ref(es, sc->target, indent + 2u);
                    mb_dm_buf_put_indent(es->out, indent + 2u);
                    mb_dm_buf_puts(es->out, "break;\n");
                    mb_dm_buf_put_indent(es->out, indent + 1u);
                    mb_dm_buf_puts(es->out, "}\n");
                }
                mb_dm_buf_put_indent(es->out, indent + 1u);
                mb_dm_buf_puts(es->out, "default: {\n");
                if (n->default_target != NULL) {
                    emit_node_ref(es, n->default_target, indent + 2u);
                }
                mb_dm_buf_put_indent(es->out, indent + 2u);
                mb_dm_buf_puts(es->out, "break;\n");
                mb_dm_buf_put_indent(es->out, indent + 1u);
                mb_dm_buf_puts(es->out, "}\n");
                mb_dm_buf_put_indent(es->out, indent);
                mb_dm_buf_puts(es->out, "}\n");
            }
            break;
    }
}

bool mb_match_emit_c99(const MbMatchResult *res,
                       const MbDmMatchArm *arms,
                       size_t arm_count,
                       const MbMatchEmitOpts *opts,
                       MbDmBuf *out) {
    DmEmitState es;
    size_t q_idx;

    if (res == NULL || res->root == NULL || out == NULL || (arm_count > 0u && arms == NULL)) {
        return false;
    }

    memset(&es, 0, sizeof(es));
    es.arms = arms;
    es.arm_count = arm_count;
    if (opts != NULL) {
        es.opts = *opts;
    }
    es.out = out;
    es.has_shared = (res->shared_nodes > 0u);

    mb_dm_buf_put_indent(out, es.opts.base_indent);
    mb_dm_buf_puts(out, "{\n");

    emit_node_body(&es, res->root, es.opts.base_indent + 1u);

    /* Emit DAG-shared fallback subtrees once, each at its own label */
    if (es.shared_len > 0u) {
        emit_goto_end(&es, es.opts.base_indent + 1u);
        for (q_idx = 0u; q_idx < es.shared_len; q_idx += 1u) {
            const MbDecisionNode *sn = es.shared_queue[q_idx];
            mb_dm_buf_put_indent(out, es.opts.base_indent + 1u);
            mb_dm_buf_puts(out, "__mb_m");
            mb_dm_buf_put_u64(out, (uint64_t)es.opts.match_id);
            mb_dm_buf_puts(out, "_n");
            mb_dm_buf_put_u64(out, (uint64_t)sn->node_id);
            mb_dm_buf_puts(out, ": {\n");
            emit_node_body(&es, sn, es.opts.base_indent + 2u);
            mb_dm_buf_put_indent(out, es.opts.base_indent + 1u);
            mb_dm_buf_puts(out, "}\n");
            emit_goto_end(&es, es.opts.base_indent + 1u);
        }
    }

    if (es.used_end_label) {
        mb_dm_buf_put_indent(out, es.opts.base_indent + 1u);
        mb_dm_buf_puts(out, "__mb_m");
        mb_dm_buf_put_u64(out, (uint64_t)es.opts.match_id);
        mb_dm_buf_puts(out, "_end: (void)0;\n");
    }

    mb_dm_buf_put_indent(out, es.opts.base_indent);
    mb_dm_buf_puts(out, "}\n");

    free(es.shared_queue);
    return !out->oom;
}

/* =========================================================================
 * PART 2: Deterministic Reverse-Order Drop / DropWith<Alloc> Elaborator
 * ========================================================================= */

typedef struct MbDropLocalEntry {
    MbLocalId id;
    char *name;
    char *c_name;
    char *c_type;
    MbDropGlueKind glue_kind;
    char *drop_fn;
    char *alloc_expr;
    MbLocalState state;
    bool initially_live;
    size_t scope_idx;
    bool has_drop_flag;
    bool flag_emitted;
    uint32_t drop_flag_id;
    bool lives_across_continue;
} MbDropLocalEntry;

typedef struct MbScopeFrame {
    MbScopeKind kind;
    char *label;
    char *break_label_c;
    char *continue_label_c;
    char *break_result_var;
    char *break_result_ty;
    MbLocalId *locals;
    size_t local_count;
    size_t local_cap;
    bool is_terminated;
} MbScopeFrame;

struct MbDropScope {
    MbScopeFrame *scopes;
    size_t scope_depth;
    size_t scope_cap;

    MbDropLocalEntry *locals;
    size_t local_count;
    size_t local_cap;

    uint32_t next_flag_id;
    uint32_t next_tmp_id;
    uint32_t indent;

    MbDropErrKind last_err;
    char *last_err_msg;
};

static void drop_set_err(MbDropScope *ds, MbDropErrKind err, const char *msg) {
    ds->last_err = err;
    free(ds->last_err_msg);
    ds->last_err_msg = heap_strdup(msg);
}

static void drop_clear_err(MbDropScope *ds) {
    ds->last_err = MB_DROP_ERR_NONE;
    free(ds->last_err_msg);
    ds->last_err_msg = NULL;
}

MbDropScope *mb_drop_scope_new(void) {
    return (MbDropScope *)calloc(1u, sizeof(MbDropScope));
}

static void free_scope_frame(MbScopeFrame *f) {
    free(f->label);
    free(f->break_label_c);
    free(f->continue_label_c);
    free(f->break_result_var);
    free(f->break_result_ty);
    free(f->locals);
    memset(f, 0, sizeof(*f));
}

void mb_drop_scope_free(MbDropScope *ds) {
    size_t i;
    if (ds == NULL) {
        return;
    }
    for (i = 0u; i < ds->scope_depth; i += 1u) {
        free_scope_frame(&ds->scopes[i]);
    }
    free(ds->scopes);
    for (i = 0u; i < ds->local_count; i += 1u) {
        free(ds->locals[i].name);
        free(ds->locals[i].c_name);
        free(ds->locals[i].c_type);
        free(ds->locals[i].drop_fn);
        free(ds->locals[i].alloc_expr);
    }
    free(ds->locals);
    free(ds->last_err_msg);
    free(ds);
}

void mb_drop_set_indent(MbDropScope *ds, uint32_t indent) {
    if (ds != NULL) {
        ds->indent = indent;
    }
}

uint32_t mb_drop_get_indent(const MbDropScope *ds) {
    return ds != NULL ? ds->indent : 0u;
}

MbDropErrKind mb_drop_last_error(const MbDropScope *ds) {
    return ds != NULL ? ds->last_err : MB_DROP_ERR_NONE;
}

const char *mb_drop_last_error_msg(const MbDropScope *ds) {
    if (ds == NULL || ds->last_err_msg == NULL) {
        return "";
    }
    return ds->last_err_msg;
}

static void emit_single_drop_call(const MbDropLocalEntry *loc, uint32_t indent, MbDmBuf *out) {
    mb_dm_buf_put_indent(out, indent);
    if (loc->glue_kind == MB_DROP_FN) {
        mb_dm_buf_puts(out, loc->drop_fn);
        mb_dm_buf_puts(out, "(&");
        mb_dm_buf_puts(out, loc->c_name);
        mb_dm_buf_puts(out, ");\n");
    } else if (loc->glue_kind == MB_DROP_WITH_ALLOC) {
        mb_dm_buf_puts(out, loc->drop_fn);
        mb_dm_buf_puts(out, "(");
        mb_dm_buf_puts(out, loc->c_name);
        mb_dm_buf_puts(out, ", ");
        mb_dm_buf_puts(out, loc->alloc_expr);
        mb_dm_buf_puts(out, ");\n");
    }
}

static void emit_drop_for_local(const MbDropLocalEntry *loc, uint32_t indent, MbDmBuf *out) {
    if (loc->glue_kind == MB_DROP_NONE) {
        return;
    }
    if (loc->state == MB_LOCAL_UNINIT || loc->state == MB_LOCAL_MOVED) {
        return;
    }
    if (loc->state == MB_LOCAL_MAYBE_LIVE) {
        mb_dm_buf_put_indent(out, indent);
        mb_dm_buf_puts(out, "if (__drop_flag_");
        mb_dm_buf_put_u64(out, (uint64_t)loc->drop_flag_id);
        mb_dm_buf_puts(out, ") {\n");
        emit_single_drop_call(loc, indent + 1u, out);
        mb_dm_buf_put_indent(out, indent + 1u);
        mb_dm_buf_puts(out, "__drop_flag_");
        mb_dm_buf_put_u64(out, (uint64_t)loc->drop_flag_id);
        mb_dm_buf_puts(out, " = false;\n");
        mb_dm_buf_put_indent(out, indent);
        mb_dm_buf_puts(out, "}\n");
        return;
    }
    /* MB_LOCAL_LIVE */
    emit_single_drop_call(loc, indent, out);
    if (loc->has_drop_flag) {
        mb_dm_buf_put_indent(out, indent);
        mb_dm_buf_puts(out, "__drop_flag_");
        mb_dm_buf_put_u64(out, (uint64_t)loc->drop_flag_id);
        mb_dm_buf_puts(out, " = false;\n");
    }
}

static void emit_drops_for_scope(const MbDropScope *ds, size_t scope_idx,
                                 bool skip_loop_headers, uint32_t indent, MbDmBuf *out) {
    const MbScopeFrame *f = &ds->scopes[scope_idx];
    size_t i = f->local_count;
    while (i > 0u) {
        const MbDropLocalEntry *loc;
        i -= 1u;
        loc = &ds->locals[f->locals[i]];
        if (skip_loop_headers && loc->lives_across_continue) {
            continue;
        }
        emit_drop_for_local(loc, indent, out);
    }
}

/* Drop scopes from innermost (scope_depth - 1) down to stop_scope_idx (inclusive) */
static void emit_drops_down_to(const MbDropScope *ds, size_t stop_scope_idx,
                               bool is_continue, uint32_t indent, MbDmBuf *out) {
    size_t s = ds->scope_depth;
    while (s > stop_scope_idx) {
        s -= 1u;
        emit_drops_for_scope(ds, s, is_continue && (s == stop_scope_idx), indent, out);
    }
}

bool mb_drop_enter_scope(MbDropScope *ds, const MbDropScopeDesc *desc) {
    MbScopeFrame *f;
    if (ds == NULL || desc == NULL) {
        return false;
    }
    drop_clear_err(ds);
    if (ds->scope_depth >= ds->scope_cap) {
        if (ds->scope_cap > SIZE_MAX / sizeof(MbScopeFrame) / 2u) {
            drop_set_err(ds, MB_DROP_ERR_OOM, "too many drop scopes");
            return false;
        }
        size_t ncap = ds->scope_cap == 0u ? 16u : ds->scope_cap * 2u;
        MbScopeFrame *arr = (MbScopeFrame *)realloc(ds->scopes, ncap * sizeof(MbScopeFrame));
        if (arr == NULL) {
            drop_set_err(ds, MB_DROP_ERR_OOM, "out of memory allocating drop scope");
            return false;
        }
        ds->scopes = arr;
        ds->scope_cap = ncap;
    }
    f = &ds->scopes[ds->scope_depth];
    memset(f, 0, sizeof(*f));
    f->kind = desc->kind;
    f->label = heap_strdup(desc->label);
    f->break_label_c = heap_strdup(desc->break_label_c);
    f->continue_label_c = heap_strdup(desc->continue_label_c);
    f->break_result_var = heap_strdup(desc->break_result_var);
    f->break_result_ty = heap_strdup(desc->break_result_ty);
    if ((desc->label != NULL && f->label == NULL) ||
        (desc->break_label_c != NULL && f->break_label_c == NULL) ||
        (desc->continue_label_c != NULL && f->continue_label_c == NULL) ||
        (desc->break_result_var != NULL && f->break_result_var == NULL) ||
        (desc->break_result_ty != NULL && f->break_result_ty == NULL)) {
        free_scope_frame(f);
        drop_set_err(ds, MB_DROP_ERR_OOM, "out of memory copying scope descriptor");
        return false;
    }
    ds->scope_depth += 1u;
    return true;
}

bool mb_drop_exit_scope(MbDropScope *ds, MbDmBuf *out) {
    MbScopeFrame *f;
    if (ds == NULL || ds->scope_depth == 0u) {
        if (ds != NULL) {
            drop_set_err(ds, MB_DROP_ERR_NO_SCOPE, "cannot exit scope: scope stack is empty");
        }
        return false;
    }
    drop_clear_err(ds);
    f = &ds->scopes[ds->scope_depth - 1u];
    if (out != NULL && !f->is_terminated) {
        emit_drops_for_scope(ds, ds->scope_depth - 1u, false, ds->indent, out);
    }
    free_scope_frame(f);
    ds->scope_depth -= 1u;
    return true;
}

bool mb_drop_exit_scope_with_value(MbDropScope *ds, MbDmBuf *out,
                                   const char *result_var,
                                   const char *result_c_type,
                                   const char *tail_expr) {
    MbScopeFrame *f;
    if (ds == NULL || ds->scope_depth == 0u) {
        if (ds != NULL) {
            drop_set_err(ds, MB_DROP_ERR_NO_SCOPE, "cannot exit scope: scope stack is empty");
        }
        return false;
    }
    drop_clear_err(ds);
    f = &ds->scopes[ds->scope_depth - 1u];
    if (out != NULL && !f->is_terminated) {
        if (tail_expr != NULL && result_var != NULL) {
            if (result_c_type != NULL && result_c_type[0] != '\0') {
                uint32_t tid = ds->next_tmp_id++;
                mb_dm_buf_put_indent(out, ds->indent);
                mb_dm_buf_puts(out, result_c_type);
                mb_dm_buf_puts(out, " __mb_blk_");
                mb_dm_buf_put_u64(out, (uint64_t)tid);
                mb_dm_buf_puts(out, " = (");
                mb_dm_buf_puts(out, tail_expr);
                mb_dm_buf_puts(out, ");\n");
                emit_drops_for_scope(ds, ds->scope_depth - 1u, false, ds->indent, out);
                mb_dm_buf_put_indent(out, ds->indent);
                mb_dm_buf_puts(out, result_var);
                mb_dm_buf_puts(out, " = __mb_blk_");
                mb_dm_buf_put_u64(out, (uint64_t)tid);
                mb_dm_buf_puts(out, ";\n");
            } else {
                mb_dm_buf_put_indent(out, ds->indent);
                mb_dm_buf_puts(out, result_var);
                mb_dm_buf_puts(out, " = (");
                mb_dm_buf_puts(out, tail_expr);
                mb_dm_buf_puts(out, ");\n");
                emit_drops_for_scope(ds, ds->scope_depth - 1u, false, ds->indent, out);
            }
        } else {
            emit_drops_for_scope(ds, ds->scope_depth - 1u, false, ds->indent, out);
        }
    }
    free_scope_frame(f);
    ds->scope_depth -= 1u;
    return true;
}

MbLocalId mb_drop_declare_local(MbDropScope *ds, const MbDropLocalDesc *desc, MbDmBuf *out) {
    MbScopeFrame *f;
    MbDropLocalEntry *loc;
    MbLocalId id;

    if (ds == NULL || desc == NULL || ds->scope_depth == 0u) {
        if (ds != NULL) {
            drop_set_err(ds, MB_DROP_ERR_NO_SCOPE, "cannot declare local outside any scope");
        }
        return MB_LOCAL_ID_NONE;
    }
    drop_clear_err(ds);
    const char *c_name = desc->c_name != NULL ? desc->c_name : desc->name;
    if (c_name == NULL || c_name[0] == '\0' ||
        (desc->glue_kind != MB_DROP_NONE && desc->glue_kind != MB_DROP_FN &&
         desc->glue_kind != MB_DROP_WITH_ALLOC) ||
        (desc->glue_kind != MB_DROP_NONE &&
         (desc->drop_fn == NULL || desc->drop_fn[0] == '\0')) ||
        (desc->glue_kind == MB_DROP_WITH_ALLOC &&
         (desc->alloc_expr == NULL || desc->alloc_expr[0] == '\0'))) {
        drop_set_err(ds, MB_DROP_ERR_INVALID_LOCAL, "invalid local, drop function or DropWith context");
        return MB_LOCAL_ID_NONE;
    }

    /* Reserve both arrays before publishing an id or emitting a flag. */
    f = &ds->scopes[ds->scope_depth - 1u];
    if (ds->local_count >= MB_LOCAL_ID_NONE ||
        (ds->local_count >= ds->local_cap && ds->local_cap > SIZE_MAX / sizeof(*ds->locals) / 2u) ||
        (f->local_count >= f->local_cap && f->local_cap > SIZE_MAX / sizeof(*f->locals) / 2u)) {
        drop_set_err(ds, MB_DROP_ERR_OOM, "too many drop locals");
        return MB_LOCAL_ID_NONE;
    }
    if (f->local_count >= f->local_cap) {
        size_t ncap = f->local_cap == 0u ? 16u : f->local_cap * 2u;
        MbLocalId *arr = (MbLocalId *)realloc(f->locals, ncap * sizeof(MbLocalId));
        if (arr == NULL) {
            drop_set_err(ds, MB_DROP_ERR_OOM, "out of memory registering scope local");
            return MB_LOCAL_ID_NONE;
        }
        f->locals = arr;
        f->local_cap = ncap;
    }
    if (ds->local_count >= ds->local_cap) {
        size_t ncap = ds->local_cap == 0u ? 32u : ds->local_cap * 2u;
        MbDropLocalEntry *arr = (MbDropLocalEntry *)realloc(
            ds->locals, ncap * sizeof(MbDropLocalEntry));
        if (arr == NULL) {
            drop_set_err(ds, MB_DROP_ERR_OOM, "out of memory allocating drop local");
            return MB_LOCAL_ID_NONE;
        }
        ds->locals = arr;
        ds->local_cap = ncap;
    }

    id = (MbLocalId)ds->local_count;
    loc = &ds->locals[ds->local_count];
    memset(loc, 0, sizeof(*loc));
    loc->id = id;
    loc->name = heap_strdup(desc->name != NULL ? desc->name : desc->c_name);
    loc->c_name = heap_strdup(c_name);
    loc->c_type = heap_strdup(desc->c_type);
    loc->glue_kind = desc->glue_kind;
    loc->drop_fn = heap_strdup(desc->drop_fn);
    loc->alloc_expr = heap_strdup(desc->alloc_expr);
    if (loc->name == NULL || loc->c_name == NULL ||
        (desc->c_type != NULL && loc->c_type == NULL) ||
        (desc->drop_fn != NULL && loc->drop_fn == NULL) ||
        (desc->alloc_expr != NULL && loc->alloc_expr == NULL)) {
        free(loc->name);
        free(loc->c_name);
        free(loc->c_type);
        free(loc->drop_fn);
        free(loc->alloc_expr);
        drop_set_err(ds, MB_DROP_ERR_OOM, "out of memory copying drop descriptor");
        return MB_LOCAL_ID_NONE;
    }
    loc->state = desc->initial_state;
    loc->initially_live = desc->initial_state == MB_LOCAL_LIVE;
    loc->scope_idx = ds->scope_depth - 1u;
    loc->lives_across_continue = desc->lives_across_continue;

    /* Copy / !needs_drop types NEVER allocate drop flags */
    if (desc->glue_kind != MB_DROP_NONE &&
        (desc->needs_dynamic_flag || desc->initial_state == MB_LOCAL_MAYBE_LIVE)) {
        loc->has_drop_flag = true;
        loc->drop_flag_id = ds->next_flag_id++;
        if (out != NULL) {
            mb_dm_buf_put_indent(out, ds->indent);
            mb_dm_buf_puts(out, "bool __drop_flag_");
            mb_dm_buf_put_u64(out, (uint64_t)loc->drop_flag_id);
            mb_dm_buf_puts(out, loc->state == MB_LOCAL_LIVE ? " = true;\n" : " = false;\n");
            mb_dm_buf_put_indent(out, ds->indent);
            mb_dm_buf_puts(out, "(void)__drop_flag_");
            mb_dm_buf_put_u64(out, (uint64_t)loc->drop_flag_id);
            mb_dm_buf_puts(out, ";\n");
            loc->flag_emitted = true;
        }
    }

    ds->local_count += 1u;
    f->locals[f->local_count++] = id;
    return id;
}

bool mb_drop_enable_flag(MbDropScope *ds, MbLocalId id, MbDmBuf *out) {
    MbDropLocalEntry *loc;
    if (ds == NULL || (size_t)id >= ds->local_count) {
        if (ds != NULL) {
            drop_set_err(ds, MB_DROP_ERR_INVALID_LOCAL, "invalid local id");
        }
        return false;
    }
    loc = &ds->locals[id];
    if (loc->glue_kind == MB_DROP_NONE) {
        return true;
    }
    if (!loc->has_drop_flag) {
        loc->has_drop_flag = true;
        loc->drop_flag_id = ds->next_flag_id++;
    }
    if (out != NULL && !loc->flag_emitted) {
        mb_dm_buf_put_indent(out, ds->indent);
        mb_dm_buf_puts(out, "bool __drop_flag_");
        mb_dm_buf_put_u64(out, (uint64_t)loc->drop_flag_id);
        mb_dm_buf_puts(out, loc->state == MB_LOCAL_LIVE ? " = true;\n" : " = false;\n");
        mb_dm_buf_put_indent(out, ds->indent);
        mb_dm_buf_puts(out, "(void)__drop_flag_");
        mb_dm_buf_put_u64(out, (uint64_t)loc->drop_flag_id);
        mb_dm_buf_puts(out, ";\n");
        loc->flag_emitted = true;
    }
    return true;
}

bool mb_drop_emit_flag_decls(const MbDropScope *ds, MbDmBuf *out) {
    size_t i;
    if (ds == NULL || out == NULL) {
        return false;
    }
    for (i = 0u; i < ds->local_count; i += 1u) {
        const MbDropLocalEntry *loc = &ds->locals[i];
        if (loc->glue_kind != MB_DROP_NONE && loc->has_drop_flag && !loc->flag_emitted) {
            mb_dm_buf_put_indent(out, ds->indent);
            mb_dm_buf_puts(out, "bool __drop_flag_");
            mb_dm_buf_put_u64(out, (uint64_t)loc->drop_flag_id);
            mb_dm_buf_puts(out, loc->initially_live ? " = true;\n" : " = false;\n");
            mb_dm_buf_put_indent(out, ds->indent);
            mb_dm_buf_puts(out, "(void)__drop_flag_");
            mb_dm_buf_put_u64(out, (uint64_t)loc->drop_flag_id);
            mb_dm_buf_puts(out, ";\n");
        }
    }
    return !out->oom;
}

bool mb_drop_mark_init(MbDropScope *ds, MbLocalId id, MbDmBuf *out) {
    MbDropLocalEntry *loc;
    if (ds == NULL || (size_t)id >= ds->local_count) {
        if (ds != NULL) {
            drop_set_err(ds, MB_DROP_ERR_INVALID_LOCAL, "invalid local id");
        }
        return false;
    }
    loc = &ds->locals[id];
    loc->state = MB_LOCAL_LIVE;
    if (out != NULL && loc->glue_kind != MB_DROP_NONE && loc->has_drop_flag) {
        mb_dm_buf_put_indent(out, ds->indent);
        mb_dm_buf_puts(out, "__drop_flag_");
        mb_dm_buf_put_u64(out, (uint64_t)loc->drop_flag_id);
        mb_dm_buf_puts(out, " = true;\n");
    }
    return true;
}

bool mb_drop_mark_moved(MbDropScope *ds, MbLocalId id, MbDmBuf *out) {
    MbDropLocalEntry *loc;
    if (ds == NULL || (size_t)id >= ds->local_count) {
        if (ds != NULL) {
            drop_set_err(ds, MB_DROP_ERR_INVALID_LOCAL, "invalid local id");
        }
        return false;
    }
    loc = &ds->locals[id];
    /* Copy / !needs_drop values are never moved out for drop purposes */
    if (loc->glue_kind == MB_DROP_NONE) {
        return true;
    }
    loc->state = MB_LOCAL_MOVED;
    if (out != NULL && loc->has_drop_flag) {
        mb_dm_buf_put_indent(out, ds->indent);
        mb_dm_buf_puts(out, "__drop_flag_");
        mb_dm_buf_put_u64(out, (uint64_t)loc->drop_flag_id);
        mb_dm_buf_puts(out, " = false;\n");
    }
    return true;
}

bool mb_drop_emit_assign(MbDropScope *ds, MbLocalId id, const char *rhs_expr, MbDmBuf *out) {
    MbDropLocalEntry *loc;
    if (ds == NULL || (size_t)id >= ds->local_count || rhs_expr == NULL || out == NULL) {
        if (ds != NULL) {
            drop_set_err(ds, MB_DROP_ERR_INVALID_LOCAL, "invalid assign local id or null rhs");
        }
        return false;
    }
    drop_clear_err(ds);
    loc = &ds->locals[id];

    /* Copy / !needs_drop: pure assignment, 0 generated noise */
    if (loc->glue_kind == MB_DROP_NONE) {
        mb_dm_buf_put_indent(out, ds->indent);
        mb_dm_buf_puts(out, loc->c_name);
        mb_dm_buf_puts(out, " = (");
        mb_dm_buf_puts(out, rhs_expr);
        mb_dm_buf_puts(out, ");\n");
        loc->state = MB_LOCAL_LIVE;
        return !out->oom;
    }

    /* Uninit or Moved: skip drop of old value */
    if (loc->state == MB_LOCAL_UNINIT || loc->state == MB_LOCAL_MOVED) {
        mb_dm_buf_put_indent(out, ds->indent);
        mb_dm_buf_puts(out, loc->c_name);
        mb_dm_buf_puts(out, " = (");
        mb_dm_buf_puts(out, rhs_expr);
        mb_dm_buf_puts(out, ");\n");
        if (loc->has_drop_flag) {
            mb_dm_buf_put_indent(out, ds->indent);
            mb_dm_buf_puts(out, "__drop_flag_");
            mb_dm_buf_put_u64(out, (uint64_t)loc->drop_flag_id);
            mb_dm_buf_puts(out, " = true;\n");
        }
        loc->state = MB_LOCAL_LIVE;
        return !out->oom;
    }

    /* Live or MaybeLive: evaluate RHS into temp FIRST, then drop old value, then store */
    if (loc->c_type == NULL || loc->c_type[0] == '\0') {
        drop_set_err(ds, MB_DROP_ERR_INVALID_LOCAL, "live reassignment requires the local's C type");
        return false;
    }
    {
        uint32_t tid = ds->next_tmp_id++;
        mb_dm_buf_put_indent(out, ds->indent);
        mb_dm_buf_puts(out, loc->c_type);
        mb_dm_buf_puts(out, " __mb_asgn_");
        mb_dm_buf_put_u64(out, (uint64_t)tid);
        mb_dm_buf_puts(out, " = (");
        mb_dm_buf_puts(out, rhs_expr);
        mb_dm_buf_puts(out, ");\n");

        emit_drop_for_local(loc, ds->indent, out);

        mb_dm_buf_put_indent(out, ds->indent);
        mb_dm_buf_puts(out, loc->c_name);
        mb_dm_buf_puts(out, " = __mb_asgn_");
        mb_dm_buf_put_u64(out, (uint64_t)tid);
        mb_dm_buf_puts(out, ";\n");
    }

    if (loc->has_drop_flag) {
        mb_dm_buf_put_indent(out, ds->indent);
        mb_dm_buf_puts(out, "__drop_flag_");
        mb_dm_buf_put_u64(out, (uint64_t)loc->drop_flag_id);
        mb_dm_buf_puts(out, " = true;\n");
    }
    loc->state = MB_LOCAL_LIVE;
    return !out->oom;
}

MbLocalState mb_drop_local_state(const MbDropScope *ds, MbLocalId id) {
    if (ds == NULL || (size_t)id >= ds->local_count) {
        return MB_LOCAL_UNINIT;
    }
    return ds->locals[id].state;
}

bool mb_drop_local_has_flag(const MbDropScope *ds, MbLocalId id) {
    if (ds == NULL || (size_t)id >= ds->local_count) {
        return false;
    }
    return ds->locals[id].has_drop_flag;
}

uint32_t mb_drop_local_flag_id(const MbDropScope *ds, MbLocalId id) {
    if (ds == NULL || (size_t)id >= ds->local_count) {
        return 0u;
    }
    return ds->locals[id].drop_flag_id;
}

MbDropSnapshot mb_drop_snapshot(const MbDropScope *ds) {
    MbDropSnapshot snap = { NULL, 0u, false };
    size_t i;
    if (ds == NULL) {
        return snap;
    }
    if (ds->scope_depth > 0u) {
        snap.top_terminated = ds->scopes[ds->scope_depth - 1u].is_terminated;
    }
    if (ds->local_count == 0u) {
        return snap;
    }
    snap.states = (MbLocalState *)malloc(ds->local_count * sizeof(MbLocalState));
    if (snap.states == NULL) {
        return snap;
    }
    snap.count = ds->local_count;
    for (i = 0u; i < ds->local_count; i += 1u) {
        snap.states[i] = ds->locals[i].state;
    }
    return snap;
}

void mb_drop_snapshot_free(MbDropSnapshot *snap) {
    if (snap == NULL) {
        return;
    }
    free(snap->states);
    snap->states = NULL;
    snap->count = 0u;
    snap->top_terminated = false;
}

void mb_drop_restore(MbDropScope *ds, const MbDropSnapshot *snap) {
    size_t i, limit;
    if (ds == NULL || snap == NULL) {
        return;
    }
    if (ds->scope_depth > 0u) {
        ds->scopes[ds->scope_depth - 1u].is_terminated = snap->top_terminated;
    }
    limit = snap->count < ds->local_count ? snap->count : ds->local_count;
    for (i = 0u; i < limit; i += 1u) {
        ds->locals[i].state = snap->states[i];
    }
}

size_t mb_drop_merge(MbDropScope *ds, const MbDropSnapshot *branch_a,
                     const MbDropSnapshot *branch_b) {
    size_t i, limit;
    size_t promoted = 0u;
    if (ds == NULL || branch_a == NULL || branch_b == NULL) {
        return 0u;
    }
    /* A terminating arm cannot affect liveness on the path after the join. */
    if (branch_a->top_terminated || branch_b->top_terminated) {
        mb_drop_restore(ds, branch_a->top_terminated ? branch_b : branch_a);
        return 0u;
    }
    limit = ds->local_count;
    if (branch_a->count < limit) {
        limit = branch_a->count;
    }
    if (branch_b->count < limit) {
        limit = branch_b->count;
    }
    for (i = 0u; i < limit; i += 1u) {
        MbDropLocalEntry *loc = &ds->locals[i];
        MbLocalState sa = branch_a->states[i];
        MbLocalState sb = branch_b->states[i];
        if (loc->glue_kind == MB_DROP_NONE) {
            loc->state = (sa == MB_LOCAL_LIVE || sb == MB_LOCAL_LIVE)
                             ? MB_LOCAL_LIVE
                             : MB_LOCAL_UNINIT;
            continue;
        }
        if (sa == sb) {
            loc->state = sa;
        } else {
            loc->state = MB_LOCAL_MAYBE_LIVE;
            if (!loc->has_drop_flag) {
                loc->has_drop_flag = true;
                loc->drop_flag_id = ds->next_flag_id++;
            }
            promoted += 1u;
        }
    }
    return promoted;
}

bool mb_drop_emit_return(MbDropScope *ds, const char *ret_c_type,
                         const char *ret_expr, MbDmBuf *out) {
    if (ds == NULL || out == NULL || ds->scope_depth == 0u) {
        if (ds != NULL) {
            drop_set_err(ds, MB_DROP_ERR_NO_SCOPE, "cannot emit return outside any scope");
        }
        return false;
    }
    drop_clear_err(ds);

    if (ret_expr != NULL && ret_expr[0] != '\0' &&
        ret_c_type != NULL && ret_c_type[0] != '\0') {
        uint32_t tid = ds->next_tmp_id++;
        /* 1. Evaluate return expression into temp FIRST (while all locals are still alive) */
        mb_dm_buf_put_indent(out, ds->indent);
        mb_dm_buf_puts(out, ret_c_type);
        mb_dm_buf_puts(out, " __mb_ret_");
        mb_dm_buf_put_u64(out, (uint64_t)tid);
        mb_dm_buf_puts(out, " = (");
        mb_dm_buf_puts(out, ret_expr);
        mb_dm_buf_puts(out, ");\n");
        /* 2. Drop all active scopes in LIFO reverse-declaration order (innermost to outermost) */
        emit_drops_down_to(ds, 0u, false, ds->indent, out);
        /* 3. Return evaluated value */
        mb_dm_buf_put_indent(out, ds->indent);
        mb_dm_buf_puts(out, "return __mb_ret_");
        mb_dm_buf_put_u64(out, (uint64_t)tid);
        mb_dm_buf_puts(out, ";\n");
    } else {
        emit_drops_down_to(ds, 0u, false, ds->indent, out);
        mb_dm_buf_put_indent(out, ds->indent);
        mb_dm_buf_puts(out, "return;\n");
    }

    ds->scopes[ds->scope_depth - 1u].is_terminated = true;
    return !out->oom;
}

static bool find_target_scope(const MbDropScope *ds, const char *label,
                              bool require_loop, size_t *out_idx) {
    size_t i = ds->scope_depth;
    while (i > 0u) {
        const MbScopeFrame *f;
        i -= 1u;
        f = &ds->scopes[i];
        if (label == NULL || label[0] == '\0') {
            if (f->kind == MB_SCOPE_LOOP) {
                *out_idx = i;
                return true;
            }
        } else if (f->label != NULL && cstr_eq(f->label, label)) {
            if (require_loop && f->kind != MB_SCOPE_LOOP) {
                return false;
            }
            *out_idx = i;
            return true;
        }
    }
    return false;
}

bool mb_drop_emit_break(MbDropScope *ds, const char *label,
                        const char *val_expr, MbDmBuf *out) {
    size_t target_idx = 0u;
    const MbScopeFrame *target;

    if (ds == NULL || out == NULL || ds->scope_depth == 0u) {
        if (ds != NULL) {
            drop_set_err(ds, MB_DROP_ERR_NO_SCOPE, "cannot emit break outside any scope");
        }
        return false;
    }
    drop_clear_err(ds);

    if (!find_target_scope(ds, label, false, &target_idx)) {
        drop_set_err(ds, MB_DROP_ERR_UNKNOWN_LABEL,
                     label != NULL ? "unknown break label" : "break outside of loop");
        return false;
    }
    target = &ds->scopes[target_idx];

    /* Evaluate break value BEFORE dropping scopes inside target loop */
    if (val_expr != NULL && val_expr[0] != '\0' &&
        target->break_result_var != NULL && target->break_result_var[0] != '\0') {
        if (target->break_result_ty != NULL && target->break_result_ty[0] != '\0') {
            uint32_t tid = ds->next_tmp_id++;
            mb_dm_buf_put_indent(out, ds->indent);
            mb_dm_buf_puts(out, target->break_result_ty);
            mb_dm_buf_puts(out, " __mb_brk_val_");
            mb_dm_buf_put_u64(out, (uint64_t)tid);
            mb_dm_buf_puts(out, " = (");
            mb_dm_buf_puts(out, val_expr);
            mb_dm_buf_puts(out, ");\n");
            emit_drops_down_to(ds, target_idx, false, ds->indent, out);
            mb_dm_buf_put_indent(out, ds->indent);
            mb_dm_buf_puts(out, target->break_result_var);
            mb_dm_buf_puts(out, " = __mb_brk_val_");
            mb_dm_buf_put_u64(out, (uint64_t)tid);
            mb_dm_buf_puts(out, ";\n");
        } else {
            mb_dm_buf_put_indent(out, ds->indent);
            mb_dm_buf_puts(out, target->break_result_var);
            mb_dm_buf_puts(out, " = (");
            mb_dm_buf_puts(out, val_expr);
            mb_dm_buf_puts(out, ");\n");
            emit_drops_down_to(ds, target_idx, false, ds->indent, out);
        }
    } else {
        emit_drops_down_to(ds, target_idx, false, ds->indent, out);
    }

    mb_dm_buf_put_indent(out, ds->indent);
    if (target->break_label_c != NULL && target->break_label_c[0] != '\0') {
        mb_dm_buf_puts(out, "goto ");
        mb_dm_buf_puts(out, target->break_label_c);
        mb_dm_buf_puts(out, ";\n");
    } else {
        mb_dm_buf_puts(out, "break;\n");
    }

    ds->scopes[ds->scope_depth - 1u].is_terminated = true;
    return !out->oom;
}

bool mb_drop_emit_continue(MbDropScope *ds, const char *label, MbDmBuf *out) {
    size_t target_idx = 0u;
    const MbScopeFrame *target;

    if (ds == NULL || out == NULL || ds->scope_depth == 0u) {
        if (ds != NULL) {
            drop_set_err(ds, MB_DROP_ERR_NO_SCOPE, "cannot emit continue outside any scope");
        }
        return false;
    }
    drop_clear_err(ds);

    if (!find_target_scope(ds, label, true, &target_idx)) {
        drop_set_err(ds, MB_DROP_ERR_NOT_A_LOOP,
                     label != NULL ? "unknown or non-loop continue label"
                                   : "continue outside of loop");
        return false;
    }
    target = &ds->scopes[target_idx];

    /* Drop only scopes inside target loop, skipping loop-header locals */
    emit_drops_down_to(ds, target_idx, true, ds->indent, out);

    mb_dm_buf_put_indent(out, ds->indent);
    if (target->continue_label_c != NULL && target->continue_label_c[0] != '\0') {
        mb_dm_buf_puts(out, "goto ");
        mb_dm_buf_puts(out, target->continue_label_c);
        mb_dm_buf_puts(out, ";\n");
    } else {
        mb_dm_buf_puts(out, "continue;\n");
    }

    ds->scopes[ds->scope_depth - 1u].is_terminated = true;
    return !out->oom;
}

bool mb_drop_emit_try(MbDropScope *ds, const MbTrySpec *spec, MbDmBuf *out) {
    uint32_t try_id;
    uint32_t ret_id;
    const char *tag_field;

    if (ds == NULL || spec == NULL || out == NULL || ds->scope_depth == 0u) {
        if (ds != NULL) {
            drop_set_err(ds, MB_DROP_ERR_NO_SCOPE, "cannot emit `?` outside any scope");
        }
        return false;
    }
    drop_clear_err(ds);

    try_id = ds->next_tmp_id++;
    ret_id = ds->next_tmp_id++;
    tag_field = (spec->tag_field != NULL && spec->tag_field[0] != '\0')
                    ? spec->tag_field
                    : "tag";

    /* 1. Evaluate Option/Result scrutinee once */
    mb_dm_buf_put_indent(out, ds->indent);
    mb_dm_buf_puts(out, spec->scrut_c_type);
    mb_dm_buf_puts(out, " __mb_try_");
    mb_dm_buf_put_u64(out, (uint64_t)try_id);
    mb_dm_buf_puts(out, " = (");
    mb_dm_buf_puts(out, spec->scrut_expr);
    mb_dm_buf_puts(out, ");\n");

    /* 2. Check for None / Err early-return branch */
    mb_dm_buf_put_indent(out, ds->indent);
    mb_dm_buf_puts(out, "if ((uint32_t)__mb_try_");
    mb_dm_buf_put_u64(out, (uint64_t)try_id);
    mb_dm_buf_putc(out, '.');
    mb_dm_buf_puts(out, tag_field);
    mb_dm_buf_puts(out, " != (uint32_t)");
    mb_dm_buf_puts(out, spec->ok_tag_expr);
    mb_dm_buf_puts(out, ") {\n");

    /* 3. Construct return value BEFORE dropping active scopes */
    mb_dm_buf_put_indent(out, ds->indent + 1u);
    mb_dm_buf_puts(out, spec->ret_c_type);
    mb_dm_buf_puts(out, " __mb_try_ret_");
    mb_dm_buf_put_u64(out, (uint64_t)ret_id);
    mb_dm_buf_puts(out, " = ");
    if (spec->kind == MB_TRY_OPTION) {
        mb_dm_buf_puts(out, spec->ret_none_expr);
    } else {
        /* MB_TRY_RESULT */
        mb_dm_buf_puts(out, spec->ret_err_ctor_fn);
        mb_dm_buf_putc(out, '(');
        if (spec->err_convert_fn != NULL && spec->err_convert_fn[0] != '\0') {
            mb_dm_buf_puts(out, spec->err_convert_fn);
            mb_dm_buf_putc(out, '(');
        }
        mb_dm_buf_puts(out, "__mb_try_");
        mb_dm_buf_put_u64(out, (uint64_t)try_id);
        if (spec->err_payload_field != NULL && spec->err_payload_field[0] != '\0') {
            mb_dm_buf_putc(out, '.');
            mb_dm_buf_puts(out, spec->err_payload_field);
        }
        if (spec->err_convert_fn != NULL && spec->err_convert_fn[0] != '\0') {
            mb_dm_buf_putc(out, ')');
        }
        mb_dm_buf_putc(out, ')');
    }
    mb_dm_buf_puts(out, ";\n");

    /* 4. Drop ALL active scopes in exact LIFO reverse-declaration order */
    emit_drops_down_to(ds, 0u, false, ds->indent + 1u, out);

    /* 5. Return constructed None / Err */
    mb_dm_buf_put_indent(out, ds->indent + 1u);
    mb_dm_buf_puts(out, "return __mb_try_ret_");
    mb_dm_buf_put_u64(out, (uint64_t)ret_id);
    mb_dm_buf_puts(out, ";\n");

    mb_dm_buf_put_indent(out, ds->indent);
    mb_dm_buf_puts(out, "}\n");

    /* 6. Unwrap Some / Ok payload if requested */
    if (spec->ok_var != NULL && spec->ok_var[0] != '\0' &&
        spec->ok_payload_field != NULL && spec->ok_payload_field[0] != '\0') {
        mb_dm_buf_put_indent(out, ds->indent);
        if (spec->ok_c_type != NULL && spec->ok_c_type[0] != '\0') {
            mb_dm_buf_puts(out, spec->ok_c_type);
            mb_dm_buf_putc(out, ' ');
        }
        mb_dm_buf_puts(out, spec->ok_var);
        mb_dm_buf_puts(out, " = __mb_try_");
        mb_dm_buf_put_u64(out, (uint64_t)try_id);
        mb_dm_buf_putc(out, '.');
        mb_dm_buf_puts(out, spec->ok_payload_field);
        mb_dm_buf_puts(out, ";\n");
    }

    return !out->oom;
}
