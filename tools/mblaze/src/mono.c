#include "mono.h"

#include <ctype.h>
#include <limits.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* =========================================================================
 * Internal utility helpers (strict ISO C99, zero POSIX extensions)
 * ========================================================================= */

static uint64_t fnv1a_init(void) {
    return UINT64_C(14695981039346656037);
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

static uint64_t fnv1a_u32(uint64_t h, uint32_t v) {
    uint8_t b[4];
    b[0] = (uint8_t)(v & 0xFFu);
    b[1] = (uint8_t)((v >> 8u) & 0xFFu);
    b[2] = (uint8_t)((v >> 16u) & 0xFFu);
    b[3] = (uint8_t)((v >> 24u) & 0xFFu);
    return fnv1a_bytes(h, b, 4u);
}

static uint64_t fnv1a_u64(uint64_t h, uint64_t v) {
    uint8_t b[8];
    b[0] = (uint8_t)(v & 0xFFu);
    b[1] = (uint8_t)((v >> 8u) & 0xFFu);
    b[2] = (uint8_t)((v >> 16u) & 0xFFu);
    b[3] = (uint8_t)((v >> 24u) & 0xFFu);
    b[4] = (uint8_t)((v >> 32u) & 0xFFu);
    b[5] = (uint8_t)((v >> 40u) & 0xFFu);
    b[6] = (uint8_t)((v >> 48u) & 0xFFu);
    b[7] = (uint8_t)((v >> 56u) & 0xFFu);
    return fnv1a_bytes(h, b, 8u);
}

static uint64_t fnv1a_cstr(uint64_t h, const char *s) {
    const char *p = (s != NULL) ? s : "";
    size_t len = strlen(p);
    h = fnv1a_u64(h, (uint64_t)len);
    if (len > 0u) {
        h = fnv1a_bytes(h, p, len);
    }
    return h;
}

static char *mb_strdup_len(const char *s, size_t len) {
    if (len == SIZE_MAX || (len > 0u && s == NULL)) {
        return NULL;
    }
    char *copy = (char *)malloc(len + 1u);
    if (copy == NULL) {
        return NULL;
    }
    if (len > 0u) {
        memcpy(copy, s, len);
    }
    copy[len] = '\0';
    return copy;
}

static char *mb_strdup(const char *s) {
    const char *src = (s != NULL) ? s : "";
    return mb_strdup_len(src, strlen(src));
}

static bool mb_str_eq_safe(const char *a, const char *b) {
    const char *sa = (a != NULL) ? a : "";
    const char *sb = (b != NULL) ? b : "";
    return strcmp(sa, sb) == 0;
}

static bool mb_is_pow2_u64(uint64_t v) {
    return (v != 0u) && ((v & (v - 1u)) == 0u);
}

static bool mb_checked_add_u64(uint64_t a, uint64_t b, uint64_t *out) {
    if (a > UINT64_MAX - b) {
        return false;
    }
    *out = a + b;
    return true;
}

static bool mb_checked_mul_u64(uint64_t a, uint64_t b, uint64_t *out) {
    if (a != 0u && b > UINT64_MAX / a) {
        return false;
    }
    *out = a * b;
    return true;
}

static bool mb_checked_align_up_u64(uint64_t val, uint64_t align, uint64_t *out) {
    uint64_t mask;
    uint64_t sum;
    if (align <= 1u) {
        *out = val;
        return true;
    }
    mask = align - 1u;
    if (!mb_checked_add_u64(val, mask, &sum)) {
        return false;
    }
    *out = sum & (~mask);
    return true;
}

static void *mb_grow_array(void *ptr, size_t *cap, size_t elem_size, size_t min_cap) {
    size_t new_cap;
    void *new_ptr;
    /* Callers request count + 1. A zero minimum means that wrapped. */
    if (min_cap == 0u || elem_size == 0u) {
        return NULL;
    }
    if (*cap >= min_cap) {
        return ptr;
    }
    new_cap = (*cap == 0u) ? 8u : *cap;
    while (new_cap < min_cap) {
        if (new_cap > (SIZE_MAX / 2u)) {
            new_cap = min_cap;
            break;
        }
        new_cap *= 2u;
    }
    if (new_cap > SIZE_MAX / elem_size) {
        return NULL;
    }
    new_ptr = realloc(ptr, new_cap * elem_size);
    if (new_ptr == NULL) {
        return NULL;
    }
    *cap = new_cap;
    return new_ptr;
}

/* =========================================================================
 * MbMonoBuf implementation
 * ========================================================================= */

void mb_mono_buf_init(MbMonoBuf *buf) {
    if (buf == NULL) {
        return;
    }
    buf->data = NULL;
    buf->len = 0u;
    buf->cap = 0u;
}

void mb_mono_buf_free(MbMonoBuf *buf) {
    if (buf == NULL) {
        return;
    }
    free(buf->data);
    buf->data = NULL;
    buf->len = 0u;
    buf->cap = 0u;
}

void mb_mono_buf_clear(MbMonoBuf *buf) {
    if (buf == NULL) {
        return;
    }
    buf->len = 0u;
    if (buf->data != NULL && buf->cap > 0u) {
        buf->data[0] = '\0';
    }
}

bool mb_mono_buf_push_mem(MbMonoBuf *buf, const char *ptr, size_t len) {
    size_t needed;
    if (buf == NULL || buf->len > buf->cap || (buf->cap && buf->data == NULL) ||
        (len != 0u && ptr == NULL) || len >= SIZE_MAX - buf->len) {
        return false;
    }
    needed = buf->len + len + 1u;
    if (needed > buf->cap) {
        size_t cap = buf->cap == 0u ? 64u : buf->cap;
        char *data;
        while (cap < needed) {
            cap = cap > SIZE_MAX / 2u ? needed : cap * 2u;
        }
        /* ptr can be a substring of the buffer, including on growth. */
        data = malloc(cap);
        if (data == NULL) { return false; }
        if (buf->len) { memcpy(data, buf->data, buf->len); }
        if (len) { memcpy(data + buf->len, ptr, len); }
        free(buf->data);
        buf->data = data;
        buf->cap = cap;
    } else if (len) {
        memmove(buf->data + buf->len, ptr, len);
    }
    buf->len += len;
    buf->data[buf->len] = '\0';
    return true;
}

bool mb_mono_buf_push_cstr(MbMonoBuf *buf, const char *s) {
    return mb_mono_buf_push_mem(buf, s, s == NULL ? 0u : strlen(s));
}

bool mb_mono_buf_push_char(MbMonoBuf *buf, char c) {
    return mb_mono_buf_push_mem(buf, &c, 1u);
}

bool mb_mono_buf_push_u64(MbMonoBuf *buf, uint64_t val) {
    char tmp[32];
    size_t start = sizeof(tmp);
    do {
        tmp[--start] = (char)('0' + (val % 10u));
        val /= 10u;
    } while (val != 0u);
    return mb_mono_buf_push_mem(buf, tmp + start, sizeof(tmp) - start);
}

bool mb_mono_buf_push_i64(MbMonoBuf *buf, int64_t val) {
    uint64_t mag;
    if (val < 0) {
        if (!mb_mono_buf_push_char(buf, '-')) {
            return false;
        }
        /* Two's-complement negation in uint64_t avoids UB on INT64_MIN. */
        mag = (uint64_t)0u - (uint64_t)val;
    } else {
        mag = (uint64_t)val;
    }
    return mb_mono_buf_push_u64(buf, mag);
}

const char *mb_mono_buf_cstr(const MbMonoBuf *buf) {
    if (buf == NULL || buf->data == NULL) {
        return "";
    }
    return buf->data;
}

/* =========================================================================
 * C99 identifier & keyword validation
 * ========================================================================= */

static bool mb_is_c99_keyword(const char *s) {
    static const char *const k_keywords[] = {
        "auto", "break", "case", "char", "const", "continue", "default", "do",
        "double", "else", "enum", "extern", "float", "for", "goto", "if",
        "inline", "int", "long", "register", "restrict", "return", "short",
        "signed", "sizeof", "static", "struct", "switch", "typedef", "union",
        "unsigned", "void", "volatile", "while", "_Bool", "_Complex", "_Imaginary"
    };
    size_t i;
    size_t n = sizeof(k_keywords) / sizeof(k_keywords[0]);
    for (i = 0u; i < n; i += 1u) {
        if (strcmp(s, k_keywords[i]) == 0) {
            return true;
        }
    }
    return false;
}

bool mb_mono_is_valid_c99_ident(const char *s) {
    size_t i;
    unsigned char c0;
    if (s == NULL || s[0] == '\0') {
        return false;
    }
    c0 = (unsigned char)s[0];
    if (!(isalpha(c0) || c0 == (unsigned char)'_')) {
        return false;
    }
    for (i = 1u; s[i] != '\0'; i += 1u) {
        unsigned char c = (unsigned char)s[i];
        if (!(isalnum(c) || c == (unsigned char)'_')) {
            return false;
        }
    }
    if (mb_is_c99_keyword(s)) {
        return false;
    }
    return true;
}

/* =========================================================================
 * Status names
 * ========================================================================= */

const char *mb_mono_status_name(MbMonoStatus status) {
    switch (status) {
        case MB_MONO_OK: return "MB_MONO_OK";
        case MB_MONO_ERR_INVALID_ARG: return "MB_MONO_ERR_INVALID_ARG";
        case MB_MONO_ERR_OOM: return "MB_MONO_ERR_OOM";
        case MB_MONO_ERR_DUPLICATE_DEF: return "MB_MONO_ERR_DUPLICATE_DEF";
        case MB_MONO_ERR_UNKNOWN_DEF: return "MB_MONO_ERR_UNKNOWN_DEF";
        case MB_MONO_ERR_UNKNOWN_TRAIT: return "MB_MONO_ERR_UNKNOWN_TRAIT";
        case MB_MONO_ERR_ARITY_MISMATCH: return "MB_MONO_ERR_ARITY_MISMATCH";
        case MB_MONO_ERR_ARG_KIND_MISMATCH: return "MB_MONO_ERR_ARG_KIND_MISMATCH";
        case MB_MONO_ERR_UNBOUND_PARAM: return "MB_MONO_ERR_UNBOUND_PARAM";
        case MB_MONO_ERR_INVALID_ARRAY_LEN: return "MB_MONO_ERR_INVALID_ARRAY_LEN";
        case MB_MONO_ERR_INFINITE_VALUE_CYCLE: return "MB_MONO_ERR_INFINITE_VALUE_CYCLE";
        case MB_MONO_ERR_RECURSION_LIMIT: return "MB_MONO_ERR_RECURSION_LIMIT";
        case MB_MONO_ERR_INST_LIMIT: return "MB_MONO_ERR_INST_LIMIT";
        case MB_MONO_ERR_LAYOUT_OVERFLOW: return "MB_MONO_ERR_LAYOUT_OVERFLOW";
        case MB_MONO_ERR_MISSING_CAPABILITY: return "MB_MONO_ERR_MISSING_CAPABILITY";
        case MB_MONO_ERR_CAPABILITY_TYPE_MISMATCH: return "MB_MONO_ERR_CAPABILITY_TYPE_MISMATCH";
        case MB_MONO_ERR_SCOPE_UNDERFLOW: return "MB_MONO_ERR_SCOPE_UNDERFLOW";
        case MB_MONO_ERR_TRAIT_METHOD_MISMATCH: return "MB_MONO_ERR_TRAIT_METHOD_MISMATCH";
    }
    return "MB_MONO_ERR_UNKNOWN";
}

/* =========================================================================
 * MbMonoSubst implementation
 * ========================================================================= */

void mb_subst_init(MbMonoSubst *s) {
    if (s == NULL) {
        return;
    }
    memset(s, 0, sizeof(*s));
}

void mb_subst_clear(MbMonoSubst *s) {
    size_t i;
    if (s == NULL) {
        return;
    }
    for (i = 0u; i < s->type_count; i += 1u) {
        free(s->types[i].name);
    }
    for (i = 0u; i < s->const_count; i += 1u) {
        free(s->consts[i].name);
    }
    s->type_count = 0u;
    s->const_count = 0u;
}

void mb_subst_free(MbMonoSubst *s) {
    if (s == NULL) {
        return;
    }
    mb_subst_clear(s);
    free(s->types);
    free(s->consts);
    memset(s, 0, sizeof(*s));
}

bool mb_subst_bind_type(MbMonoSubst *s, const char *param_name, MbMonoTypeId ty) {
    size_t i;
    char *copy;
    if (s == NULL || param_name == NULL || param_name[0] == '\0' || ty == MB_MONO_TYPE_NONE) {
        return false;
    }
    for (i = 0u; i < s->type_count; i += 1u) {
        if (strcmp(s->types[i].name, param_name) == 0) {
            s->types[i].ty = ty;
            return true;
        }
    }
    void *grown = mb_grow_array(s->types, &s->type_cap, sizeof(MbSubstTypeEntry), s->type_count + 1u);
    if (grown == NULL) {
        return false;
    }
    s->types = grown;
    copy = mb_strdup(param_name);
    if (copy == NULL) {
        return false;
    }
    s->types[s->type_count].name = copy;
    s->types[s->type_count].ty = ty;
    s->type_count += 1u;
    return true;
}

bool mb_subst_bind_const(MbMonoSubst *s, const char *param_name, int64_t val) {
    size_t i;
    char *copy;
    if (s == NULL || param_name == NULL || param_name[0] == '\0') {
        return false;
    }
    for (i = 0u; i < s->const_count; i += 1u) {
        if (strcmp(s->consts[i].name, param_name) == 0) {
            s->consts[i].val = val;
            return true;
        }
    }
    void *grown = mb_grow_array(s->consts, &s->const_cap, sizeof(MbSubstConstEntry), s->const_count + 1u);
    if (grown == NULL) {
        return false;
    }
    s->consts = grown;
    copy = mb_strdup(param_name);
    if (copy == NULL) {
        return false;
    }
    s->consts[s->const_count].name = copy;
    s->consts[s->const_count].val = val;
    s->const_count += 1u;
    return true;
}

bool mb_subst_lookup_type(const MbMonoSubst *s, const char *param_name, MbMonoTypeId *out_ty) {
    size_t i;
    if (s == NULL || param_name == NULL) {
        return false;
    }
    for (i = 0u; i < s->type_count; i += 1u) {
        if (strcmp(s->types[i].name, param_name) == 0) {
            if (out_ty != NULL) {
                *out_ty = s->types[i].ty;
            }
            return true;
        }
    }
    return false;
}

bool mb_subst_lookup_const(const MbMonoSubst *s, const char *param_name, int64_t *out_val) {
    size_t i;
    if (s == NULL || param_name == NULL) {
        return false;
    }
    for (i = 0u; i < s->const_count; i += 1u) {
        if (strcmp(s->consts[i].name, param_name) == 0) {
            if (out_val != NULL) {
                *out_val = s->consts[i].val;
            }
            return true;
        }
    }
    return false;
}

bool mb_subst_clone(const MbMonoSubst *src, MbMonoSubst *dst) {
    size_t i;
    if (dst == NULL) {
        return false;
    }
    if (src == dst) {
        return true;
    }
    mb_subst_init(dst);
    if (src == NULL) {
        return true;
    }
    for (i = 0u; i < src->type_count; i += 1u) {
        if (!mb_subst_bind_type(dst, src->types[i].name, src->types[i].ty)) {
            mb_subst_free(dst);
            return false;
        }
    }
    for (i = 0u; i < src->const_count; i += 1u) {
        if (!mb_subst_bind_const(dst, src->consts[i].name, src->consts[i].val)) {
            mb_subst_free(dst);
            return false;
        }
    }
    return true;
}

/* =========================================================================
 * Capability normalization & lexical scope stack (`MbCapScopeStack`)
 * ========================================================================= */

/* The standalone scope API accepts source spellings. Erase lifetimes but
 * retain generic arguments so e.g. Pool<u8> cannot supply Pool<u64>. */
static char *mb_normalize_cap_type(const char *raw) {
    const char *p;
    char *out;
    size_t n = 0u;
    if (raw == NULL) {
        return mb_strdup("");
    }
    p = raw;
    while (*p != '\0' && (isspace((unsigned char)*p) || *p == '&')) {
        p += 1;
        if (*p == '\'') {
            ++p;
            while (isalnum((unsigned char)*p) || *p == '_') { ++p; }
        }
    }
    if (strncmp(p, "mut", 3u) == 0 && (p[3] == '\0' || isspace((unsigned char)p[3]))) {
        p += 3;
        while (*p != '\0' && isspace((unsigned char)*p)) {
            p += 1;
        }
    }
    for (const char *q = p; *q && *q != '<'; ++q) {
        if (q[0] == ':' && q[1] == ':') { p = q + 2; }
    }
    out = mb_strdup(p);
    if (out == NULL) { return NULL; }
    while (*p) {
        if (isspace((unsigned char)*p)) { ++p; continue; }
        if (*p == '\'') {
            ++p;
            while (isalnum((unsigned char)*p) || *p == '_') { ++p; }
            while (isspace((unsigned char)*p)) { ++p; }
            if (*p == ',') { ++p; }
            continue;
        }
        if (*p == '>' && n != 0u && out[n - 1u] == ',') { --n; }
        if (*p == '>' && n != 0u && out[n - 1u] == '<') { --n; ++p; continue; }
        out[n++] = *p++;
    }
    out[n] = '\0';
    return out;
}

bool mb_mono_cap_c_type(const char *cap_type, const char *explicit_c_type, MbMonoBuf *out) {
    char *norm;
    size_t i;
    if (out == NULL) {
        return false;
    }
    if (explicit_c_type != NULL && explicit_c_type[0] != '\0') {
        return mb_mono_buf_push_cstr(out, explicit_c_type);
    }
    norm = mb_normalize_cap_type(cap_type);
    if (norm == NULL) {
        return false;
    }
    if (!mb_mono_buf_push_cstr(out, "mblaze_")) {
        free(norm);
        return false;
    }
    /* Punctuation and case distinguish generic arguments (Pool<A, B>
     * versus Pool<AB>). Keep the established names for simple capabilities. */
    if (strchr(norm, '<') != NULL) {
        static const char hex[] = "0123456789abcdef";
        for (i = 0u; norm[i] != '\0'; ++i) {
            unsigned char c = (unsigned char)norm[i];
            if (!mb_mono_buf_push_char(out, hex[c >> 4]) ||
                !mb_mono_buf_push_char(out, hex[c & 15u])) {
                free(norm);
                return false;
            }
        }
        free(norm);
        return mb_mono_buf_push_cstr(out, "_t");
    }
    for (i = 0u; norm[i] != '\0'; i += 1u) {
        unsigned char c = (unsigned char)norm[i];
        if (isupper(c)) {
            if (i > 0u && islower((unsigned char)norm[i - 1u])) {
                if (!mb_mono_buf_push_char(out, '_')) {
                    free(norm);
                    return false;
                }
            }
            if (!mb_mono_buf_push_char(out, (char)tolower(c))) {
                free(norm);
                return false;
            }
        } else if (isalnum(c) || c == (unsigned char)'_') {
            if (!mb_mono_buf_push_char(out, (char)c)) {
                free(norm);
                return false;
            }
        }
    }
    free(norm);
    return mb_mono_buf_push_cstr(out, "_t");
}

bool mb_mono_cap_param_name(const char *cap_name, MbMonoBuf *out) {
    if (out == NULL || cap_name == NULL || cap_name[0] == '\0') {
        return false;
    }
    if (!mb_mono_buf_push_cstr(out, "__cap_")) {
        return false;
    }
    return mb_mono_buf_push_cstr(out, cap_name);
}

void mb_cap_stack_init(MbCapScopeStack *st) {
    if (st == NULL) {
        return;
    }
    memset(st, 0, sizeof(*st));
}

void mb_cap_stack_clear(MbCapScopeStack *st) {
    size_t i;
    if (st == NULL) {
        return;
    }
    for (i = 0u; i < st->count; i += 1u) {
        free(st->bindings[i].cap_name);
        free(st->bindings[i].cap_type);
        free(st->bindings[i].c_expr);
    }
    st->count = 0u;
    st->depth = 0u;
}

void mb_cap_stack_free(MbCapScopeStack *st) {
    if (st == NULL) {
        return;
    }
    mb_cap_stack_clear(st);
    free(st->bindings);
    memset(st, 0, sizeof(*st));
}

void mb_cap_stack_push_scope(MbCapScopeStack *st) {
    if (st == NULL) {
        return;
    }
    st->depth += 1u;
}

MbMonoStatus mb_cap_stack_pop_scope(MbCapScopeStack *st) {
    if (st == NULL || st->depth == 0u) {
        return MB_MONO_ERR_SCOPE_UNDERFLOW;
    }
    while (st->count > 0u && st->bindings[st->count - 1u].scope_depth == st->depth) {
        st->count -= 1u;
        free(st->bindings[st->count].cap_name);
        free(st->bindings[st->count].cap_type);
        free(st->bindings[st->count].c_expr);
    }
    st->depth -= 1u;
    return MB_MONO_OK;
}

size_t mb_cap_stack_depth(const MbCapScopeStack *st) {
    return (st != NULL) ? st->depth : 0u;
}

bool mb_cap_stack_bind(
    MbCapScopeStack *st,
    const char *cap_name,
    const char *cap_type,
    const char *c_expr,
    bool take_addr
) {
    MbCapBinding *b;
    char *n_copy;
    char *t_copy;
    char *e_copy;
    if (st == NULL || cap_name == NULL || cap_name[0] == '\0' || c_expr == NULL || c_expr[0] == '\0') {
        return false;
    }
    void *grown = mb_grow_array(st->bindings, &st->cap, sizeof(MbCapBinding), st->count + 1u);
    if (grown == NULL) {
        return false;
    }
    st->bindings = grown;
    n_copy = mb_strdup(cap_name);
    t_copy = mb_normalize_cap_type(cap_type);
    e_copy = mb_strdup(c_expr);
    if (n_copy == NULL || t_copy == NULL || e_copy == NULL) {
        free(n_copy);
        free(t_copy);
        free(e_copy);
        return false;
    }
    b = &st->bindings[st->count];
    b->cap_name = n_copy;
    b->cap_type = t_copy;
    b->c_expr = e_copy;
    b->take_addr = take_addr;
    b->scope_depth = st->depth;
    st->count += 1u;
    return true;
}

bool mb_cap_stack_resolve(
    const MbCapScopeStack *st,
    const char *cap_name,
    const char *expected_cap_type,
    MbCapBinding *out_binding,
    bool *out_type_mismatch
) {
    size_t i;
    char *expected_norm = NULL;
    if (out_type_mismatch != NULL) {
        *out_type_mismatch = false;
    }
    if (st == NULL || cap_name == NULL) {
        return false;
    }
    if (expected_cap_type != NULL && expected_cap_type[0] != '\0') {
        expected_norm = mb_normalize_cap_type(expected_cap_type);
        if (expected_norm == NULL) {
            return false;
        }
    }
    for (i = st->count; i > 0u; i -= 1u) {
        const MbCapBinding *b = &st->bindings[i - 1u];
        if (strcmp(b->cap_name, cap_name) == 0) {
            if (expected_norm != NULL && expected_norm[0] != '\0' &&
                b->cap_type[0] != '\0' && strcmp(b->cap_type, expected_norm) != 0) {
                if (out_type_mismatch != NULL) {
                    *out_type_mismatch = true;
                }
                free(expected_norm);
                return false;
            }
            if (out_binding != NULL) {
                *out_binding = *b;
            }
            free(expected_norm);
            return true;
        }
    }
    free(expected_norm);
    return false;
}

/* =========================================================================
 * Owned internal definition structs
 * ========================================================================= */

typedef struct MbOwnedGenericParam {
    char *name;
    bool is_const;
} MbOwnedGenericParam;

typedef struct MbOwnedField {
    char *name;
    MbMonoTypeId ty;
} MbOwnedField;

typedef struct MbOwnedVariant {
    char *name;
    uint32_t discriminant;
    MbOwnedField *fields;
    size_t field_count;
} MbOwnedVariant;

typedef struct MbOwnedStructDef {
    char *module_path;
    char *name;
    MbOwnedGenericParam *generics;
    size_t generic_count;
    MbOwnedField *fields;
    size_t field_count;
    uint64_t explicit_align;
} MbOwnedStructDef;

typedef struct MbOwnedEnumDef {
    char *module_path;
    char *name;
    MbOwnedGenericParam *generics;
    size_t generic_count;
    MbOwnedVariant *variants;
    size_t variant_count;
} MbOwnedEnumDef;

typedef struct MbOwnedCapParam {
    char *name;
    char *cap_type;
    char *c_type;
    bool is_const;
} MbOwnedCapParam;

typedef struct MbOwnedGenericArg {
    MbMonoGenericArgKind kind;
    MbMonoTypeId ty;
    int64_t const_val;
    char *const_param;
} MbOwnedGenericArg;

typedef struct MbOwnedBodyOp {
    MbMonoBodyOpKind kind;
    char *cap_name;
    char *cap_type;
    char *cap_c_expr;
    bool cap_take_addr;
    char *callee_module;
    char *callee_owner;
    char *callee_name;
    MbOwnedGenericArg *callee_args;
    size_t callee_arg_count;
    char *call_args_c;
    MbMonoTypeId target_ty;
    char *trait_name;
} MbOwnedBodyOp;

typedef struct MbOwnedFnDef {
    char *module_path;
    char *owner_type;
    char *name;
    MbOwnedGenericParam *owner_generics;
    size_t owner_generic_count;
    MbOwnedGenericParam *fn_generics;
    size_t fn_generic_count;
    MbMonoSelfKind self_kind;
    MbMonoTypeId self_ty;
    MbOwnedField *params;
    size_t param_count;
    MbMonoTypeId ret_ty;
    MbOwnedCapParam *using_caps;
    size_t using_cap_count;
    MbOwnedBodyOp *body_ops;
    size_t body_op_count;
} MbOwnedFnDef;

typedef struct MbOwnedTraitMethod {
    char *name;
    MbMonoSelfKind self_kind;
    MbOwnedField *params;
    size_t param_count;
    MbMonoTypeId ret_ty;
    MbOwnedCapParam *using_caps;
    size_t using_cap_count;
} MbOwnedTraitMethod;

typedef struct MbOwnedTraitDef {
    char *name;
    MbOwnedTraitMethod *methods;
    size_t method_count;
} MbOwnedTraitDef;

typedef struct MbOwnedDynImplDef {
    char *trait_name;
    size_t trait_idx;
    MbMonoTypeId concrete_ty;
    char *drop_fn_c_name;
    char **method_c_names;
    size_t method_count;
} MbOwnedDynImplDef;

/* Open-addressed hash table slot */
typedef struct MbHtSlot {
    uint64_t hash;
    uint32_t value;
    bool occupied;
} MbHtSlot;

typedef struct MbLayoutVisit {
    bool is_enum;
    size_t def_idx;
    uint32_t node_count;
    MbMonoInstId inst_id;
} MbLayoutVisit;

struct MbMonoCtx {
    uint64_t ptr_size;
    uint64_t ptr_align;
    uint32_t max_depth;
    uint32_t max_insts;
    MbMonoDiag last_err;

    /* Hash-consed type pool */
    MbMonoType *types;
    size_t type_count;
    size_t type_cap;
    MbHtSlot *type_ht;
    size_t type_ht_cap;

    /* Registered generic definitions */
    MbOwnedStructDef *structs;
    size_t struct_count;
    size_t struct_cap;

    MbOwnedEnumDef *enums;
    size_t enum_count;
    size_t enum_cap;

    MbOwnedFnDef *fns;
    size_t fn_count;
    size_t fn_cap;
    MbHtSlot *fn_ht;
    size_t fn_ht_cap;

    MbOwnedTraitDef *traits;
    size_t trait_count;
    size_t trait_cap;

    MbOwnedDynImplDef *dyn_impls;
    size_t dyn_impl_count;
    size_t dyn_impl_cap;

    /* Deduplicated instantiation table + open-addressed maps */
    MbMonoInst *insts;
    size_t inst_count;
    size_t inst_cap;

    MbHtSlot *inst_ht;    /* canonical_key -> MbMonoInstId */
    size_t inst_ht_cap;

    MbHtSlot *sym_ht;     /* c_symbol -> MbMonoInstId */
    size_t sym_ht_cap;

    /* FIFO worklist queue */
    MbMonoInstId *worklist;
    size_t wl_head;
    size_t wl_tail;
    size_t wl_cap;
};

/* =========================================================================
 * Diagnostics helper
 * ========================================================================= */

static MbMonoStatus set_err(MbMonoCtx *ctx, MbMonoStatus st, const char *fmt, ...) {
    va_list ap;
    int n;
    if (ctx == NULL) {
        return st;
    }
    ctx->last_err.status = st;
    va_start(ap, fmt);
    n = vsnprintf(ctx->last_err.message, sizeof(ctx->last_err.message), fmt, ap);
    va_end(ap);
    if (n < 0) {
        static const char failure[] = "diagnostic formatting failed";
        memcpy(ctx->last_err.message, failure, sizeof(failure));
    } else if ((size_t)n >= sizeof(ctx->last_err.message)) {
        memcpy(ctx->last_err.message + sizeof(ctx->last_err.message) - sizeof("..."),
               "...", sizeof("..."));
    }
    return st;
}

const MbMonoDiag *mb_mono_last_error(const MbMonoCtx *ctx) {
    return (ctx != NULL) ? &ctx->last_err : NULL;
}

/* =========================================================================
 * Free helpers for owned definitions & instantiations
 * ========================================================================= */

static void free_owned_generics(MbOwnedGenericParam *g, size_t n) {
    size_t i;
    if (g == NULL) { return; }
    for (i = 0u; i < n; i += 1u) {
        free(g[i].name);
    }
    free(g);
}

static void free_owned_fields(MbOwnedField *f, size_t n) {
    size_t i;
    if (f == NULL) { return; }
    for (i = 0u; i < n; i += 1u) {
        free(f[i].name);
    }
    free(f);
}

static void free_owned_caps(MbOwnedCapParam *c, size_t n) {
    size_t i;
    if (c == NULL) { return; }
    for (i = 0u; i < n; i += 1u) {
        free(c[i].name);
        free(c[i].cap_type);
        free(c[i].c_type);
    }
    free(c);
}

static void free_owned_gargs(MbOwnedGenericArg *a, size_t n) {
    size_t i;
    if (a == NULL) { return; }
    for (i = 0u; i < n; i += 1u) {
        free(a[i].const_param);
    }
    free(a);
}

static void free_mono_type_contents(MbMonoType *t) {
    size_t i;
    free(t->module_path);
    free(t->name);
    free(t->elems);
    if (t->args != NULL) {
        for (i = 0u; i < t->arg_count; i += 1u) {
            if (t->args[i].kind == MB_MGARG_CONST_PARAM) {
                free((void *)(uintptr_t)t->args[i].const_param);
            }
        }
        free(t->args);
    }
}

static void free_inst_contents(MbMonoInst *inst) {
    size_t i;
    size_t j;
    free(inst->canonical_key);
    free(inst->c_symbol);
    if (inst->args != NULL) {
        for (i = 0u; i < inst->arg_count; i += 1u) {
            if (inst->args[i].kind == MB_MGARG_CONST_PARAM) {
                free((void *)(uintptr_t)inst->args[i].const_param);
            }
        }
        free(inst->args);
    }
    for (i = 0u; i < inst->field_count; i += 1u) {
        free(inst->fields[i].name);
    }
    free(inst->fields);
    for (i = 0u; i < inst->variant_count; i += 1u) {
        free(inst->variants[i].name);
        for (j = 0u; j < inst->variants[i].field_count; j += 1u) {
            free(inst->variants[i].fields[j].name);
        }
        free(inst->variants[i].fields);
    }
    free(inst->variants);
    for (i = 0u; i < inst->fn_param_count; i += 1u) {
        free(inst->fn_params[i].name);
    }
    free(inst->fn_params);
    for (i = 0u; i < inst->cap_param_count; i += 1u) {
        free(inst->cap_params[i].cap_name);
        free(inst->cap_params[i].cap_type);
        free(inst->cap_params[i].c_type);
        free(inst->cap_params[i].c_param_name);
    }
    free(inst->cap_params);
    for (i = 0u; i < inst->call_count; i += 1u) {
        free(inst->calls[i].callee_c_name);
        free(inst->calls[i].explicit_args_c);
        for (j = 0u; j < inst->calls[i].cap_arg_count; j += 1u) {
            free(inst->calls[i].cap_arg_exprs[j]);
        }
        free(inst->calls[i].cap_arg_exprs);
    }
    free(inst->calls);
    free(inst->vtable_c_name);
    free(inst->coerce_c_name);
    free(inst->drop_tramp_c_name);
}

/* =========================================================================
 * Lifecycle
 * ========================================================================= */

MbMonoCtx *mb_mono_ctx_new(void) {
    MbMonoCtx *ctx = (MbMonoCtx *)calloc(1u, sizeof(MbMonoCtx));
    if (ctx == NULL) {
        return NULL;
    }
    ctx->ptr_size = 8u;
    ctx->ptr_align = 8u;
    ctx->max_depth = MB_MONO_DEFAULT_MAX_DEPTH;
    ctx->max_insts = MB_MONO_DEFAULT_MAX_INSTS;
    return ctx;
}

void mb_mono_ctx_free(MbMonoCtx *ctx) {
    size_t i;
    size_t j;
    if (ctx == NULL) {
        return;
    }
    for (i = 0u; i < ctx->type_count; i += 1u) {
        free_mono_type_contents(&ctx->types[i]);
    }
    free(ctx->types);
    free(ctx->type_ht);

    for (i = 0u; i < ctx->struct_count; i += 1u) {
        free(ctx->structs[i].module_path);
        free(ctx->structs[i].name);
        free_owned_generics(ctx->structs[i].generics, ctx->structs[i].generic_count);
        free_owned_fields(ctx->structs[i].fields, ctx->structs[i].field_count);
    }
    free(ctx->structs);

    for (i = 0u; i < ctx->enum_count; i += 1u) {
        free(ctx->enums[i].module_path);
        free(ctx->enums[i].name);
        free_owned_generics(ctx->enums[i].generics, ctx->enums[i].generic_count);
        for (j = 0u; j < ctx->enums[i].variant_count; j += 1u) {
            free(ctx->enums[i].variants[j].name);
            free_owned_fields(ctx->enums[i].variants[j].fields, ctx->enums[i].variants[j].field_count);
        }
        free(ctx->enums[i].variants);
    }
    free(ctx->enums);

    for (i = 0u; i < ctx->fn_count; i += 1u) {
        free(ctx->fns[i].module_path);
        free(ctx->fns[i].owner_type);
        free(ctx->fns[i].name);
        free_owned_generics(ctx->fns[i].owner_generics, ctx->fns[i].owner_generic_count);
        free_owned_generics(ctx->fns[i].fn_generics, ctx->fns[i].fn_generic_count);
        free_owned_fields(ctx->fns[i].params, ctx->fns[i].param_count);
        free_owned_caps(ctx->fns[i].using_caps, ctx->fns[i].using_cap_count);
        for (j = 0u; j < ctx->fns[i].body_op_count; j += 1u) {
            MbOwnedBodyOp *op = &ctx->fns[i].body_ops[j];
            free(op->cap_name);
            free(op->cap_type);
            free(op->cap_c_expr);
            free(op->callee_module);
            free(op->callee_owner);
            free(op->callee_name);
            free_owned_gargs(op->callee_args, op->callee_arg_count);
            free(op->call_args_c);
            free(op->trait_name);
        }
        free(ctx->fns[i].body_ops);
    }
    free(ctx->fns);
    free(ctx->fn_ht);

    for (i = 0u; i < ctx->trait_count; i += 1u) {
        free(ctx->traits[i].name);
        for (j = 0u; j < ctx->traits[i].method_count; j += 1u) {
            free(ctx->traits[i].methods[j].name);
            free_owned_fields(ctx->traits[i].methods[j].params, ctx->traits[i].methods[j].param_count);
            free_owned_caps(ctx->traits[i].methods[j].using_caps, ctx->traits[i].methods[j].using_cap_count);
        }
        free(ctx->traits[i].methods);
    }
    free(ctx->traits);

    for (i = 0u; i < ctx->dyn_impl_count; i += 1u) {
        free(ctx->dyn_impls[i].trait_name);
        free(ctx->dyn_impls[i].drop_fn_c_name);
        for (j = 0u; j < ctx->dyn_impls[i].method_count; j += 1u) {
            free(ctx->dyn_impls[i].method_c_names[j]);
        }
        free(ctx->dyn_impls[i].method_c_names);
    }
    free(ctx->dyn_impls);

    for (i = 0u; i < ctx->inst_count; i += 1u) {
        free_inst_contents(&ctx->insts[i]);
    }
    free(ctx->insts);
    free(ctx->inst_ht);
    free(ctx->sym_ht);
    free(ctx->worklist);
    free(ctx);
}

void mb_mono_ctx_set_ptr_layout(MbMonoCtx *ctx, uint64_t ptr_size, uint64_t ptr_align) {
    if (ctx == NULL || ptr_size == 0u || !mb_is_pow2_u64(ptr_align)) {
        return;
    }
    ctx->ptr_size = ptr_size;
    ctx->ptr_align = ptr_align;
}

void mb_mono_ctx_set_limits(MbMonoCtx *ctx, uint32_t max_depth, uint32_t max_insts) {
    if (ctx == NULL) {
        return;
    }
    if (max_depth > 0u) {
        ctx->max_depth = max_depth;
    }
    if (max_insts > 0u) {
        ctx->max_insts = max_insts;
    }
}

/* =========================================================================
 * Hash-consed Type Pool
 * ========================================================================= */

MbMonoGenericArg mb_mono_garg_type(MbMonoTypeId ty) {
    MbMonoGenericArg a;
    a.kind = MB_MGARG_TYPE;
    a.ty = ty;
    a.const_val = 0;
    a.const_param = NULL;
    return a;
}

MbMonoGenericArg mb_mono_garg_const(int64_t val) {
    MbMonoGenericArg a;
    a.kind = MB_MGARG_CONST_VAL;
    a.ty = MB_MONO_TYPE_NONE;
    a.const_val = val;
    a.const_param = NULL;
    return a;
}

MbMonoGenericArg mb_mono_garg_const_param(const char *param_name) {
    MbMonoGenericArg a;
    a.kind = MB_MGARG_CONST_PARAM;
    a.ty = MB_MONO_TYPE_NONE;
    a.const_val = 0;
    a.const_param = param_name;
    return a;
}

static uint64_t hash_type_key(const MbMonoType *t) {
    uint64_t h = fnv1a_init();
    size_t i;
    h = fnv1a_u32(h, (uint32_t)t->kind);
    h = fnv1a_u32(h, (uint32_t)t->prim);
    h = fnv1a_u32(h, t->is_mut ? 1u : 0u);
    h = fnv1a_u32(h, t->array_len_is_param ? 1u : 0u);
    h = fnv1a_u64(h, (uint64_t)t->array_len);
    h = fnv1a_cstr(h, t->module_path);
    h = fnv1a_cstr(h, t->name);
    h = fnv1a_u32(h, t->inner);
    h = fnv1a_u64(h, (uint64_t)t->elem_count);
    for (i = 0u; i < t->elem_count; i += 1u) {
        h = fnv1a_u32(h, t->elems[i]);
    }
    h = fnv1a_u64(h, (uint64_t)t->arg_count);
    for (i = 0u; i < t->arg_count; i += 1u) {
        h = fnv1a_u32(h, (uint32_t)t->args[i].kind);
        if (t->args[i].kind == MB_MGARG_TYPE) {
            h = fnv1a_u32(h, t->args[i].ty);
        } else if (t->args[i].kind == MB_MGARG_CONST_VAL) {
            h = fnv1a_u64(h, (uint64_t)t->args[i].const_val);
        } else {
            h = fnv1a_cstr(h, t->args[i].const_param);
        }
    }
    h = fnv1a_u64(h, t->opaque_size);
    h = fnv1a_u64(h, t->opaque_align);
    return h;
}

static bool type_key_eq(const MbMonoType *a, const MbMonoType *b) {
    size_t i;
    if (a->hash != b->hash || a->kind != b->kind || a->prim != b->prim ||
        a->is_mut != b->is_mut || a->array_len_is_param != b->array_len_is_param ||
        a->array_len != b->array_len || a->inner != b->inner ||
        a->elem_count != b->elem_count || a->arg_count != b->arg_count ||
        a->opaque_size != b->opaque_size || a->opaque_align != b->opaque_align) {
        return false;
    }
    if (!mb_str_eq_safe(a->module_path, b->module_path) || !mb_str_eq_safe(a->name, b->name)) {
        return false;
    }
    for (i = 0u; i < a->elem_count; i += 1u) {
        if (a->elems[i] != b->elems[i]) {
            return false;
        }
    }
    for (i = 0u; i < a->arg_count; i += 1u) {
        if (a->args[i].kind != b->args[i].kind) {
            return false;
        }
        if (a->args[i].kind == MB_MGARG_TYPE) {
            if (a->args[i].ty != b->args[i].ty) {
                return false;
            }
        } else if (a->args[i].kind == MB_MGARG_CONST_VAL) {
            if (a->args[i].const_val != b->args[i].const_val) {
                return false;
            }
        } else {
            if (!mb_str_eq_safe(a->args[i].const_param, b->args[i].const_param)) {
                return false;
            }
        }
    }
    return true;
}

static uint32_t sat_add_u32(uint32_t a, uint32_t b) {
    if (a > UINT32_MAX - b) {
        return UINT32_MAX;
    }
    return a + b;
}

static uint32_t compute_type_nodes(const MbMonoCtx *ctx, const MbMonoType *t) {
    uint32_t total = 1u;
    size_t i;
    if (t->inner != MB_MONO_TYPE_NONE && t->inner < ctx->type_count) {
        total = sat_add_u32(total, ctx->types[t->inner].node_count);
    }
    for (i = 0u; i < t->elem_count; i += 1u) {
        if (t->elems[i] != MB_MONO_TYPE_NONE && t->elems[i] < ctx->type_count) {
            total = sat_add_u32(total, ctx->types[t->elems[i]].node_count);
        }
    }
    for (i = 0u; i < t->arg_count; i += 1u) {
        if (t->args[i].kind == MB_MGARG_TYPE &&
            t->args[i].ty != MB_MONO_TYPE_NONE &&
            t->args[i].ty < ctx->type_count) {
            total = sat_add_u32(total, ctx->types[t->args[i].ty].node_count);
        } else {
            total = sat_add_u32(total, 1u);
        }
    }
    return total;
}

/* Grow before the next insertion reaches 70%, without scaling the full capacity. */
static bool ht_needs_growth(size_t count, size_t capacity) {
    size_t threshold = (capacity / 10u) * 7u + ((capacity % 10u) * 7u + 9u) / 10u;
    return capacity == 0u || count >= threshold - 1u;
}

static bool grow_ht(MbHtSlot **table, size_t *capacity) {
    size_t new_cap;
    size_t i;
    MbHtSlot *nt;
    if (*capacity > SIZE_MAX / 2u) {
        return false;
    }
    new_cap = *capacity == 0u ? 64u : *capacity * 2u;
    if (new_cap > SIZE_MAX / sizeof(*nt)) {
        return false;
    }
    nt = (MbHtSlot *)calloc(new_cap, sizeof(*nt));
    if (nt == NULL) {
        return false;
    }
    for (i = 0u; i < *capacity; i += 1u) {
        MbHtSlot slot = (*table)[i];
        if (slot.occupied) {
            size_t idx = (size_t)slot.hash & (new_cap - 1u);
            while (nt[idx].occupied) {
                idx = (idx + 1u) & (new_cap - 1u);
            }
            nt[idx] = slot;
        }
    }
    free(*table);
    *table = nt;
    *capacity = new_cap;
    return true;
}

static MbMonoTypeId intern_type(MbMonoCtx *ctx, const MbMonoType *key_in) {
    MbMonoType probe;
    size_t mask;
    size_t idx;
    MbMonoType owned;
    size_t i;
    MbMonoTypeId id;

    if (ctx == NULL) {
        return MB_MONO_TYPE_NONE;
    }
    probe = *key_in;
    /* Check before hashing. Substitution copies the same arrays at these widths. */
    if (probe.elem_count > SIZE_MAX / sizeof(*probe.elems) ||
        probe.arg_count > SIZE_MAX / sizeof(*probe.args)) {
        (void)set_err(ctx, MB_MONO_ERR_INVALID_ARG, "type argument array too large");
        return MB_MONO_TYPE_NONE;
    }
    probe.hash = hash_type_key(&probe);

    if (ht_needs_growth(ctx->type_count, ctx->type_ht_cap)) {
        if (!grow_ht(&ctx->type_ht, &ctx->type_ht_cap)) {
            (void)set_err(ctx, MB_MONO_ERR_OOM, "out of memory growing type hash table");
            return MB_MONO_TYPE_NONE;
        }
    }

    mask = ctx->type_ht_cap - 1u;
    idx = (size_t)(probe.hash & (uint64_t)mask);
    while (ctx->type_ht[idx].occupied) {
        MbMonoTypeId existing_id = ctx->type_ht[idx].value;
        if (ctx->type_ht[idx].hash == probe.hash && type_key_eq(&ctx->types[existing_id], &probe)) {
            return existing_id;
        }
        idx = (idx + 1u) & mask;
    }

    if (ctx->type_count >= (size_t)UINT32_MAX - 1u) {
        (void)set_err(ctx, MB_MONO_ERR_OOM, "type pool limit exceeded");
        return MB_MONO_TYPE_NONE;
    }
    void *grown = mb_grow_array(ctx->types, &ctx->type_cap, sizeof(MbMonoType), ctx->type_count + 1u);
    if (grown == NULL) {
        (void)set_err(ctx, MB_MONO_ERR_OOM, "out of memory growing type pool");
        return MB_MONO_TYPE_NONE;
    }
    ctx->types = grown;

    memset(&owned, 0, sizeof(owned));
    owned.kind = probe.kind;
    owned.prim = probe.prim;
    owned.is_mut = probe.is_mut;
    owned.array_len_is_param = probe.array_len_is_param;
    owned.array_len = probe.array_len;
    owned.inner = probe.inner;
    owned.opaque_size = probe.opaque_size;
    owned.opaque_align = probe.opaque_align;
    owned.hash = probe.hash;
    owned.module_path = mb_strdup(probe.module_path);
    owned.name = mb_strdup(probe.name);
    if (owned.module_path == NULL || owned.name == NULL) {
        free_mono_type_contents(&owned);
        (void)set_err(ctx, MB_MONO_ERR_OOM, "out of memory duplicating type name");
        return MB_MONO_TYPE_NONE;
    }
    if (probe.elem_count > 0u) {
        owned.elems = (MbMonoTypeId *)malloc(probe.elem_count * sizeof(MbMonoTypeId));
        if (owned.elems == NULL) {
            free_mono_type_contents(&owned);
            (void)set_err(ctx, MB_MONO_ERR_OOM, "out of memory duplicating type elems");
            return MB_MONO_TYPE_NONE;
        }
        memcpy(owned.elems, probe.elems, probe.elem_count * sizeof(MbMonoTypeId));
        owned.elem_count = probe.elem_count;
    }
    if (probe.arg_count > 0u) {
        owned.args = (MbMonoGenericArg *)calloc(probe.arg_count, sizeof(MbMonoGenericArg));
        if (owned.args == NULL) {
            free_mono_type_contents(&owned);
            (void)set_err(ctx, MB_MONO_ERR_OOM, "out of memory duplicating generic args");
            return MB_MONO_TYPE_NONE;
        }
        owned.arg_count = probe.arg_count;
        for (i = 0u; i < probe.arg_count; i += 1u) {
            owned.args[i] = probe.args[i];
            if (probe.args[i].kind == MB_MGARG_CONST_PARAM) {
                owned.args[i].const_param = mb_strdup(probe.args[i].const_param);
                if (owned.args[i].const_param == NULL) {
                    free_mono_type_contents(&owned);
                    (void)set_err(ctx, MB_MONO_ERR_OOM, "out of memory duplicating const param");
                    return MB_MONO_TYPE_NONE;
                }
            }
        }
    }
    owned.node_count = compute_type_nodes(ctx, &owned);

    id = (MbMonoTypeId)ctx->type_count;
    ctx->types[ctx->type_count] = owned;
    ctx->type_count += 1u;
    ctx->type_ht[idx].hash = owned.hash;
    ctx->type_ht[idx].value = id;
    ctx->type_ht[idx].occupied = true;
    return id;
}

MbMonoTypeId mb_mono_ty_prim(MbMonoCtx *ctx, MbMonoPrim prim) {
    MbMonoType t;
    memset(&t, 0, sizeof(t));
    t.kind = MB_MTY_PRIM;
    t.prim = prim;
    t.inner = MB_MONO_TYPE_NONE;
    return intern_type(ctx, &t);
}

MbMonoTypeId mb_mono_ty_param(MbMonoCtx *ctx, const char *name) {
    MbMonoType t;
    if (name == NULL || name[0] == '\0') {
        return MB_MONO_TYPE_NONE;
    }
    memset(&t, 0, sizeof(t));
    t.kind = MB_MTY_PARAM;
    t.name = (char *)(uintptr_t)name;
    t.inner = MB_MONO_TYPE_NONE;
    return intern_type(ctx, &t);
}

MbMonoTypeId mb_mono_ty_ptr(MbMonoCtx *ctx, bool is_mut, MbMonoTypeId inner) {
    MbMonoType t;
    if (inner == MB_MONO_TYPE_NONE) {
        return MB_MONO_TYPE_NONE;
    }
    memset(&t, 0, sizeof(t));
    t.kind = MB_MTY_PTR;
    t.is_mut = is_mut;
    t.inner = inner;
    return intern_type(ctx, &t);
}

MbMonoTypeId mb_mono_ty_ref(MbMonoCtx *ctx, bool is_mut, MbMonoTypeId inner) {
    MbMonoType t;
    if (inner == MB_MONO_TYPE_NONE) {
        return MB_MONO_TYPE_NONE;
    }
    memset(&t, 0, sizeof(t));
    t.kind = MB_MTY_REF;
    t.is_mut = is_mut;
    t.inner = inner;
    return intern_type(ctx, &t);
}

MbMonoTypeId mb_mono_ty_slice(MbMonoCtx *ctx, bool is_mut, MbMonoTypeId elem) {
    MbMonoType t;
    if (elem == MB_MONO_TYPE_NONE) {
        return MB_MONO_TYPE_NONE;
    }
    memset(&t, 0, sizeof(t));
    t.kind = MB_MTY_SLICE;
    t.is_mut = is_mut;
    t.inner = elem;
    return intern_type(ctx, &t);
}

MbMonoTypeId mb_mono_ty_array(MbMonoCtx *ctx, MbMonoTypeId elem, int64_t len) {
    MbMonoType t;
    if (elem == MB_MONO_TYPE_NONE || len < 0) {
        return MB_MONO_TYPE_NONE;
    }
    memset(&t, 0, sizeof(t));
    t.kind = MB_MTY_ARRAY;
    t.inner = elem;
    t.array_len = len;
    t.array_len_is_param = false;
    return intern_type(ctx, &t);
}

MbMonoTypeId mb_mono_ty_array_const_param(MbMonoCtx *ctx, MbMonoTypeId elem, const char *const_param) {
    MbMonoType t;
    if (elem == MB_MONO_TYPE_NONE || const_param == NULL || const_param[0] == '\0') {
        return MB_MONO_TYPE_NONE;
    }
    memset(&t, 0, sizeof(t));
    t.kind = MB_MTY_ARRAY;
    t.inner = elem;
    t.array_len_is_param = true;
    t.name = (char *)(uintptr_t)const_param;
    return intern_type(ctx, &t);
}

MbMonoTypeId mb_mono_ty_tuple(MbMonoCtx *ctx, const MbMonoTypeId *elems, size_t elem_count) {
    MbMonoType t;
    if (elem_count > 0u && elems == NULL) {
        return MB_MONO_TYPE_NONE;
    }
    memset(&t, 0, sizeof(t));
    t.kind = MB_MTY_TUPLE;
    t.inner = MB_MONO_TYPE_NONE;
    t.elems = (MbMonoTypeId *)(uintptr_t)elems;
    t.elem_count = elem_count;
    return intern_type(ctx, &t);
}

MbMonoTypeId mb_mono_ty_adt(
    MbMonoCtx *ctx,
    const char *module_path,
    const char *name,
    const MbMonoGenericArg *args,
    size_t arg_count
) {
    MbMonoType t;
    if (name == NULL || name[0] == '\0' || (arg_count > 0u && args == NULL)) {
        return MB_MONO_TYPE_NONE;
    }
    memset(&t, 0, sizeof(t));
    t.kind = MB_MTY_ADT;
    t.module_path = (char *)(uintptr_t)(module_path != NULL ? module_path : "");
    t.name = (char *)(uintptr_t)name;
    t.inner = MB_MONO_TYPE_NONE;
    t.args = (MbMonoGenericArg *)(uintptr_t)args;
    t.arg_count = arg_count;
    return intern_type(ctx, &t);
}

MbMonoTypeId mb_mono_ty_dyn(MbMonoCtx *ctx, const char *trait_name, bool is_mut) {
    MbMonoType t;
    if (trait_name == NULL || trait_name[0] == '\0') {
        return MB_MONO_TYPE_NONE;
    }
    memset(&t, 0, sizeof(t));
    t.kind = MB_MTY_DYN_TRAIT;
    t.name = (char *)(uintptr_t)trait_name;
    t.is_mut = is_mut;
    t.inner = MB_MONO_TYPE_NONE;
    return intern_type(ctx, &t);
}

MbMonoTypeId mb_mono_ty_fn_ptr(
    MbMonoCtx *ctx,
    const MbMonoTypeId *params,
    size_t param_count,
    MbMonoTypeId ret_ty
) {
    MbMonoType t;
    if (ret_ty == MB_MONO_TYPE_NONE || (param_count > 0u && params == NULL)) {
        return MB_MONO_TYPE_NONE;
    }
    memset(&t, 0, sizeof(t));
    t.kind = MB_MTY_FN_PTR;
    t.inner = ret_ty;
    t.elems = (MbMonoTypeId *)(uintptr_t)params;
    t.elem_count = param_count;
    return intern_type(ctx, &t);
}

MbMonoTypeId mb_mono_ty_opaque_c(
    MbMonoCtx *ctx,
    const char *c_name,
    uint64_t size,
    uint64_t align
) {
    MbMonoType t;
    if (c_name == NULL || c_name[0] == '\0' || !mb_is_pow2_u64(align)) {
        return MB_MONO_TYPE_NONE;
    }
    memset(&t, 0, sizeof(t));
    t.kind = MB_MTY_OPAQUE_C;
    t.name = (char *)(uintptr_t)c_name;
    t.inner = MB_MONO_TYPE_NONE;
    t.opaque_size = size;
    t.opaque_align = align;
    return intern_type(ctx, &t);
}

const MbMonoType *mb_mono_get_type(const MbMonoCtx *ctx, MbMonoTypeId id) {
    if (ctx == NULL || id == MB_MONO_TYPE_NONE || (size_t)id >= ctx->type_count) {
        return NULL;
    }
    return &ctx->types[id];
}

uint32_t mb_mono_type_node_count(const MbMonoCtx *ctx, MbMonoTypeId id) {
    const MbMonoType *t = mb_mono_get_type(ctx, id);
    return (t != NULL) ? t->node_count : 0u;
}

/* =========================================================================
 * Type Substitution Engine
 * ========================================================================= */

MbMonoStatus mb_mono_build_subst(
    MbMonoCtx *ctx,
    const MbMonoGenericParam *params,
    size_t param_count,
    const MbMonoGenericArg *args,
    size_t arg_count,
    MbMonoSubst *out_subst
) {
    size_t i;
    if (ctx == NULL || out_subst == NULL ||
        param_count > SIZE_MAX / sizeof(*params) || arg_count > SIZE_MAX / sizeof(*args) ||
        (param_count > 0u && params == NULL) ||
        (arg_count > 0u && args == NULL)) {
        return set_err(ctx, MB_MONO_ERR_INVALID_ARG, "invalid substitution arguments");
    }
    mb_subst_init(out_subst);
    if (param_count != arg_count) {
        return set_err(ctx, MB_MONO_ERR_ARITY_MISMATCH,
                       "generic argument arity mismatch: expected %zu, got %zu",
                       param_count, arg_count);
    }
    for (i = 0u; i < param_count; i += 1u) {
        if (params[i].name == NULL || params[i].name[0] == '\0') {
            mb_subst_free(out_subst);
            return set_err(ctx, MB_MONO_ERR_INVALID_ARG, "missing generic parameter name");
        }
        if (params[i].is_const) {
            if (args[i].kind != MB_MGARG_CONST_VAL) {
                mb_subst_free(out_subst);
                return set_err(ctx, MB_MONO_ERR_ARG_KIND_MISMATCH,
                               "const generic param '%s' requires a concrete const value",
                               params[i].name);
            }
            if (!mb_subst_bind_const(out_subst, params[i].name, args[i].const_val)) {
                mb_subst_free(out_subst);
                return set_err(ctx, MB_MONO_ERR_OOM, "out of memory binding const param");
            }
        } else {
            if (args[i].kind != MB_MGARG_TYPE || args[i].ty == MB_MONO_TYPE_NONE) {
                mb_subst_free(out_subst);
                return set_err(ctx, MB_MONO_ERR_ARG_KIND_MISMATCH,
                               "type generic param '%s' requires a type argument",
                               params[i].name);
            }
            if (!mb_subst_bind_type(out_subst, params[i].name, args[i].ty)) {
                mb_subst_free(out_subst);
                return set_err(ctx, MB_MONO_ERR_OOM, "out of memory binding type param");
            }
        }
    }
    return MB_MONO_OK;
}

static MbMonoStatus subst_type_rec(
    MbMonoCtx *ctx,
    MbMonoTypeId ty,
    const MbMonoSubst *subst,
    uint32_t depth,
    MbMonoTypeId *out_ty
) {
    const MbMonoType *t;
    MbMonoTypeId inner_sub;
    MbMonoStatus st;

    if (depth > ctx->max_depth) {
        return set_err(ctx, MB_MONO_ERR_RECURSION_LIMIT,
                       "type substitution exceeded max depth %lu", (unsigned long)ctx->max_depth);
    }
    t = mb_mono_get_type(ctx, ty);
    if (t == NULL) {
        return set_err(ctx, MB_MONO_ERR_INVALID_ARG, "invalid type id %lu in substitution",
                       (unsigned long)ty);
    }

    switch (t->kind) {
        case MB_MTY_PRIM:
        case MB_MTY_DYN_TRAIT:
        case MB_MTY_OPAQUE_C:
            *out_ty = ty;
            return MB_MONO_OK;

        case MB_MTY_PARAM: {
            MbMonoTypeId bound = MB_MONO_TYPE_NONE;
            if (subst == NULL || !mb_subst_lookup_type(subst, t->name, &bound)) {
                return set_err(ctx, MB_MONO_ERR_UNBOUND_PARAM,
                               "unbound generic type parameter '%s'", t->name);
            }
            *out_ty = bound;
            return MB_MONO_OK;
        }

        case MB_MTY_PTR: {
            bool is_mut = t->is_mut;
            st = subst_type_rec(ctx, t->inner, subst, depth + 1u, &inner_sub);
            if (st != MB_MONO_OK) {
                return st;
            }
            *out_ty = mb_mono_ty_ptr(ctx, is_mut, inner_sub);
            return (*out_ty != MB_MONO_TYPE_NONE) ? MB_MONO_OK : ctx->last_err.status;
        }

        case MB_MTY_REF: {
            bool is_mut = t->is_mut;
            st = subst_type_rec(ctx, t->inner, subst, depth + 1u, &inner_sub);
            if (st != MB_MONO_OK) {
                return st;
            }
            *out_ty = mb_mono_ty_ref(ctx, is_mut, inner_sub);
            return (*out_ty != MB_MONO_TYPE_NONE) ? MB_MONO_OK : ctx->last_err.status;
        }

        case MB_MTY_SLICE: {
            bool is_mut = t->is_mut;
            st = subst_type_rec(ctx, t->inner, subst, depth + 1u, &inner_sub);
            if (st != MB_MONO_OK) {
                return st;
            }
            *out_ty = mb_mono_ty_slice(ctx, is_mut, inner_sub);
            return (*out_ty != MB_MONO_TYPE_NONE) ? MB_MONO_OK : ctx->last_err.status;
        }

        case MB_MTY_ARRAY: {
            bool len_is_param = t->array_len_is_param;
            int64_t len = t->array_len;
            char *param_name = len_is_param ? mb_strdup(t->name) : NULL;
            if (len_is_param && param_name == NULL) {
                return set_err(ctx, MB_MONO_ERR_OOM, "out of memory cloning const array param");
            }
            st = subst_type_rec(ctx, t->inner, subst, depth + 1u, &inner_sub);
            if (st != MB_MONO_OK) {
                free(param_name);
                return st;
            }
            if (len_is_param) {
                if (subst == NULL || !mb_subst_lookup_const(subst, param_name, &len)) {
                    st = set_err(ctx, MB_MONO_ERR_UNBOUND_PARAM,
                                 "unbound const generic array length '%s'", param_name);
                    free(param_name);
                    return st;
                }
                free(param_name);
            }
            if (len < 0) {
                return set_err(ctx, MB_MONO_ERR_INVALID_ARRAY_LEN,
                               "negative array length %lld after substitution", (long long)len);
            }
            *out_ty = mb_mono_ty_array(ctx, inner_sub, len);
            return (*out_ty != MB_MONO_TYPE_NONE) ? MB_MONO_OK : ctx->last_err.status;
        }

        case MB_MTY_TUPLE: {
            size_t n = t->elem_count;
            MbMonoTypeId *elems = NULL;
            size_t i;
            if (n > 0u) {
                elems = (MbMonoTypeId *)malloc(n * sizeof(MbMonoTypeId));
                if (elems == NULL) {
                    return set_err(ctx, MB_MONO_ERR_OOM, "out of memory substituting tuple");
                }
                for (i = 0u; i < n; i += 1u) {
                    MbMonoTypeId orig = ctx->types[ty].elems[i];
                    st = subst_type_rec(ctx, orig, subst, depth + 1u, &elems[i]);
                    if (st != MB_MONO_OK) {
                        free(elems);
                        return st;
                    }
                }
            }
            *out_ty = mb_mono_ty_tuple(ctx, elems, n);
            free(elems);
            return (*out_ty != MB_MONO_TYPE_NONE) ? MB_MONO_OK : ctx->last_err.status;
        }

        case MB_MTY_FN_PTR: {
            size_t n = t->elem_count;
            MbMonoTypeId *params = NULL;
            MbMonoTypeId ret_sub = MB_MONO_TYPE_NONE;
            size_t i;
            if (n > 0u) {
                params = (MbMonoTypeId *)malloc(n * sizeof(MbMonoTypeId));
                if (params == NULL) {
                    return set_err(ctx, MB_MONO_ERR_OOM, "out of memory substituting fn ptr");
                }
                for (i = 0u; i < n; i += 1u) {
                    MbMonoTypeId orig = ctx->types[ty].elems[i];
                    st = subst_type_rec(ctx, orig, subst, depth + 1u, &params[i]);
                    if (st != MB_MONO_OK) {
                        free(params);
                        return st;
                    }
                }
            }
            st = subst_type_rec(ctx, ctx->types[ty].inner, subst, depth + 1u, &ret_sub);
            if (st != MB_MONO_OK) {
                free(params);
                return st;
            }
            *out_ty = mb_mono_ty_fn_ptr(ctx, params, n, ret_sub);
            free(params);
            return (*out_ty != MB_MONO_TYPE_NONE) ? MB_MONO_OK : ctx->last_err.status;
        }

        case MB_MTY_ADT: {
            size_t n = t->arg_count;
            char *mod_copy = mb_strdup(t->module_path);
            char *name_copy = mb_strdup(t->name);
            MbMonoGenericArg *new_args = NULL;
            size_t i;
            if (mod_copy == NULL || name_copy == NULL) {
                free(mod_copy);
                free(name_copy);
                return set_err(ctx, MB_MONO_ERR_OOM, "out of memory cloning ADT name");
            }
            if (n > 0u) {
                new_args = (MbMonoGenericArg *)calloc(n, sizeof(MbMonoGenericArg));
                if (new_args == NULL) {
                    free(mod_copy);
                    free(name_copy);
                    return set_err(ctx, MB_MONO_ERR_OOM, "out of memory substituting ADT args");
                }
                for (i = 0u; i < n; i += 1u) {
                    MbMonoGenericArg orig = ctx->types[ty].args[i];
                    if (orig.kind == MB_MGARG_TYPE) {
                        MbMonoTypeId sub_a = MB_MONO_TYPE_NONE;
                        st = subst_type_rec(ctx, orig.ty, subst, depth + 1u, &sub_a);
                        if (st != MB_MONO_OK) {
                            free(mod_copy);
                            free(name_copy);
                            free(new_args);
                            return st;
                        }
                        new_args[i] = mb_mono_garg_type(sub_a);
                    } else if (orig.kind == MB_MGARG_CONST_VAL) {
                        new_args[i] = mb_mono_garg_const(orig.const_val);
                    } else {
                        int64_t val = 0;
                        if (subst == NULL || !mb_subst_lookup_const(subst, orig.const_param, &val)) {
                            st = set_err(ctx, MB_MONO_ERR_UNBOUND_PARAM,
                                         "unbound const generic argument '%s'", orig.const_param);
                            free(mod_copy);
                            free(name_copy);
                            free(new_args);
                            return st;
                        }
                        new_args[i] = mb_mono_garg_const(val);
                    }
                }
            }
            *out_ty = mb_mono_ty_adt(ctx, mod_copy, name_copy, new_args, n);
            free(mod_copy);
            free(name_copy);
            free(new_args);
            return (*out_ty != MB_MONO_TYPE_NONE) ? MB_MONO_OK : ctx->last_err.status;
        }
    }
    return MB_MONO_ERR_INVALID_ARG;
}

MbMonoStatus mb_mono_subst_type(
    MbMonoCtx *ctx,
    MbMonoTypeId ty,
    const MbMonoSubst *subst,
    MbMonoTypeId *out_ty
) {
    if (ctx == NULL || out_ty == NULL) {
        return MB_MONO_ERR_INVALID_ARG;
    }
    return subst_type_rec(ctx, ty, subst, 0u, out_ty);
}

/* =========================================================================
 * Deterministic, Collision-Free, Valid-C99 Symbol Mangling
 * ========================================================================= */

static const char *prim_mangle_name(MbMonoPrim p) {
    switch (p) {
        case MB_MPRIM_UNIT: return "unit";
        case MB_MPRIM_BOOL: return "bool";
        case MB_MPRIM_U8: return "u8";
        case MB_MPRIM_U16: return "u16";
        case MB_MPRIM_U32: return "u32";
        case MB_MPRIM_U64: return "u64";
        case MB_MPRIM_U128: return "u128";
        case MB_MPRIM_USIZE: return "usize";
        case MB_MPRIM_I8: return "i8";
        case MB_MPRIM_I16: return "i16";
        case MB_MPRIM_I32: return "i32";
        case MB_MPRIM_I64: return "i64";
        case MB_MPRIM_I128: return "i128";
        case MB_MPRIM_ISIZE: return "isize";
        case MB_MPRIM_F32: return "f32";
        case MB_MPRIM_F64: return "f64";
        case MB_MPRIM_CHAR: return "char";
        case MB_MPRIM_STR: return "str";
        case MB_MPRIM_NEVER: return "never";
    }
    return "unknown";
}

static bool push_sanitized_path(MbMonoBuf *out, const char *path) {
    size_t i;
    if (path == NULL || path[0] == '\0') {
        return true;
    }
    for (i = 0u; path[i] != '\0'; i += 1u) {
        unsigned char c = (unsigned char)path[i];
        if (c == (unsigned char)':' && path[i + 1u] == ':') {
            if (!mb_mono_buf_push_cstr(out, "__")) {
                return false;
            }
            i += 1u;
        } else if (isalnum(c) || c == (unsigned char)'_') {
            if (!mb_mono_buf_push_char(out, (char)c)) {
                return false;
            }
        } else {
            if (!mb_mono_buf_push_char(out, '_')) {
                return false;
            }
        }
    }
    return true;
}

static bool mangle_const_val(MbMonoBuf *out, int64_t val) {
    uint64_t mag;
    if (val < 0) {
        if (!mb_mono_buf_push_cstr(out, "cn")) {
            return false;
        }
        mag = (uint64_t)0u - (uint64_t)val;
    } else {
        if (!mb_mono_buf_push_char(out, 'c')) {
            return false;
        }
        mag = (uint64_t)val;
    }
    return mb_mono_buf_push_u64(out, mag);
}

static bool mangle_type_rec(const MbMonoCtx *ctx, MbMonoTypeId ty, bool bracket_generic_adt, MbMonoBuf *out);

static bool mangle_garg_list(
    const MbMonoCtx *ctx,
    const MbMonoGenericArg *args,
    size_t arg_count,
    MbMonoBuf *out
) {
    size_t i;
    bool bracket_nested = (arg_count > 1u);
    if ((arg_count > 0u && args == NULL) || arg_count > SIZE_MAX / sizeof(*args)) {
        return false;
    }
    for (i = 0u; i < arg_count; i += 1u) {
        if (!mb_mono_buf_push_cstr(out, "__")) {
            return false;
        }
        if (args[i].kind == MB_MGARG_TYPE) {
            if (!mangle_type_rec(ctx, args[i].ty, bracket_nested, out)) {
                return false;
            }
        } else if (args[i].kind == MB_MGARG_CONST_VAL) {
            if (!mangle_const_val(out, args[i].const_val)) {
                return false;
            }
        } else {
            if (!mb_mono_buf_push_cstr(out, "cp_")) {
                return false;
            }
            if (!push_sanitized_path(out, args[i].const_param)) {
                return false;
            }
        }
    }
    return true;
}

static bool mangle_type_rec(const MbMonoCtx *ctx, MbMonoTypeId ty, bool bracket_generic_adt, MbMonoBuf *out) {
    const MbMonoType *t = mb_mono_get_type(ctx, ty);
    size_t i;
    if (t == NULL) {
        return false;
    }
    switch (t->kind) {
        case MB_MTY_PRIM:
            return mb_mono_buf_push_cstr(out, prim_mangle_name(t->prim));

        case MB_MTY_PARAM:
            return push_sanitized_path(out, t->name);

        case MB_MTY_PTR:
            if (!mb_mono_buf_push_cstr(out, t->is_mut ? "ptrmut_" : "ptr_")) {
                return false;
            }
            return mangle_type_rec(ctx, t->inner, true, out);

        case MB_MTY_REF:
            if (!mb_mono_buf_push_cstr(out, t->is_mut ? "refmut_" : "ref_")) {
                return false;
            }
            return mangle_type_rec(ctx, t->inner, true, out);

        case MB_MTY_SLICE:
            if (!mb_mono_buf_push_cstr(out, t->is_mut ? "slicemut_" : "slice_")) {
                return false;
            }
            return mangle_type_rec(ctx, t->inner, true, out);

        case MB_MTY_ARRAY:
            if (!mb_mono_buf_push_cstr(out, "arr_")) {
                return false;
            }
            if (!mangle_type_rec(ctx, t->inner, true, out)) {
                return false;
            }
            if (!mb_mono_buf_push_char(out, '_')) {
                return false;
            }
            if (t->array_len_is_param) {
                if (!mb_mono_buf_push_cstr(out, "cp_")) {
                    return false;
                }
                return push_sanitized_path(out, t->name);
            }
            return mangle_const_val(out, t->array_len);

        case MB_MTY_TUPLE:
            if (!mb_mono_buf_push_cstr(out, "tup")) {
                return false;
            }
            if (!mb_mono_buf_push_u64(out, (uint64_t)t->elem_count)) {
                return false;
            }
            for (i = 0u; i < t->elem_count; i += 1u) {
                if (!mb_mono_buf_push_char(out, '_')) {
                    return false;
                }
                if (!mangle_type_rec(ctx, t->elems[i], true, out)) {
                    return false;
                }
            }
            return true;

        case MB_MTY_ADT: {
            bool wrap = bracket_generic_adt && (t->arg_count > 0u);
            if (wrap) {
                if (!mb_mono_buf_push_char(out, 'g') ||
                    !mb_mono_buf_push_u64(out, (uint64_t)t->arg_count) ||
                    !mb_mono_buf_push_char(out, '_')) {
                    return false;
                }
            }
            if (t->module_path != NULL && t->module_path[0] != '\0') {
                if (!push_sanitized_path(out, t->module_path) ||
                    !mb_mono_buf_push_cstr(out, "__")) {
                    return false;
                }
            }
            if (!push_sanitized_path(out, t->name)) {
                return false;
            }
            if (!mangle_garg_list(ctx, t->args, t->arg_count, out)) {
                return false;
            }
            if (wrap) {
                if (!mb_mono_buf_push_cstr(out, "_eg")) {
                    return false;
                }
            }
            return true;
        }

        case MB_MTY_DYN_TRAIT:
            if (!mb_mono_buf_push_cstr(out, t->is_mut ? "dynmut_" : "dyn_")) {
                return false;
            }
            return push_sanitized_path(out, t->name);

        case MB_MTY_FN_PTR:
            if (!mb_mono_buf_push_cstr(out, "fn") ||
                !mb_mono_buf_push_u64(out, (uint64_t)t->elem_count)) {
                return false;
            }
            for (i = 0u; i < t->elem_count; i += 1u) {
                if (!mb_mono_buf_push_char(out, '_') ||
                    !mangle_type_rec(ctx, t->elems[i], true, out)) {
                    return false;
                }
            }
            if (!mb_mono_buf_push_cstr(out, "_r_")) {
                return false;
            }
            return mangle_type_rec(ctx, t->inner, true, out);

        case MB_MTY_OPAQUE_C:
            return push_sanitized_path(out, t->name);
    }
    return false;
}

static bool finalize_c99_symbol(MbMonoBuf *out) {
    const char *s = mb_mono_buf_cstr(out);
    if (s[0] == '\0' || s[0] == '_' || isdigit((unsigned char)s[0]) || mb_is_c99_keyword(s)) {
        char *orig = mb_strdup(s);
        bool ok;
        if (orig == NULL) {
            return false;
        }
        mb_mono_buf_clear(out);
        ok = mb_mono_buf_push_cstr(out, "mb_") && mb_mono_buf_push_cstr(out, orig);
        free(orig);
        return ok;
    }
    return true;
}

bool mb_mono_mangle_type(const MbMonoCtx *ctx, MbMonoTypeId ty, MbMonoBuf *out) {
    if (ctx == NULL || out == NULL) {
        return false;
    }
    if (!mangle_type_rec(ctx, ty, false, out)) {
        return false;
    }
    return finalize_c99_symbol(out);
}

bool mb_mono_mangle_adt(
    const MbMonoCtx *ctx,
    const char *module_path,
    const char *name,
    const MbMonoGenericArg *args,
    size_t arg_count,
    MbMonoBuf *out
) {
    if (ctx == NULL || name == NULL || name[0] == '\0' || out == NULL) {
        return false;
    }
    if (module_path != NULL && module_path[0] != '\0') {
        if (!push_sanitized_path(out, module_path) || !mb_mono_buf_push_cstr(out, "__")) {
            return false;
        }
    }
    if (!push_sanitized_path(out, name)) {
        return false;
    }
    if (!mangle_garg_list(ctx, args, arg_count, out)) {
        return false;
    }
    return finalize_c99_symbol(out);
}

bool mb_mono_mangle_fn(
    const MbMonoCtx *ctx,
    const char *module_path,
    const char *owner_type,
    const MbMonoGenericArg *owner_args,
    size_t owner_arg_count,
    const char *fn_name,
    const MbMonoGenericArg *fn_args,
    size_t fn_arg_count,
    MbMonoBuf *out
) {
    if (ctx == NULL || fn_name == NULL || fn_name[0] == '\0' || out == NULL) {
        return false;
    }
    if (module_path != NULL && module_path[0] != '\0') {
        if (!push_sanitized_path(out, module_path) || !mb_mono_buf_push_cstr(out, "__")) {
            return false;
        }
    }
    if (owner_type != NULL && owner_type[0] != '\0') {
        if (!push_sanitized_path(out, owner_type) ||
            !mangle_garg_list(ctx, owner_args, owner_arg_count, out) ||
            !mb_mono_buf_push_cstr(out, "__")) {
            return false;
        }
    }
    if (!push_sanitized_path(out, fn_name)) {
        return false;
    }
    if (!mangle_garg_list(ctx, fn_args, fn_arg_count, out)) {
        return false;
    }
    return finalize_c99_symbol(out);
}

/* Exact structural key serialization (unambiguous, collision-free primary key) */
static bool push_canonical_type_key(const MbMonoCtx *ctx, MbMonoTypeId ty, MbMonoBuf *out) {
    const MbMonoType *t = mb_mono_get_type(ctx, ty);
    size_t i;
    if (t == NULL) {
        return false;
    }
    switch (t->kind) {
        case MB_MTY_PRIM:
            return mb_mono_buf_push_cstr(out, prim_mangle_name(t->prim));
        case MB_MTY_PARAM:
            return mb_mono_buf_push_char(out, '$') && mb_mono_buf_push_cstr(out, t->name);
        case MB_MTY_PTR:
            return mb_mono_buf_push_cstr(out, t->is_mut ? "*mut(" : "*const(") &&
                   push_canonical_type_key(ctx, t->inner, out) &&
                   mb_mono_buf_push_char(out, ')');
        case MB_MTY_REF:
            return mb_mono_buf_push_cstr(out, t->is_mut ? "&mut(" : "&(") &&
                   push_canonical_type_key(ctx, t->inner, out) &&
                   mb_mono_buf_push_char(out, ')');
        case MB_MTY_SLICE:
            return mb_mono_buf_push_cstr(out, t->is_mut ? "&mut[" : "&[") &&
                   push_canonical_type_key(ctx, t->inner, out) &&
                   mb_mono_buf_push_char(out, ']');
        case MB_MTY_ARRAY:
            if (!mb_mono_buf_push_char(out, '[') ||
                !push_canonical_type_key(ctx, t->inner, out) ||
                !mb_mono_buf_push_char(out, ';')) {
                return false;
            }
            if (t->array_len_is_param) {
                if (!mb_mono_buf_push_char(out, '$') || !mb_mono_buf_push_cstr(out, t->name)) {
                    return false;
                }
            } else {
                if (!mb_mono_buf_push_i64(out, t->array_len)) {
                    return false;
                }
            }
            return mb_mono_buf_push_char(out, ']');
        case MB_MTY_TUPLE:
            if (!mb_mono_buf_push_char(out, '(')) {
                return false;
            }
            for (i = 0u; i < t->elem_count; i += 1u) {
                if (i > 0u && !mb_mono_buf_push_char(out, ',')) {
                    return false;
                }
                if (!push_canonical_type_key(ctx, t->elems[i], out)) {
                    return false;
                }
            }
            return mb_mono_buf_push_char(out, ')');
        case MB_MTY_ADT:
            if (t->module_path != NULL && t->module_path[0] != '\0') {
                if (!mb_mono_buf_push_cstr(out, t->module_path) || !mb_mono_buf_push_cstr(out, "::")) {
                    return false;
                }
            }
            if (!mb_mono_buf_push_cstr(out, t->name)) {
                return false;
            }
            if (t->arg_count > 0u) {
                if (!mb_mono_buf_push_char(out, '<')) {
                    return false;
                }
                for (i = 0u; i < t->arg_count; i += 1u) {
                    if (i > 0u && !mb_mono_buf_push_char(out, ',')) {
                        return false;
                    }
                    if (t->args[i].kind == MB_MGARG_TYPE) {
                        if (!push_canonical_type_key(ctx, t->args[i].ty, out)) {
                            return false;
                        }
                    } else if (t->args[i].kind == MB_MGARG_CONST_VAL) {
                        if (!mb_mono_buf_push_char(out, '#') ||
                            !mb_mono_buf_push_i64(out, t->args[i].const_val)) {
                            return false;
                        }
                    } else {
                        if (!mb_mono_buf_push_cstr(out, "#$") ||
                            !mb_mono_buf_push_cstr(out, t->args[i].const_param)) {
                            return false;
                        }
                    }
                }
                if (!mb_mono_buf_push_char(out, '>')) {
                    return false;
                }
            }
            return true;
        case MB_MTY_DYN_TRAIT:
            return mb_mono_buf_push_cstr(out, t->is_mut ? "dyn_mut(" : "dyn(") &&
                   mb_mono_buf_push_cstr(out, t->name) &&
                   mb_mono_buf_push_char(out, ')');
        case MB_MTY_FN_PTR:
            if (!mb_mono_buf_push_cstr(out, "fn(")) {
                return false;
            }
            for (i = 0u; i < t->elem_count; i += 1u) {
                if (i > 0u && !mb_mono_buf_push_char(out, ',')) {
                    return false;
                }
                if (!push_canonical_type_key(ctx, t->elems[i], out)) {
                    return false;
                }
            }
            return mb_mono_buf_push_cstr(out, ")->") &&
                   push_canonical_type_key(ctx, t->inner, out);
        case MB_MTY_OPAQUE_C:
            return mb_mono_buf_push_cstr(out, "c:") && mb_mono_buf_push_cstr(out, t->name);
    }
    return false;
}

static bool push_canonical_args_key(
    const MbMonoCtx *ctx,
    const MbMonoGenericArg *args,
    size_t arg_count,
    MbMonoBuf *out
) {
    size_t i;
    if (!mb_mono_buf_push_char(out, '<')) {
        return false;
    }
    for (i = 0u; i < arg_count; i += 1u) {
        if (i > 0u && !mb_mono_buf_push_char(out, ',')) {
            return false;
        }
        if (args[i].kind == MB_MGARG_TYPE) {
            if (!push_canonical_type_key(ctx, args[i].ty, out)) {
                return false;
            }
        } else if (args[i].kind == MB_MGARG_CONST_VAL) {
            if (!mb_mono_buf_push_char(out, '#') || !mb_mono_buf_push_i64(out, args[i].const_val)) {
                return false;
            }
        } else {
            if (!mb_mono_buf_push_cstr(out, "#$") || !mb_mono_buf_push_cstr(out, args[i].const_param)) {
                return false;
            }
        }
    }
    return mb_mono_buf_push_char(out, '>');
}

/* =========================================================================
 * Definition Cloning & Registration
 * ========================================================================= */

static MbOwnedGenericParam *clone_generics(const MbMonoGenericParam *src, size_t n) {
    MbOwnedGenericParam *dst;
    size_t i;
    if (n == 0u) {
        return NULL;
    }
    dst = (MbOwnedGenericParam *)calloc(n, sizeof(MbOwnedGenericParam));
    if (dst == NULL) {
        return NULL;
    }
    for (i = 0u; i < n; i += 1u) {
        dst[i].name = mb_strdup(src[i].name);
        dst[i].is_const = src[i].is_const;
        if (dst[i].name == NULL) {
            free_owned_generics(dst, n);
            return NULL;
        }
    }
    return dst;
}

static MbOwnedField *clone_fields(const MbMonoFieldDef *src, size_t n) {
    MbOwnedField *dst;
    size_t i;
    if (n == 0u) {
        return NULL;
    }
    dst = (MbOwnedField *)calloc(n, sizeof(MbOwnedField));
    if (dst == NULL) {
        return NULL;
    }
    for (i = 0u; i < n; i += 1u) {
        dst[i].name = mb_strdup(src[i].name);
        dst[i].ty = src[i].ty;
        if (dst[i].name == NULL) {
            free_owned_fields(dst, n);
            return NULL;
        }
    }
    return dst;
}

static MbOwnedField *clone_params(const MbMonoParamDef *src, size_t n) {
    MbOwnedField *dst;
    size_t i;
    if (n == 0u) {
        return NULL;
    }
    dst = (MbOwnedField *)calloc(n, sizeof(MbOwnedField));
    if (dst == NULL) {
        return NULL;
    }
    for (i = 0u; i < n; i += 1u) {
        dst[i].name = mb_strdup(src[i].name);
        dst[i].ty = src[i].ty;
        if (dst[i].name == NULL) {
            free_owned_fields(dst, n);
            return NULL;
        }
    }
    return dst;
}

static MbOwnedCapParam *clone_caps(const MbMonoCapParam *src, size_t n) {
    MbOwnedCapParam *dst;
    size_t i;
    if (n == 0u) {
        return NULL;
    }
    dst = (MbOwnedCapParam *)calloc(n, sizeof(MbOwnedCapParam));
    if (dst == NULL) {
        return NULL;
    }
    for (i = 0u; i < n; i += 1u) {
        dst[i].name = mb_strdup(src[i].name);
        dst[i].cap_type = mb_strdup(src[i].cap_type);
        dst[i].c_type = mb_strdup(src[i].c_type);
        dst[i].is_const = src[i].is_const;
        if (dst[i].name == NULL || dst[i].cap_type == NULL || dst[i].c_type == NULL) {
            free_owned_caps(dst, n);
            return NULL;
        }
    }
    return dst;
}

static bool find_struct_def(const MbMonoCtx *ctx, const char *mod, const char *name, size_t *out_idx) {
    size_t i;
    for (i = 0u; i < ctx->struct_count; i += 1u) {
        if (mb_str_eq_safe(ctx->structs[i].module_path, mod) &&
            mb_str_eq_safe(ctx->structs[i].name, name)) {
            if (out_idx != NULL) {
                *out_idx = i;
            }
            return true;
        }
    }
    return false;
}

static bool find_enum_def(const MbMonoCtx *ctx, const char *mod, const char *name, size_t *out_idx) {
    size_t i;
    for (i = 0u; i < ctx->enum_count; i += 1u) {
        if (mb_str_eq_safe(ctx->enums[i].module_path, mod) &&
            mb_str_eq_safe(ctx->enums[i].name, name)) {
            if (out_idx != NULL) {
                *out_idx = i;
            }
            return true;
        }
    }
    return false;
}

static uint64_t hash_fn_def(const char *mod, const char *owner, const char *name) {
    uint64_t hash = fnv1a_cstr(fnv1a_init(), mod);
    hash = fnv1a_cstr(hash, owner);
    return fnv1a_cstr(hash, name);
}

static bool find_fn_def(
    const MbMonoCtx *ctx,
    const char *mod,
    const char *owner,
    const char *name,
    size_t *out_idx
) {
    uint64_t hash;
    size_t idx;
    size_t mask;
    if (ctx->fn_ht_cap == 0u) {
        return false;
    }
    hash = hash_fn_def(mod, owner, name);
    mask = ctx->fn_ht_cap - 1u;
    idx = (size_t)hash & mask;
    while (ctx->fn_ht[idx].occupied) {
        size_t i = ctx->fn_ht[idx].value;
        if (ctx->fn_ht[idx].hash == hash &&
            mb_str_eq_safe(ctx->fns[i].module_path, mod) &&
            mb_str_eq_safe(ctx->fns[i].owner_type, owner) &&
            mb_str_eq_safe(ctx->fns[i].name, name)) {
            if (out_idx != NULL) {
                *out_idx = i;
            }
            return true;
        }
        idx = (idx + 1u) & mask;
    }
    return false;
}

static bool find_trait_def(const MbMonoCtx *ctx, const char *name, size_t *out_idx) {
    size_t i;
    for (i = 0u; i < ctx->trait_count; i += 1u) {
        if (mb_str_eq_safe(ctx->traits[i].name, name)) {
            if (out_idx != NULL) {
                *out_idx = i;
            }
            return true;
        }
    }
    return false;
}

static bool find_dyn_impl_def(
    const MbMonoCtx *ctx,
    const char *trait_name,
    MbMonoTypeId concrete_ty,
    size_t *out_idx
) {
    size_t i;
    for (i = 0u; i < ctx->dyn_impl_count; i += 1u) {
        if (mb_str_eq_safe(ctx->dyn_impls[i].trait_name, trait_name) &&
            ctx->dyn_impls[i].concrete_ty == concrete_ty) {
            if (out_idx != NULL) {
                *out_idx = i;
            }
            return true;
        }
    }
    return false;
}

MbMonoStatus mb_mono_register_struct(MbMonoCtx *ctx, const MbMonoStructDef *def) {
    MbOwnedStructDef owned;
    if (ctx == NULL || def == NULL || def->name == NULL || def->name[0] == '\0' ||
        (def->generic_count > 0u && def->generics == NULL) ||
        (def->field_count > 0u && def->fields == NULL)) {
        return set_err(ctx, MB_MONO_ERR_INVALID_ARG, "invalid struct definition");
    }
    if (def->explicit_align != 0u && !mb_is_pow2_u64(def->explicit_align)) {
        return set_err(ctx, MB_MONO_ERR_INVALID_ARG, "struct '%s' alignment must be a power of 2", def->name);
    }
    if (find_struct_def(ctx, def->module_path, def->name, NULL) ||
        find_enum_def(ctx, def->module_path, def->name, NULL)) {
        return set_err(ctx, MB_MONO_ERR_DUPLICATE_DEF, "duplicate type definition '%s'", def->name);
    }
    void *grown = mb_grow_array(ctx->structs, &ctx->struct_cap, sizeof(MbOwnedStructDef), ctx->struct_count + 1u);
    if (grown == NULL) {
        return set_err(ctx, MB_MONO_ERR_OOM, "out of memory registering struct");
    }
    ctx->structs = grown;
    memset(&owned, 0, sizeof(owned));
    owned.module_path = mb_strdup(def->module_path);
    owned.name = mb_strdup(def->name);
    owned.generics = clone_generics(def->generics, def->generic_count);
    owned.generic_count = def->generic_count;
    owned.fields = clone_fields(def->fields, def->field_count);
    owned.field_count = def->field_count;
    owned.explicit_align = def->explicit_align;
    if (owned.module_path == NULL || owned.name == NULL ||
        (def->generic_count > 0u && owned.generics == NULL) ||
        (def->field_count > 0u && owned.fields == NULL)) {
        free(owned.module_path);
        free(owned.name);
        free_owned_generics(owned.generics, owned.generic_count);
        free_owned_fields(owned.fields, owned.field_count);
        return set_err(ctx, MB_MONO_ERR_OOM, "out of memory cloning struct definition");
    }
    ctx->structs[ctx->struct_count] = owned;
    ctx->struct_count += 1u;
    return MB_MONO_OK;
}

MbMonoStatus mb_mono_register_enum(MbMonoCtx *ctx, const MbMonoEnumDef *def) {
    MbOwnedEnumDef owned;
    size_t i;
    if (ctx == NULL || def == NULL || def->name == NULL || def->name[0] == '\0' ||
        (def->generic_count > 0u && def->generics == NULL) ||
        def->variant_count > SIZE_MAX / sizeof(*def->variants) ||
        (def->variant_count > 0u && def->variants == NULL)) {
        return set_err(ctx, MB_MONO_ERR_INVALID_ARG, "invalid enum definition");
    }
    if (find_struct_def(ctx, def->module_path, def->name, NULL) ||
        find_enum_def(ctx, def->module_path, def->name, NULL)) {
        return set_err(ctx, MB_MONO_ERR_DUPLICATE_DEF, "duplicate type definition '%s'", def->name);
    }
    for (i = 0u; i < def->variant_count; ++i) {
        if (def->variants[i].field_count && def->variants[i].fields == NULL) {
            return set_err(ctx, MB_MONO_ERR_INVALID_ARG, "missing variant fields in enum '%s'", def->name);
        }
    }
    void *grown = mb_grow_array(ctx->enums, &ctx->enum_cap, sizeof(MbOwnedEnumDef), ctx->enum_count + 1u);
    if (grown == NULL) {
        return set_err(ctx, MB_MONO_ERR_OOM, "out of memory registering enum");
    }
    ctx->enums = grown;
    memset(&owned, 0, sizeof(owned));
    owned.module_path = mb_strdup(def->module_path);
    owned.name = mb_strdup(def->name);
    owned.generics = clone_generics(def->generics, def->generic_count);
    owned.generic_count = def->generic_count;
    owned.variant_count = def->variant_count;
    if (def->variant_count > 0u) {
        owned.variants = (MbOwnedVariant *)calloc(def->variant_count, sizeof(MbOwnedVariant));
    }
    if (owned.module_path == NULL || owned.name == NULL ||
        (def->generic_count > 0u && owned.generics == NULL) ||
        (def->variant_count > 0u && owned.variants == NULL)) {
        free(owned.module_path);
        free(owned.name);
        free_owned_generics(owned.generics, owned.generic_count);
        free(owned.variants);
        return set_err(ctx, MB_MONO_ERR_OOM, "out of memory cloning enum definition");
    }
    for (i = 0u; i < def->variant_count; i += 1u) {
        owned.variants[i].name = mb_strdup(def->variants[i].name);
        owned.variants[i].discriminant = def->variants[i].discriminant;
        owned.variants[i].fields = clone_fields(def->variants[i].fields, def->variants[i].field_count);
        owned.variants[i].field_count = def->variants[i].field_count;
        if (owned.variants[i].name == NULL ||
            (def->variants[i].field_count > 0u && owned.variants[i].fields == NULL)) {
            size_t k;
            for (k = 0u; k <= i; k += 1u) {
                free(owned.variants[k].name);
                free_owned_fields(owned.variants[k].fields, owned.variants[k].field_count);
            }
            free(owned.variants);
            free(owned.module_path);
            free(owned.name);
            free_owned_generics(owned.generics, owned.generic_count);
            return set_err(ctx, MB_MONO_ERR_OOM, "out of memory cloning enum variants");
        }
    }
    ctx->enums[ctx->enum_count] = owned;
    ctx->enum_count += 1u;
    return MB_MONO_OK;
}

MbMonoStatus mb_mono_register_fn(MbMonoCtx *ctx, const MbMonoFnDef *def) {
    MbOwnedFnDef owned;
    size_t i;
    size_t j;
    if (ctx == NULL || def == NULL || def->name == NULL || def->name[0] == '\0' ||
        def->owner_generic_count > SIZE_MAX - def->fn_generic_count ||
        (def->owner_generic_count > 0u && def->owner_generics == NULL) ||
        (def->fn_generic_count > 0u && def->fn_generics == NULL) ||
        (def->param_count > 0u && def->params == NULL) ||
        (def->using_cap_count > 0u && def->using_caps == NULL) ||
        def->body_op_count > SIZE_MAX / sizeof(*def->body_ops) ||
        (def->body_op_count > 0u && def->body_ops == NULL)) {
        return set_err(ctx, MB_MONO_ERR_INVALID_ARG, "invalid function definition");
    }
    if (find_fn_def(ctx, def->module_path, def->owner_type, def->name, NULL)) {
        return set_err(ctx, MB_MONO_ERR_DUPLICATE_DEF, "duplicate function definition '%s'", def->name);
    }
    for (i = 0u; i < def->body_op_count; ++i) {
        const MbMonoBodyOp *op = &def->body_ops[i];
        if (op->callee_arg_count > SIZE_MAX / sizeof(*op->callee_args)) {
            return set_err(ctx, MB_MONO_ERR_INVALID_ARG, "too many call arguments in function '%s'", def->name);
        }
        if (op->callee_arg_count && op->callee_args == NULL) {
            return set_err(ctx, MB_MONO_ERR_INVALID_ARG, "missing call arguments in function '%s'", def->name);
        }
        for (j = 0u; j < op->callee_arg_count; ++j) {
            const MbMonoGenericArg *arg = &op->callee_args[j];
            if (arg->kind == MB_MGARG_CONST_PARAM) {
                if (arg->const_param == NULL || arg->const_param[0] == '\0') {
                    return set_err(ctx, MB_MONO_ERR_INVALID_ARG,
                                   "missing const parameter name in function '%s'", def->name);
                }
            } else if (arg->kind != MB_MGARG_TYPE && arg->kind != MB_MGARG_CONST_VAL) {
                return set_err(ctx, MB_MONO_ERR_INVALID_ARG,
                               "unknown generic argument kind in function '%s'", def->name);
            }
        }
    }
    if (ctx->fn_count >= UINT32_MAX ||
        (ctx->fn_count >= ctx->fn_ht_cap / 2u && !grow_ht(&ctx->fn_ht, &ctx->fn_ht_cap))) {
        return set_err(ctx, MB_MONO_ERR_OOM, "function definition index capacity exhausted");
    }
    void *grown = mb_grow_array(ctx->fns, &ctx->fn_cap, sizeof(MbOwnedFnDef), ctx->fn_count + 1u);
    if (grown == NULL) {
        return set_err(ctx, MB_MONO_ERR_OOM, "out of memory registering function");
    }
    ctx->fns = grown;
    memset(&owned, 0, sizeof(owned));
    owned.module_path = mb_strdup(def->module_path);
    owned.owner_type = mb_strdup(def->owner_type);
    owned.name = mb_strdup(def->name);
    owned.owner_generics = clone_generics(def->owner_generics, def->owner_generic_count);
    owned.owner_generic_count = def->owner_generic_count;
    owned.fn_generics = clone_generics(def->fn_generics, def->fn_generic_count);
    owned.fn_generic_count = def->fn_generic_count;
    owned.self_kind = def->self_kind;
    owned.self_ty = def->self_ty;
    owned.params = clone_params(def->params, def->param_count);
    owned.param_count = def->param_count;
    owned.ret_ty = (def->ret_ty != MB_MONO_TYPE_NONE) ? def->ret_ty : mb_mono_ty_prim(ctx, MB_MPRIM_UNIT);
    owned.using_caps = clone_caps(def->using_caps, def->using_cap_count);
    owned.using_cap_count = def->using_cap_count;
    owned.body_op_count = def->body_op_count;
    if (def->body_op_count > 0u) {
        owned.body_ops = (MbOwnedBodyOp *)calloc(def->body_op_count, sizeof(MbOwnedBodyOp));
    }
    if (owned.module_path == NULL || owned.owner_type == NULL || owned.name == NULL ||
        owned.ret_ty == MB_MONO_TYPE_NONE ||
        (def->owner_generic_count > 0u && owned.owner_generics == NULL) ||
        (def->fn_generic_count > 0u && owned.fn_generics == NULL) ||
        (def->param_count > 0u && owned.params == NULL) ||
        (def->using_cap_count > 0u && owned.using_caps == NULL) ||
        (def->body_op_count > 0u && owned.body_ops == NULL)) {
        free(owned.module_path);
        free(owned.owner_type);
        free(owned.name);
        free_owned_generics(owned.owner_generics, owned.owner_generic_count);
        free_owned_generics(owned.fn_generics, owned.fn_generic_count);
        free_owned_fields(owned.params, owned.param_count);
        free_owned_caps(owned.using_caps, owned.using_cap_count);
        free(owned.body_ops);
        return set_err(ctx, MB_MONO_ERR_OOM, "out of memory cloning function definition");
    }
    for (i = 0u; i < def->body_op_count; i += 1u) {
        const MbMonoBodyOp *src = &def->body_ops[i];
        MbOwnedBodyOp *dst = &owned.body_ops[i];
        dst->kind = src->kind;
        dst->cap_name = mb_strdup(src->cap_name);
        dst->cap_type = mb_strdup(src->cap_type);
        dst->cap_c_expr = mb_strdup(src->cap_c_expr);
        dst->cap_take_addr = src->cap_take_addr;
        dst->callee_module = mb_strdup(src->callee_module);
        dst->callee_owner = mb_strdup(src->callee_owner);
        dst->callee_name = mb_strdup(src->callee_name);
        dst->call_args_c = mb_strdup(src->call_args_c);
        dst->target_ty = src->target_ty;
        dst->trait_name = mb_strdup(src->trait_name);
        dst->callee_arg_count = src->callee_arg_count;
        if (src->callee_arg_count > 0u) {
            dst->callee_args = (MbOwnedGenericArg *)calloc(src->callee_arg_count, sizeof(MbOwnedGenericArg));
            if (dst->callee_args == NULL) {
                goto fn_oom;
            }
            for (j = 0u; j < src->callee_arg_count; j += 1u) {
                const MbMonoGenericArg *arg = &src->callee_args[j];
                dst->callee_args[j].kind = arg->kind;
                if (arg->kind == MB_MGARG_TYPE) {
                    dst->callee_args[j].ty = arg->ty;
                } else if (arg->kind == MB_MGARG_CONST_VAL) {
                    dst->callee_args[j].const_val = arg->const_val;
                } else if (arg->kind == MB_MGARG_CONST_PARAM) {
                    dst->callee_args[j].const_param = mb_strdup(arg->const_param);
                    if (dst->callee_args[j].const_param == NULL) {
                        goto fn_oom;
                    }
                }
            }
        }
        if (dst->cap_name == NULL || dst->cap_type == NULL || dst->cap_c_expr == NULL ||
            dst->callee_module == NULL || dst->callee_owner == NULL || dst->callee_name == NULL ||
            dst->call_args_c == NULL || dst->trait_name == NULL) {
            goto fn_oom;
        }
    }
    /* Publish only after the entire definition has been cloned. */
    {
        uint64_t hash = hash_fn_def(owned.module_path, owned.owner_type, owned.name);
        size_t mask = ctx->fn_ht_cap - 1u;
        size_t idx = (size_t)hash & mask;
        while (ctx->fn_ht[idx].occupied) {
            idx = (idx + 1u) & mask;
        }
        ctx->fn_ht[idx].hash = hash;
        ctx->fn_ht[idx].value = (uint32_t)ctx->fn_count;
        ctx->fn_ht[idx].occupied = true;
    }
    ctx->fns[ctx->fn_count] = owned;
    ctx->fn_count += 1u;
    return MB_MONO_OK;

fn_oom:
    for (j = 0u; j < owned.body_op_count; j += 1u) {
        free(owned.body_ops[j].cap_name);
        free(owned.body_ops[j].cap_type);
        free(owned.body_ops[j].cap_c_expr);
        free(owned.body_ops[j].callee_module);
        free(owned.body_ops[j].callee_owner);
        free(owned.body_ops[j].callee_name);
        free_owned_gargs(owned.body_ops[j].callee_args, owned.body_ops[j].callee_arg_count);
        free(owned.body_ops[j].call_args_c);
        free(owned.body_ops[j].trait_name);
    }
    free(owned.body_ops);
    free(owned.module_path);
    free(owned.owner_type);
    free(owned.name);
    free_owned_generics(owned.owner_generics, owned.owner_generic_count);
    free_owned_generics(owned.fn_generics, owned.fn_generic_count);
    free_owned_fields(owned.params, owned.param_count);
    free_owned_caps(owned.using_caps, owned.using_cap_count);
    return set_err(ctx, MB_MONO_ERR_OOM, "out of memory cloning function body ops");
}

MbMonoStatus mb_mono_register_trait(MbMonoCtx *ctx, const MbMonoTraitDef *def) {
    MbOwnedTraitDef owned;
    size_t i;
    if (ctx == NULL || def == NULL || def->name == NULL || def->name[0] == '\0' ||
        def->method_count > SIZE_MAX / sizeof(*def->methods) ||
        (def->method_count > 0u && def->methods == NULL)) {
        return set_err(ctx, MB_MONO_ERR_INVALID_ARG, "invalid trait definition");
    }
    if (find_trait_def(ctx, def->name, NULL)) {
        return set_err(ctx, MB_MONO_ERR_DUPLICATE_DEF, "duplicate trait '%s'", def->name);
    }
    for (i = 0u; i < def->method_count; ++i) {
        if ((def->methods[i].param_count && def->methods[i].params == NULL) ||
            (def->methods[i].using_cap_count && def->methods[i].using_caps == NULL)) {
            return set_err(ctx, MB_MONO_ERR_INVALID_ARG, "missing method parameters in trait '%s'", def->name);
        }
    }
    void *grown = mb_grow_array(ctx->traits, &ctx->trait_cap, sizeof(MbOwnedTraitDef), ctx->trait_count + 1u);
    if (grown == NULL) {
        return set_err(ctx, MB_MONO_ERR_OOM, "out of memory registering trait");
    }
    ctx->traits = grown;
    memset(&owned, 0, sizeof(owned));
    owned.name = mb_strdup(def->name);
    owned.method_count = def->method_count;
    if (def->method_count > 0u) {
        owned.methods = (MbOwnedTraitMethod *)calloc(def->method_count, sizeof(MbOwnedTraitMethod));
    }
    if (owned.name == NULL || (def->method_count > 0u && owned.methods == NULL)) {
        free(owned.name);
        free(owned.methods);
        return set_err(ctx, MB_MONO_ERR_OOM, "out of memory cloning trait");
    }
    for (i = 0u; i < def->method_count; i += 1u) {
        owned.methods[i].name = mb_strdup(def->methods[i].name);
        owned.methods[i].self_kind = def->methods[i].self_kind;
        owned.methods[i].params = clone_params(def->methods[i].params, def->methods[i].param_count);
        owned.methods[i].param_count = def->methods[i].param_count;
        owned.methods[i].ret_ty = (def->methods[i].ret_ty != MB_MONO_TYPE_NONE)
            ? def->methods[i].ret_ty
            : mb_mono_ty_prim(ctx, MB_MPRIM_UNIT);
        owned.methods[i].using_caps = clone_caps(def->methods[i].using_caps, def->methods[i].using_cap_count);
        owned.methods[i].using_cap_count = def->methods[i].using_cap_count;
        if (owned.methods[i].name == NULL || owned.methods[i].ret_ty == MB_MONO_TYPE_NONE ||
            (def->methods[i].param_count > 0u && owned.methods[i].params == NULL) ||
            (def->methods[i].using_cap_count > 0u && owned.methods[i].using_caps == NULL)) {
            size_t k;
            for (k = 0u; k <= i; k += 1u) {
                free(owned.methods[k].name);
                free_owned_fields(owned.methods[k].params, owned.methods[k].param_count);
                free_owned_caps(owned.methods[k].using_caps, owned.methods[k].using_cap_count);
            }
            free(owned.methods);
            free(owned.name);
            return set_err(ctx, MB_MONO_ERR_OOM, "out of memory cloning trait methods");
        }
    }
    ctx->traits[ctx->trait_count] = owned;
    ctx->trait_count += 1u;
    return MB_MONO_OK;
}

static bool type_is_concrete(const MbMonoCtx *ctx, MbMonoTypeId ty);

MbMonoStatus mb_mono_register_dyn_impl(MbMonoCtx *ctx, const MbMonoDynImplDef *def) {
    size_t trait_idx = 0u;
    MbOwnedDynImplDef owned;
    size_t i;
    if (ctx == NULL || def == NULL || def->trait_name == NULL || def->concrete_ty == MB_MONO_TYPE_NONE ||
        def->method_count > SIZE_MAX / sizeof(*def->method_c_names) ||
        (def->method_count > 0u && def->method_c_names == NULL)) {
        return set_err(ctx, MB_MONO_ERR_INVALID_ARG, "invalid dyn impl definition");
    }
    if (!type_is_concrete(ctx, def->concrete_ty)) {
        return set_err(ctx, MB_MONO_ERR_UNBOUND_PARAM, "dyn impl concrete type must be concrete");
    }
    for (i = 0u; i < def->method_count; i += 1u) {
        if (def->method_c_names[i] == NULL || def->method_c_names[i][0] == '\0') {
            return set_err(ctx, MB_MONO_ERR_INVALID_ARG, "dyn impl method symbol cannot be empty");
        }
    }
    if (!find_trait_def(ctx, def->trait_name, &trait_idx)) {
        return set_err(ctx, MB_MONO_ERR_UNKNOWN_TRAIT, "unknown trait '%s'", def->trait_name);
    }
    if (def->method_count != ctx->traits[trait_idx].method_count) {
        return set_err(ctx, MB_MONO_ERR_TRAIT_METHOD_MISMATCH,
                       "dyn impl for trait '%s' expected %zu methods, got %zu",
                       def->trait_name, ctx->traits[trait_idx].method_count, def->method_count);
    }
    if (find_dyn_impl_def(ctx, def->trait_name, def->concrete_ty, NULL)) {
        return set_err(ctx, MB_MONO_ERR_DUPLICATE_DEF,
                       "duplicate dyn impl for trait '%s'", def->trait_name);
    }
    void *grown = mb_grow_array(ctx->dyn_impls, &ctx->dyn_impl_cap, sizeof(MbOwnedDynImplDef), ctx->dyn_impl_count + 1u);
    if (grown == NULL) {
        return set_err(ctx, MB_MONO_ERR_OOM, "out of memory registering dyn impl");
    }
    ctx->dyn_impls = grown;
    memset(&owned, 0, sizeof(owned));
    owned.trait_name = mb_strdup(def->trait_name);
    owned.trait_idx = trait_idx;
    owned.concrete_ty = def->concrete_ty;
    owned.drop_fn_c_name = mb_strdup(def->drop_fn_c_name);
    owned.method_count = def->method_count;
    if (def->method_count > 0u) {
        owned.method_c_names = (char **)calloc(def->method_count, sizeof(char *));
    }
    if (owned.trait_name == NULL || owned.drop_fn_c_name == NULL ||
        (def->method_count > 0u && owned.method_c_names == NULL)) {
        free(owned.trait_name);
        free(owned.drop_fn_c_name);
        free(owned.method_c_names);
        return set_err(ctx, MB_MONO_ERR_OOM, "out of memory cloning dyn impl");
    }
    for (i = 0u; i < def->method_count; i += 1u) {
        owned.method_c_names[i] = mb_strdup(def->method_c_names[i]);
        if (owned.method_c_names[i] == NULL) {
            size_t k;
            for (k = 0u; k < i; k += 1u) {
                free(owned.method_c_names[k]);
            }
            free(owned.method_c_names);
            free(owned.trait_name);
            free(owned.drop_fn_c_name);
            return set_err(ctx, MB_MONO_ERR_OOM, "out of memory cloning dyn method name");
        }
    }
    ctx->dyn_impls[ctx->dyn_impl_count] = owned;
    ctx->dyn_impl_count += 1u;
    return MB_MONO_OK;
}

/* =========================================================================
 * Open-Addressed Instantiation Table + Symbol Collision Guard + FIFO Queue
 * ========================================================================= */

static bool lookup_inst_by_key(const MbMonoCtx *ctx, const char *key, uint64_t hash, MbMonoInstId *out_id) {
    size_t mask;
    size_t idx;
    if (ctx->inst_ht_cap == 0u) {
        return false;
    }
    mask = ctx->inst_ht_cap - 1u;
    idx = (size_t)(hash & (uint64_t)mask);
    while (ctx->inst_ht[idx].occupied) {
        MbMonoInstId id = ctx->inst_ht[idx].value;
        if (ctx->inst_ht[idx].hash == hash && strcmp(ctx->insts[id].canonical_key, key) == 0) {
            if (out_id != NULL) {
                *out_id = id;
            }
            return true;
        }
        idx = (idx + 1u) & mask;
    }
    return false;
}

static bool lookup_inst_by_sym(const MbMonoCtx *ctx, const char *sym, uint64_t hash, MbMonoInstId *out_id) {
    size_t mask;
    size_t idx;
    if (ctx->sym_ht_cap == 0u) {
        return false;
    }
    mask = ctx->sym_ht_cap - 1u;
    idx = (size_t)(hash & (uint64_t)mask);
    while (ctx->sym_ht[idx].occupied) {
        MbMonoInstId id = ctx->sym_ht[idx].value;
        if (ctx->sym_ht[idx].hash == hash && strcmp(ctx->insts[id].c_symbol, sym) == 0) {
            if (out_id != NULL) {
                *out_id = id;
            }
            return true;
        }
        idx = (idx + 1u) & mask;
    }
    return false;
}

static bool ensure_unique_symbol(
    const MbMonoCtx *ctx,
    const char *base_sym,
    uint64_t key_hash,
    MbMonoBuf *out_sym
) {
    uint64_t sh;
    uint32_t salt = 0u;
    mb_mono_buf_clear(out_sym);
    if (!mb_mono_buf_push_cstr(out_sym, base_sym)) {
        return false;
    }
    for (;;) {
        const char *cand = mb_mono_buf_cstr(out_sym);
        sh = fnv1a_cstr(fnv1a_init(), cand);
        if (!lookup_inst_by_sym(ctx, cand, sh, NULL)) {
            return true;
        }
        {
            char hex[24];
            uint64_t mixed = fnv1a_u32(key_hash, salt);
            int n = snprintf(hex, sizeof(hex), "_h%08lx", (unsigned long)(uint32_t)mixed);
            if (n < 0 || (size_t)n >= sizeof(hex)) {
                return false;
            }
            mb_mono_buf_clear(out_sym);
            if (!mb_mono_buf_push_cstr(out_sym, base_sym) ||
                !mb_mono_buf_push_cstr(out_sym, hex)) {
                return false;
            }
            salt += 1u;
        }
    }
}

static bool enqueue_worklist(MbMonoCtx *ctx, MbMonoInstId id) {
    void *grown = mb_grow_array(ctx->worklist, &ctx->wl_cap, sizeof(MbMonoInstId), ctx->wl_tail + 1u);
    if (grown == NULL) {
        return false;
    }
    ctx->worklist = grown;
    ctx->worklist[ctx->wl_tail] = id;
    ctx->wl_tail += 1u;
    return true;
}

static MbMonoStatus insert_inst(
    MbMonoCtx *ctx,
    MbMonoInstKind kind,
    const char *canonical_key,
    const char *preferred_sym,
    size_t def_idx,
    MbMonoTypeId self_ty,
    const MbMonoGenericArg *args,
    size_t arg_count,
    MbMonoInstId *out_id
) {
    uint64_t key_hash = fnv1a_cstr(fnv1a_init(), canonical_key);
    MbMonoInstId existing = MB_MONO_INST_NONE;
    MbMonoBuf unique_sym;
    MbMonoInst inst;
    size_t i;
    size_t mask;
    size_t idx;
    uint64_t sym_hash;

    if (lookup_inst_by_key(ctx, canonical_key, key_hash, &existing)) {
        if (out_id != NULL) {
            *out_id = existing;
        }
        return MB_MONO_OK;
    }
    if (ctx->inst_count >= (size_t)ctx->max_insts) {
        return set_err(ctx, MB_MONO_ERR_INST_LIMIT,
                       "monomorphization instantiation limit (%lu) exceeded on '%s'",
                       (unsigned long)ctx->max_insts, canonical_key);
    }

    if (ht_needs_growth(ctx->inst_count, ctx->inst_ht_cap)) {
        if (!grow_ht(&ctx->inst_ht, &ctx->inst_ht_cap)) {
            return set_err(ctx, MB_MONO_ERR_OOM, "out of memory growing inst hash table");
        }
    }

    if (ht_needs_growth(ctx->inst_count, ctx->sym_ht_cap)) {
        if (!grow_ht(&ctx->sym_ht, &ctx->sym_ht_cap)) {
            return set_err(ctx, MB_MONO_ERR_OOM, "out of memory growing symbol hash table");
        }
    }

    mb_mono_buf_init(&unique_sym);
    if (!ensure_unique_symbol(ctx, preferred_sym, key_hash, &unique_sym)) {
        mb_mono_buf_free(&unique_sym);
        return set_err(ctx, MB_MONO_ERR_OOM, "out of memory disambiguating symbol");
    }

    void *grown = mb_grow_array(ctx->insts, &ctx->inst_cap, sizeof(MbMonoInst), ctx->inst_count + 1u);
    if (grown == NULL) {
        mb_mono_buf_free(&unique_sym);
        return set_err(ctx, MB_MONO_ERR_OOM, "out of memory growing instantiation table");
    }
    ctx->insts = grown;

    memset(&inst, 0, sizeof(inst));
    inst.id = (MbMonoInstId)ctx->inst_count;
    inst.kind = kind;
    inst.canonical_key = mb_strdup(canonical_key);
    inst.c_symbol = mb_strdup(mb_mono_buf_cstr(&unique_sym));
    inst.def_idx = def_idx;
    inst.self_ty = self_ty;
    inst.ret_ty = MB_MONO_TYPE_NONE;
    mb_mono_buf_free(&unique_sym);

    if (inst.canonical_key == NULL || inst.c_symbol == NULL) {
        free_inst_contents(&inst);
        return set_err(ctx, MB_MONO_ERR_OOM, "out of memory storing instantiation metadata");
    }
    if (arg_count > 0u) {
        inst.args = (MbMonoGenericArg *)calloc(arg_count, sizeof(MbMonoGenericArg));
        if (inst.args == NULL) {
            free_inst_contents(&inst);
            return set_err(ctx, MB_MONO_ERR_OOM, "out of memory cloning instantiation args");
        }
        inst.arg_count = arg_count;
        for (i = 0u; i < arg_count; i += 1u) {
            inst.args[i] = args[i];
            if (args[i].kind == MB_MGARG_CONST_PARAM) {
                inst.args[i].const_param = mb_strdup(args[i].const_param);
                if (inst.args[i].const_param == NULL) {
                    free_inst_contents(&inst);
                    return set_err(ctx, MB_MONO_ERR_OOM, "out of memory cloning const arg");
                }
            }
        }
    }

    if (!enqueue_worklist(ctx, inst.id)) {
        free_inst_contents(&inst);
        return set_err(ctx, MB_MONO_ERR_OOM, "out of memory enqueueing worklist item");
    }

    ctx->insts[ctx->inst_count] = inst;
    ctx->inst_count += 1u;

    /* Insert into canonical key hash table */
    mask = ctx->inst_ht_cap - 1u;
    idx = (size_t)(key_hash & (uint64_t)mask);
    while (ctx->inst_ht[idx].occupied) {
        idx = (idx + 1u) & mask;
    }
    ctx->inst_ht[idx].hash = key_hash;
    ctx->inst_ht[idx].value = inst.id;
    ctx->inst_ht[idx].occupied = true;

    /* Insert into C symbol hash table */
    sym_hash = fnv1a_cstr(fnv1a_init(), inst.c_symbol);
    mask = ctx->sym_ht_cap - 1u;
    idx = (size_t)(sym_hash & (uint64_t)mask);
    while (ctx->sym_ht[idx].occupied) {
        idx = (idx + 1u) & mask;
    }
    ctx->sym_ht[idx].hash = sym_hash;
    ctx->sym_ht[idx].value = inst.id;
    ctx->sym_ht[idx].occupied = true;

    if (out_id != NULL) {
        *out_id = inst.id;
    }
    return MB_MONO_OK;
}

/* =========================================================================
 * Request APIs (Struct, Enum, Function/Method, Dyn Vtable)
 * ========================================================================= */

static bool type_is_concrete(const MbMonoCtx *ctx, MbMonoTypeId ty) {
    const MbMonoType *t = mb_mono_get_type(ctx, ty);
    size_t i;
    if (t == NULL) {
        return false;
    }
    switch (t->kind) {
        case MB_MTY_PRIM:
        case MB_MTY_DYN_TRAIT:
        case MB_MTY_OPAQUE_C:
            return true;
        case MB_MTY_PARAM:
            return false;
        case MB_MTY_PTR:
        case MB_MTY_REF:
        case MB_MTY_SLICE:
            return type_is_concrete(ctx, t->inner);
        case MB_MTY_ARRAY:
            if (t->array_len_is_param) {
                return false;
            }
            return type_is_concrete(ctx, t->inner);
        case MB_MTY_TUPLE:
            for (i = 0u; i < t->elem_count; i += 1u) {
                if (!type_is_concrete(ctx, t->elems[i])) {
                    return false;
                }
            }
            return true;
        case MB_MTY_FN_PTR:
            for (i = 0u; i < t->elem_count; i += 1u) {
                if (!type_is_concrete(ctx, t->elems[i])) {
                    return false;
                }
            }
            return type_is_concrete(ctx, t->inner);
        case MB_MTY_ADT:
            for (i = 0u; i < t->arg_count; i += 1u) {
                if (t->args[i].kind == MB_MGARG_CONST_PARAM) {
                    return false;
                }
                if (t->args[i].kind == MB_MGARG_TYPE && !type_is_concrete(ctx, t->args[i].ty)) {
                    return false;
                }
            }
            return true;
    }
    return false;
}

static MbMonoStatus validate_args_against_owned_params(
    MbMonoCtx *ctx,
    const char *item_name,
    const MbOwnedGenericParam *params,
    size_t param_count,
    const MbMonoGenericArg *args,
    size_t arg_count
) {
    size_t i;
    if (arg_count > 0u && args == NULL) {
        return set_err(ctx, MB_MONO_ERR_INVALID_ARG, "'%s' generic args pointer is NULL", item_name);
    }
    if (param_count != arg_count) {
        return set_err(ctx, MB_MONO_ERR_ARITY_MISMATCH,
                       "'%s' expects %lu generic args, got %lu",
                       item_name, (unsigned long)param_count, (unsigned long)arg_count);
    }
    for (i = 0u; i < param_count; i += 1u) {
        if (params[i].is_const) {
            if (args[i].kind != MB_MGARG_CONST_VAL) {
                return set_err(ctx, MB_MONO_ERR_ARG_KIND_MISMATCH,
                               "'%s' const param '%s' requires concrete const arg",
                               item_name, params[i].name);
            }
        } else {
            if (args[i].kind != MB_MGARG_TYPE || args[i].ty == MB_MONO_TYPE_NONE) {
                return set_err(ctx, MB_MONO_ERR_ARG_KIND_MISMATCH,
                               "'%s' type param '%s' requires concrete type arg",
                               item_name, params[i].name);
            }
            if (!type_is_concrete(ctx, args[i].ty)) {
                return set_err(ctx, MB_MONO_ERR_UNBOUND_PARAM,
                               "'%s' type param '%s' received non-concrete type arg",
                               item_name, params[i].name);
            }
        }
    }
    return MB_MONO_OK;
}

MbMonoStatus mb_mono_request_struct(
    MbMonoCtx *ctx,
    const char *module_path,
    const char *name,
    const MbMonoGenericArg *args,
    size_t arg_count,
    MbMonoInstId *out_id
) {
    size_t def_idx = 0u;
    MbMonoStatus st;
    MbMonoBuf key;
    MbMonoBuf sym;
    MbMonoTypeId self_ty;

    if (ctx == NULL || name == NULL || name[0] == '\0') {
        return set_err(ctx, MB_MONO_ERR_INVALID_ARG, "invalid struct instantiation request");
    }
    if (!find_struct_def(ctx, module_path, name, &def_idx)) {
        return set_err(ctx, MB_MONO_ERR_UNKNOWN_DEF, "unknown struct '%s'", name);
    }
    st = validate_args_against_owned_params(
        ctx, name,
        ctx->structs[def_idx].generics, ctx->structs[def_idx].generic_count,
        args, arg_count);
    if (st != MB_MONO_OK) {
        return st;
    }

    self_ty = mb_mono_ty_adt(ctx, ctx->structs[def_idx].module_path, ctx->structs[def_idx].name, args, arg_count);
    if (self_ty == MB_MONO_TYPE_NONE) {
        return ctx->last_err.status;
    }

    mb_mono_buf_init(&key);
    mb_mono_buf_init(&sym);
    if (!mb_mono_buf_push_cstr(&key, "S:") ||
        !push_canonical_type_key(ctx, self_ty, &key) ||
        !mb_mono_mangle_adt(ctx, ctx->structs[def_idx].module_path, ctx->structs[def_idx].name, args, arg_count, &sym)) {
        mb_mono_buf_free(&key);
        mb_mono_buf_free(&sym);
        return set_err(ctx, MB_MONO_ERR_OOM, "out of memory building struct key");
    }
    st = insert_inst(ctx, MB_INST_STRUCT, mb_mono_buf_cstr(&key), mb_mono_buf_cstr(&sym),
                     def_idx, self_ty, args, arg_count, out_id);
    mb_mono_buf_free(&key);
    mb_mono_buf_free(&sym);
    return st;
}

MbMonoStatus mb_mono_request_enum(
    MbMonoCtx *ctx,
    const char *module_path,
    const char *name,
    const MbMonoGenericArg *args,
    size_t arg_count,
    MbMonoInstId *out_id
) {
    size_t def_idx = 0u;
    MbMonoStatus st;
    MbMonoBuf key;
    MbMonoBuf sym;
    MbMonoTypeId self_ty;

    if (ctx == NULL || name == NULL || name[0] == '\0') {
        return set_err(ctx, MB_MONO_ERR_INVALID_ARG, "invalid enum instantiation request");
    }
    if (!find_enum_def(ctx, module_path, name, &def_idx)) {
        return set_err(ctx, MB_MONO_ERR_UNKNOWN_DEF, "unknown enum '%s'", name);
    }
    st = validate_args_against_owned_params(
        ctx, name,
        ctx->enums[def_idx].generics, ctx->enums[def_idx].generic_count,
        args, arg_count);
    if (st != MB_MONO_OK) {
        return st;
    }

    self_ty = mb_mono_ty_adt(ctx, ctx->enums[def_idx].module_path, ctx->enums[def_idx].name, args, arg_count);
    if (self_ty == MB_MONO_TYPE_NONE) {
        return ctx->last_err.status;
    }

    mb_mono_buf_init(&key);
    mb_mono_buf_init(&sym);
    if (!mb_mono_buf_push_cstr(&key, "E:") ||
        !push_canonical_type_key(ctx, self_ty, &key) ||
        !mb_mono_mangle_adt(ctx, ctx->enums[def_idx].module_path, ctx->enums[def_idx].name, args, arg_count, &sym)) {
        mb_mono_buf_free(&key);
        mb_mono_buf_free(&sym);
        return set_err(ctx, MB_MONO_ERR_OOM, "out of memory building enum key");
    }
    st = insert_inst(ctx, MB_INST_ENUM, mb_mono_buf_cstr(&key), mb_mono_buf_cstr(&sym),
                     def_idx, self_ty, args, arg_count, out_id);
    mb_mono_buf_free(&key);
    mb_mono_buf_free(&sym);
    return st;
}

MbMonoStatus mb_mono_request_fn(
    MbMonoCtx *ctx,
    const char *module_path,
    const char *owner_type,
    const char *name,
    const MbMonoGenericArg *args,
    size_t arg_count,
    MbMonoInstId *out_id
) {
    size_t def_idx = 0u;
    const MbOwnedFnDef *fdef;
    size_t total_generics;
    MbMonoStatus st;
    MbMonoBuf key;
    MbMonoBuf sym;
    const MbMonoGenericArg *owner_args;
    const MbMonoGenericArg *fn_args;
    MbMonoTypeId self_ty = MB_MONO_TYPE_NONE;

    if (ctx == NULL || name == NULL || name[0] == '\0' || (arg_count != 0u && args == NULL)) {
        return set_err(ctx, MB_MONO_ERR_INVALID_ARG, "invalid function instantiation request");
    }
    if (!find_fn_def(ctx, module_path, owner_type, name, &def_idx)) {
        return set_err(ctx, MB_MONO_ERR_UNKNOWN_DEF, "unknown function '%s'", name);
    }
    fdef = &ctx->fns[def_idx];
    total_generics = fdef->owner_generic_count + fdef->fn_generic_count;
    if (arg_count != total_generics) {
        return set_err(ctx, MB_MONO_ERR_ARITY_MISMATCH,
                       "function '%s' expects %lu generic args, got %lu",
                       name, (unsigned long)total_generics, (unsigned long)arg_count);
    }
    owner_args = (fdef->owner_generic_count > 0u) ? args : NULL;
    fn_args = (fdef->fn_generic_count > 0u) ? (args + fdef->owner_generic_count) : NULL;

    st = validate_args_against_owned_params(ctx, name, fdef->owner_generics, fdef->owner_generic_count,
                                            owner_args, fdef->owner_generic_count);
    if (st != MB_MONO_OK) {
        return st;
    }
    st = validate_args_against_owned_params(ctx, name, fdef->fn_generics, fdef->fn_generic_count,
                                            fn_args, fdef->fn_generic_count);
    if (st != MB_MONO_OK) {
        return st;
    }

    if (fdef->owner_type[0] != '\0') {
        self_ty = mb_mono_ty_adt(ctx, fdef->module_path, fdef->owner_type,
                                 owner_args, fdef->owner_generic_count);
        if (self_ty == MB_MONO_TYPE_NONE) {
            return ctx->last_err.status;
        }
    }

    mb_mono_buf_init(&key);
    mb_mono_buf_init(&sym);
    if (!mb_mono_buf_push_cstr(&key, "F:") ||
        !mb_mono_buf_push_cstr(&key, fdef->module_path) ||
        !mb_mono_buf_push_cstr(&key, "::") ||
        !mb_mono_buf_push_cstr(&key, fdef->owner_type) ||
        !push_canonical_args_key(ctx, owner_args, fdef->owner_generic_count, &key) ||
        !mb_mono_buf_push_cstr(&key, "::") ||
        !mb_mono_buf_push_cstr(&key, fdef->name) ||
        !push_canonical_args_key(ctx, fn_args, fdef->fn_generic_count, &key) ||
        !mb_mono_mangle_fn(ctx, fdef->module_path, fdef->owner_type,
                           owner_args, fdef->owner_generic_count,
                           fdef->name, fn_args, fdef->fn_generic_count, &sym)) {
        mb_mono_buf_free(&key);
        mb_mono_buf_free(&sym);
        return set_err(ctx, MB_MONO_ERR_OOM, "out of memory building function key");
    }

    st = insert_inst(ctx, MB_INST_FN, mb_mono_buf_cstr(&key), mb_mono_buf_cstr(&sym),
                     def_idx, self_ty, args, arg_count, out_id);
    mb_mono_buf_free(&key);
    mb_mono_buf_free(&sym);
    return st;
}

MbMonoStatus mb_mono_request_dyn_vtable(
    MbMonoCtx *ctx,
    const char *trait_name,
    MbMonoTypeId concrete_ty,
    MbMonoInstId *out_id
) {
    size_t impl_idx = 0u;
    MbMonoBuf key;
    MbMonoBuf sym;
    MbMonoBuf concrete_mangled;
    MbMonoStatus st;

    if (ctx == NULL || trait_name == NULL || trait_name[0] == '\0' || concrete_ty == MB_MONO_TYPE_NONE) {
        return set_err(ctx, MB_MONO_ERR_INVALID_ARG, "invalid dyn vtable request");
    }
    if (!find_dyn_impl_def(ctx, trait_name, concrete_ty, &impl_idx)) {
        return set_err(ctx, MB_MONO_ERR_UNKNOWN_DEF,
                       "no dyn impl registered for trait '%s'", trait_name);
    }

    mb_mono_buf_init(&key);
    mb_mono_buf_init(&sym);
    mb_mono_buf_init(&concrete_mangled);
    if (!mb_mono_mangle_type(ctx, concrete_ty, &concrete_mangled) ||
        !mb_mono_buf_push_cstr(&key, "V:") ||
        !mb_mono_buf_push_cstr(&key, trait_name) ||
        !mb_mono_buf_push_char(&key, ':') ||
        !push_canonical_type_key(ctx, concrete_ty, &key) ||
        !mb_mono_buf_push_cstr(&sym, "mb_vtable_") ||
        !push_sanitized_path(&sym, trait_name) ||
        !mb_mono_buf_push_cstr(&sym, "__") ||
        !mb_mono_buf_push_cstr(&sym, mb_mono_buf_cstr(&concrete_mangled))) {
        mb_mono_buf_free(&key);
        mb_mono_buf_free(&sym);
        mb_mono_buf_free(&concrete_mangled);
        return set_err(ctx, MB_MONO_ERR_OOM, "out of memory building dyn vtable key");
    }

    {
        MbMonoInstId inst_id = MB_MONO_INST_NONE;
        st = insert_inst(ctx, MB_INST_DYN_VTABLE, mb_mono_buf_cstr(&key), mb_mono_buf_cstr(&sym),
                         impl_idx, concrete_ty, NULL, 0u, &inst_id);
        if (st == MB_MONO_OK) {
            MbMonoInst *inst = &ctx->insts[inst_id];
            if (inst->vtable_c_name == NULL) {
                MbMonoBuf coerce_buf;
                MbMonoBuf drop_buf;
                mb_mono_buf_init(&coerce_buf);
                mb_mono_buf_init(&drop_buf);
                inst->trait_idx = ctx->dyn_impls[impl_idx].trait_idx;
                inst->vtable_c_name = mb_strdup(inst->c_symbol);
                if (mb_mono_buf_push_cstr(&coerce_buf, "mb_coerce_") &&
                    mb_mono_buf_push_cstr(&coerce_buf, mb_mono_buf_cstr(&concrete_mangled)) &&
                    mb_mono_buf_push_cstr(&coerce_buf, "_to_dyn_") &&
                    push_sanitized_path(&coerce_buf, trait_name) &&
                    mb_mono_buf_push_cstr(&drop_buf, "mb_drop_tramp_") &&
                    push_sanitized_path(&drop_buf, trait_name) &&
                    mb_mono_buf_push_cstr(&drop_buf, "__") &&
                    mb_mono_buf_push_cstr(&drop_buf, mb_mono_buf_cstr(&concrete_mangled))) {
                    inst->coerce_c_name = mb_strdup(mb_mono_buf_cstr(&coerce_buf));
                    inst->drop_tramp_c_name = mb_strdup(mb_mono_buf_cstr(&drop_buf));
                }
                mb_mono_buf_free(&coerce_buf);
                mb_mono_buf_free(&drop_buf);
                if (inst->vtable_c_name == NULL || inst->coerce_c_name == NULL || inst->drop_tramp_c_name == NULL) {
                    free(inst->vtable_c_name);
                    free(inst->coerce_c_name);
                    free(inst->drop_tramp_c_name);
                    inst->vtable_c_name = inst->coerce_c_name = inst->drop_tramp_c_name = NULL;
                    mb_mono_buf_free(&key);
                    mb_mono_buf_free(&sym);
                    mb_mono_buf_free(&concrete_mangled);
                    return set_err(ctx, MB_MONO_ERR_OOM, "out of memory storing dyn vtable names");
                }
            }
            if (out_id != NULL) {
                *out_id = inst_id;
            }
        }
    }

    mb_mono_buf_free(&key);
    mb_mono_buf_free(&sym);
    mb_mono_buf_free(&concrete_mangled);
    return st;
}

/* =========================================================================
 * Helper: Request any ADTs referenced inside a concrete type
 * ========================================================================= */

static MbMonoStatus request_adt_from_type_id(MbMonoCtx *ctx, MbMonoTypeId ty, MbMonoInstId *out_inst) {
    const MbMonoType *t = mb_mono_get_type(ctx, ty);
    size_t idx = 0u;
    char *mod_copy;
    char *name_copy;
    MbMonoGenericArg *args_copy = NULL;
    size_t arg_count;
    MbMonoStatus st;

    if (t == NULL || t->kind != MB_MTY_ADT) {
        return MB_MONO_ERR_INVALID_ARG;
    }
    mod_copy = mb_strdup(t->module_path);
    name_copy = mb_strdup(t->name);
    arg_count = t->arg_count;
    if (mod_copy == NULL || name_copy == NULL) {
        free(mod_copy);
        free(name_copy);
        return set_err(ctx, MB_MONO_ERR_OOM, "out of memory cloning ADT request");
    }
    if (arg_count > 0u) {
        args_copy = (MbMonoGenericArg *)malloc(arg_count * sizeof(MbMonoGenericArg));
        if (args_copy == NULL) {
            free(mod_copy);
            free(name_copy);
            return set_err(ctx, MB_MONO_ERR_OOM, "out of memory cloning ADT args");
        }
        memcpy(args_copy, t->args, arg_count * sizeof(MbMonoGenericArg));
    }

    if (find_struct_def(ctx, mod_copy, name_copy, &idx)) {
        st = mb_mono_request_struct(ctx, mod_copy, name_copy, args_copy, arg_count, out_inst);
    } else if (find_enum_def(ctx, mod_copy, name_copy, &idx)) {
        st = mb_mono_request_enum(ctx, mod_copy, name_copy, args_copy, arg_count, out_inst);
    } else {
        st = set_err(ctx, MB_MONO_ERR_UNKNOWN_DEF, "unknown ADT '%s'", name_copy);
    }

    free(mod_copy);
    free(name_copy);
    free(args_copy);
    return st;
}

static MbMonoStatus enqueue_types_referenced_in(MbMonoCtx *ctx, MbMonoTypeId ty, uint32_t depth) {
    const MbMonoType *t = mb_mono_get_type(ctx, ty);
    MbMonoStatus st;
    size_t i;
    if (t == NULL) {
        return MB_MONO_OK;
    }
    if (depth > ctx->max_depth) {
        return set_err(ctx, MB_MONO_ERR_RECURSION_LIMIT,
                       "type traversal exceeded max depth %lu", (unsigned long)ctx->max_depth);
    }
    switch (t->kind) {
        case MB_MTY_PRIM:
        case MB_MTY_PARAM:
        case MB_MTY_DYN_TRAIT:
        case MB_MTY_OPAQUE_C:
            return MB_MONO_OK;
        case MB_MTY_PTR:
        case MB_MTY_REF:
        case MB_MTY_SLICE:
        case MB_MTY_ARRAY:
            return enqueue_types_referenced_in(ctx, t->inner, depth + 1u);
        case MB_MTY_TUPLE:
            for (i = 0u; i < ctx->types[ty].elem_count; i += 1u) {
                MbMonoTypeId elem = ctx->types[ty].elems[i];
                st = enqueue_types_referenced_in(ctx, elem, depth + 1u);
                if (st != MB_MONO_OK) {
                    return st;
                }
            }
            return MB_MONO_OK;
        case MB_MTY_FN_PTR:
            for (i = 0u; i < ctx->types[ty].elem_count; i += 1u) {
                MbMonoTypeId p = ctx->types[ty].elems[i];
                st = enqueue_types_referenced_in(ctx, p, depth + 1u);
                if (st != MB_MONO_OK) {
                    return st;
                }
            }
            return enqueue_types_referenced_in(ctx, ctx->types[ty].inner, depth + 1u);
        case MB_MTY_ADT: {
            size_t n = t->arg_count;
            for (i = 0u; i < n; i += 1u) {
                if (ctx->types[ty].args[i].kind == MB_MGARG_TYPE) {
                    MbMonoTypeId a = ctx->types[ty].args[i].ty;
                    st = enqueue_types_referenced_in(ctx, a, depth + 1u);
                    if (st != MB_MONO_OK) {
                        return st;
                    }
                }
            }
            return request_adt_from_type_id(ctx, ty, NULL);
        }
    }
    return MB_MONO_OK;
}

/* =========================================================================
 * Specialization of Struct/Enum Fields & Layout + Value-Cycle Detection
 * ========================================================================= */

static MbMonoStatus build_subst_from_owned(
    MbMonoCtx *ctx,
    const MbOwnedGenericParam *params,
    size_t param_count,
    const MbMonoGenericArg *args,
    size_t arg_count,
    MbMonoSubst *out_subst
) {
    size_t i;
    mb_subst_init(out_subst);
    if (param_count != arg_count) {
        return set_err(ctx, MB_MONO_ERR_ARITY_MISMATCH, "generic arity mismatch");
    }
    for (i = 0u; i < param_count; i += 1u) {
        if (params[i].is_const) {
            if (!mb_subst_bind_const(out_subst, params[i].name, args[i].const_val)) {
                mb_subst_free(out_subst);
                return set_err(ctx, MB_MONO_ERR_OOM, "out of memory binding const param");
            }
        } else {
            if (!mb_subst_bind_type(out_subst, params[i].name, args[i].ty)) {
                mb_subst_free(out_subst);
                return set_err(ctx, MB_MONO_ERR_OOM, "out of memory binding type param");
            }
        }
    }
    return MB_MONO_OK;
}

static MbMonoStatus specialize_adt_members(MbMonoCtx *ctx, MbMonoInstId inst_id) {
    MbMonoInst *inst = &ctx->insts[inst_id];
    MbMonoSubst subst;
    MbMonoStatus st;
    size_t i;
    size_t j;

    if (inst->kind == MB_INST_STRUCT) {
        size_t def_idx = inst->def_idx;
        size_t field_count = ctx->structs[def_idx].field_count;
        if (inst->fields != NULL || field_count == 0u) {
            return MB_MONO_OK;
        }
        st = build_subst_from_owned(ctx, ctx->structs[def_idx].generics, ctx->structs[def_idx].generic_count,
                                    inst->args, inst->arg_count, &subst);
        if (st != MB_MONO_OK) {
            return st;
        }
        {
            MbMonoFieldLayout *fl = (MbMonoFieldLayout *)calloc(field_count, sizeof(MbMonoFieldLayout));
            if (fl == NULL) {
                mb_subst_free(&subst);
                return set_err(ctx, MB_MONO_ERR_OOM, "out of memory allocating struct fields");
            }
            for (i = 0u; i < field_count; i += 1u) {
                MbMonoTypeId sub_ty = MB_MONO_TYPE_NONE;
                fl[i].name = mb_strdup(ctx->structs[def_idx].fields[i].name);
                if (fl[i].name == NULL) {
                    size_t k;
                    for (k = 0u; k < i; k += 1u) { free(fl[k].name); }
                    free(fl);
                    mb_subst_free(&subst);
                    return set_err(ctx, MB_MONO_ERR_OOM, "out of memory cloning field name");
                }
                st = mb_mono_subst_type(ctx, ctx->structs[def_idx].fields[i].ty, &subst, &sub_ty);
                if (st != MB_MONO_OK) {
                    size_t k;
                    for (k = 0u; k <= i; k += 1u) { free(fl[k].name); }
                    free(fl);
                    mb_subst_free(&subst);
                    return st;
                }
                fl[i].ty = sub_ty;
            }
            /* Re-fetch inst pointer in case type pool grew */
            ctx->insts[inst_id].fields = fl;
            ctx->insts[inst_id].field_count = field_count;
        }
        mb_subst_free(&subst);
        for (i = 0u; i < field_count; i += 1u) {
            MbMonoTypeId fty = ctx->insts[inst_id].fields[i].ty;
            st = enqueue_types_referenced_in(ctx, fty, 0u);
            if (st != MB_MONO_OK) {
                return st;
            }
        }
        return MB_MONO_OK;
    }

    if (inst->kind == MB_INST_ENUM) {
        size_t def_idx = inst->def_idx;
        size_t vcount = ctx->enums[def_idx].variant_count;
        if (inst->variants != NULL || vcount == 0u) {
            return MB_MONO_OK;
        }
        st = build_subst_from_owned(ctx, ctx->enums[def_idx].generics, ctx->enums[def_idx].generic_count,
                                    inst->args, inst->arg_count, &subst);
        if (st != MB_MONO_OK) {
            return st;
        }
        {
            MbMonoVariantLayout *vl = (MbMonoVariantLayout *)calloc(vcount, sizeof(MbMonoVariantLayout));
            if (vl == NULL) {
                mb_subst_free(&subst);
                return set_err(ctx, MB_MONO_ERR_OOM, "out of memory allocating enum variants");
            }
            for (i = 0u; i < vcount; i += 1u) {
                size_t fcount = ctx->enums[def_idx].variants[i].field_count;
                vl[i].name = mb_strdup(ctx->enums[def_idx].variants[i].name);
                vl[i].discriminant = ctx->enums[def_idx].variants[i].discriminant;
                vl[i].field_count = fcount;
                if (vl[i].name == NULL) {
                    goto enum_spec_fail;
                }
                if (fcount > 0u) {
                    vl[i].fields = (MbMonoFieldLayout *)calloc(fcount, sizeof(MbMonoFieldLayout));
                    if (vl[i].fields == NULL) {
                        goto enum_spec_fail;
                    }
                    for (j = 0u; j < fcount; j += 1u) {
                        MbMonoTypeId sub_ty = MB_MONO_TYPE_NONE;
                        vl[i].fields[j].name = mb_strdup(ctx->enums[def_idx].variants[i].fields[j].name);
                        if (vl[i].fields[j].name == NULL) {
                            goto enum_spec_fail;
                        }
                        st = mb_mono_subst_type(ctx, ctx->enums[def_idx].variants[i].fields[j].ty, &subst, &sub_ty);
                        if (st != MB_MONO_OK) {
                            goto enum_spec_fail_st;
                        }
                        vl[i].fields[j].ty = sub_ty;
                    }
                }
            }
            ctx->insts[inst_id].variants = vl;
            ctx->insts[inst_id].variant_count = vcount;
            mb_subst_free(&subst);
            for (i = 0u; i < vcount; i += 1u) {
                size_t fcount = ctx->insts[inst_id].variants[i].field_count;
                for (j = 0u; j < fcount; j += 1u) {
                    MbMonoTypeId fty = ctx->insts[inst_id].variants[i].fields[j].ty;
                    st = enqueue_types_referenced_in(ctx, fty, 0u);
                    if (st != MB_MONO_OK) {
                        return st;
                    }
                }
            }
            return MB_MONO_OK;

enum_spec_fail:
            st = set_err(ctx, MB_MONO_ERR_OOM, "out of memory specializing enum variant");
enum_spec_fail_st:
            for (i = 0u; i < vcount; i += 1u) {
                free(vl[i].name);
                for (j = 0u; j < vl[i].field_count; j += 1u) {
                    if (vl[i].fields != NULL) {
                        free(vl[i].fields[j].name);
                    }
                }
                free(vl[i].fields);
            }
            free(vl);
            mb_subst_free(&subst);
            return st;
        }
    }

    return MB_MONO_OK;
}

static MbMonoStatus compute_inst_layout(
    MbMonoCtx *ctx,
    MbMonoInstId inst_id,
    MbLayoutVisit **stack,
    size_t *stack_len,
    size_t *stack_cap
);

static MbMonoStatus compute_type_layout(
    MbMonoCtx *ctx,
    MbMonoTypeId ty,
    uint64_t *out_size,
    uint64_t *out_align,
    MbLayoutVisit **stack,
    size_t *stack_len,
    size_t *stack_cap
) {
    const MbMonoType *t = mb_mono_get_type(ctx, ty);
    MbMonoStatus st;
    if (t == NULL) {
        return set_err(ctx, MB_MONO_ERR_INVALID_ARG, "invalid type id in layout computation");
    }
    switch (t->kind) {
        case MB_MTY_PRIM:
            switch (t->prim) {
                case MB_MPRIM_UNIT:
                case MB_MPRIM_NEVER:
                    *out_size = 0u; *out_align = 1u; return MB_MONO_OK;
                case MB_MPRIM_BOOL:
                case MB_MPRIM_U8:
                case MB_MPRIM_I8:
                    *out_size = 1u; *out_align = 1u; return MB_MONO_OK;
                case MB_MPRIM_U16:
                case MB_MPRIM_I16:
                    *out_size = 2u; *out_align = 2u; return MB_MONO_OK;
                case MB_MPRIM_U32:
                case MB_MPRIM_I32:
                case MB_MPRIM_F32:
                case MB_MPRIM_CHAR:
                    *out_size = 4u; *out_align = 4u; return MB_MONO_OK;
                case MB_MPRIM_U64:
                case MB_MPRIM_I64:
                case MB_MPRIM_F64:
                    *out_size = 8u; *out_align = 8u; return MB_MONO_OK;
                case MB_MPRIM_U128:
                case MB_MPRIM_I128:
                    *out_size = 16u; *out_align = 16u; return MB_MONO_OK;
                case MB_MPRIM_USIZE:
                case MB_MPRIM_ISIZE:
                    *out_size = ctx->ptr_size; *out_align = ctx->ptr_align; return MB_MONO_OK;
                case MB_MPRIM_STR:
                    if (!mb_checked_mul_u64(ctx->ptr_size, 2u, out_size)) {
                        return set_err(ctx, MB_MONO_ERR_LAYOUT_OVERFLOW, "str slice size overflow");
                    }
                    *out_align = ctx->ptr_align;
                    return MB_MONO_OK;
            }
            return MB_MONO_ERR_INVALID_ARG;

        case MB_MTY_PARAM:
            return set_err(ctx, MB_MONO_ERR_UNBOUND_PARAM,
                           "cannot compute layout of uninstantiated type param '%s'", t->name);

        /* Indirection breaks value-type recursion cycles cleanly! */
        case MB_MTY_PTR:
        case MB_MTY_REF: {
            const MbMonoType *inner = mb_mono_get_type(ctx, t->inner);
            if (inner == NULL) { return MB_MONO_ERR_INVALID_ARG; }
            /* emit_c99_type lowers &dyn Trait directly to the fat pointer. */
            if (inner->kind == MB_MTY_DYN_TRAIT) {
                return compute_type_layout(ctx, t->inner, out_size, out_align, stack, stack_len, stack_cap);
            }
            *out_size = ctx->ptr_size;
            *out_align = ctx->ptr_align;
            return MB_MONO_OK;
        }
        case MB_MTY_FN_PTR:
            *out_size = ctx->ptr_size;
            *out_align = ctx->ptr_align;
            return MB_MONO_OK;

        /* Fat pointers (slice / dyn Trait) also break value-type recursion cycles! */
        case MB_MTY_SLICE:
        case MB_MTY_DYN_TRAIT:
            if (!mb_checked_mul_u64(ctx->ptr_size, 2u, out_size)) {
                return set_err(ctx, MB_MONO_ERR_LAYOUT_OVERFLOW, "fat pointer size overflow");
            }
            *out_align = ctx->ptr_align;
            return MB_MONO_OK;

        case MB_MTY_OPAQUE_C:
            *out_size = t->opaque_size;
            *out_align = t->opaque_align;
            return MB_MONO_OK;

        case MB_MTY_ARRAY: {
            uint64_t elem_sz = 0u;
            uint64_t elem_al = 1u;
            int64_t len = t->array_len;
            if (t->array_len_is_param) {
                return set_err(ctx, MB_MONO_ERR_UNBOUND_PARAM,
                               "cannot compute layout of array with unbound const len '%s'", t->name);
            }
            if (len < 0) {
                return set_err(ctx, MB_MONO_ERR_INVALID_ARRAY_LEN, "negative array length");
            }
            st = compute_type_layout(ctx, t->inner, &elem_sz, &elem_al, stack, stack_len, stack_cap);
            if (st != MB_MONO_OK) {
                return st;
            }
            if (!mb_checked_mul_u64(elem_sz, (uint64_t)len, out_size)) {
                return set_err(ctx, MB_MONO_ERR_LAYOUT_OVERFLOW, "array layout size overflow");
            }
            *out_align = elem_al;
            return MB_MONO_OK;
        }

        case MB_MTY_TUPLE: {
            uint64_t cur = 0u;
            uint64_t max_al = 1u;
            size_t i;
            size_t n = t->elem_count;
            for (i = 0u; i < n; i += 1u) {
                uint64_t esz = 0u;
                uint64_t eal = 1u;
                uint64_t off = 0u;
                MbMonoTypeId ety = ctx->types[ty].elems[i];
                st = compute_type_layout(ctx, ety, &esz, &eal, stack, stack_len, stack_cap);
                if (st != MB_MONO_OK) {
                    return st;
                }
                if (eal > max_al) {
                    max_al = eal;
                }
                if (!mb_checked_align_up_u64(cur, eal, &off) || !mb_checked_add_u64(off, esz, &cur)) {
                    return set_err(ctx, MB_MONO_ERR_LAYOUT_OVERFLOW, "tuple layout overflow");
                }
            }
            if (!mb_checked_align_up_u64(cur, max_al, out_size)) {
                return set_err(ctx, MB_MONO_ERR_LAYOUT_OVERFLOW, "tuple tail padding overflow");
            }
            *out_align = max_al;
            return MB_MONO_OK;
        }

        case MB_MTY_ADT: {
            MbMonoInstId child_id = MB_MONO_INST_NONE;
            st = request_adt_from_type_id(ctx, ty, &child_id);
            if (st != MB_MONO_OK) {
                return st;
            }
            st = compute_inst_layout(ctx, child_id, stack, stack_len, stack_cap);
            if (st != MB_MONO_OK) {
                return st;
            }
            *out_size = ctx->insts[child_id].layout.size;
            *out_align = ctx->insts[child_id].layout.align;
            return MB_MONO_OK;
        }
    }
    return MB_MONO_ERR_INVALID_ARG;
}

static MbMonoStatus compute_inst_layout(
    MbMonoCtx *ctx,
    MbMonoInstId inst_id,
    MbLayoutVisit **stack,
    size_t *stack_len,
    size_t *stack_cap
) {
    MbMonoStatus st;
    bool is_enum;
    size_t def_idx;
    uint32_t node_count;
    size_t i;
    size_t j;

    if (ctx->insts[inst_id].layout_computed) {
        return MB_MONO_OK;
    }
    if (ctx->insts[inst_id].kind != MB_INST_STRUCT && ctx->insts[inst_id].kind != MB_INST_ENUM) {
        return MB_MONO_OK;
    }

    is_enum = (ctx->insts[inst_id].kind == MB_INST_ENUM);
    def_idx = ctx->insts[inst_id].def_idx;
    node_count = mb_mono_type_node_count(ctx, ctx->insts[inst_id].self_ty);

    /* Cycle detection: exact concrete cycle OR polymorphic non-decreasing cycle */
    for (i = 0u; i < *stack_len; i += 1u) {
        const MbLayoutVisit *v = &(*stack)[i];
        if (v->inst_id == inst_id) {
            return set_err(ctx, MB_MONO_ERR_INFINITE_VALUE_CYCLE,
                           "infinite value-type recursion cycle detected on '%s'",
                           ctx->insts[inst_id].c_symbol);
        }
        if (v->is_enum == is_enum && v->def_idx == def_idx && node_count >= v->node_count) {
            const char *dname = is_enum ? ctx->enums[def_idx].name : ctx->structs[def_idx].name;
            return set_err(ctx, MB_MONO_ERR_INFINITE_VALUE_CYCLE,
                           "infinite polymorphic value-type recursion in '%s' (structural size %lu -> %lu)",
                           dname, (unsigned long)v->node_count, (unsigned long)node_count);
        }
    }
    if (*stack_len >= (size_t)ctx->max_depth) {
        return set_err(ctx, MB_MONO_ERR_RECURSION_LIMIT,
                       "value-type layout recursion limit (%lu) exceeded on '%s'",
                       (unsigned long)ctx->max_depth, ctx->insts[inst_id].c_symbol);
    }

    void *grown = mb_grow_array(*stack, stack_cap, sizeof(MbLayoutVisit), *stack_len + 1u);
    if (grown == NULL) {
        return set_err(ctx, MB_MONO_ERR_OOM, "out of memory growing layout visit stack");
    }
    *stack = grown;
    (*stack)[*stack_len].is_enum = is_enum;
    (*stack)[*stack_len].def_idx = def_idx;
    (*stack)[*stack_len].node_count = node_count;
    (*stack)[*stack_len].inst_id = inst_id;
    *stack_len += 1u;

    /* Ensure concrete fields/variants are specialized before laying them out */
    st = specialize_adt_members(ctx, inst_id);
    if (st != MB_MONO_OK) {
        *stack_len -= 1u;
        return st;
    }

    if (!is_enum) {
        uint64_t cur = 0u;
        uint64_t max_al = 1u;
        uint64_t total_sz = 0u;
        size_t fcount = ctx->insts[inst_id].field_count;
        uint64_t exp_al = ctx->structs[def_idx].explicit_align;
        if (exp_al > max_al) {
            max_al = exp_al;
        }
        for (i = 0u; i < fcount; i += 1u) {
            uint64_t fsz = 0u;
            uint64_t fal = 1u;
            uint64_t off = 0u;
            MbMonoTypeId fty = ctx->insts[inst_id].fields[i].ty;
            st = compute_type_layout(ctx, fty, &fsz, &fal, stack, stack_len, stack_cap);
            if (st != MB_MONO_OK) {
                *stack_len -= 1u;
                return st;
            }
            if (fal > max_al) {
                max_al = fal;
            }
            if (!mb_checked_align_up_u64(cur, fal, &off) || !mb_checked_add_u64(off, fsz, &cur)) {
                *stack_len -= 1u;
                return set_err(ctx, MB_MONO_ERR_LAYOUT_OVERFLOW,
                               "struct '%s' layout size overflow", ctx->insts[inst_id].c_symbol);
            }
            ctx->insts[inst_id].fields[i].offset = off;
            ctx->insts[inst_id].fields[i].size = fsz;
            ctx->insts[inst_id].fields[i].align = fal;
        }
        if (!mb_checked_align_up_u64(cur, max_al, &total_sz)) {
            *stack_len -= 1u;
            return set_err(ctx, MB_MONO_ERR_LAYOUT_OVERFLOW,
                           "struct '%s' tail padding overflow", ctx->insts[inst_id].c_symbol);
        }
        ctx->insts[inst_id].layout.size = total_sz;
        ctx->insts[inst_id].layout.align = max_al;
        ctx->insts[inst_id].layout_computed = true;
    } else {
        size_t vcount = ctx->insts[inst_id].variant_count;
        uint64_t tag_sz = (vcount <= 256u) ? 1u : ((vcount <= 65536u) ? 2u : 4u);
        uint64_t payload_sz = 0u;
        uint64_t payload_al = 1u;
        bool has_payload = false;
        uint64_t enum_al;
        uint64_t payload_off;
        uint64_t total_sz = 0u;
        uint64_t end_off = 0u;

        for (i = 0u; i < vcount; i += 1u) {
            /* Sparse explicit discriminants can exceed the variant count. */
            uint32_t tag = ctx->insts[inst_id].variants[i].discriminant;
            if (tag > UINT16_MAX) { tag_sz = 4u; }
            else if (tag > UINT8_MAX && tag_sz < 2u) { tag_sz = 2u; }
            size_t fcount = ctx->insts[inst_id].variants[i].field_count;
            uint64_t vcur = 0u;
            uint64_t val = 1u;
            uint64_t vsz = 0u;
            if (fcount > 0u) {
                has_payload = true;
            }
            for (j = 0u; j < fcount; j += 1u) {
                uint64_t fsz = 0u;
                uint64_t fal = 1u;
                uint64_t off = 0u;
                MbMonoTypeId fty = ctx->insts[inst_id].variants[i].fields[j].ty;
                st = compute_type_layout(ctx, fty, &fsz, &fal, stack, stack_len, stack_cap);
                if (st != MB_MONO_OK) {
                    *stack_len -= 1u;
                    return st;
                }
                if (fal > val) {
                    val = fal;
                }
                if (!mb_checked_align_up_u64(vcur, fal, &off) || !mb_checked_add_u64(off, fsz, &vcur)) {
                    *stack_len -= 1u;
                    return set_err(ctx, MB_MONO_ERR_LAYOUT_OVERFLOW,
                                   "enum '%s' variant layout overflow", ctx->insts[inst_id].c_symbol);
                }
                ctx->insts[inst_id].variants[i].fields[j].offset = off;
                ctx->insts[inst_id].variants[i].fields[j].size = fsz;
                ctx->insts[inst_id].variants[i].fields[j].align = fal;
            }
            if (!mb_checked_align_up_u64(vcur, val, &vsz)) {
                *stack_len -= 1u;
                return set_err(ctx, MB_MONO_ERR_LAYOUT_OVERFLOW,
                               "enum '%s' variant size overflow", ctx->insts[inst_id].c_symbol);
            }
            ctx->insts[inst_id].variants[i].size = vsz;
            ctx->insts[inst_id].variants[i].align = val;
            if (val > payload_al) {
                payload_al = val;
            }
            if (vsz > payload_sz) {
                payload_sz = vsz;
            }
        }

        if (has_payload) {
            if (!mb_checked_align_up_u64(payload_sz, payload_al, &payload_sz)) {
                *stack_len -= 1u;
                return set_err(ctx, MB_MONO_ERR_LAYOUT_OVERFLOW, "enum payload align overflow");
            }
            enum_al = (tag_sz > payload_al) ? tag_sz : payload_al;
            if (!mb_checked_align_up_u64(tag_sz, payload_al, &payload_off) ||
                !mb_checked_add_u64(payload_off, payload_sz, &end_off) ||
                !mb_checked_align_up_u64(end_off, enum_al, &total_sz)) {
                *stack_len -= 1u;
                return set_err(ctx, MB_MONO_ERR_LAYOUT_OVERFLOW, "enum total size overflow");
            }
        } else {
            enum_al = tag_sz;
            payload_off = tag_sz;
            payload_sz = 0u;
            payload_al = 1u;
            total_sz = tag_sz;
        }

        ctx->insts[inst_id].layout.size = total_sz;
        ctx->insts[inst_id].layout.align = enum_al;
        ctx->insts[inst_id].layout.tag_size = tag_sz;
        ctx->insts[inst_id].layout.payload_offset = payload_off;
        ctx->insts[inst_id].layout.payload_size = payload_sz;
        ctx->insts[inst_id].layout.payload_align = payload_al;
        ctx->insts[inst_id].layout.has_payload = has_payload;
        ctx->insts[inst_id].layout_computed = true;
    }

    *stack_len -= 1u;
    return MB_MONO_OK;
}

/* =========================================================================
 * Function Specialization & `using` Capability Lowering
 * ========================================================================= */

static MbMonoStatus process_fn_inst(MbMonoCtx *ctx, MbMonoInstId inst_id) {
    size_t def_idx = ctx->insts[inst_id].def_idx;
    MbMonoSubst subst;
    MbCapScopeStack cap_stack;
    MbMonoStatus st = MB_MONO_OK;
    size_t i;
    size_t j;
    size_t owner_gcount;
    size_t fn_gcount;
    size_t param_count;
    size_t cap_count;
    size_t op_count;

    mb_subst_init(&subst);
    mb_cap_stack_init(&cap_stack);

    /* Build combined owner + fn substitution table */
    owner_gcount = ctx->fns[def_idx].owner_generic_count;
    fn_gcount = ctx->fns[def_idx].fn_generic_count;
    for (i = 0u; i < owner_gcount; i += 1u) {
        const MbOwnedGenericParam *gp = &ctx->fns[def_idx].owner_generics[i];
        const MbMonoGenericArg *ga = &ctx->insts[inst_id].args[i];
        if (gp->is_const) {
            if (!mb_subst_bind_const(&subst, gp->name, ga->const_val)) {
                st = set_err(ctx, MB_MONO_ERR_OOM, "out of memory binding owner const param");
                goto cleanup;
            }
        } else {
            if (!mb_subst_bind_type(&subst, gp->name, ga->ty)) {
                st = set_err(ctx, MB_MONO_ERR_OOM, "out of memory binding owner type param");
                goto cleanup;
            }
        }
    }
    for (i = 0u; i < fn_gcount; i += 1u) {
        const MbOwnedGenericParam *gp = &ctx->fns[def_idx].fn_generics[i];
        const MbMonoGenericArg *ga = &ctx->insts[inst_id].args[owner_gcount + i];
        if (gp->is_const) {
            if (!mb_subst_bind_const(&subst, gp->name, ga->const_val)) {
                st = set_err(ctx, MB_MONO_ERR_OOM, "out of memory binding fn const param");
                goto cleanup;
            }
        } else {
            if (!mb_subst_bind_type(&subst, gp->name, ga->ty)) {
                st = set_err(ctx, MB_MONO_ERR_OOM, "out of memory binding fn type param");
                goto cleanup;
            }
        }
    }

    /* Substitute self_ty, params, return type */
    ctx->insts[inst_id].self_kind = ctx->fns[def_idx].self_kind;
    if (ctx->fns[def_idx].self_ty != MB_MONO_TYPE_NONE) {
        MbMonoTypeId sub_self = MB_MONO_TYPE_NONE;
        st = mb_mono_subst_type(ctx, ctx->fns[def_idx].self_ty, &subst, &sub_self);
        if (st != MB_MONO_OK) {
            goto cleanup;
        }
        ctx->insts[inst_id].self_ty = sub_self;
    }
    if (ctx->insts[inst_id].self_ty != MB_MONO_TYPE_NONE) {
        st = enqueue_types_referenced_in(ctx, ctx->insts[inst_id].self_ty, 0u);
        if (st != MB_MONO_OK) {
            goto cleanup;
        }
    }

    param_count = ctx->fns[def_idx].param_count;
    if (param_count > 0u) {
        MbMonoFieldLayout *pl = (MbMonoFieldLayout *)calloc(param_count, sizeof(MbMonoFieldLayout));
        if (pl == NULL) {
            st = set_err(ctx, MB_MONO_ERR_OOM, "out of memory allocating fn params");
            goto cleanup;
        }
        ctx->insts[inst_id].fn_params = pl;
        ctx->insts[inst_id].fn_param_count = param_count;
        for (i = 0u; i < param_count; i += 1u) {
            MbMonoTypeId pty = MB_MONO_TYPE_NONE;
            ctx->insts[inst_id].fn_params[i].name = mb_strdup(ctx->fns[def_idx].params[i].name);
            if (ctx->insts[inst_id].fn_params[i].name == NULL) {
                st = set_err(ctx, MB_MONO_ERR_OOM, "out of memory cloning param name");
                goto cleanup;
            }
            st = mb_mono_subst_type(ctx, ctx->fns[def_idx].params[i].ty, &subst, &pty);
            if (st != MB_MONO_OK) {
                goto cleanup;
            }
            ctx->insts[inst_id].fn_params[i].ty = pty;
            st = enqueue_types_referenced_in(ctx, pty, 0u);
            if (st != MB_MONO_OK) {
                goto cleanup;
            }
        }
    }

    {
        MbMonoTypeId rty = MB_MONO_TYPE_NONE;
        st = mb_mono_subst_type(ctx, ctx->fns[def_idx].ret_ty, &subst, &rty);
        if (st != MB_MONO_OK) {
            goto cleanup;
        }
        ctx->insts[inst_id].ret_ty = rty;
        st = enqueue_types_referenced_in(ctx, rty, 0u);
        if (st != MB_MONO_OK) {
            goto cleanup;
        }
    }

    /* Lower `using` capability parameters into trailing hidden C99 params */
    mb_cap_stack_push_scope(&cap_stack);
    cap_count = ctx->fns[def_idx].using_cap_count;
    if (cap_count > 0u) {
        MbMonoLoweredCapParam *lcp = (MbMonoLoweredCapParam *)calloc(cap_count, sizeof(MbMonoLoweredCapParam));
        if (lcp == NULL) {
            st = set_err(ctx, MB_MONO_ERR_OOM, "out of memory allocating lowered cap params");
            goto cleanup;
        }
        ctx->insts[inst_id].cap_params = lcp;
        ctx->insts[inst_id].cap_param_count = cap_count;

        for (i = 0u; i < cap_count; i += 1u) {
            const MbOwnedCapParam *cp = &ctx->fns[def_idx].using_caps[i];
            MbMonoBuf ctype_buf;
            MbMonoBuf pname_buf;
            mb_mono_buf_init(&ctype_buf);
            mb_mono_buf_init(&pname_buf);
            if (!mb_mono_cap_c_type(cp->cap_type, cp->c_type, &ctype_buf) ||
                !mb_mono_cap_param_name(cp->name, &pname_buf)) {
                mb_mono_buf_free(&ctype_buf);
                mb_mono_buf_free(&pname_buf);
                st = set_err(ctx, MB_MONO_ERR_OOM, "out of memory formatting cap param");
                goto cleanup;
            }
            ctx->insts[inst_id].cap_params[i].cap_name = mb_strdup(cp->name);
            ctx->insts[inst_id].cap_params[i].cap_type = mb_normalize_cap_type(cp->cap_type);
            ctx->insts[inst_id].cap_params[i].c_type = mb_strdup(mb_mono_buf_cstr(&ctype_buf));
            ctx->insts[inst_id].cap_params[i].c_param_name = mb_strdup(mb_mono_buf_cstr(&pname_buf));
            ctx->insts[inst_id].cap_params[i].is_const = cp->is_const;
            mb_mono_buf_free(&ctype_buf);
            mb_mono_buf_free(&pname_buf);

            if (ctx->insts[inst_id].cap_params[i].cap_name == NULL ||
                ctx->insts[inst_id].cap_params[i].cap_type == NULL ||
                ctx->insts[inst_id].cap_params[i].c_type == NULL ||
                ctx->insts[inst_id].cap_params[i].c_param_name == NULL) {
                st = set_err(ctx, MB_MONO_ERR_OOM, "out of memory storing cap param");
                goto cleanup;
            }

            /* Bind this incoming capability into scope 1 as already-pointer `__cap_<name>` */
            if (!mb_cap_stack_bind(&cap_stack,
                                   ctx->insts[inst_id].cap_params[i].cap_name,
                                   ctx->insts[inst_id].cap_params[i].cap_type,
                                   ctx->insts[inst_id].cap_params[i].c_param_name,
                                   false)) {
                st = set_err(ctx, MB_MONO_ERR_OOM, "out of memory binding incoming cap");
                goto cleanup;
            }
        }
    }

    /* Lower body ops: lexical `with` scopes, transitive calls, type uses, dyn coercions */
    op_count = ctx->fns[def_idx].body_op_count;
    for (i = 0u; i < op_count; i += 1u) {
        const MbOwnedBodyOp *op = &ctx->fns[def_idx].body_ops[i];
        switch (op->kind) {
            case MB_BOP_WITH_BEGIN:
                mb_cap_stack_push_scope(&cap_stack);
                if (!mb_cap_stack_bind(&cap_stack, op->cap_name, op->cap_type,
                                       op->cap_c_expr, op->cap_take_addr)) {
                    st = set_err(ctx, MB_MONO_ERR_OOM, "out of memory binding lexical with cap");
                    goto cleanup;
                }
                break;

            case MB_BOP_WITH_END:
                if (mb_cap_stack_depth(&cap_stack) <= 1u) {
                    st = set_err(ctx, MB_MONO_ERR_SCOPE_UNDERFLOW,
                                 "unbalanced `with` scope end in '%s'", ctx->insts[inst_id].c_symbol);
                    goto cleanup;
                }
                st = mb_cap_stack_pop_scope(&cap_stack);
                if (st != MB_MONO_OK) {
                    goto cleanup;
                }
                break;

            case MB_BOP_USE_TYPE: {
                MbMonoTypeId sub_ty = MB_MONO_TYPE_NONE;
                st = mb_mono_subst_type(ctx, op->target_ty, &subst, &sub_ty);
                if (st != MB_MONO_OK) {
                    goto cleanup;
                }
                st = enqueue_types_referenced_in(ctx, sub_ty, 0u);
                if (st != MB_MONO_OK) {
                    goto cleanup;
                }
                break;
            }

            case MB_BOP_COERCE_DYN: {
                MbMonoTypeId sub_ty = MB_MONO_TYPE_NONE;
                char *tr_copy = mb_strdup(op->trait_name);
                if (tr_copy == NULL) {
                    st = set_err(ctx, MB_MONO_ERR_OOM, "out of memory cloning trait name");
                    goto cleanup;
                }
                st = mb_mono_subst_type(ctx, op->target_ty, &subst, &sub_ty);
                if (st != MB_MONO_OK) {
                    free(tr_copy);
                    goto cleanup;
                }
                st = enqueue_types_referenced_in(ctx, sub_ty, 0u);
                if (st != MB_MONO_OK) {
                    free(tr_copy);
                    goto cleanup;
                }
                st = mb_mono_request_dyn_vtable(ctx, tr_copy, sub_ty, NULL);
                free(tr_copy);
                if (st != MB_MONO_OK) {
                    goto cleanup;
                }
                break;
            }

            case MB_BOP_CALL: {
                size_t carg_count = op->callee_arg_count;
                MbMonoGenericArg *sub_args = NULL;
                MbMonoInstId callee_id = MB_MONO_INST_NONE;
                size_t callee_def_idx;
                size_t req_cap_count;
                MbMonoLoweredCall lcall;
                char *mod_c = mb_strdup(op->callee_module);
                char *own_c = mb_strdup(op->callee_owner);
                char *nam_c = mb_strdup(op->callee_name);
                char *exp_c = mb_strdup(op->call_args_c);

                if (mod_c == NULL || own_c == NULL || nam_c == NULL || exp_c == NULL) {
                    free(mod_c); free(own_c); free(nam_c); free(exp_c);
                    st = set_err(ctx, MB_MONO_ERR_OOM, "out of memory cloning call info");
                    goto cleanup;
                }
                if (carg_count > 0u) {
                    sub_args = (MbMonoGenericArg *)calloc(carg_count, sizeof(MbMonoGenericArg));
                    if (sub_args == NULL) {
                        free(mod_c); free(own_c); free(nam_c); free(exp_c);
                        st = set_err(ctx, MB_MONO_ERR_OOM, "out of memory substituting call args");
                        goto cleanup;
                    }
                    for (j = 0u; j < carg_count; j += 1u) {
                        const MbOwnedGenericArg *orig = &ctx->fns[def_idx].body_ops[i].callee_args[j];
                        if (orig->kind == MB_MGARG_TYPE) {
                            MbMonoTypeId sty = MB_MONO_TYPE_NONE;
                            st = mb_mono_subst_type(ctx, orig->ty, &subst, &sty);
                            if (st != MB_MONO_OK) {
                                free(sub_args); free(mod_c); free(own_c); free(nam_c); free(exp_c);
                                goto cleanup;
                            }
                            sub_args[j] = mb_mono_garg_type(sty);
                        } else if (orig->kind == MB_MGARG_CONST_VAL) {
                            sub_args[j] = mb_mono_garg_const(orig->const_val);
                        } else if (orig->kind == MB_MGARG_CONST_PARAM &&
                                   orig->const_param != NULL && orig->const_param[0] != '\0') {
                            int64_t val = 0;
                            if (!mb_subst_lookup_const(&subst, orig->const_param, &val)) {
                                st = set_err(ctx, MB_MONO_ERR_UNBOUND_PARAM,
                                             "unbound const generic arg '%s' at call to '%s'",
                                             orig->const_param, nam_c);
                                free(sub_args); free(mod_c); free(own_c); free(nam_c); free(exp_c);
                                goto cleanup;
                            }
                            sub_args[j] = mb_mono_garg_const(val);
                        } else {
                            st = set_err(ctx, MB_MONO_ERR_INVALID_ARG,
                                         "invalid generic argument at call to '%s'", nam_c);
                            free(sub_args); free(mod_c); free(own_c); free(nam_c); free(exp_c);
                            goto cleanup;
                        }
                    }
                }

                st = mb_mono_request_fn(ctx, mod_c, own_c, nam_c, sub_args, carg_count, &callee_id);
                free(sub_args);
                free(mod_c);
                free(own_c);
                if (st != MB_MONO_OK) {
                    free(nam_c);
                    free(exp_c);
                    goto cleanup;
                }

                callee_def_idx = ctx->insts[callee_id].def_idx;
                req_cap_count = ctx->fns[callee_def_idx].using_cap_count;
                memset(&lcall, 0, sizeof(lcall));
                lcall.callee_inst = callee_id;
                lcall.callee_c_name = mb_strdup(ctx->insts[callee_id].c_symbol);
                lcall.explicit_args_c = exp_c;
                lcall.cap_arg_count = req_cap_count;

                if (lcall.callee_c_name == NULL) {
                    free(nam_c);
                    free(lcall.explicit_args_c);
                    st = set_err(ctx, MB_MONO_ERR_OOM, "out of memory cloning callee symbol");
                    goto cleanup;
                }
                if (req_cap_count > 0u) {
                    lcall.cap_arg_exprs = (char **)calloc(req_cap_count, sizeof(char *));
                    if (lcall.cap_arg_exprs == NULL) {
                        free(nam_c);
                        free(lcall.callee_c_name);
                        free(lcall.explicit_args_c);
                        st = set_err(ctx, MB_MONO_ERR_OOM, "out of memory allocating cap args");
                        goto cleanup;
                    }
                    for (j = 0u; j < req_cap_count; j += 1u) {
                        const MbOwnedCapParam *req = &ctx->fns[callee_def_idx].using_caps[j];
                        MbCapBinding bound;
                        bool type_mismatch = false;
                        MbMonoBuf expr_buf;
                        if (!mb_cap_stack_resolve(&cap_stack, req->name, req->cap_type,
                                                  &bound, &type_mismatch)) {
                            size_t k;
                            for (k = 0u; k < j; k += 1u) { free(lcall.cap_arg_exprs[k]); }
                            free(lcall.cap_arg_exprs);
                            free(lcall.callee_c_name);
                            free(lcall.explicit_args_c);
                            if (type_mismatch) {
                                st = set_err(ctx, MB_MONO_ERR_CAPABILITY_TYPE_MISMATCH,
                                             "capability '%s' in '%s' has wrong type for callee '%s' (expected '%s')",
                                             req->name, ctx->insts[inst_id].c_symbol, nam_c, req->cap_type);
                            } else {
                                st = set_err(ctx, MB_MONO_ERR_MISSING_CAPABILITY,
                                             "missing ambient capability '%s' (%s) required by callee '%s' in caller '%s'",
                                             req->name, req->cap_type, nam_c, ctx->insts[inst_id].c_symbol);
                            }
                            free(nam_c);
                            goto cleanup;
                        }
                        mb_mono_buf_init(&expr_buf);
                        if ((bound.take_addr && !mb_mono_buf_push_char(&expr_buf, '&')) ||
                            !mb_mono_buf_push_cstr(&expr_buf, bound.c_expr)) {
                            size_t k;
                            mb_mono_buf_free(&expr_buf);
                            for (k = 0u; k < j; k += 1u) { free(lcall.cap_arg_exprs[k]); }
                            free(lcall.cap_arg_exprs);
                            free(lcall.callee_c_name);
                            free(lcall.explicit_args_c);
                            free(nam_c);
                            st = set_err(ctx, MB_MONO_ERR_OOM, "out of memory formatting cap arg");
                            goto cleanup;
                        }
                        lcall.cap_arg_exprs[j] = mb_strdup(mb_mono_buf_cstr(&expr_buf));
                        mb_mono_buf_free(&expr_buf);
                        if (lcall.cap_arg_exprs[j] == NULL) {
                            size_t k;
                            for (k = 0u; k < j; k += 1u) { free(lcall.cap_arg_exprs[k]); }
                            free(lcall.cap_arg_exprs);
                            free(lcall.callee_c_name);
                            free(lcall.explicit_args_c);
                            free(nam_c);
                            st = set_err(ctx, MB_MONO_ERR_OOM, "out of memory cloning cap arg");
                            goto cleanup;
                        }
                    }
                }
                free(nam_c);

                {
                    size_t count = ctx->insts[inst_id].call_count;
                    MbMonoLoweredCall *nc = NULL;
                    if (count < SIZE_MAX / sizeof(*nc)) {
                        nc = realloc(ctx->insts[inst_id].calls, (count + 1u) * sizeof(*nc));
                    }
                    if (nc == NULL) {
                        size_t k;
                        for (k = 0u; k < lcall.cap_arg_count; k += 1u) { free(lcall.cap_arg_exprs[k]); }
                        free(lcall.cap_arg_exprs);
                        free(lcall.callee_c_name);
                        free(lcall.explicit_args_c);
                        st = set_err(ctx, MB_MONO_ERR_OOM, "out of memory appending lowered call");
                        goto cleanup;
                    }
                    ctx->insts[inst_id].calls = nc;
                    ctx->insts[inst_id].calls[ctx->insts[inst_id].call_count] = lcall;
                    ctx->insts[inst_id].call_count = count + 1u;
                }
                break;
            }
        }
    }

    if (mb_cap_stack_depth(&cap_stack) != 1u) {
        st = set_err(ctx, MB_MONO_ERR_SCOPE_UNDERFLOW,
                     "unclosed `with` lexical scope in '%s'", ctx->insts[inst_id].c_symbol);
    }

cleanup:
    mb_cap_stack_free(&cap_stack);
    mb_subst_free(&subst);
    return st;
}

/* =========================================================================
 * Worklist Driver (`mb_mono_run_worklist`)
 * ========================================================================= */

MbMonoStatus mb_mono_run_worklist(MbMonoCtx *ctx) {
    MbLayoutVisit *visit_stack = NULL;
    size_t visit_len = 0u;
    size_t visit_cap = 0u;
    MbMonoStatus st = MB_MONO_OK;

    if (ctx == NULL) {
        return MB_MONO_ERR_INVALID_ARG;
    }

    while (ctx->wl_head < ctx->wl_tail) {
        MbMonoInstId id = ctx->worklist[ctx->wl_head];
        ctx->wl_head += 1u;
        if (ctx->insts[id].processed) {
            continue;
        }
        ctx->insts[id].processed = true;

        switch (ctx->insts[id].kind) {
            case MB_INST_STRUCT:
            case MB_INST_ENUM:
                st = specialize_adt_members(ctx, id);
                if (st != MB_MONO_OK) {
                    goto done;
                }
                st = compute_inst_layout(ctx, id, &visit_stack, &visit_len, &visit_cap);
                if (st != MB_MONO_OK) {
                    goto done;
                }
                break;

            case MB_INST_FN:
                st = process_fn_inst(ctx, id);
                if (st != MB_MONO_OK) {
                    goto done;
                }
                break;

            case MB_INST_DYN_VTABLE: {
                MbMonoTypeId cty = ctx->insts[id].self_ty;
                uint64_t csz = 0u;
                uint64_t cal = 1u;
                st = enqueue_types_referenced_in(ctx, cty, 0u);
                if (st != MB_MONO_OK) {
                    goto done;
                }
                st = compute_type_layout(ctx, cty, &csz, &cal, &visit_stack, &visit_len, &visit_cap);
                if (st != MB_MONO_OK) {
                    goto done;
                }
                ctx->insts[id].layout.size = csz;
                ctx->insts[id].layout.align = cal;
                ctx->insts[id].layout_computed = true;
                break;
            }
        }
    }

done:
    free(visit_stack);
    return st;
}

/* =========================================================================
 * Query APIs
 * ========================================================================= */

size_t mb_mono_inst_count(const MbMonoCtx *ctx) {
    return (ctx != NULL) ? ctx->inst_count : 0u;
}

const MbMonoInst *mb_mono_get_inst(const MbMonoCtx *ctx, MbMonoInstId id) {
    if (ctx == NULL || id == MB_MONO_INST_NONE || (size_t)id >= ctx->inst_count) {
        return NULL;
    }
    return &ctx->insts[id];
}

const MbMonoInst *mb_mono_find_inst_by_symbol(const MbMonoCtx *ctx, const char *c_symbol) {
    MbMonoInstId id = MB_MONO_INST_NONE;
    uint64_t h;
    if (ctx == NULL || c_symbol == NULL) {
        return NULL;
    }
    h = fnv1a_cstr(fnv1a_init(), c_symbol);
    if (!lookup_inst_by_sym(ctx, c_symbol, h, &id)) {
        return NULL;
    }
    return &ctx->insts[id];
}

/* =========================================================================
 * Strict ISO C99 Emission (Deterministic, Topologically Ordered)
 * ========================================================================= */

static bool emit_c99_type(const MbMonoCtx *ctx, MbMonoTypeId ty, MbMonoBuf *out);

/* Qualify the pointee itself, including when it is another pointer. Tuple
 * tags may be referenced before their typedefs by recursive containers. */
static bool emit_pointee(const MbMonoCtx *ctx, MbMonoTypeId ty, bool is_mut, MbMonoBuf *out) {
    const MbMonoType *t = mb_mono_get_type(ctx, ty);
    if (t == NULL) { return false; }
    bool pointer = t->kind == MB_MTY_PTR || t->kind == MB_MTY_REF || t->kind == MB_MTY_FN_PTR;
    return (is_mut || pointer || mb_mono_buf_push_cstr(out, "const ")) &&
           (t->kind != MB_MTY_TUPLE || mb_mono_buf_push_cstr(out, "struct ")) &&
           emit_c99_type(ctx, ty, out) &&
           (is_mut || !pointer || mb_mono_buf_push_cstr(out, " const"));
}

static bool emit_c99_type(const MbMonoCtx *ctx, MbMonoTypeId ty, MbMonoBuf *out) {
    const MbMonoType *t = mb_mono_get_type(ctx, ty);
    if (t == NULL) {
        return false;
    }
    switch (t->kind) {
        case MB_MTY_PRIM:
            switch (t->prim) {
                case MB_MPRIM_UNIT:
                case MB_MPRIM_NEVER: return mb_mono_buf_push_cstr(out, "void");
                case MB_MPRIM_BOOL:  return mb_mono_buf_push_cstr(out, "bool");
                case MB_MPRIM_U8:    return mb_mono_buf_push_cstr(out, "uint8_t");
                case MB_MPRIM_U16:   return mb_mono_buf_push_cstr(out, "uint16_t");
                case MB_MPRIM_U32:   return mb_mono_buf_push_cstr(out, "uint32_t");
                case MB_MPRIM_U64:   return mb_mono_buf_push_cstr(out, "uint64_t");
                case MB_MPRIM_U128:  return mb_mono_buf_push_cstr(out, "MbU128");
                case MB_MPRIM_USIZE: return mb_mono_buf_push_cstr(out, "size_t");
                case MB_MPRIM_I8:    return mb_mono_buf_push_cstr(out, "int8_t");
                case MB_MPRIM_I16:   return mb_mono_buf_push_cstr(out, "int16_t");
                case MB_MPRIM_I32:   return mb_mono_buf_push_cstr(out, "int32_t");
                case MB_MPRIM_I64:   return mb_mono_buf_push_cstr(out, "int64_t");
                case MB_MPRIM_I128:  return mb_mono_buf_push_cstr(out, "MbI128");
                case MB_MPRIM_ISIZE: return mb_mono_buf_push_cstr(out, "ptrdiff_t");
                case MB_MPRIM_F32:   return mb_mono_buf_push_cstr(out, "float");
                case MB_MPRIM_F64:   return mb_mono_buf_push_cstr(out, "double");
                case MB_MPRIM_CHAR:  return mb_mono_buf_push_cstr(out, "uint32_t");
                case MB_MPRIM_STR:   return mb_mono_buf_push_cstr(out, "MbStrSlice");
            }
            return false;

        case MB_MTY_PTR:
        case MB_MTY_REF: {
            const MbMonoType *inner = mb_mono_get_type(ctx, t->inner);
            if (inner != NULL && inner->kind == MB_MTY_DYN_TRAIT) {
                return mb_mono_buf_push_cstr(out, "MbDyn_") && push_sanitized_path(out, inner->name);
            }
            return emit_pointee(ctx, t->inner, t->is_mut, out) && mb_mono_buf_push_char(out, '*');
        }

        case MB_MTY_SLICE: {
            MbMonoBuf elem_m;
            bool ok;
            mb_mono_buf_init(&elem_m);
            ok = mb_mono_mangle_type(ctx, t->inner, &elem_m) &&
                 mb_mono_buf_push_cstr(out, t->is_mut ? "MbSlice_" : "MbSliceConst_") &&
                 mb_mono_buf_push_cstr(out, mb_mono_buf_cstr(&elem_m));
            mb_mono_buf_free(&elem_m);
            return ok;
        }

        case MB_MTY_ARRAY:
            return emit_c99_type(ctx, t->inner, out);

        case MB_MTY_TUPLE: {
            MbMonoBuf tm;
            bool ok;
            mb_mono_buf_init(&tm);
            ok = mb_mono_mangle_type(ctx, ty, &tm) &&
                 mb_mono_buf_push_cstr(out, "MbTup_") &&
                 mb_mono_buf_push_cstr(out, mb_mono_buf_cstr(&tm));
            mb_mono_buf_free(&tm);
            return ok;
        }

        case MB_MTY_ADT: {
            MbMonoBuf key;
            MbMonoInstId id = MB_MONO_INST_NONE;
            bool found = false;
            mb_mono_buf_init(&key);
            if (mb_mono_buf_push_cstr(&key, "S:") && push_canonical_type_key(ctx, ty, &key)) {
                found = lookup_inst_by_key(ctx, mb_mono_buf_cstr(&key),
                                           fnv1a_cstr(fnv1a_init(), mb_mono_buf_cstr(&key)), &id);
            }
            if (!found) {
                mb_mono_buf_clear(&key);
                if (mb_mono_buf_push_cstr(&key, "E:") && push_canonical_type_key(ctx, ty, &key)) {
                    found = lookup_inst_by_key(ctx, mb_mono_buf_cstr(&key),
                                               fnv1a_cstr(fnv1a_init(), mb_mono_buf_cstr(&key)), &id);
                }
            }
            mb_mono_buf_free(&key);
            if (found) {
                return mb_mono_buf_push_cstr(out, ctx->insts[id].c_symbol);
            }
            return mb_mono_mangle_type(ctx, ty, out);
        }

        case MB_MTY_DYN_TRAIT:
            return mb_mono_buf_push_cstr(out, "MbDyn_") && push_sanitized_path(out, t->name);

        case MB_MTY_FN_PTR:
            return mb_mono_buf_push_cstr(out, "void*");

        case MB_MTY_OPAQUE_C:
            return mb_mono_buf_push_cstr(out, t->name);

        case MB_MTY_PARAM:
            return mb_mono_buf_push_cstr(out, t->name);
    }
    return false;
}

static bool emit_c99_field_decl(const MbMonoCtx *ctx, MbMonoTypeId ty, const char *field_name, MbMonoBuf *out) {
    const MbMonoType *t = mb_mono_get_type(ctx, ty);
    if (t == NULL) {
        return false;
    }
    if (t->kind == MB_MTY_ARRAY) {
        MbMonoTypeId base_ty = ty;
        MbMonoBuf dims;
        bool has_zero = false;
        bool ok;
        mb_mono_buf_init(&dims);
        while (base_ty != MB_MONO_TYPE_NONE) {
            const MbMonoType *cur = mb_mono_get_type(ctx, base_ty);
            if (cur == NULL || cur->kind != MB_MTY_ARRAY) {
                break;
            }
            if (cur->array_len == 0) {
                has_zero = true;
            }
            if (!mb_mono_buf_push_char(&dims, '[') ||
                !mb_mono_buf_push_i64(&dims, cur->array_len) ||
                !mb_mono_buf_push_char(&dims, ']')) {
                mb_mono_buf_free(&dims);
                return false;
            }
            base_ty = cur->inner;
        }
        /* C99 does not allow zero-length arrays in structs; emit 1-byte sentinel if any dim == 0. */
        if (has_zero) {
            mb_mono_buf_free(&dims);
            return mb_mono_buf_push_cstr(out, "uint8_t ") &&
                   mb_mono_buf_push_cstr(out, field_name) &&
                   mb_mono_buf_push_cstr(out, "_zst");
        }
        ok = emit_c99_field_decl(ctx, base_ty, field_name, out) &&
             mb_mono_buf_push_cstr(out, mb_mono_buf_cstr(&dims));
        mb_mono_buf_free(&dims);
        return ok;
    }
    if (t->kind == MB_MTY_PRIM && (t->prim == MB_MPRIM_UNIT || t->prim == MB_MPRIM_NEVER)) {
        return mb_mono_buf_push_cstr(out, "uint8_t ") &&
               mb_mono_buf_push_cstr(out, field_name);
    }
    return emit_c99_type(ctx, ty, out) &&
           mb_mono_buf_push_char(out, ' ') &&
           mb_mono_buf_push_cstr(out, field_name);
}

static bool lookup_adt_inst_id(const MbMonoCtx *ctx, MbMonoTypeId ty, MbMonoInstId *out_id) {
    MbMonoBuf key;
    bool found = false;
    mb_mono_buf_init(&key);
    if (mb_mono_buf_push_cstr(&key, "S:") && push_canonical_type_key(ctx, ty, &key)) {
        found = lookup_inst_by_key(ctx, mb_mono_buf_cstr(&key),
                                   fnv1a_cstr(fnv1a_init(), mb_mono_buf_cstr(&key)), out_id);
    }
    if (!found) {
        mb_mono_buf_clear(&key);
        if (mb_mono_buf_push_cstr(&key, "E:") && push_canonical_type_key(ctx, ty, &key)) {
            found = lookup_inst_by_key(ctx, mb_mono_buf_cstr(&key),
                                       fnv1a_cstr(fnv1a_init(), mb_mono_buf_cstr(&key)), out_id);
        }
    }
    mb_mono_buf_free(&key);
    return found;
}

static void topo_visit_type_deps(
    const MbMonoCtx *ctx,
    MbMonoTypeId ty,
    uint8_t *state,
    MbMonoInstId *order,
    size_t *order_len
);

static void topo_visit_inst(
    const MbMonoCtx *ctx,
    MbMonoInstId id,
    uint8_t *state,
    MbMonoInstId *order,
    size_t *order_len
) {
    const MbMonoInst *inst = &ctx->insts[id];
    size_t i;
    size_t j;
    if (state[id] != 0u) {
        return;
    }
    if (inst->kind != MB_INST_STRUCT && inst->kind != MB_INST_ENUM) {
        state[id] = 2u;
        return;
    }
    state[id] = 1u;
    if (inst->kind == MB_INST_STRUCT) {
        for (i = 0u; i < inst->field_count; i += 1u) {
            topo_visit_type_deps(ctx, inst->fields[i].ty, state, order, order_len);
        }
    } else {
        for (i = 0u; i < inst->variant_count; i += 1u) {
            for (j = 0u; j < inst->variants[i].field_count; j += 1u) {
                topo_visit_type_deps(ctx, inst->variants[i].fields[j].ty, state, order, order_len);
            }
        }
    }
    state[id] = 2u;
    order[*order_len] = id;
    *order_len += 1u;
}

static void topo_visit_type_deps(
    const MbMonoCtx *ctx,
    MbMonoTypeId ty,
    uint8_t *state,
    MbMonoInstId *order,
    size_t *order_len
) {
    const MbMonoType *t = mb_mono_get_type(ctx, ty);
    size_t i;
    if (t == NULL) {
        return;
    }
    switch (t->kind) {
        case MB_MTY_ARRAY:
            topo_visit_type_deps(ctx, t->inner, state, order, order_len);
            break;
        case MB_MTY_TUPLE:
            for (i = 0u; i < t->elem_count; i += 1u) {
                topo_visit_type_deps(ctx, t->elems[i], state, order, order_len);
            }
            break;
        case MB_MTY_ADT: {
            MbMonoInstId dep_id = MB_MONO_INST_NONE;
            if (lookup_adt_inst_id(ctx, ty, &dep_id)) {
                topo_visit_inst(ctx, dep_id, state, order, order_len);
            }
            break;
        }
        /* Pointers, refs, slices, dyn traits only require forward declarations! */
        case MB_MTY_PRIM:
        case MB_MTY_PARAM:
        case MB_MTY_PTR:
        case MB_MTY_REF:
        case MB_MTY_SLICE:
        case MB_MTY_DYN_TRAIT:
        case MB_MTY_FN_PTR:
        case MB_MTY_OPAQUE_C:
            break;
    }
}

/* The standalone emitter follows emit_c99.c's array ABI. The first argument
 * points to the full result array, while by-value inputs decay one dimension. */
static bool mono_sret(const MbMonoCtx *ctx, MbMonoTypeId ty) {
    const MbMonoType *t = mb_mono_get_type(ctx, ty);
    return t != NULL && t->kind == MB_MTY_ARRAY;
}

static bool emit_c99_param(const MbMonoCtx *ctx, MbMonoTypeId ty, const char *name, MbMonoBuf *out) {
    const MbMonoType *t = mb_mono_get_type(ctx, ty);
    const MbMonoType *leaf = t;
    while (leaf && leaf->kind == MB_MTY_ARRAY) {
        ty = leaf->inner;
        leaf = mb_mono_get_type(ctx, ty);
    }
    if (leaf == NULL) { return false; }
    if (name && leaf != t && leaf->kind != MB_MTY_REF && leaf->kind != MB_MTY_PTR &&
        leaf->kind != MB_MTY_FN_PTR && !mb_mono_buf_push_cstr(out, "const ")) { return false; }
    if (!emit_c99_field_decl(ctx, ty, name ? name : "(*_mb_sret)", out)) {
        return false;
    }
    while (t->kind == MB_MTY_ARRAY) {
        if (!mb_mono_buf_push_char(out, '[') ||
            !mb_mono_buf_push_i64(out, t->array_len ? t->array_len : 1) ||
            !mb_mono_buf_push_char(out, ']')) { return false; }
        t = mb_mono_get_type(ctx, t->inner);
    }
    return true;
}

static bool emit_fn_signature(const MbMonoCtx *ctx, const MbMonoInst *inst, MbMonoBuf *out) {
    size_t i;
    bool need_comma = mono_sret(ctx, inst->ret_ty);
    bool has_any = need_comma || (inst->self_kind != MB_MSELF_NONE) || (inst->fn_param_count > 0u) || (inst->cap_param_count > 0u);

    if (!(need_comma ? mb_mono_buf_push_cstr(out, "void") : emit_c99_type(ctx, inst->ret_ty, out)) ||
        !mb_mono_buf_push_char(out, ' ') ||
        !mb_mono_buf_push_cstr(out, inst->c_symbol) ||
        !mb_mono_buf_push_char(out, '(')) {
        return false;
    }

    if (!has_any) {
        return mb_mono_buf_push_cstr(out, "void)");
    }

    if (need_comma && !emit_c99_param(ctx, inst->ret_ty, NULL, out)) { return false; }
    if (inst->self_kind != MB_MSELF_NONE) {
        if (need_comma && !mb_mono_buf_push_cstr(out, ", ")) { return false; }
        if (inst->self_kind == MB_MSELF_REF || inst->self_kind == MB_MSELF_REF_MUT) {
            if (!emit_pointee(ctx, inst->self_ty, inst->self_kind == MB_MSELF_REF_MUT, out) ||
                !mb_mono_buf_push_cstr(out, "* self")) {
                return false;
            }
        } else {
            if (!emit_c99_param(ctx, inst->self_ty, "self", out)) {
                return false;
            }
        }
        need_comma = true;
    }

    for (i = 0u; i < inst->fn_param_count; i += 1u) {
        if (need_comma && !mb_mono_buf_push_cstr(out, ", ")) {
            return false;
        }
        if (!emit_c99_param(ctx, inst->fn_params[i].ty, inst->fn_params[i].name, out)) {
            return false;
        }
        need_comma = true;
    }

    for (i = 0u; i < inst->cap_param_count; i += 1u) {
        const MbMonoLoweredCapParam *cp = &inst->cap_params[i];
        if (need_comma && !mb_mono_buf_push_cstr(out, ", ")) {
            return false;
        }
        if (cp->is_const && !mb_mono_buf_push_cstr(out, "const ")) {
            return false;
        }
        if (!mb_mono_buf_push_cstr(out, cp->c_type) ||
            !mb_mono_buf_push_cstr(out, "* ") ||
            !mb_mono_buf_push_cstr(out, cp->c_param_name)) {
            return false;
        }
        need_comma = true;
    }

    return mb_mono_buf_push_char(out, ')');
}

static bool emit_slice_typedefs(const MbMonoCtx *ctx, MbMonoBuf *out) {
    size_t i;
    bool emitted_any = false;
    for (i = 0u; i < ctx->type_count; i += 1u) {
        if (ctx->types[i].kind == MB_MTY_SLICE && type_is_concrete(ctx, (MbMonoTypeId)i)) {
            MbMonoBuf sname;
            mb_mono_buf_init(&sname);
            if (!emit_c99_type(ctx, (MbMonoTypeId)i, &sname)) {
                mb_mono_buf_free(&sname);
                return false;
            }
            if (!mb_mono_buf_push_cstr(out, "typedef struct ") ||
                !mb_mono_buf_push_cstr(out, mb_mono_buf_cstr(&sname)) ||
                !mb_mono_buf_push_cstr(out, " { ") ||
                !emit_pointee(ctx, ctx->types[i].inner, ctx->types[i].is_mut, out) ||
                !mb_mono_buf_push_cstr(out, "* ptr; size_t len; } ") ||
                !mb_mono_buf_push_cstr(out, mb_mono_buf_cstr(&sname)) ||
                !mb_mono_buf_push_cstr(out, ";\n")) {
                mb_mono_buf_free(&sname);
                return false;
            }
            mb_mono_buf_free(&sname);
            emitted_any = true;
        }
    }
    if (emitted_any) {
        return mb_mono_buf_push_char(out, '\n');
    }
    return true;
}

static bool emit_tuple_one(const MbMonoCtx *ctx, MbMonoTypeId ty, bool *tuple_emitted, MbMonoBuf *out) {
    const MbMonoType *t = mb_mono_get_type(ctx, ty);
    size_t j;
    MbMonoBuf tname;
    while (t != NULL && t->kind == MB_MTY_ARRAY) {
        ty = t->inner;
        t = mb_mono_get_type(ctx, ty);
    }
    if (t == NULL || t->kind != MB_MTY_TUPLE || !type_is_concrete(ctx, ty)) {
        return true;
    }
    if (tuple_emitted[ty]) {
        return true;
    }
    /* Emit nested tuple elements first so inner tuples precede outer tuples */
    for (j = 0u; j < t->elem_count; j += 1u) {
        if (!emit_tuple_one(ctx, t->elems[j], tuple_emitted, out)) {
            return false;
        }
    }
    tuple_emitted[ty] = true;
    mb_mono_buf_init(&tname);
    if (!emit_c99_type(ctx, ty, &tname)) {
        mb_mono_buf_free(&tname);
        return false;
    }
    if (!mb_mono_buf_push_cstr(out, "typedef struct ") ||
        !mb_mono_buf_push_cstr(out, mb_mono_buf_cstr(&tname)) ||
        !mb_mono_buf_push_cstr(out, " { ")) {
        mb_mono_buf_free(&tname);
        return false;
    }
    if (t->elem_count == 0u) {
        if (!mb_mono_buf_push_cstr(out, "uint8_t _zst; ")) {
            mb_mono_buf_free(&tname);
            return false;
        }
    } else {
        for (j = 0u; j < t->elem_count; j += 1u) {
            char fname[sizeof(size_t) * CHAR_BIT + 2u];
            int n = snprintf(fname, sizeof(fname), "f%zu", j);
            if (n < 0 || (size_t)n >= sizeof(fname) ||
                !emit_c99_field_decl(ctx, t->elems[j], fname, out) ||
                !mb_mono_buf_push_cstr(out, "; ")) {
                mb_mono_buf_free(&tname);
                return false;
            }
        }
    }
    if (!mb_mono_buf_push_cstr(out, "} ") ||
        !mb_mono_buf_push_cstr(out, mb_mono_buf_cstr(&tname)) ||
        !mb_mono_buf_push_cstr(out, ";\n")) {
        mb_mono_buf_free(&tname);
        return false;
    }
    mb_mono_buf_free(&tname);
    return true;
}

static bool emit_dyn_params(const MbMonoCtx *ctx, const MbOwnedTraitMethod *m, MbMonoBuf *out) {
    size_t k;
    if (mono_sret(ctx, m->ret_ty) &&
        (!emit_c99_param(ctx, m->ret_ty, NULL, out) || !mb_mono_buf_push_cstr(out, ", "))) { return false; }
    if (!mb_mono_buf_push_cstr(out, "void* self")) { return false; }
    for (k = 0u; k < m->param_count; k += 1u) {
        if (!mb_mono_buf_push_cstr(out, ", ") ||
            !emit_c99_param(ctx, m->params[k].ty, m->params[k].name, out)) {
            return false;
        }
    }
    for (k = 0u; k < m->using_cap_count; k += 1u) {
        MbMonoBuf ct;
        MbMonoBuf pn;
        mb_mono_buf_init(&ct);
        mb_mono_buf_init(&pn);
        if (!mb_mono_cap_c_type(m->using_caps[k].cap_type, m->using_caps[k].c_type, &ct) ||
            !mb_mono_cap_param_name(m->using_caps[k].name, &pn) ||
            !mb_mono_buf_push_cstr(out, ", ") ||
            (m->using_caps[k].is_const && !mb_mono_buf_push_cstr(out, "const ")) ||
            !mb_mono_buf_push_cstr(out, mb_mono_buf_cstr(&ct)) ||
            !mb_mono_buf_push_cstr(out, "* ") ||
            !mb_mono_buf_push_cstr(out, mb_mono_buf_cstr(&pn))) {
            mb_mono_buf_free(&ct);
            mb_mono_buf_free(&pn);
            return false;
        }
        mb_mono_buf_free(&ct);
        mb_mono_buf_free(&pn);
    }
    return true;
}

static bool emit_trait_vtable_decl(const MbMonoCtx *ctx, size_t tidx, MbMonoBuf *out) {
    const MbOwnedTraitDef *tr = &ctx->traits[tidx];
    size_t j;
    if (!mb_mono_buf_push_cstr(out, "typedef struct MbVtable_") ||
        !push_sanitized_path(out, tr->name) ||
        !mb_mono_buf_push_cstr(out, " {\n") ||
        !mb_mono_buf_push_cstr(out, "    size_t size;\n") ||
        !mb_mono_buf_push_cstr(out, "    size_t align;\n") ||
        !mb_mono_buf_push_cstr(out, "    void (*drop_fn)(void* data);\n")) {
        return false;
    }
    for (j = 0u; j < tr->method_count; j += 1u) {
        const MbOwnedTraitMethod *m = &tr->methods[j];
        if (!mb_mono_buf_push_cstr(out, "    ") ||
            !(mono_sret(ctx, m->ret_ty) ? mb_mono_buf_push_cstr(out, "void") : emit_c99_type(ctx, m->ret_ty, out)) ||
            !mb_mono_buf_push_cstr(out, " (*") ||
            !mb_mono_buf_push_cstr(out, m->name) ||
            !mb_mono_buf_push_cstr(out, ")(") || !emit_dyn_params(ctx, m, out)) {
            return false;
        }
        if (!mb_mono_buf_push_cstr(out, ");\n")) {
            return false;
        }
    }
    return mb_mono_buf_push_cstr(out, "} MbVtable_") &&
           push_sanitized_path(out, tr->name) &&
           mb_mono_buf_push_cstr(out, ";\n\n") &&
           mb_mono_buf_push_cstr(out, "typedef struct MbDyn_") &&
           push_sanitized_path(out, tr->name) &&
           mb_mono_buf_push_cstr(out, " {\n    void* data;\n    const MbVtable_") &&
           push_sanitized_path(out, tr->name) &&
           mb_mono_buf_push_cstr(out, "* vtable;\n} MbDyn_") &&
           push_sanitized_path(out, tr->name) &&
           mb_mono_buf_push_cstr(out, ";\n\n");
}

MbMonoStatus mb_mono_emit_c99(const MbMonoCtx *ctx, MbMonoBuf *out) {
    size_t i;
    size_t j;
    size_t k;
    uint8_t *state = NULL;
    MbMonoInstId *topo_order = NULL;
    size_t topo_len = 0u;
    bool *trait_emitted = NULL;
    bool *tuple_emitted = NULL;
    MbMonoStatus st = MB_MONO_OK;

    if (ctx == NULL || out == NULL) {
        return MB_MONO_ERR_INVALID_ARG;
    }

    if (!mb_mono_buf_push_cstr(out, "/* Generated by mblaze mono/using/dyn engine (strict ISO C99) */\n") ||
        !mb_mono_buf_push_cstr(out, "#include <stdbool.h>\n#include <stddef.h>\n#include <stdint.h>\n\n")) {
        return MB_MONO_ERR_OOM;
    }

    /* 1. Forward declarations for all instantiated structs and enums */
    for (i = 0u; i < ctx->inst_count; i += 1u) {
        const MbMonoInst *inst = &ctx->insts[i];
        if (inst->kind == MB_INST_STRUCT || inst->kind == MB_INST_ENUM) {
            if (!mb_mono_buf_push_cstr(out, "typedef struct ") ||
                !mb_mono_buf_push_cstr(out, inst->c_symbol) ||
                !mb_mono_buf_push_char(out, ' ') ||
                !mb_mono_buf_push_cstr(out, inst->c_symbol) ||
                !mb_mono_buf_push_cstr(out, ";\n")) {
                return MB_MONO_ERR_OOM;
            }
        }
    }
    if (!mb_mono_buf_push_char(out, '\n')) {
        return MB_MONO_ERR_OOM;
    }

    /* 2. Slice typedefs for any concrete slices (only need forward decls) */
    if (!emit_slice_typedefs(ctx, out)) {
        return MB_MONO_ERR_OOM;
    }

    if (ctx->type_count > 0u) {
        tuple_emitted = (bool *)calloc(ctx->type_count, sizeof(bool));
        if (tuple_emitted == NULL) {
            st = MB_MONO_ERR_OOM;
            goto cleanup;
        }
    }

    /* 3. Struct & enum definitions in deterministic topological dependency order */
    if (ctx->inst_count > 0u) {
        state = (uint8_t *)calloc(ctx->inst_count, sizeof(uint8_t));
        topo_order = (MbMonoInstId *)calloc(ctx->inst_count, sizeof(MbMonoInstId));
        if (state == NULL || topo_order == NULL) {
            st = MB_MONO_ERR_OOM;
            goto cleanup;
        }
        for (i = 0u; i < ctx->inst_count; i += 1u) {
            topo_visit_inst(ctx, (MbMonoInstId)i, state, topo_order, &topo_len);
        }
    }

    for (i = 0u; i < topo_len; i += 1u) {
        const MbMonoInst *inst = &ctx->insts[topo_order[i]];
        if (inst->kind == MB_INST_STRUCT) {
            for (j = 0u; j < inst->field_count; j += 1u) {
                if (!emit_tuple_one(ctx, inst->fields[j].ty, tuple_emitted, out)) {
                    st = MB_MONO_ERR_OOM;
                    goto cleanup;
                }
            }
            if (!mb_mono_buf_push_cstr(out, "struct ") ||
                !mb_mono_buf_push_cstr(out, inst->c_symbol) ||
                !mb_mono_buf_push_cstr(out, " {\n")) {
                st = MB_MONO_ERR_OOM;
                goto cleanup;
            }
            if (inst->field_count == 0u) {
                if (!mb_mono_buf_push_cstr(out, "    uint8_t _zst;\n")) {
                    st = MB_MONO_ERR_OOM;
                    goto cleanup;
                }
            } else {
                for (j = 0u; j < inst->field_count; j += 1u) {
                    if (!mb_mono_buf_push_cstr(out, "    ") ||
                        !emit_c99_field_decl(ctx, inst->fields[j].ty, inst->fields[j].name, out) ||
                        !mb_mono_buf_push_cstr(out, ";\n")) {
                        st = MB_MONO_ERR_OOM;
                        goto cleanup;
                    }
                }
            }
            if (!mb_mono_buf_push_cstr(out, "};\n\n")) {
                st = MB_MONO_ERR_OOM;
                goto cleanup;
            }
        } else if (inst->kind == MB_INST_ENUM) {
            const char *tag_ctype = (inst->layout.tag_size <= 1u)
                ? "uint8_t"
                : ((inst->layout.tag_size <= 2u) ? "uint16_t" : "uint32_t");
            for (j = 0u; j < inst->variant_count; j += 1u) {
                for (k = 0u; k < inst->variants[j].field_count; k += 1u) {
                    if (!emit_tuple_one(ctx, inst->variants[j].fields[k].ty, tuple_emitted, out)) {
                        st = MB_MONO_ERR_OOM;
                        goto cleanup;
                    }
                }
            }
            for (j = 0u; j < inst->variant_count; j += 1u) {
                /* C99 enumerator values must fit int. */
                bool wide = inst->variants[j].discriminant > INT_MAX;
                if (!mb_mono_buf_push_cstr(out, wide ? "#define " : "enum { ") ||
                    !mb_mono_buf_push_cstr(out, inst->c_symbol) ||
                    !mb_mono_buf_push_cstr(out, "_TAG_") ||
                    !mb_mono_buf_push_cstr(out, inst->variants[j].name) ||
                    !mb_mono_buf_push_cstr(out, wide ? " UINT32_C(" : " = ") ||
                    !mb_mono_buf_push_u64(out, (uint64_t)inst->variants[j].discriminant) ||
                    !mb_mono_buf_push_cstr(out, wide ? ")\n" : " };\n")) {
                    st = MB_MONO_ERR_OOM;
                    goto cleanup;
                }
            }
            if (!mb_mono_buf_push_cstr(out, "struct ") ||
                !mb_mono_buf_push_cstr(out, inst->c_symbol) ||
                !mb_mono_buf_push_cstr(out, " {\n    ") ||
                !mb_mono_buf_push_cstr(out, tag_ctype) ||
                !mb_mono_buf_push_cstr(out, " tag;\n")) {
                st = MB_MONO_ERR_OOM;
                goto cleanup;
            }
            if (inst->layout.has_payload) {
                if (!mb_mono_buf_push_cstr(out, "    union {\n")) {
                    st = MB_MONO_ERR_OOM;
                    goto cleanup;
                }
                for (j = 0u; j < inst->variant_count; j += 1u) {
                    if (inst->variants[j].field_count == 0u) {
                        continue;
                    }
                    if (!mb_mono_buf_push_cstr(out, "        struct {\n")) {
                        st = MB_MONO_ERR_OOM;
                        goto cleanup;
                    }
                    for (k = 0u; k < inst->variants[j].field_count; k += 1u) {
                        if (!mb_mono_buf_push_cstr(out, "            ") ||
                            !emit_c99_field_decl(ctx, inst->variants[j].fields[k].ty,
                                                 inst->variants[j].fields[k].name, out) ||
                            !mb_mono_buf_push_cstr(out, ";\n")) {
                            st = MB_MONO_ERR_OOM;
                            goto cleanup;
                        }
                    }
                    if (!mb_mono_buf_push_cstr(out, "        } v_") ||
                        !mb_mono_buf_push_cstr(out, inst->variants[j].name) ||
                        !mb_mono_buf_push_cstr(out, ";\n")) {
                        st = MB_MONO_ERR_OOM;
                        goto cleanup;
                    }
                }
                if (!mb_mono_buf_push_cstr(out, "    } payload;\n")) {
                    st = MB_MONO_ERR_OOM;
                    goto cleanup;
                }
            }
            if (!mb_mono_buf_push_cstr(out, "};\n\n")) {
                st = MB_MONO_ERR_OOM;
                goto cleanup;
            }
        }
    }

    /* Emit any remaining concrete tuple typedefs (e.g. used only in fn signatures) */
    for (i = 0u; i < ctx->type_count; i += 1u) {
        if (ctx->types[i].kind == MB_MTY_TUPLE && !tuple_emitted[i]) {
            if (!emit_tuple_one(ctx, (MbMonoTypeId)i, tuple_emitted, out)) {
                st = MB_MONO_ERR_OOM;
                goto cleanup;
            }
        }
    }

    /* 4. `dyn Trait` vtable struct & fat-pointer typedefs */
    if (ctx->trait_count > 0u) {
        trait_emitted = (bool *)calloc(ctx->trait_count, sizeof(bool));
        if (trait_emitted == NULL) {
            st = MB_MONO_ERR_OOM;
            goto cleanup;
        }
    }
    for (i = 0u; i < ctx->inst_count; i += 1u) {
        const MbMonoInst *inst = &ctx->insts[i];
        size_t tidx;
        if (inst->kind != MB_INST_DYN_VTABLE) {
            continue;
        }
        tidx = inst->trait_idx;
        if (trait_emitted[tidx]) {
            continue;
        }
        trait_emitted[tidx] = true;
        if (!emit_trait_vtable_decl(ctx, tidx, out)) {
            st = MB_MONO_ERR_OOM;
            goto cleanup;
        }
    }
    for (i = 0u; i < ctx->type_count; i += 1u) {
        if (ctx->types[i].kind == MB_MTY_DYN_TRAIT) {
            size_t tidx = 0u;
            if (find_trait_def(ctx, ctx->types[i].name, &tidx) && !trait_emitted[tidx]) {
                trait_emitted[tidx] = true;
                if (!emit_trait_vtable_decl(ctx, tidx, out)) {
                    st = MB_MONO_ERR_OOM;
                    goto cleanup;
                }
            }
        }
    }

    /* 5. Function forward declarations (with lowered trailing `__cap_*` params) */
    for (i = 0u; i < ctx->inst_count; i += 1u) {
        const MbMonoInst *inst = &ctx->insts[i];
        if (inst->kind != MB_INST_FN) {
            continue;
        }
        if (!emit_fn_signature(ctx, inst, out) || !mb_mono_buf_push_cstr(out, ";\n")) {
            st = MB_MONO_ERR_OOM;
            goto cleanup;
        }
    }
    if (!mb_mono_buf_push_char(out, '\n')) {
        st = MB_MONO_ERR_OOM;
        goto cleanup;
    }

    /* 6. Static `const` vtables, drop/method trampolines, and unsized coercion helpers */
    for (i = 0u; i < ctx->inst_count; i += 1u) {
        const MbMonoInst *inst = &ctx->insts[i];
        const MbOwnedDynImplDef *di;
        const MbOwnedTraitDef *tr;
        MbMonoBuf concrete_ctype;
        MbMonoBuf concrete_mangled;
        if (inst->kind != MB_INST_DYN_VTABLE) {
            continue;
        }
        di = &ctx->dyn_impls[inst->def_idx];
        tr = &ctx->traits[inst->trait_idx];
        mb_mono_buf_init(&concrete_ctype);
        mb_mono_buf_init(&concrete_mangled);
        if (!emit_c99_type(ctx, inst->self_ty, &concrete_ctype) ||
            !mb_mono_mangle_type(ctx, inst->self_ty, &concrete_mangled)) {
            mb_mono_buf_free(&concrete_ctype);
            mb_mono_buf_free(&concrete_mangled);
            st = MB_MONO_ERR_OOM;
            goto cleanup;
        }

        /* Drop trampoline */
        if (!mb_mono_buf_push_cstr(out, "static void ") ||
            !mb_mono_buf_push_cstr(out, inst->drop_tramp_c_name) ||
            !mb_mono_buf_push_cstr(out, "(void* data) {\n")) {
            mb_mono_buf_free(&concrete_ctype);
            mb_mono_buf_free(&concrete_mangled);
            st = MB_MONO_ERR_OOM;
            goto cleanup;
        }
        if (di->drop_fn_c_name[0] != '\0') {
            if (!mb_mono_buf_push_cstr(out, "    ") ||
                !mb_mono_buf_push_cstr(out, di->drop_fn_c_name) ||
                !mb_mono_buf_push_cstr(out, "((") ||
                !mb_mono_buf_push_cstr(out, mb_mono_buf_cstr(&concrete_ctype)) ||
                !mb_mono_buf_push_cstr(out, "*)data);\n")) {
                mb_mono_buf_free(&concrete_ctype);
                mb_mono_buf_free(&concrete_mangled);
                st = MB_MONO_ERR_OOM;
                goto cleanup;
            }
        } else {
            if (!mb_mono_buf_push_cstr(out, "    (void)data;\n")) {
                mb_mono_buf_free(&concrete_ctype);
                mb_mono_buf_free(&concrete_mangled);
                st = MB_MONO_ERR_OOM;
                goto cleanup;
            }
        }
        if (!mb_mono_buf_push_cstr(out, "}\n")) {
            mb_mono_buf_free(&concrete_ctype);
            mb_mono_buf_free(&concrete_mangled);
            st = MB_MONO_ERR_OOM;
            goto cleanup;
        }

        /* Method trampolines casting void* back to ConcreteType* */
        for (j = 0u; j < tr->method_count; j += 1u) {
            const MbOwnedTraitMethod *m = &tr->methods[j];
            const MbMonoType *rty = mb_mono_get_type(ctx, m->ret_ty);
            bool sret = mono_sret(ctx, m->ret_ty);
            bool is_void = (rty != NULL && rty->kind == MB_MTY_PRIM &&
                            (rty->prim == MB_MPRIM_UNIT || rty->prim == MB_MPRIM_NEVER));
            if (!mb_mono_buf_push_cstr(out, "static ") ||
                !(sret ? mb_mono_buf_push_cstr(out, "void") : emit_c99_type(ctx, m->ret_ty, out)) ||
                !mb_mono_buf_push_cstr(out, " mb_vt_tramp_") ||
                !push_sanitized_path(out, tr->name) ||
                !mb_mono_buf_push_cstr(out, "__") ||
                !mb_mono_buf_push_cstr(out, mb_mono_buf_cstr(&concrete_mangled)) ||
                !mb_mono_buf_push_cstr(out, "__") ||
                !mb_mono_buf_push_cstr(out, m->name) ||
                !mb_mono_buf_push_char(out, '(') || !emit_dyn_params(ctx, m, out)) {
                mb_mono_buf_free(&concrete_ctype);
                mb_mono_buf_free(&concrete_mangled);
                st = MB_MONO_ERR_OOM;
                goto cleanup;
            }
            if (!mb_mono_buf_push_cstr(out, ") {\n    ") ||
                (!sret && !is_void && !mb_mono_buf_push_cstr(out, "return ")) ||
                !mb_mono_buf_push_cstr(out, di->method_c_names[j]) ||
                !mb_mono_buf_push_cstr(out, sret ? "(_mb_sret, (" : "((") ||
                !mb_mono_buf_push_cstr(out, mb_mono_buf_cstr(&concrete_ctype)) ||
                !mb_mono_buf_push_cstr(out, "*)self")) {
                mb_mono_buf_free(&concrete_ctype);
                mb_mono_buf_free(&concrete_mangled);
                st = MB_MONO_ERR_OOM;
                goto cleanup;
            }
            for (k = 0u; k < m->param_count; k += 1u) {
                if (!mb_mono_buf_push_cstr(out, ", ") ||
                    !mb_mono_buf_push_cstr(out, m->params[k].name)) {
                    mb_mono_buf_free(&concrete_ctype);
                    mb_mono_buf_free(&concrete_mangled);
                    st = MB_MONO_ERR_OOM;
                    goto cleanup;
                }
            }
            for (k = 0u; k < m->using_cap_count; k += 1u) {
                MbMonoBuf pn;
                mb_mono_buf_init(&pn);
                if (!mb_mono_cap_param_name(m->using_caps[k].name, &pn) ||
                    !mb_mono_buf_push_cstr(out, ", ") ||
                    !mb_mono_buf_push_cstr(out, mb_mono_buf_cstr(&pn))) {
                    mb_mono_buf_free(&pn);
                    mb_mono_buf_free(&concrete_ctype);
                    mb_mono_buf_free(&concrete_mangled);
                    st = MB_MONO_ERR_OOM;
                    goto cleanup;
                }
                mb_mono_buf_free(&pn);
            }
            if (!mb_mono_buf_push_cstr(out, ");\n}\n")) {
                mb_mono_buf_free(&concrete_ctype);
                mb_mono_buf_free(&concrete_mangled);
                st = MB_MONO_ERR_OOM;
                goto cleanup;
            }
        }

        /* Static const vtable instance */
        if (!mb_mono_buf_push_cstr(out, "static const MbVtable_") ||
            !push_sanitized_path(out, tr->name) ||
            !mb_mono_buf_push_char(out, ' ') ||
            !mb_mono_buf_push_cstr(out, inst->vtable_c_name) ||
            !mb_mono_buf_push_cstr(out, " = {\n    sizeof(") ||
            !mb_mono_buf_push_cstr(out, mb_mono_buf_cstr(&concrete_ctype)) ||
            !mb_mono_buf_push_cstr(out, "),\n    (size_t)") ||
            !mb_mono_buf_push_u64(out, inst->layout.align) ||
            !mb_mono_buf_push_cstr(out, "u,\n    ") ||
            !mb_mono_buf_push_cstr(out, inst->drop_tramp_c_name)) {
            mb_mono_buf_free(&concrete_ctype);
            mb_mono_buf_free(&concrete_mangled);
            st = MB_MONO_ERR_OOM;
            goto cleanup;
        }
        for (j = 0u; j < tr->method_count; j += 1u) {
            if (!mb_mono_buf_push_cstr(out, ",\n    mb_vt_tramp_") ||
                !push_sanitized_path(out, tr->name) ||
                !mb_mono_buf_push_cstr(out, "__") ||
                !mb_mono_buf_push_cstr(out, mb_mono_buf_cstr(&concrete_mangled)) ||
                !mb_mono_buf_push_cstr(out, "__") ||
                !mb_mono_buf_push_cstr(out, tr->methods[j].name)) {
                mb_mono_buf_free(&concrete_ctype);
                mb_mono_buf_free(&concrete_mangled);
                st = MB_MONO_ERR_OOM;
                goto cleanup;
            }
        }
        if (!mb_mono_buf_push_cstr(out, "\n};\n")) {
            mb_mono_buf_free(&concrete_ctype);
            mb_mono_buf_free(&concrete_mangled);
            st = MB_MONO_ERR_OOM;
            goto cleanup;
        }

        /* Unsized coercion helper: &ConcreteType -> MbDyn_<Trait> */
        if (!mb_mono_buf_push_cstr(out, "static inline MbDyn_") ||
            !push_sanitized_path(out, tr->name) ||
            !mb_mono_buf_push_char(out, ' ') ||
            !mb_mono_buf_push_cstr(out, inst->coerce_c_name) ||
            !mb_mono_buf_push_char(out, '(') ||
            !mb_mono_buf_push_cstr(out, mb_mono_buf_cstr(&concrete_ctype)) ||
            !mb_mono_buf_push_cstr(out, "* val) {\n    MbDyn_") ||
            !push_sanitized_path(out, tr->name) ||
            !mb_mono_buf_push_cstr(out, " fat;\n    fat.data = (void*)val;\n    fat.vtable = &") ||
            !mb_mono_buf_push_cstr(out, inst->vtable_c_name) ||
            !mb_mono_buf_push_cstr(out, ";\n    return fat;\n}\n\n")) {
            mb_mono_buf_free(&concrete_ctype);
            mb_mono_buf_free(&concrete_mangled);
            st = MB_MONO_ERR_OOM;
            goto cleanup;
        }

        mb_mono_buf_free(&concrete_ctype);
        mb_mono_buf_free(&concrete_mangled);
    }

    /* 7. Lowered call-site forwarding comments/statements for functions with lowered calls */
    for (i = 0u; i < ctx->inst_count; i += 1u) {
        const MbMonoInst *inst = &ctx->insts[i];
        if (inst->kind != MB_INST_FN || inst->call_count == 0u) {
            continue;
        }
        if (!mb_mono_buf_push_cstr(out, "/* Lowered calls in ") ||
            !mb_mono_buf_push_cstr(out, inst->c_symbol) ||
            !mb_mono_buf_push_cstr(out, ":\n")) {
            st = MB_MONO_ERR_OOM;
            goto cleanup;
        }
        for (j = 0u; j < inst->call_count; j += 1u) {
            const MbMonoLoweredCall *lc = &inst->calls[j];
            bool need_comma = false;
            if (!mb_mono_buf_push_cstr(out, " *   ") ||
                !mb_mono_buf_push_cstr(out, lc->callee_c_name) ||
                !mb_mono_buf_push_char(out, '(')) {
                st = MB_MONO_ERR_OOM;
                goto cleanup;
            }
            if (mono_sret(ctx, ctx->insts[lc->callee_inst].ret_ty)) {
                if (!mb_mono_buf_push_cstr(out, "&_mb_result")) {
                    st = MB_MONO_ERR_OOM;
                    goto cleanup;
                }
                need_comma = true;
            }
            if (lc->explicit_args_c != NULL && lc->explicit_args_c[0] != '\0') {
                if ((need_comma && !mb_mono_buf_push_cstr(out, ", ")) ||
                    !mb_mono_buf_push_cstr(out, lc->explicit_args_c)) {
                    st = MB_MONO_ERR_OOM;
                    goto cleanup;
                }
                need_comma = true;
            }
            for (k = 0u; k < lc->cap_arg_count; k += 1u) {
                if (need_comma && !mb_mono_buf_push_cstr(out, ", ")) {
                    st = MB_MONO_ERR_OOM;
                    goto cleanup;
                }
                if (!mb_mono_buf_push_cstr(out, lc->cap_arg_exprs[k])) {
                    st = MB_MONO_ERR_OOM;
                    goto cleanup;
                }
                need_comma = true;
            }
            if (!mb_mono_buf_push_cstr(out, ");\n")) {
                st = MB_MONO_ERR_OOM;
                goto cleanup;
            }
        }
        if (!mb_mono_buf_push_cstr(out, " */\n")) {
            st = MB_MONO_ERR_OOM;
            goto cleanup;
        }
    }

cleanup:
    free(state);
    free(topo_order);
    free(trait_emitted);
    free(tuple_emitted);
    return st;
}
