#include "closure_iter.h"

#include <ctype.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* =========================================================================
 * Internal Helpers (Strict ISO C99, zero POSIX extensions, zero ULL)
 * ========================================================================= */

#define CI_MAX_PIPELINE_DEPTH 32u

static char *ci_strdup(const char *s) {
    size_t len;
    char *copy;
    if (s == NULL) {
        return NULL;
    }
    len = strlen(s);
    copy = (char *)malloc(len + 1u);
    if (copy == NULL) {
        return NULL;
    }
    memcpy(copy, s, len + 1u);
    return copy;
}

static char *ci_str_concat2(const char *a, const char *b) {
    size_t la = (a != NULL) ? strlen(a) : 0u;
    size_t lb = (b != NULL) ? strlen(b) : 0u;
    char *out;
    if (la >= SIZE_MAX - lb) {
        return NULL;
    }
    out = (char *)malloc(la + lb + 1u);
    if (out == NULL) {
        return NULL;
    }
    if (la > 0u) {
        memcpy(out, a, la);
    }
    if (lb > 0u) {
        memcpy(out + la, b, lb);
    }
    out[la + lb] = '\0';
    return out;
}

static char *ci_str_concat3(const char *a, const char *b, const char *c) {
    size_t la = (a != NULL) ? strlen(a) : 0u;
    size_t lb = (b != NULL) ? strlen(b) : 0u;
    size_t lc = (c != NULL) ? strlen(c) : 0u;
    char *out;
    if (la >= SIZE_MAX - lb || la + lb >= SIZE_MAX - lc) {
        return NULL;
    }
    out = (char *)malloc(la + lb + lc + 1u);
    if (out == NULL) {
        return NULL;
    }
    if (la > 0u) {
        memcpy(out, a, la);
    }
    if (lb > 0u) {
        memcpy(out + la, b, lb);
    }
    if (lc > 0u) {
        memcpy(out + la + lb, c, lc);
    }
    out[la + lb + lc] = '\0';
    return out;
}

static MbCiResult ci_ok(void) {
    MbCiResult r;
    r.err = MB_CI_OK;
    r.msg[0] = '\0';
    return r;
}

static MbCiResult ci_err(MbCiErrKind kind, const char *msg) {
    MbCiResult r;
    r.err = kind;
    r.msg[0] = '\0';
    if (msg != NULL) {
        size_t n = strlen(msg);
        if (n >= sizeof(r.msg)) {
            n = sizeof(r.msg) - 1u;
        }
        memcpy(r.msg, msg, n);
        r.msg[n] = '\0';
    }
    return r;
}

static bool ci_is_ident_start(char c) {
    unsigned char uc = (unsigned char)c;
    return (isalpha(uc) != 0) || c == '_';
}

static bool ci_is_ident_cont(char c) {
    unsigned char uc = (unsigned char)c;
    return (isalnum(uc) != 0) || c == '_';
}

static bool ci_is_void_type(const char *c_type) {
    const char *p;
    if (c_type == NULL) {
        return true;
    }
    p = c_type;
    while (*p == ' ' || *p == '\t') {
        p += 1;
    }
    if (strncmp(p, "void", 4u) != 0) {
        return false;
    }
    p += 4;
    while (*p == ' ' || *p == '\t') {
        p += 1;
    }
    return *p == '\0';
}

/* =========================================================================
 * Growable C99 String Buffer
 * ========================================================================= */

void mb_ci_buf_init(MbCiBuf *buf) {
    if (buf == NULL) {
        return;
    }
    buf->data = NULL;
    buf->len = 0u;
    buf->cap = 0u;
    buf->oom = false;
}

void mb_ci_buf_free(MbCiBuf *buf) {
    if (buf == NULL) {
        return;
    }
    free(buf->data);
    buf->data = NULL;
    buf->len = 0u;
    buf->cap = 0u;
    buf->oom = false;
}

void mb_ci_buf_clear(MbCiBuf *buf) {
    if (buf == NULL) {
        return;
    }
    buf->len = 0u;
    if (buf->data != NULL) {
        buf->data[0] = '\0';
    }
    buf->oom = false;
}

void mb_ci_buf_putn(MbCiBuf *buf, const char *s, size_t n) {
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

void mb_ci_buf_putc(MbCiBuf *buf, char c) {
    mb_ci_buf_putn(buf, &c, 1u);
}

void mb_ci_buf_puts(MbCiBuf *buf, const char *s) {
    if (s == NULL) {
        return;
    }
    mb_ci_buf_putn(buf, s, strlen(s));
}

void mb_ci_buf_put_u64(MbCiBuf *buf, uint64_t v) {
    char tmp[32];
    size_t idx = 0u;
    if (v == UINT64_C(0)) {
        mb_ci_buf_putc(buf, '0');
        return;
    }
    while (v > UINT64_C(0)) {
        uint64_t digit = v % UINT64_C(10);
        tmp[idx] = (char)('0' + (char)digit);
        idx += 1u;
        v /= UINT64_C(10);
    }
    while (idx > 0u) {
        idx -= 1u;
        mb_ci_buf_putc(buf, tmp[idx]);
    }
}

void mb_ci_buf_put_u32(MbCiBuf *buf, uint32_t v) {
    mb_ci_buf_put_u64(buf, (uint64_t)v);
}

void mb_ci_buf_put_i64(MbCiBuf *buf, int64_t v) {
    uint64_t mag;
    if (v < INT64_C(0)) {
        mb_ci_buf_putc(buf, '-');
        mag = UINT64_C(0) - (uint64_t)v;
    } else {
        mag = (uint64_t)v;
    }
    mb_ci_buf_put_u64(buf, mag);
}

void mb_ci_buf_put_indent(MbCiBuf *buf, uint32_t level) {
    uint32_t i;
    for (i = 0u; i < level; i += 1u) {
        mb_ci_buf_putn(buf, "    ", 4u);
    }
}

const char *mb_ci_buf_cstr(const MbCiBuf *buf) {
    if (buf == NULL || buf->data == NULL) {
        return "";
    }
    return buf->data;
}

const char *mb_ci_err_name(MbCiErrKind err) {
    switch (err) {
    case MB_CI_OK: return "ok";
    case MB_CI_ERR_INVALID_ARG: return "invalid_arg";
    case MB_CI_ERR_OOM: return "oom";
    case MB_CI_ERR_DUPLICATE_PARAM: return "duplicate_param";
    case MB_CI_ERR_NOT_ANALYZED: return "not_analyzed";
    case MB_CI_ERR_NON_REVERSIBLE: return "non_reversible";
    case MB_CI_ERR_MISSING_SOURCE: return "missing_source";
    case MB_CI_ERR_MISSING_TERMINAL: return "missing_terminal";
    case MB_CI_ERR_INVALID_STEP_OR_CHUNK: return "invalid_step_or_chunk";
    case MB_CI_ERR_TYPE_MISMATCH: return "type_mismatch";
    case MB_CI_ERR_CONFLICTING_CAPTURE: return "conflicting_capture";
    }
    return "unknown";
}

/* =========================================================================
 * PART 1: Closure Capture Analysis & Environment Struct Synthesis
 * ========================================================================= */

const char *mb_cap_mode_name(MbCapMode mode) {
    switch (mode) {
    case MB_CAP_BY_REF: return "by_ref";
    case MB_CAP_BY_MUT_REF: return "by_mut_ref";
    case MB_CAP_BY_VALUE: return "by_value";
    case MB_CAP_COPY_VALUE: return "copy_value";
    }
    return "unknown";
}

const char *mb_closure_trait_name(MbClosureTrait trait_kind) {
    switch (trait_kind) {
    case MB_CLOS_FN: return "Fn";
    case MB_CLOS_FN_MUT: return "FnMut";
    case MB_CLOS_FN_ONCE: return "FnOnce";
    }
    return "unknown";
}

void mb_closure_init(MbClosureEnv *env, uint32_t id, bool is_move, const char *ret_c_type) {
    if (env == NULL) {
        return;
    }
    memset(env, 0, sizeof(*env));
    env->id = id;
    env->is_move = is_move;
    env->ret_c_type = ci_strdup((ret_c_type != NULL && ret_c_type[0] != '\0') ? ret_c_type : "void");
    env->trait_kind = MB_CLOS_FN;
    env->coercible_to_fn_ptr = true;
    env->tramp_kind = MB_TRAMP_NONE;
}

void mb_closure_free(MbClosureEnv *env) {
    size_t i;
    if (env == NULL) {
        return;
    }
    free(env->ret_c_type);
    for (i = 0u; i < env->param_count; i += 1u) {
        free(env->params[i].name);
        free(env->params[i].c_type);
    }
    free(env->params);
    for (i = 0u; i < env->capture_count; i += 1u) {
        free(env->captures[i].name);
        free(env->captures[i].c_type);
        free(env->captures[i].init_expr);
    }
    free(env->captures);
    free(env->body_c);
    free(env->cmp_elem_c_type);
    memset(env, 0, sizeof(*env));
}

static bool ci_has_param(const MbClosureEnv *env, const char *name, size_t len) {
    size_t i;
    for (i = 0u; i < env->param_count; i += 1u) {
        if (strlen(env->params[i].name) == len &&
            memcmp(env->params[i].name, name, len) == 0) {
            return true;
        }
    }
    return false;
}

MbCiResult mb_closure_add_param(MbClosureEnv *env,
                                const char *name,
                                const char *c_type,
                                bool is_mut) {
    size_t new_cap;
    MbClosureParam *arr;
    char *dup_name;
    char *dup_type;
    if (env == NULL || name == NULL || name[0] == '\0' || c_type == NULL || c_type[0] == '\0') {
        return ci_err(MB_CI_ERR_INVALID_ARG, "closure param requires non-empty name and C type");
    }
    if (ci_has_param(env, name, strlen(name))) {
        return ci_err(MB_CI_ERR_DUPLICATE_PARAM, "duplicate closure parameter name");
    }
    if (env->param_count == env->param_cap) {
        if (env->param_cap > SIZE_MAX / sizeof(*arr) / 2u) {
            return ci_err(MB_CI_ERR_OOM, "closure parameter capacity overflow");
        }
        new_cap = (env->param_cap == 0u) ? 4u : (env->param_cap * 2u);
        arr = (MbClosureParam *)realloc(env->params, new_cap * sizeof(MbClosureParam));
        if (arr == NULL) {
            return ci_err(MB_CI_ERR_OOM, "out of memory growing closure params");
        }
        env->params = arr;
        env->param_cap = new_cap;
    }
    dup_name = ci_strdup(name);
    dup_type = ci_strdup(c_type);
    if (dup_name == NULL || dup_type == NULL) {
        free(dup_name);
        free(dup_type);
        return ci_err(MB_CI_ERR_OOM, "out of memory duplicating closure param");
    }
    env->params[env->param_count].name = dup_name;
    env->params[env->param_count].c_type = dup_type;
    env->params[env->param_count].is_mut = is_mut;
    env->param_count += 1u;
    env->analyzed = false;
    return ci_ok();
}

MbCiResult mb_closure_set_body(MbClosureEnv *env, const char *body_c, bool is_expr) {
    char *dup;
    if (env == NULL || body_c == NULL) {
        return ci_err(MB_CI_ERR_INVALID_ARG, "closure body must be non-NULL");
    }
    dup = ci_strdup(body_c);
    if (dup == NULL) {
        return ci_err(MB_CI_ERR_OOM, "out of memory duplicating closure body");
    }
    free(env->body_c);
    env->body_c = dup;
    env->body_is_expr = is_expr;
    env->analyzed = false;
    return ci_ok();
}

MbCiResult mb_closure_set_trampoline(MbClosureEnv *env,
                                     MbTrampKind kind,
                                     const char *cmp_elem_c_type,
                                     bool cmp_params_are_ptrs) {
    char *dup = NULL;
    if (env == NULL) {
        return ci_err(MB_CI_ERR_INVALID_ARG, "closure env is NULL");
    }
    if (kind == MB_TRAMP_SLICE_CMP || kind == MB_TRAMP_BSEARCH_BY) {
        if (cmp_elem_c_type == NULL || cmp_elem_c_type[0] == '\0') {
            return ci_err(MB_CI_ERR_INVALID_ARG,
                          "slice comparator trampoline requires non-empty elem C type");
        }
        dup = ci_strdup(cmp_elem_c_type);
        if (dup == NULL) {
            return ci_err(MB_CI_ERR_OOM, "out of memory duplicating comparator elem type");
        }
    }
    free(env->cmp_elem_c_type);
    env->tramp_kind = kind;
    env->cmp_elem_c_type = dup;
    env->cmp_params_are_ptrs = cmp_params_are_ptrs;
    return ci_ok();
}

static MbCapture *ci_find_capture_mut(MbClosureEnv *env, const char *name, size_t len) {
    size_t i;
    for (i = 0u; i < env->capture_count; i += 1u) {
        if (strlen(env->captures[i].name) == len &&
            memcmp(env->captures[i].name, name, len) == 0) {
            return &env->captures[i];
        }
    }
    return NULL;
}

MbCiResult mb_closure_record_use(MbClosureEnv *env,
                                 const MbOuterVar *outer_var,
                                 MbVarUseKind use_kind) {
    MbCapture *cap;
    size_t new_cap;
    MbCapture *arr;
    char *dup_name;
    char *dup_type;
    char *dup_init;
    if (env == NULL || outer_var == NULL ||
        outer_var->name == NULL || outer_var->name[0] == '\0' ||
        outer_var->c_type == NULL || outer_var->c_type[0] == '\0') {
        return ci_err(MB_CI_ERR_INVALID_ARG, "outer_var requires non-empty name and C type");
    }
    /* Parameters shadow outer bindings */
    if (ci_has_param(env, outer_var->name, strlen(outer_var->name))) {
        return ci_ok();
    }
    cap = ci_find_capture_mut(env, outer_var->name, strlen(outer_var->name));
    if (cap == NULL) {
        if (env->capture_count == env->capture_cap) {
            if (env->capture_cap > SIZE_MAX / sizeof(*arr) / 2u) {
                return ci_err(MB_CI_ERR_OOM, "closure capture capacity overflow");
            }
            new_cap = (env->capture_cap == 0u) ? 4u : (env->capture_cap * 2u);
            arr = (MbCapture *)realloc(env->captures, new_cap * sizeof(MbCapture));
            if (arr == NULL) {
                return ci_err(MB_CI_ERR_OOM, "out of memory growing captures");
            }
            env->captures = arr;
            env->capture_cap = new_cap;
        }
        dup_name = ci_strdup(outer_var->name);
        dup_type = ci_strdup(outer_var->c_type);
        dup_init = ci_strdup((outer_var->init_expr != NULL && outer_var->init_expr[0] != '\0')
                                 ? outer_var->init_expr
                                 : outer_var->name);
        if (dup_name == NULL || dup_type == NULL || dup_init == NULL) {
            free(dup_name);
            free(dup_type);
            free(dup_init);
            return ci_err(MB_CI_ERR_OOM, "out of memory duplicating capture");
        }
        cap = &env->captures[env->capture_count];
        memset(cap, 0, sizeof(*cap));
        cap->name = dup_name;
        cap->c_type = dup_type;
        cap->init_expr = dup_init;
        cap->is_copy = outer_var->is_copy;
        cap->is_mut_outer = outer_var->is_mut;
        env->capture_count += 1u;
    }
    switch (use_kind) {
    case MB_USE_READ:
        cap->read_used = true;
        break;
    case MB_USE_MUTATE:
        cap->mut_used = true;
        break;
    case MB_USE_CONSUME:
        cap->consume_used = true;
        break;
    }
    env->analyzed = false;
    return ci_ok();
}

/* Check whether token at body[start..end) is preceded by `.` or `->` */
static bool ci_is_member_access(const char *body, size_t start) {
    size_t j = start;
    while (j > 0u && isspace((unsigned char)body[j - 1u]) != 0) {
        j -= 1u;
    }
    if (j >= 1u && body[j - 1u] == '.') {
        return true;
    }
    if (j >= 2u && body[j - 2u] == '-' && body[j - 1u] == '>') {
        return true;
    }
    return false;
}

/* Detect whether identifier at body[start..end) is mutated by adjacent C99 operator,
 * walking through chained `.field` and `[subscript]` lvalue projections. */
static bool ci_is_mutating_use(const char *body, size_t len, size_t start, size_t end) {
    size_t j = start;
    size_t k = end;
    while (j > 0u && isspace((unsigned char)body[j - 1u]) != 0) {
        j -= 1u;
    }
    if (j >= 2u && ((body[j - 2u] == '+' && body[j - 1u] == '+') ||
                    (body[j - 2u] == '-' && body[j - 1u] == '-'))) {
        return true;
    }
    /* Walk through chained `.field` and `[...]` lvalue projections */
    for (;;) {
        while (k < len && isspace((unsigned char)body[k]) != 0) {
            k += 1u;
        }
        if (k < len && body[k] == '.') {
            k += 1u;
            while (k < len && isspace((unsigned char)body[k]) != 0) {
                k += 1u;
            }
            if (k < len && ci_is_ident_start(body[k])) {
                k += 1u;
                while (k < len && ci_is_ident_cont(body[k])) {
                    k += 1u;
                }
                continue;
            }
            break;
        }
        if (k < len && body[k] == '[') {
            uint32_t depth = 1u;
            k += 1u;
            while (k < len && depth > 0u) {
                if (body[k] == '[') {
                    depth += 1u;
                } else if (body[k] == ']') {
                    depth -= 1u;
                }
                k += 1u;
            }
            if (depth == 0u) {
                continue;
            }
            break;
        }
        break;
    }
    if (k >= len) {
        return false;
    }
    if (body[k] == '=') {
        /* Exclude `==` */
        if (k + 1u < len && body[k + 1u] == '=') {
            return false;
        }
        return true;
    }
    if (k + 1u < len) {
        char c0 = body[k];
        char c1 = body[k + 1u];
        if ((c0 == '+' && c1 == '+') || (c0 == '-' && c1 == '-')) {
            return true;
        }
        if (c1 == '=' && (c0 == '+' || c0 == '-' || c0 == '*' || c0 == '/' ||
                          c0 == '%' || c0 == '&' || c0 == '|' || c0 == '^')) {
            return true;
        }
    }
    if (len - k >= 3u) {
        if ((body[k] == '<' && body[k + 1u] == '<' && body[k + 2u] == '=') ||
            (body[k] == '>' && body[k + 1u] == '>' && body[k + 2u] == '=')) {
            return true;
        }
    }
    return false;
}

MbCiResult mb_closure_scan_body(MbClosureEnv *env,
                                const MbOuterVar *outer_vars,
                                size_t outer_count) {
    const char *s;
    size_t len;
    size_t i = 0u;
    if (env == NULL) {
        return ci_err(MB_CI_ERR_INVALID_ARG, "closure env is NULL");
    }
    if (env->body_c == NULL || outer_vars == NULL || outer_count == 0u) {
        return ci_ok();
    }
    s = env->body_c;
    len = strlen(s);
    while (i < len) {
        if (s[i] == '"' || s[i] == '\'') {
            char q = s[i];
            i += 1u;
            while (i < len) {
                if (s[i] == '\\' && i + 1u < len) {
                    i += 2u;
                    continue;
                }
                if (s[i] == q) {
                    i += 1u;
                    break;
                }
                i += 1u;
            }
            continue;
        }
        if (s[i] == '/' && i + 1u < len && s[i + 1u] == '/') {
            i += 2u;
            while (i < len && s[i] != '\n') {
                i += 1u;
            }
            continue;
        }
        if (s[i] == '/' && i + 1u < len && s[i + 1u] == '*') {
            i += 2u;
            while (i + 1u < len && !(s[i] == '*' && s[i + 1u] == '/')) {
                i += 1u;
            }
            i = (i + 1u < len) ? (i + 2u) : len;
            continue;
        }
        if (ci_is_ident_start(s[i])) {
            size_t start = i;
            size_t tok_len;
            i += 1u;
            while (i < len && ci_is_ident_cont(s[i])) {
                i += 1u;
            }
            tok_len = i - start;
            if (!ci_is_member_access(s, start) && !ci_has_param(env, s + start, tok_len)) {
                size_t k;
                for (k = 0u; k < outer_count; k += 1u) {
                    const MbOuterVar *ov = &outer_vars[k];
                    if (ov->name != NULL && strlen(ov->name) == tok_len &&
                        memcmp(ov->name, s + start, tok_len) == 0) {
                        MbVarUseKind uk = ci_is_mutating_use(s, len, start, i)
                                              ? MB_USE_MUTATE
                                              : MB_USE_READ;
                        MbCiResult r = mb_closure_record_use(env, ov, uk);
                        if (r.err != MB_CI_OK) {
                            return r;
                        }
                        break;
                    }
                }
            }
            continue;
        }
        i += 1u;
    }
    return ci_ok();
}

MbCiResult mb_closure_analyze(MbClosureEnv *env) {
    size_t i;
    MbClosureTrait worst = MB_CLOS_FN;
    if (env == NULL) {
        return ci_err(MB_CI_ERR_INVALID_ARG, "closure env is NULL");
    }
    if (env->ret_c_type == NULL) {
        return ci_err(MB_CI_ERR_OOM, "out of memory duplicating closure return type");
    }
    for (i = 0u; i < env->capture_count; i += 1u) {
        MbCapture *c = &env->captures[i];
        MbClosureTrait req = MB_CLOS_FN;

        if (env->is_move) {
            if (c->is_copy) {
                c->mode = MB_CAP_COPY_VALUE;
                if (c->mut_used) {
                    req = MB_CLOS_FN_MUT;
                } else {
                    req = MB_CLOS_FN;
                }
            } else {
                c->mode = MB_CAP_BY_VALUE;
                if (c->consume_used) {
                    req = MB_CLOS_FN_ONCE;
                } else if (c->mut_used) {
                    req = MB_CLOS_FN_MUT;
                } else {
                    req = MB_CLOS_FN;
                }
            }
        } else {
            if (c->consume_used && !c->is_copy) {
                c->mode = MB_CAP_BY_VALUE;
                req = MB_CLOS_FN_ONCE;
            } else if (c->mut_used) {
                if (!c->is_mut_outer) {
                    return ci_err(MB_CI_ERR_CONFLICTING_CAPTURE,
                                  "cannot mutably borrow immutable outer variable in non-move closure");
                }
                c->mode = MB_CAP_BY_MUT_REF;
                req = MB_CLOS_FN_MUT;
            } else {
                c->mode = MB_CAP_BY_REF;
                req = MB_CLOS_FN;
            }
        }

        if ((int)req > (int)worst) {
            worst = req;
        }
    }

    env->trait_kind = worst;
    env->coercible_to_fn_ptr = (env->capture_count == 0u);
    env->analyzed = true;
    return ci_ok();
}

MbClosureTrait mb_closure_trait(const MbClosureEnv *env) {
    if (env == NULL) {
        return MB_CLOS_FN;
    }
    return env->trait_kind;
}

bool mb_closure_is_fn_ptr_coercible(const MbClosureEnv *env) {
    if (env == NULL) {
        return false;
    }
    return env->analyzed && env->coercible_to_fn_ptr;
}

const MbCapture *mb_closure_find_capture(const MbClosureEnv *env, const char *name) {
    size_t i;
    size_t len;
    if (env == NULL || name == NULL) {
        return NULL;
    }
    len = strlen(name);
    for (i = 0u; i < env->capture_count; i += 1u) {
        if (strlen(env->captures[i].name) == len &&
            memcmp(env->captures[i].name, name, len) == 0) {
            return &env->captures[i];
        }
    }
    return NULL;
}

static void ci_emit_rewritten_body(const MbClosureEnv *env, MbCiBuf *out) {
    const char *s = (env->body_c != NULL) ? env->body_c : "";
    size_t len = strlen(s);
    size_t i = 0u;

    while (i < len) {
        if (s[i] == '"' || s[i] == '\'') {
            char q = s[i];
            size_t start = i;
            i += 1u;
            while (i < len) {
                if (s[i] == '\\' && i + 1u < len) {
                    i += 2u;
                    continue;
                }
                if (s[i] == q) {
                    i += 1u;
                    break;
                }
                i += 1u;
            }
            mb_ci_buf_putn(out, s + start, i - start);
            continue;
        }
        if (s[i] == '/' && i + 1u < len && s[i + 1u] == '/') {
            size_t start = i;
            i += 2u;
            while (i < len && s[i] != '\n') {
                i += 1u;
            }
            mb_ci_buf_putn(out, s + start, i - start);
            continue;
        }
        if (s[i] == '/' && i + 1u < len && s[i + 1u] == '*') {
            size_t start = i;
            i += 2u;
            while (i + 1u < len && !(s[i] == '*' && s[i + 1u] == '/')) {
                i += 1u;
            }
            i = (i + 1u < len) ? (i + 2u) : len;
            mb_ci_buf_putn(out, s + start, i - start);
            continue;
        }
        if (ci_is_ident_start(s[i])) {
            size_t start = i;
            size_t tok_len;
            const MbCapture *cap = NULL;
            size_t k;
            i += 1u;
            while (i < len && ci_is_ident_cont(s[i])) {
                i += 1u;
            }
            tok_len = i - start;
            if (!ci_is_member_access(s, start) && !ci_has_param(env, s + start, tok_len)) {
                for (k = 0u; k < env->capture_count; k += 1u) {
                    if (strlen(env->captures[k].name) == tok_len &&
                        memcmp(env->captures[k].name, s + start, tok_len) == 0) {
                        cap = &env->captures[k];
                        break;
                    }
                }
            }
            if (cap != NULL) {
                if (cap->mode == MB_CAP_BY_REF || cap->mode == MB_CAP_BY_MUT_REF) {
                    mb_ci_buf_puts(out, "(*__env->");
                    mb_ci_buf_puts(out, cap->name);
                    mb_ci_buf_putc(out, ')');
                } else {
                    mb_ci_buf_puts(out, "(__env->");
                    mb_ci_buf_puts(out, cap->name);
                    mb_ci_buf_putc(out, ')');
                }
            } else {
                mb_ci_buf_putn(out, s + start, tok_len);
            }
            continue;
        }
        mb_ci_buf_putc(out, s[i]);
        i += 1u;
    }
}

MbCiResult mb_closure_emit_env_typedef(const MbClosureEnv *env, MbCiBuf *out) {
    size_t i;
    if (env == NULL || out == NULL) {
        return ci_err(MB_CI_ERR_INVALID_ARG, "env or out buffer is NULL");
    }
    if (!env->analyzed) {
        return ci_err(MB_CI_ERR_NOT_ANALYZED, "call mb_closure_analyze before emitting");
    }
    mb_ci_buf_puts(out, "typedef struct MbEnv_");
    mb_ci_buf_put_u32(out, env->id);
    mb_ci_buf_puts(out, " {\n");
    if (env->capture_count == 0u) {
        /* Strict ISO C99 forbids empty structs under -Wpedantic */
        mb_ci_buf_puts(out, "    uint8_t __empty;\n");
    } else {
        for (i = 0u; i < env->capture_count; i += 1u) {
            const MbCapture *c = &env->captures[i];
            mb_ci_buf_puts(out, "    ");
            switch (c->mode) {
            case MB_CAP_BY_REF:
                if (strchr(c->c_type, '*') != NULL) {
                    mb_ci_buf_puts(out, c->c_type);
                    mb_ci_buf_puts(out, " const *");
                } else {
                    mb_ci_buf_puts(out, "const ");
                    mb_ci_buf_puts(out, c->c_type);
                    mb_ci_buf_puts(out, " *");
                }
                break;
            case MB_CAP_BY_MUT_REF:
                mb_ci_buf_puts(out, c->c_type);
                mb_ci_buf_puts(out, " *");
                break;
            case MB_CAP_BY_VALUE:
            case MB_CAP_COPY_VALUE:
                mb_ci_buf_puts(out, c->c_type);
                mb_ci_buf_putc(out, ' ');
                break;
            }
            mb_ci_buf_puts(out, c->name);
            mb_ci_buf_puts(out, ";\n");
        }
    }
    mb_ci_buf_puts(out, "} MbEnv_");
    mb_ci_buf_put_u32(out, env->id);
    mb_ci_buf_puts(out, ";\n");
    return out->oom ? ci_err(MB_CI_ERR_OOM, "buffer OOM") : ci_ok();
}

MbCiResult mb_closure_emit_env_init(const MbClosureEnv *env, MbCiBuf *out) {
    size_t i;
    if (env == NULL || out == NULL) {
        return ci_err(MB_CI_ERR_INVALID_ARG, "env or out buffer is NULL");
    }
    if (!env->analyzed) {
        return ci_err(MB_CI_ERR_NOT_ANALYZED, "call mb_closure_analyze before emitting");
    }
    mb_ci_buf_puts(out, "{ ");
    if (env->capture_count == 0u) {
        mb_ci_buf_puts(out, "0u");
    } else {
        for (i = 0u; i < env->capture_count; i += 1u) {
            const MbCapture *c = &env->captures[i];
            if (i > 0u) {
                mb_ci_buf_puts(out, ", ");
            }
            if (c->mode == MB_CAP_BY_REF || c->mode == MB_CAP_BY_MUT_REF) {
                mb_ci_buf_putc(out, '&');
                mb_ci_buf_puts(out, c->init_expr);
            } else {
                mb_ci_buf_puts(out, c->init_expr);
            }
        }
    }
    mb_ci_buf_puts(out, " }");
    return out->oom ? ci_err(MB_CI_ERR_OOM, "buffer OOM") : ci_ok();
}

MbCiResult mb_closure_emit_fn(const MbClosureEnv *env, MbCiBuf *out) {
    size_t i;
    bool ret_void;
    if (env == NULL || out == NULL) {
        return ci_err(MB_CI_ERR_INVALID_ARG, "env or out buffer is NULL");
    }
    if (!env->analyzed) {
        return ci_err(MB_CI_ERR_NOT_ANALYZED, "call mb_closure_analyze before emitting");
    }
    ret_void = ci_is_void_type(env->ret_c_type);
    if (!ret_void && (env->body_c == NULL || env->body_c[0] == '\0')) {
        return ci_err(MB_CI_ERR_INVALID_ARG, "non-void closure requires a body");
    }
    mb_ci_buf_puts(out, "static ");
    mb_ci_buf_puts(out, env->ret_c_type);
    mb_ci_buf_puts(out, " mb_clos_");
    mb_ci_buf_put_u32(out, env->id);
    mb_ci_buf_putc(out, '(');
    if (env->trait_kind == MB_CLOS_FN) {
        mb_ci_buf_puts(out, "const MbEnv_");
    } else {
        mb_ci_buf_puts(out, "MbEnv_");
    }
    mb_ci_buf_put_u32(out, env->id);
    mb_ci_buf_puts(out, " *__env");
    for (i = 0u; i < env->param_count; i += 1u) {
        mb_ci_buf_puts(out, ", ");
        mb_ci_buf_puts(out, env->params[i].c_type);
        mb_ci_buf_putc(out, ' ');
        mb_ci_buf_puts(out, env->params[i].name);
    }
    mb_ci_buf_puts(out, ") {\n");
    if (env->capture_count == 0u) {
        mb_ci_buf_puts(out, "    (void)__env;\n");
    }
    if (env->body_c != NULL && env->body_c[0] != '\0') {
        if (env->body_is_expr) {
            mb_ci_buf_puts(out, "    ");
            if (!ret_void) {
                mb_ci_buf_puts(out, "return ");
            }
            ci_emit_rewritten_body(env, out);
            mb_ci_buf_puts(out, ";\n");
        } else {
            mb_ci_buf_puts(out, "    ");
            ci_emit_rewritten_body(env, out);
            mb_ci_buf_putc(out, '\n');
        }
    }
    mb_ci_buf_puts(out, "}\n");
    return out->oom ? ci_err(MB_CI_ERR_OOM, "buffer OOM") : ci_ok();
}

MbCiResult mb_closure_emit_fnptr_wrapper(const MbClosureEnv *env, MbCiBuf *out) {
    size_t i;
    bool ret_void;
    if (env == NULL || out == NULL) {
        return ci_err(MB_CI_ERR_INVALID_ARG, "env or out buffer is NULL");
    }
    if (!env->analyzed) {
        return ci_err(MB_CI_ERR_NOT_ANALYZED, "call mb_closure_analyze before emitting");
    }
    if (!env->coercible_to_fn_ptr) {
        return ci_err(MB_CI_ERR_TYPE_MISMATCH,
                      "capturing closure cannot coerce to bare function pointer");
    }
    ret_void = ci_is_void_type(env->ret_c_type);
    mb_ci_buf_puts(out, "static ");
    mb_ci_buf_puts(out, env->ret_c_type);
    mb_ci_buf_puts(out, " mb_clos_fnptr_");
    mb_ci_buf_put_u32(out, env->id);
    mb_ci_buf_putc(out, '(');
    if (env->param_count == 0u) {
        mb_ci_buf_puts(out, "void");
    } else {
        for (i = 0u; i < env->param_count; i += 1u) {
            if (i > 0u) {
                mb_ci_buf_puts(out, ", ");
            }
            mb_ci_buf_puts(out, env->params[i].c_type);
            mb_ci_buf_putc(out, ' ');
            mb_ci_buf_puts(out, env->params[i].name);
        }
    }
    mb_ci_buf_puts(out, ") {\n    ");
    if (!ret_void) {
        mb_ci_buf_puts(out, "return ");
    }
    mb_ci_buf_puts(out, "mb_clos_");
    mb_ci_buf_put_u32(out, env->id);
    mb_ci_buf_puts(out, "(NULL");
    for (i = 0u; i < env->param_count; i += 1u) {
        mb_ci_buf_puts(out, ", ");
        mb_ci_buf_puts(out, env->params[i].name);
    }
    mb_ci_buf_puts(out, ");\n}\n");
    return out->oom ? ci_err(MB_CI_ERR_OOM, "buffer OOM") : ci_ok();
}

MbCiResult mb_closure_emit_trampoline(const MbClosureEnv *env, MbCiBuf *out) {
    size_t i;
    bool ret_void;
    const char *env_cast_prefix;
    if (env == NULL || out == NULL) {
        return ci_err(MB_CI_ERR_INVALID_ARG, "env or out buffer is NULL");
    }
    if (!env->analyzed) {
        return ci_err(MB_CI_ERR_NOT_ANALYZED, "call mb_closure_analyze before emitting");
    }
    if (env->tramp_kind == MB_TRAMP_NONE) {
        return ci_ok();
    }
    ret_void = ci_is_void_type(env->ret_c_type);
    env_cast_prefix = (env->trait_kind == MB_CLOS_FN) ? "(const MbEnv_" : "(MbEnv_";

    if (env->tramp_kind == MB_TRAMP_GENERIC) {
        mb_ci_buf_puts(out, "static ");
        mb_ci_buf_puts(out, env->ret_c_type);
        mb_ci_buf_puts(out, " mb_clos_tramp_");
        mb_ci_buf_put_u32(out, env->id);
        mb_ci_buf_puts(out, "(void *__ctx");
        for (i = 0u; i < env->param_count; i += 1u) {
            mb_ci_buf_puts(out, ", ");
            mb_ci_buf_puts(out, env->params[i].c_type);
            mb_ci_buf_putc(out, ' ');
            mb_ci_buf_puts(out, env->params[i].name);
        }
        mb_ci_buf_puts(out, ") {\n    ");
        if (!ret_void) {
            mb_ci_buf_puts(out, "return ");
        }
        mb_ci_buf_puts(out, "mb_clos_");
        mb_ci_buf_put_u32(out, env->id);
        mb_ci_buf_putc(out, '(');
        mb_ci_buf_puts(out, env_cast_prefix);
        mb_ci_buf_put_u32(out, env->id);
        mb_ci_buf_puts(out, " *)__ctx");
        for (i = 0u; i < env->param_count; i += 1u) {
            mb_ci_buf_puts(out, ", ");
            mb_ci_buf_puts(out, env->params[i].name);
        }
        mb_ci_buf_puts(out, ");\n}\n");
    } else if (env->tramp_kind == MB_TRAMP_SLICE_CMP) {
        if (env->param_count != 2u) {
            return ci_err(MB_CI_ERR_TYPE_MISMATCH,
                          "MB_TRAMP_SLICE_CMP requires a 2-parameter comparator closure");
        }
        mb_ci_buf_puts(out, "static int mb_clos_tramp_");
        mb_ci_buf_put_u32(out, env->id);
        mb_ci_buf_puts(out, "(const void *__a, const void *__b, void *__ctx) {\n    return (int)mb_clos_");
        mb_ci_buf_put_u32(out, env->id);
        mb_ci_buf_putc(out, '(');
        mb_ci_buf_puts(out, env_cast_prefix);
        mb_ci_buf_put_u32(out, env->id);
        mb_ci_buf_puts(out, " *)__ctx, ");
        if (!env->cmp_params_are_ptrs) {
            mb_ci_buf_putc(out, '*');
        }
        mb_ci_buf_puts(out, "(const ");
        mb_ci_buf_puts(out, env->cmp_elem_c_type);
        mb_ci_buf_puts(out, " *)__a, ");
        if (!env->cmp_params_are_ptrs) {
            mb_ci_buf_putc(out, '*');
        }
        mb_ci_buf_puts(out, "(const ");
        mb_ci_buf_puts(out, env->cmp_elem_c_type);
        mb_ci_buf_puts(out, " *)__b);\n}\n");
    } else if (env->tramp_kind == MB_TRAMP_BSEARCH_BY) {
        if (env->param_count != 1u) {
            return ci_err(MB_CI_ERR_TYPE_MISMATCH,
                          "MB_TRAMP_BSEARCH_BY requires a 1-parameter probe closure");
        }
        mb_ci_buf_puts(out, "static int mb_clos_tramp_");
        mb_ci_buf_put_u32(out, env->id);
        mb_ci_buf_puts(out, "(const void *__elem, const void *__key_unused, void *__ctx) {\n");
        mb_ci_buf_puts(out, "    (void)__key_unused;\n");
        mb_ci_buf_puts(out, "    return (int)mb_clos_");
        mb_ci_buf_put_u32(out, env->id);
        mb_ci_buf_putc(out, '(');
        mb_ci_buf_puts(out, env_cast_prefix);
        mb_ci_buf_put_u32(out, env->id);
        mb_ci_buf_puts(out, " *)__ctx, ");
        if (!env->cmp_params_are_ptrs) {
            mb_ci_buf_putc(out, '*');
        }
        mb_ci_buf_puts(out, "(const ");
        mb_ci_buf_puts(out, env->cmp_elem_c_type);
        mb_ci_buf_puts(out, " *)__elem);\n}\n");
    }
    return out->oom ? ci_err(MB_CI_ERR_OOM, "buffer OOM") : ci_ok();
}

MbCiResult mb_closure_emit_all(const MbClosureEnv *env, MbCiBuf *out) {
    MbCiResult r;
    r = mb_closure_emit_env_typedef(env, out);
    if (r.err != MB_CI_OK) {
        return r;
    }
    r = mb_closure_emit_fn(env, out);
    if (r.err != MB_CI_OK) {
        return r;
    }
    if (env->coercible_to_fn_ptr) {
        r = mb_closure_emit_fnptr_wrapper(env, out);
        if (r.err != MB_CI_OK) {
            return r;
        }
    }
    if (env->tramp_kind != MB_TRAMP_NONE) {
        r = mb_closure_emit_trampoline(env, out);
        if (r.err != MB_CI_OK) {
            return r;
        }
    }
    return ci_ok();
}

MbCiResult mb_closure_emit_call(const MbClosureEnv *env,
                                const char *env_var_expr,
                                const char *const *arg_exprs,
                                size_t arg_count,
                                MbCiBuf *out) {
    size_t i;
    if (env == NULL || out == NULL) {
        return ci_err(MB_CI_ERR_INVALID_ARG, "env or out is NULL");
    }
    if (!env->analyzed) {
        return ci_err(MB_CI_ERR_NOT_ANALYZED, "call mb_closure_analyze before emitting call");
    }
    if (arg_count != env->param_count) {
        return ci_err(MB_CI_ERR_TYPE_MISMATCH, "closure call argument count mismatch");
    }
    for (i = 0u; i < arg_count; i += 1u) {
        if (arg_exprs == NULL || arg_exprs[i] == NULL || arg_exprs[i][0] == '\0') {
            return ci_err(MB_CI_ERR_INVALID_ARG, "missing closure call argument");
        }
    }
    if (env_var_expr == NULL || env_var_expr[0] == '\0') {
        if (!env->coercible_to_fn_ptr) {
            return ci_err(MB_CI_ERR_INVALID_ARG, "capturing closure requires an environment");
        }
        mb_ci_buf_puts(out, "mb_clos_fnptr_");
        mb_ci_buf_put_u32(out, env->id);
        mb_ci_buf_putc(out, '(');
        for (i = 0u; i < arg_count; i += 1u) {
            if (i > 0u) {
                mb_ci_buf_puts(out, ", ");
            }
            mb_ci_buf_puts(out, arg_exprs[i]);
        }
        mb_ci_buf_putc(out, ')');
    } else {
        mb_ci_buf_puts(out, "mb_clos_");
        mb_ci_buf_put_u32(out, env->id);
        mb_ci_buf_putc(out, '(');
        mb_ci_buf_putc(out, '&');
        mb_ci_buf_puts(out, env_var_expr);
        for (i = 0u; i < arg_count; i += 1u) {
            mb_ci_buf_puts(out, ", ");
            mb_ci_buf_puts(out, arg_exprs[i]);
        }
        mb_ci_buf_putc(out, ')');
    }
    return out->oom ? ci_err(MB_CI_ERR_OOM, "buffer OOM") : ci_ok();
}

/* =========================================================================
 * PART 2: Defunctionalized Iterator-Chain Fusion to Flat Strict-C99 Loops
 * ========================================================================= */

const char *mb_iter_source_kind_name(MbIterSourceKind kind) {
    switch (kind) {
    case MB_ITER_SRC_NONE: return "none";
    case MB_ITER_SRC_SLICE: return "SliceIter";
    case MB_ITER_SRC_SLICE_MUT: return "SliceIterMut";
    case MB_ITER_SRC_RANGE: return "Range";
    case MB_ITER_SRC_CHUNKS_EXACT: return "ChunksExact";
    case MB_ITER_SRC_CHUNKS_EXACT_MUT: return "ChunksExactMut";
    case MB_ITER_SRC_WINDOWS: return "Windows";
    case MB_ITER_SRC_STR_BYTES: return "StrBytes";
    case MB_ITER_SRC_STR_CHARS: return "StrChars";
    case MB_ITER_SRC_REPEAT: return "Repeat";
    case MB_ITER_SRC_ONCE: return "Once";
    case MB_ITER_SRC_CUSTOM: return "Custom";
    }
    return "unknown";
}

const char *mb_iter_adapter_kind_name(MbIterAdapterKind kind) {
    switch (kind) {
    case MB_ITER_ADAPT_MAP: return "Map";
    case MB_ITER_ADAPT_FILTER: return "Filter";
    case MB_ITER_ADAPT_FILTER_MAP: return "FilterMap";
    case MB_ITER_ADAPT_ENUMERATE: return "Enumerate";
    case MB_ITER_ADAPT_TAKE: return "Take";
    case MB_ITER_ADAPT_TAKE_WHILE: return "TakeWhile";
    case MB_ITER_ADAPT_SKIP: return "Skip";
    case MB_ITER_ADAPT_SKIP_WHILE: return "SkipWhile";
    case MB_ITER_ADAPT_ZIP: return "Zip";
    case MB_ITER_ADAPT_REV: return "Rev";
    case MB_ITER_ADAPT_COPIED: return "Copied";
    case MB_ITER_ADAPT_CLONED: return "Cloned";
    case MB_ITER_ADAPT_STEP_BY: return "StepBy";
    case MB_ITER_ADAPT_CHAIN: return "Chain";
    }
    return "unknown";
}

const char *mb_iter_term_kind_name(MbIterTermKind kind) {
    switch (kind) {
    case MB_ITER_TERM_NONE: return "none";
    case MB_ITER_TERM_FOR_EACH: return "ForEach";
    case MB_ITER_TERM_FOLD: return "Fold";
    case MB_ITER_TERM_TRY_FOLD: return "TryFold";
    case MB_ITER_TERM_FIND: return "Find";
    case MB_ITER_TERM_POSITION: return "Position";
    case MB_ITER_TERM_ANY: return "Any";
    case MB_ITER_TERM_ALL: return "All";
    case MB_ITER_TERM_COUNT: return "Count";
    case MB_ITER_TERM_SUM: return "Sum";
    case MB_ITER_TERM_MIN: return "Min";
    case MB_ITER_TERM_MAX: return "Max";
    case MB_ITER_TERM_NTH: return "Nth";
    case MB_ITER_TERM_COLLECT_TO_VEC: return "CollectToVec";
    case MB_ITER_TERM_COLLECT_TO_ARRAY: return "CollectToArray";
    }
    return "unknown";
}

static void ci_free_source(MbIterSource *src) {
    free(src->ptr_expr);
    free(src->len_expr);
    free(src->start_expr);
    free(src->end_expr);
    free(src->val_expr);
    free(src->size_expr);
    free(src->elem_c_type);
    free(src->yield_c_type);
    free(src->state_c_type);
    free(src->next_fn_name);
    free(src->option_c_type);
    free(src->option_tag);
    free(src->option_payload);
    memset(src, 0, sizeof(*src));
}

static void ci_free_adapter(MbIterAdapter *a) {
    free(a->expr_tmpl);
    free(a->val_tmpl);
    free(a->opt_c_type);
    free(a->some_field);
    free(a->val_field);
    free(a->count_expr);
    free(a->out_c_type);
    free(a->auto_lhs_type);
    free(a->auto_rhs_type);
    memset(a, 0, sizeof(*a));
}

static void ci_free_terminal(MbIterTerminal *t) {
    free(t->out_var);
    free(t->len_var);
    free(t->arr_cap_expr);
    free(t->acc_c_type);
    free(t->err_c_type);
    free(t->res_c_type);
    free(t->init_expr);
    free(t->body_tmpl);
    free(t->n_expr);
    free(t->ok_check_field);
    free(t->ok_val_field);
    free(t->err_val_field);
    free(t->push_fn);
    free(t->data_field);
    free(t->len_field);
    free(t->cap_field);
    memset(t, 0, sizeof(*t));
}

void mb_iter_init(MbIterPipeline *pipe, uint32_t id) {
    if (pipe == NULL) {
        return;
    }
    memset(pipe, 0, sizeof(*pipe));
    pipe->id = id;
}

void mb_iter_free(MbIterPipeline *pipe) {
    size_t i;
    if (pipe == NULL) {
        return;
    }
    ci_free_source(&pipe->source);
    for (i = 0u; i < pipe->adapter_count; i += 1u) {
        ci_free_adapter(&pipe->adapters[i]);
    }
    free(pipe->adapters);
    ci_free_terminal(&pipe->terminal);
    memset(pipe, 0, sizeof(*pipe));
}

static MbIterAdapter *ci_push_adapter(MbIterPipeline *pipe, MbIterAdapterKind kind) {
    size_t new_cap;
    MbIterAdapter *arr;
    MbIterAdapter *a;
    if (pipe->adapter_count == pipe->adapter_cap) {
        if (pipe->adapter_cap > SIZE_MAX / sizeof(*arr) / 2u) {
            return NULL;
        }
        new_cap = (pipe->adapter_cap == 0u) ? 8u : (pipe->adapter_cap * 2u);
        arr = (MbIterAdapter *)realloc(pipe->adapters, new_cap * sizeof(MbIterAdapter));
        if (arr == NULL) {
            return NULL;
        }
        pipe->adapters = arr;
        pipe->adapter_cap = new_cap;
    }
    a = &pipe->adapters[pipe->adapter_count];
    memset(a, 0, sizeof(*a));
    a->kind = kind;
    pipe->adapter_count += 1u;
    pipe->validated = false;
    return a;
}

static void ci_pop_adapter(MbIterPipeline *pipe) {
    if (pipe->adapter_count > 0u) {
        pipe->adapter_count -= 1u;
        ci_free_adapter(&pipe->adapters[pipe->adapter_count]);
    }
}

/* Format auto-synthesized type name such as "MbIterEnum_3_1" */
static char *ci_make_auto_name(const char *prefix, uint32_t pipe_id, size_t stage_idx, bool has_stage) {
    MbCiBuf b;
    char *res;
    mb_ci_buf_init(&b);
    mb_ci_buf_puts(&b, prefix);
    mb_ci_buf_put_u32(&b, pipe_id);
    if (has_stage) {
        mb_ci_buf_putc(&b, '_');
        mb_ci_buf_put_u64(&b, (uint64_t)stage_idx);
    }
    res = b.oom ? NULL : ci_strdup(mb_ci_buf_cstr(&b));
    mb_ci_buf_free(&b);
    return res;
}

const char *mb_iter_current_item_type(const MbIterPipeline *pipe) {
    const char *cur;
    size_t i;
    if (pipe == NULL || pipe->source.kind == MB_ITER_SRC_NONE) {
        return NULL;
    }
    cur = pipe->source.yield_c_type;
    for (i = 0u; i < pipe->adapter_count; i += 1u) {
        const MbIterAdapter *a = &pipe->adapters[i];
        if (a->out_c_type != NULL && a->out_c_type[0] != '\0') {
            cur = a->out_c_type;
        }
    }
    return cur;
}

/* -------- Source builders -------- */

MbCiResult mb_iter_set_slice(MbIterPipeline *pipe,
                             const char *ptr_expr,
                             const char *len_expr,
                             const char *elem_c_type,
                             bool yield_ptr) {
    MbIterSource s;
    if (pipe == NULL || ptr_expr == NULL || len_expr == NULL ||
        elem_c_type == NULL || elem_c_type[0] == '\0') {
        return ci_err(MB_CI_ERR_INVALID_ARG, "SliceIter requires ptr, len, and elem C type");
    }
    memset(&s, 0, sizeof(s));
    s.kind = MB_ITER_SRC_SLICE;
    s.ptr_expr = ci_strdup(ptr_expr);
    s.len_expr = ci_strdup(len_expr);
    s.elem_c_type = ci_strdup(elem_c_type);
    s.yield_ptr = yield_ptr;
    s.yield_c_type = yield_ptr ? ci_str_concat3("const ", elem_c_type, " *") : ci_strdup(elem_c_type);
    if (s.ptr_expr == NULL || s.len_expr == NULL || s.elem_c_type == NULL || s.yield_c_type == NULL) {
        ci_free_source(&s);
        return ci_err(MB_CI_ERR_OOM, "OOM setting SliceIter source");
    }
    ci_free_source(&pipe->source);
    pipe->source = s;
    pipe->validated = false;
    return ci_ok();
}

MbCiResult mb_iter_set_slice_mut(MbIterPipeline *pipe,
                                 const char *ptr_expr,
                                 const char *len_expr,
                                 const char *elem_c_type) {
    MbIterSource s;
    if (pipe == NULL || ptr_expr == NULL || len_expr == NULL ||
        elem_c_type == NULL || elem_c_type[0] == '\0') {
        return ci_err(MB_CI_ERR_INVALID_ARG, "SliceIterMut requires ptr, len, and elem C type");
    }
    memset(&s, 0, sizeof(s));
    s.kind = MB_ITER_SRC_SLICE_MUT;
    s.ptr_expr = ci_strdup(ptr_expr);
    s.len_expr = ci_strdup(len_expr);
    s.elem_c_type = ci_strdup(elem_c_type);
    s.yield_ptr = true;
    s.yield_c_type = ci_str_concat2(elem_c_type, " *");
    if (s.ptr_expr == NULL || s.len_expr == NULL || s.elem_c_type == NULL || s.yield_c_type == NULL) {
        ci_free_source(&s);
        return ci_err(MB_CI_ERR_OOM, "OOM setting SliceIterMut source");
    }
    ci_free_source(&pipe->source);
    pipe->source = s;
    pipe->validated = false;
    return ci_ok();
}

MbCiResult mb_iter_set_range(MbIterPipeline *pipe,
                             const char *start_expr,
                             const char *end_expr,
                             const char *elem_c_type,
                             bool inclusive) {
    MbIterSource s;
    if (pipe == NULL || start_expr == NULL || end_expr == NULL ||
        elem_c_type == NULL || elem_c_type[0] == '\0') {
        return ci_err(MB_CI_ERR_INVALID_ARG, "Range requires start, end, and elem C type");
    }
    memset(&s, 0, sizeof(s));
    s.kind = MB_ITER_SRC_RANGE;
    s.start_expr = ci_strdup(start_expr);
    s.end_expr = ci_strdup(end_expr);
    s.elem_c_type = ci_strdup(elem_c_type);
    s.yield_c_type = ci_strdup(elem_c_type);
    s.inclusive = inclusive;
    if (s.start_expr == NULL || s.end_expr == NULL || s.elem_c_type == NULL || s.yield_c_type == NULL) {
        ci_free_source(&s);
        return ci_err(MB_CI_ERR_OOM, "OOM setting Range source");
    }
    ci_free_source(&pipe->source);
    pipe->source = s;
    pipe->validated = false;
    return ci_ok();
}

MbCiResult mb_iter_set_chunks_exact(MbIterPipeline *pipe,
                                    const char *ptr_expr,
                                    const char *len_expr,
                                    const char *chunk_size_expr,
                                    bool has_static_size,
                                    uint64_t static_chunk_size,
                                    const char *elem_c_type,
                                    bool is_mut) {
    MbIterSource s;
    if (pipe == NULL || ptr_expr == NULL || len_expr == NULL ||
        chunk_size_expr == NULL || elem_c_type == NULL || elem_c_type[0] == '\0') {
        return ci_err(MB_CI_ERR_INVALID_ARG, "ChunksExact requires ptr, len, chunk_size, and elem type");
    }
    if (has_static_size && static_chunk_size == UINT64_C(0)) {
        return ci_err(MB_CI_ERR_INVALID_STEP_OR_CHUNK, "chunks_exact chunk size must be > 0");
    }
    memset(&s, 0, sizeof(s));
    s.kind = is_mut ? MB_ITER_SRC_CHUNKS_EXACT_MUT : MB_ITER_SRC_CHUNKS_EXACT;
    s.ptr_expr = ci_strdup(ptr_expr);
    s.len_expr = ci_strdup(len_expr);
    s.size_expr = ci_strdup(chunk_size_expr);
    s.has_static_size = has_static_size;
    s.static_size = static_chunk_size;
    s.elem_c_type = ci_strdup(elem_c_type);
    s.yield_ptr = true;
    s.yield_c_type = is_mut ? ci_str_concat2(elem_c_type, " *")
                            : ci_str_concat3("const ", elem_c_type, " *");
    if (s.ptr_expr == NULL || s.len_expr == NULL || s.size_expr == NULL ||
        s.elem_c_type == NULL || s.yield_c_type == NULL) {
        ci_free_source(&s);
        return ci_err(MB_CI_ERR_OOM, "OOM setting ChunksExact source");
    }
    ci_free_source(&pipe->source);
    pipe->source = s;
    pipe->validated = false;
    return ci_ok();
}

MbCiResult mb_iter_set_windows(MbIterPipeline *pipe,
                               const char *ptr_expr,
                               const char *len_expr,
                               const char *win_size_expr,
                               bool has_static_size,
                               uint64_t static_win_size,
                               const char *elem_c_type) {
    MbIterSource s;
    if (pipe == NULL || ptr_expr == NULL || len_expr == NULL ||
        win_size_expr == NULL || elem_c_type == NULL || elem_c_type[0] == '\0') {
        return ci_err(MB_CI_ERR_INVALID_ARG, "Windows requires ptr, len, win_size, and elem type");
    }
    if (has_static_size && static_win_size == UINT64_C(0)) {
        return ci_err(MB_CI_ERR_INVALID_STEP_OR_CHUNK, "windows size must be > 0");
    }
    memset(&s, 0, sizeof(s));
    s.kind = MB_ITER_SRC_WINDOWS;
    s.ptr_expr = ci_strdup(ptr_expr);
    s.len_expr = ci_strdup(len_expr);
    s.size_expr = ci_strdup(win_size_expr);
    s.has_static_size = has_static_size;
    s.static_size = static_win_size;
    s.elem_c_type = ci_strdup(elem_c_type);
    s.yield_ptr = true;
    s.yield_c_type = ci_str_concat3("const ", elem_c_type, " *");
    if (s.ptr_expr == NULL || s.len_expr == NULL || s.size_expr == NULL ||
        s.elem_c_type == NULL || s.yield_c_type == NULL) {
        ci_free_source(&s);
        return ci_err(MB_CI_ERR_OOM, "OOM setting Windows source");
    }
    ci_free_source(&pipe->source);
    pipe->source = s;
    pipe->validated = false;
    return ci_ok();
}

MbCiResult mb_iter_set_str_bytes(MbIterPipeline *pipe,
                                 const char *ptr_expr,
                                 const char *len_expr) {
    MbIterSource s;
    if (pipe == NULL || ptr_expr == NULL || len_expr == NULL) {
        return ci_err(MB_CI_ERR_INVALID_ARG, "StrBytes requires ptr and len");
    }
    memset(&s, 0, sizeof(s));
    s.kind = MB_ITER_SRC_STR_BYTES;
    s.ptr_expr = ci_strdup(ptr_expr);
    s.len_expr = ci_strdup(len_expr);
    s.elem_c_type = ci_strdup("uint8_t");
    s.yield_c_type = ci_strdup("uint8_t");
    if (s.ptr_expr == NULL || s.len_expr == NULL || s.elem_c_type == NULL || s.yield_c_type == NULL) {
        ci_free_source(&s);
        return ci_err(MB_CI_ERR_OOM, "OOM setting StrBytes source");
    }
    ci_free_source(&pipe->source);
    pipe->source = s;
    pipe->validated = false;
    return ci_ok();
}

MbCiResult mb_iter_set_str_chars(MbIterPipeline *pipe,
                                 const char *ptr_expr,
                                 const char *len_expr) {
    MbIterSource s;
    if (pipe == NULL || ptr_expr == NULL || len_expr == NULL) {
        return ci_err(MB_CI_ERR_INVALID_ARG, "StrChars requires ptr and len");
    }
    memset(&s, 0, sizeof(s));
    s.kind = MB_ITER_SRC_STR_CHARS;
    s.ptr_expr = ci_strdup(ptr_expr);
    s.len_expr = ci_strdup(len_expr);
    s.elem_c_type = ci_strdup("uint32_t");
    s.yield_c_type = ci_strdup("uint32_t");
    if (s.ptr_expr == NULL || s.len_expr == NULL || s.elem_c_type == NULL || s.yield_c_type == NULL) {
        ci_free_source(&s);
        return ci_err(MB_CI_ERR_OOM, "OOM setting StrChars source");
    }
    ci_free_source(&pipe->source);
    pipe->source = s;
    pipe->validated = false;
    return ci_ok();
}

MbCiResult mb_iter_set_repeat(MbIterPipeline *pipe,
                              const char *val_expr,
                              const char *elem_c_type) {
    MbIterSource s;
    if (pipe == NULL || val_expr == NULL || elem_c_type == NULL || elem_c_type[0] == '\0') {
        return ci_err(MB_CI_ERR_INVALID_ARG, "Repeat requires val_expr and elem C type");
    }
    memset(&s, 0, sizeof(s));
    s.kind = MB_ITER_SRC_REPEAT;
    s.val_expr = ci_strdup(val_expr);
    s.elem_c_type = ci_strdup(elem_c_type);
    s.yield_c_type = ci_strdup(elem_c_type);
    if (s.val_expr == NULL || s.elem_c_type == NULL || s.yield_c_type == NULL) {
        ci_free_source(&s);
        return ci_err(MB_CI_ERR_OOM, "OOM setting Repeat source");
    }
    ci_free_source(&pipe->source);
    pipe->source = s;
    pipe->validated = false;
    return ci_ok();
}

MbCiResult mb_iter_set_once(MbIterPipeline *pipe,
                            const char *val_expr,
                            const char *elem_c_type) {
    MbIterSource s;
    if (pipe == NULL || val_expr == NULL || elem_c_type == NULL || elem_c_type[0] == '\0') {
        return ci_err(MB_CI_ERR_INVALID_ARG, "Once requires val_expr and elem C type");
    }
    memset(&s, 0, sizeof(s));
    s.kind = MB_ITER_SRC_ONCE;
    s.val_expr = ci_strdup(val_expr);
    s.elem_c_type = ci_strdup(elem_c_type);
    s.yield_c_type = ci_strdup(elem_c_type);
    if (s.val_expr == NULL || s.elem_c_type == NULL || s.yield_c_type == NULL) {
        ci_free_source(&s);
        return ci_err(MB_CI_ERR_OOM, "OOM setting Once source");
    }
    ci_free_source(&pipe->source);
    pipe->source = s;
    pipe->validated = false;
    return ci_ok();
}

MbCiResult mb_iter_set_custom(MbIterPipeline *pipe,
                              const char *state_c_type, const char *state_expr,
                              const char *next_fn_name, const char *option_c_type,
                              const char *option_tag, const char *option_payload,
                              const char *yield_c_type) {
    MbIterSource source = {0};
    if (pipe == NULL || state_c_type == NULL || state_expr == NULL ||
        next_fn_name == NULL || option_c_type == NULL || option_tag == NULL ||
        option_payload == NULL || yield_c_type == NULL) {
        return ci_err(MB_CI_ERR_INVALID_ARG, "Custom source requires state, next and option layout");
    }
    source.kind = MB_ITER_SRC_CUSTOM;
    source.state_c_type = ci_strdup(state_c_type);
    source.val_expr = ci_strdup(state_expr);
    source.next_fn_name = ci_strdup(next_fn_name);
    source.option_c_type = ci_strdup(option_c_type);
    source.option_tag = ci_strdup(option_tag);
    source.option_payload = ci_strdup(option_payload);
    source.yield_c_type = ci_strdup(yield_c_type);
    if (source.state_c_type == NULL || source.val_expr == NULL || source.next_fn_name == NULL ||
        source.option_c_type == NULL || source.option_tag == NULL ||
        source.option_payload == NULL || source.yield_c_type == NULL) {
        ci_free_source(&source);
        return ci_err(MB_CI_ERR_OOM, "OOM setting Custom source");
    }
    ci_free_source(&pipe->source);
    pipe->source = source;
    pipe->validated = false;
    return ci_ok();
}

 /* -------- Adapter builders -------- */


MbCiResult mb_iter_add_map(MbIterPipeline *pipe,
                           const char *expr_tmpl,
                           const char *out_c_type) {
    MbIterAdapter *a;
    if (pipe == NULL || expr_tmpl == NULL || out_c_type == NULL || out_c_type[0] == '\0') {
        return ci_err(MB_CI_ERR_INVALID_ARG, "Map requires expr_tmpl and out_c_type");
    }
    a = ci_push_adapter(pipe, MB_ITER_ADAPT_MAP);
    if (a == NULL) {
        return ci_err(MB_CI_ERR_OOM, "OOM adding Map adapter");
    }
    a->expr_tmpl = ci_strdup(expr_tmpl);
    a->out_c_type = ci_strdup(out_c_type);
    if (a->expr_tmpl == NULL || a->out_c_type == NULL) {
        ci_pop_adapter(pipe);
        return ci_err(MB_CI_ERR_OOM, "OOM duplicating Map fields");
    }
    return ci_ok();
}

MbCiResult mb_iter_add_map_closure(MbIterPipeline *pipe,
                                   const MbClosureEnv *clos,
                                   const char *env_var_expr,
                                   const char *out_c_type) {
    MbCiBuf call_buf;
    const char *arg_item = "{item}";
    MbCiResult r;
    if (pipe == NULL || clos == NULL) {
        return ci_err(MB_CI_ERR_INVALID_ARG, "Map closure requires non-NULL pipe and closure");
    }
    mb_ci_buf_init(&call_buf);
    r = mb_closure_emit_call(clos, env_var_expr, &arg_item, 1u, &call_buf);
    if (r.err != MB_CI_OK) {
        mb_ci_buf_free(&call_buf);
        return r;
    }
    r = mb_iter_add_map(pipe,
                        mb_ci_buf_cstr(&call_buf),
                        (out_c_type != NULL && out_c_type[0] != '\0') ? out_c_type : clos->ret_c_type);
    mb_ci_buf_free(&call_buf);
    return r;
}

MbCiResult mb_iter_add_filter(MbIterPipeline *pipe, const char *pred_tmpl) {
    MbIterAdapter *a;
    if (pipe == NULL || pred_tmpl == NULL || pred_tmpl[0] == '\0') {
        return ci_err(MB_CI_ERR_INVALID_ARG, "Filter requires non-empty pred_tmpl");
    }
    a = ci_push_adapter(pipe, MB_ITER_ADAPT_FILTER);
    if (a == NULL) {
        return ci_err(MB_CI_ERR_OOM, "OOM adding Filter adapter");
    }
    a->expr_tmpl = ci_strdup(pred_tmpl);
    if (a->expr_tmpl == NULL) {
        ci_pop_adapter(pipe);
        return ci_err(MB_CI_ERR_OOM, "OOM duplicating Filter pred");
    }
    return ci_ok();
}

MbCiResult mb_iter_add_filter_closure(MbIterPipeline *pipe,
                                      const MbClosureEnv *clos,
                                      const char *env_var_expr) {
    MbCiBuf call_buf;
    const char *arg_item = "{item}";
    MbCiResult r;
    if (pipe == NULL || clos == NULL) {
        return ci_err(MB_CI_ERR_INVALID_ARG, "Filter closure requires non-NULL pipe and closure");
    }
    mb_ci_buf_init(&call_buf);
    r = mb_closure_emit_call(clos, env_var_expr, &arg_item, 1u, &call_buf);
    if (r.err != MB_CI_OK) {
        mb_ci_buf_free(&call_buf);
        return r;
    }
    r = mb_iter_add_filter(pipe, mb_ci_buf_cstr(&call_buf));
    mb_ci_buf_free(&call_buf);
    return r;
}

MbCiResult mb_iter_add_filter_map(MbIterPipeline *pipe,
                                  const char *pred_tmpl,
                                  const char *val_tmpl,
                                  const char *out_c_type) {
    MbIterAdapter *a;
    if (pipe == NULL || pred_tmpl == NULL || val_tmpl == NULL ||
        out_c_type == NULL || out_c_type[0] == '\0') {
        return ci_err(MB_CI_ERR_INVALID_ARG, "FilterMap requires pred_tmpl, val_tmpl, out_c_type");
    }
    a = ci_push_adapter(pipe, MB_ITER_ADAPT_FILTER_MAP);
    if (a == NULL) {
        return ci_err(MB_CI_ERR_OOM, "OOM adding FilterMap adapter");
    }
    a->expr_tmpl = ci_strdup(pred_tmpl);
    a->val_tmpl = ci_strdup(val_tmpl);
    a->out_c_type = ci_strdup(out_c_type);
    if (a->expr_tmpl == NULL || a->val_tmpl == NULL || a->out_c_type == NULL) {
        ci_pop_adapter(pipe);
        return ci_err(MB_CI_ERR_OOM, "OOM duplicating FilterMap fields");
    }
    return ci_ok();
}

MbCiResult mb_iter_add_filter_map_opt(MbIterPipeline *pipe,
                                      const char *opt_expr_tmpl,
                                      const char *opt_c_type,
                                      const char *some_field,
                                      const char *val_field,
                                      const char *out_c_type) {
    MbIterAdapter *a;
    if (pipe == NULL || opt_expr_tmpl == NULL || opt_c_type == NULL ||
        out_c_type == NULL || out_c_type[0] == '\0') {
        return ci_err(MB_CI_ERR_INVALID_ARG, "FilterMapOpt requires opt_expr, opt_c_type, out_c_type");
    }
    a = ci_push_adapter(pipe, MB_ITER_ADAPT_FILTER_MAP);
    if (a == NULL) {
        return ci_err(MB_CI_ERR_OOM, "OOM adding FilterMapOpt adapter");
    }
    a->expr_tmpl = ci_strdup(opt_expr_tmpl);
    a->opt_c_type = ci_strdup(opt_c_type);
    a->some_field = ci_strdup((some_field != NULL && some_field[0] != '\0') ? some_field : "is_some");
    a->val_field = ci_strdup((val_field != NULL && val_field[0] != '\0') ? val_field : "val");
    a->out_c_type = ci_strdup(out_c_type);
    if (a->expr_tmpl == NULL || a->opt_c_type == NULL ||
        a->some_field == NULL || a->val_field == NULL || a->out_c_type == NULL) {
        ci_pop_adapter(pipe);
        return ci_err(MB_CI_ERR_OOM, "OOM duplicating FilterMapOpt fields");
    }
    return ci_ok();
}

MbCiResult mb_iter_add_enumerate(MbIterPipeline *pipe, const char *pair_c_type_opt) {
    MbIterAdapter *a;
    const char *in_ty;
    size_t stage_idx;
    if (pipe == NULL) {
        return ci_err(MB_CI_ERR_INVALID_ARG, "Enumerate requires non-NULL pipe");
    }
    in_ty = mb_iter_current_item_type(pipe);
    if (in_ty == NULL) {
        return ci_err(MB_CI_ERR_MISSING_SOURCE, "set iterator source before adding Enumerate");
    }
    stage_idx = pipe->adapter_count;
    a = ci_push_adapter(pipe, MB_ITER_ADAPT_ENUMERATE);
    if (a == NULL) {
        return ci_err(MB_CI_ERR_OOM, "OOM adding Enumerate adapter");
    }
    if (pair_c_type_opt != NULL && pair_c_type_opt[0] != '\0') {
        a->out_c_type = ci_strdup(pair_c_type_opt);
        a->auto_type = false;
    } else {
        a->out_c_type = ci_make_auto_name("MbIterEnum_", pipe->id, stage_idx, true);
        a->auto_type = true;
        a->auto_lhs_type = ci_strdup("size_t");
        a->auto_rhs_type = ci_strdup(in_ty);
    }
    if (a->out_c_type == NULL ||
        (a->auto_type && (a->auto_lhs_type == NULL || a->auto_rhs_type == NULL))) {
        ci_pop_adapter(pipe);
        return ci_err(MB_CI_ERR_OOM, "OOM allocating Enumerate type");
    }
    return ci_ok();
}

MbCiResult mb_iter_add_take(MbIterPipeline *pipe, const char *count_expr) {
    MbIterAdapter *a;
    if (pipe == NULL || count_expr == NULL || count_expr[0] == '\0') {
        return ci_err(MB_CI_ERR_INVALID_ARG, "Take requires non-empty count_expr");
    }
    a = ci_push_adapter(pipe, MB_ITER_ADAPT_TAKE);
    if (a == NULL) {
        return ci_err(MB_CI_ERR_OOM, "OOM adding Take adapter");
    }
    a->count_expr = ci_strdup(count_expr);
    if (a->count_expr == NULL) {
        ci_pop_adapter(pipe);
        return ci_err(MB_CI_ERR_OOM, "OOM duplicating Take count");
    }
    return ci_ok();
}

MbCiResult mb_iter_add_take_while(MbIterPipeline *pipe, const char *pred_tmpl) {
    MbIterAdapter *a;
    if (pipe == NULL || pred_tmpl == NULL || pred_tmpl[0] == '\0') {
        return ci_err(MB_CI_ERR_INVALID_ARG, "TakeWhile requires non-empty pred_tmpl");
    }
    a = ci_push_adapter(pipe, MB_ITER_ADAPT_TAKE_WHILE);
    if (a == NULL) {
        return ci_err(MB_CI_ERR_OOM, "OOM adding TakeWhile adapter");
    }
    a->expr_tmpl = ci_strdup(pred_tmpl);
    if (a->expr_tmpl == NULL) {
        ci_pop_adapter(pipe);
        return ci_err(MB_CI_ERR_OOM, "OOM duplicating TakeWhile pred");
    }
    return ci_ok();
}

MbCiResult mb_iter_add_skip(MbIterPipeline *pipe, const char *count_expr) {
    MbIterAdapter *a;
    if (pipe == NULL || count_expr == NULL || count_expr[0] == '\0') {
        return ci_err(MB_CI_ERR_INVALID_ARG, "Skip requires non-empty count_expr");
    }
    a = ci_push_adapter(pipe, MB_ITER_ADAPT_SKIP);
    if (a == NULL) {
        return ci_err(MB_CI_ERR_OOM, "OOM adding Skip adapter");
    }
    a->count_expr = ci_strdup(count_expr);
    if (a->count_expr == NULL) {
        ci_pop_adapter(pipe);
        return ci_err(MB_CI_ERR_OOM, "OOM duplicating Skip count");
    }
    return ci_ok();
}

MbCiResult mb_iter_add_skip_while(MbIterPipeline *pipe, const char *pred_tmpl) {
    MbIterAdapter *a;
    if (pipe == NULL || pred_tmpl == NULL || pred_tmpl[0] == '\0') {
        return ci_err(MB_CI_ERR_INVALID_ARG, "SkipWhile requires non-empty pred_tmpl");
    }
    a = ci_push_adapter(pipe, MB_ITER_ADAPT_SKIP_WHILE);
    if (a == NULL) {
        return ci_err(MB_CI_ERR_OOM, "OOM adding SkipWhile adapter");
    }
    a->expr_tmpl = ci_strdup(pred_tmpl);
    if (a->expr_tmpl == NULL) {
        ci_pop_adapter(pipe);
        return ci_err(MB_CI_ERR_OOM, "OOM duplicating SkipWhile pred");
    }
    return ci_ok();
}

MbCiResult mb_iter_add_zip(MbIterPipeline *pipe,
                           MbIterPipeline *other,
                           const char *pair_c_type_opt) {
    MbIterAdapter *a;
    const char *lhs_ty;
    const char *rhs_ty;
    size_t stage_idx;
    if (pipe == NULL || other == NULL || pipe == other) {
        return ci_err(MB_CI_ERR_INVALID_ARG, "Zip requires two distinct non-NULL pipelines");
    }
    lhs_ty = mb_iter_current_item_type(pipe);
    rhs_ty = mb_iter_current_item_type(other);
    if (lhs_ty == NULL || rhs_ty == NULL) {
        return ci_err(MB_CI_ERR_MISSING_SOURCE, "both Zip pipelines must have sources set");
    }
    stage_idx = pipe->adapter_count;
    a = ci_push_adapter(pipe, MB_ITER_ADAPT_ZIP);
    if (a == NULL) {
        return ci_err(MB_CI_ERR_OOM, "OOM adding Zip adapter");
    }
    a->other = other;
    if (pair_c_type_opt != NULL && pair_c_type_opt[0] != '\0') {
        a->out_c_type = ci_strdup(pair_c_type_opt);
        a->auto_type = false;
    } else {
        a->out_c_type = ci_make_auto_name("MbIterZip_", pipe->id, stage_idx, true);
        a->auto_type = true;
        a->auto_lhs_type = ci_strdup(lhs_ty);
        a->auto_rhs_type = ci_strdup(rhs_ty);
    }
    if (a->out_c_type == NULL ||
        (a->auto_type && (a->auto_lhs_type == NULL || a->auto_rhs_type == NULL))) {
        ci_pop_adapter(pipe);
        return ci_err(MB_CI_ERR_OOM, "OOM allocating Zip pair type");
    }
    return ci_ok();
}

MbCiResult mb_iter_add_rev(MbIterPipeline *pipe) {
    MbIterAdapter *a;
    if (pipe == NULL) {
        return ci_err(MB_CI_ERR_INVALID_ARG, "Rev requires non-NULL pipe");
    }
    a = ci_push_adapter(pipe, MB_ITER_ADAPT_REV);
    if (a == NULL) {
        return ci_err(MB_CI_ERR_OOM, "OOM adding Rev adapter");
    }
    return ci_ok();
}

MbCiResult mb_iter_add_copied(MbIterPipeline *pipe, const char *value_c_type) {
    MbIterAdapter *a;
    if (pipe == NULL || value_c_type == NULL || value_c_type[0] == '\0') {
        return ci_err(MB_CI_ERR_INVALID_ARG, "Copied requires non-empty value_c_type");
    }
    a = ci_push_adapter(pipe, MB_ITER_ADAPT_COPIED);
    if (a == NULL) {
        return ci_err(MB_CI_ERR_OOM, "OOM adding Copied adapter");
    }
    a->out_c_type = ci_strdup(value_c_type);
    if (a->out_c_type == NULL) {
        ci_pop_adapter(pipe);
        return ci_err(MB_CI_ERR_OOM, "OOM duplicating Copied type");
    }
    return ci_ok();
}

MbCiResult mb_iter_add_cloned(MbIterPipeline *pipe,
                              const char *value_c_type,
                              const char *clone_expr_tmpl) {
    MbIterAdapter *a;
    if (pipe == NULL || value_c_type == NULL || value_c_type[0] == '\0') {
        return ci_err(MB_CI_ERR_INVALID_ARG, "Cloned requires non-empty value_c_type");
    }
    a = ci_push_adapter(pipe, MB_ITER_ADAPT_CLONED);
    if (a == NULL) {
        return ci_err(MB_CI_ERR_OOM, "OOM adding Cloned adapter");
    }
    a->out_c_type = ci_strdup(value_c_type);
    if (clone_expr_tmpl != NULL && clone_expr_tmpl[0] != '\0') {
        a->expr_tmpl = ci_strdup(clone_expr_tmpl);
        if (a->expr_tmpl == NULL) {
            ci_pop_adapter(pipe);
            return ci_err(MB_CI_ERR_OOM, "OOM duplicating Cloned expr");
        }
    }
    if (a->out_c_type == NULL) {
        ci_pop_adapter(pipe);
        return ci_err(MB_CI_ERR_OOM, "OOM duplicating Cloned type");
    }
    return ci_ok();
}

MbCiResult mb_iter_add_step_by(MbIterPipeline *pipe,
                               const char *step_expr,
                               bool has_static_step,
                               uint64_t static_step) {
    MbIterAdapter *a;
    if (pipe == NULL || step_expr == NULL || step_expr[0] == '\0') {
        return ci_err(MB_CI_ERR_INVALID_ARG, "StepBy requires non-empty step_expr");
    }
    if (has_static_step && static_step == UINT64_C(0)) {
        return ci_err(MB_CI_ERR_INVALID_STEP_OR_CHUNK, "step_by step must be > 0");
    }
    a = ci_push_adapter(pipe, MB_ITER_ADAPT_STEP_BY);
    if (a == NULL) {
        return ci_err(MB_CI_ERR_OOM, "OOM adding StepBy adapter");
    }
    a->count_expr = ci_strdup(step_expr);
    a->has_static_step = has_static_step;
    a->static_step = static_step;
    if (a->count_expr == NULL) {
        ci_pop_adapter(pipe);
        return ci_err(MB_CI_ERR_OOM, "OOM duplicating StepBy step");
    }
    return ci_ok();
}

MbCiResult mb_iter_add_chain(MbIterPipeline *pipe, MbIterPipeline *other) {
    MbIterAdapter *a;
    const char *lhs_ty;
    const char *rhs_ty;
    if (pipe == NULL || other == NULL || pipe == other) {
        return ci_err(MB_CI_ERR_INVALID_ARG, "Chain requires two distinct non-NULL pipelines");
    }
    lhs_ty = mb_iter_current_item_type(pipe);
    rhs_ty = mb_iter_current_item_type(other);
    if (lhs_ty == NULL || rhs_ty == NULL) {
        return ci_err(MB_CI_ERR_MISSING_SOURCE, "both Chain pipelines must have sources set");
    }
    if (strcmp(lhs_ty, rhs_ty) != 0) {
        return ci_err(MB_CI_ERR_TYPE_MISMATCH, "Chain pipelines must yield identical C99 item types");
    }
    a = ci_push_adapter(pipe, MB_ITER_ADAPT_CHAIN);
    if (a == NULL) {
        return ci_err(MB_CI_ERR_OOM, "OOM adding Chain adapter");
    }
    a->other = other;
    a->out_c_type = ci_strdup(lhs_ty);
    if (a->out_c_type == NULL) {
        ci_pop_adapter(pipe);
        return ci_err(MB_CI_ERR_OOM, "OOM duplicating Chain type");
    }
    return ci_ok();
}

/* -------- Terminal consumer setters -------- */

MbCiResult mb_iter_term_for_each(MbIterPipeline *pipe, const char *body_tmpl) {
    MbIterTerminal t;
    if (pipe == NULL || body_tmpl == NULL || body_tmpl[0] == '\0') {
        return ci_err(MB_CI_ERR_INVALID_ARG, "ForEach requires non-empty body_tmpl");
    }
    memset(&t, 0, sizeof(t));
    t.kind = MB_ITER_TERM_FOR_EACH;
    t.body_tmpl = ci_strdup(body_tmpl);
    if (t.body_tmpl == NULL) {
        return ci_err(MB_CI_ERR_OOM, "OOM setting ForEach");
    }
    ci_free_terminal(&pipe->terminal);
    pipe->terminal = t;
    return ci_ok();
}

MbCiResult mb_iter_term_fold(MbIterPipeline *pipe,
                             const char *out_var,
                             const char *acc_c_type,
                             const char *init_expr,
                             const char *step_tmpl) {
    MbIterTerminal t;
    if (pipe == NULL || out_var == NULL || out_var[0] == '\0' ||
        acc_c_type == NULL || acc_c_type[0] == '\0' ||
        init_expr == NULL || step_tmpl == NULL) {
        return ci_err(MB_CI_ERR_INVALID_ARG, "Fold requires out_var, acc_c_type, init_expr, step_tmpl");
    }
    memset(&t, 0, sizeof(t));
    t.kind = MB_ITER_TERM_FOLD;
    t.out_var = ci_strdup(out_var);
    t.acc_c_type = ci_strdup(acc_c_type);
    t.init_expr = ci_strdup(init_expr);
    t.body_tmpl = ci_strdup(step_tmpl);
    if (t.out_var == NULL || t.acc_c_type == NULL || t.init_expr == NULL || t.body_tmpl == NULL) {
        ci_free_terminal(&t);
        return ci_err(MB_CI_ERR_OOM, "OOM setting Fold");
    }
    ci_free_terminal(&pipe->terminal);
    pipe->terminal = t;
    return ci_ok();
}

MbCiResult mb_iter_term_try_fold(MbIterPipeline *pipe,
                                 const char *out_var,
                                 const char *acc_c_type,
                                 const char *err_c_type,
                                 const char *res_c_type_opt,
                                 const char *init_expr,
                                 const char *step_tmpl,
                                 const char *ok_check_field,
                                 const char *ok_val_field,
                                 const char *err_val_field) {
    MbIterTerminal t;
    if (pipe == NULL || out_var == NULL || out_var[0] == '\0' ||
        acc_c_type == NULL || acc_c_type[0] == '\0' ||
        init_expr == NULL || step_tmpl == NULL) {
        return ci_err(MB_CI_ERR_INVALID_ARG, "TryFold requires out_var, acc_c_type, init_expr, step_tmpl");
    }
    if ((res_c_type_opt == NULL || res_c_type_opt[0] == '\0') &&
        (err_c_type == NULL || err_c_type[0] == '\0')) {
        return ci_err(MB_CI_ERR_INVALID_ARG, "TryFold requires res_c_type_opt or err_c_type");
    }
    memset(&t, 0, sizeof(t));
    t.kind = MB_ITER_TERM_TRY_FOLD;
    t.out_var = ci_strdup(out_var);
    t.acc_c_type = ci_strdup(acc_c_type);
    t.err_c_type = (err_c_type != NULL && err_c_type[0] != '\0') ? ci_strdup(err_c_type) : ci_strdup("int32_t");
    if (res_c_type_opt != NULL && res_c_type_opt[0] != '\0') {
        t.res_c_type = ci_strdup(res_c_type_opt);
        t.auto_res_type = false;
    } else {
        t.res_c_type = ci_make_auto_name("MbIterRes_", pipe->id, 0u, false);
        t.auto_res_type = true;
    }
    t.init_expr = ci_strdup(init_expr);
    t.body_tmpl = ci_strdup(step_tmpl);
    t.ok_check_field = ci_strdup((ok_check_field != NULL && ok_check_field[0] != '\0') ? ok_check_field : "is_ok");
    t.ok_val_field = ci_strdup((ok_val_field != NULL && ok_val_field[0] != '\0') ? ok_val_field : "ok");
    t.err_val_field = ci_strdup((err_val_field != NULL && err_val_field[0] != '\0') ? err_val_field : "err");
    if (t.out_var == NULL || t.acc_c_type == NULL || t.err_c_type == NULL ||
        t.res_c_type == NULL || t.init_expr == NULL || t.body_tmpl == NULL ||
        t.ok_check_field == NULL || t.ok_val_field == NULL || t.err_val_field == NULL) {
        ci_free_terminal(&t);
        return ci_err(MB_CI_ERR_OOM, "OOM setting TryFold");
    }
    ci_free_terminal(&pipe->terminal);
    pipe->terminal = t;
    return ci_ok();
}

static MbCiResult ci_set_opt_terminal(MbIterPipeline *pipe,
                                      MbIterTermKind kind,
                                      const char *out_var,
                                      const char *opt_c_type_opt,
                                      const char *body_tmpl_opt,
                                      const char *n_expr_opt) {
    MbIterTerminal t;
    if (pipe == NULL || out_var == NULL || out_var[0] == '\0') {
        return ci_err(MB_CI_ERR_INVALID_ARG, "terminal requires non-empty out_var");
    }
    memset(&t, 0, sizeof(t));
    t.kind = kind;
    t.out_var = ci_strdup(out_var);
    if (opt_c_type_opt != NULL && opt_c_type_opt[0] != '\0') {
        t.res_c_type = ci_strdup(opt_c_type_opt);
        t.auto_res_type = false;
    } else {
        t.res_c_type = ci_make_auto_name("MbIterOpt_", pipe->id, 0u, false);
        t.auto_res_type = true;
    }
    if (body_tmpl_opt != NULL) {
        t.body_tmpl = ci_strdup(body_tmpl_opt);
    }
    if (n_expr_opt != NULL) {
        t.n_expr = ci_strdup(n_expr_opt);
    }
    if (t.out_var == NULL || t.res_c_type == NULL ||
        (body_tmpl_opt != NULL && t.body_tmpl == NULL) ||
        (n_expr_opt != NULL && t.n_expr == NULL)) {
        ci_free_terminal(&t);
        return ci_err(MB_CI_ERR_OOM, "OOM setting Option terminal");
    }
    ci_free_terminal(&pipe->terminal);
    pipe->terminal = t;
    return ci_ok();
}

MbCiResult mb_iter_term_find(MbIterPipeline *pipe,
                             const char *out_var,
                             const char *opt_c_type_opt,
                             const char *pred_tmpl) {
    if (pred_tmpl == NULL || pred_tmpl[0] == '\0') {
        return ci_err(MB_CI_ERR_INVALID_ARG, "Find requires non-empty pred_tmpl");
    }
    return ci_set_opt_terminal(pipe, MB_ITER_TERM_FIND, out_var, opt_c_type_opt, pred_tmpl, NULL);
}

MbCiResult mb_iter_term_position(MbIterPipeline *pipe,
                                 const char *out_var,
                                 const char *opt_c_type_opt,
                                 const char *pred_tmpl) {
    if (pred_tmpl == NULL || pred_tmpl[0] == '\0') {
        return ci_err(MB_CI_ERR_INVALID_ARG, "Position requires non-empty pred_tmpl");
    }
    return ci_set_opt_terminal(pipe, MB_ITER_TERM_POSITION, out_var, opt_c_type_opt, pred_tmpl, NULL);
}

MbCiResult mb_iter_term_any(MbIterPipeline *pipe,
                            const char *out_var,
                            const char *pred_tmpl) {
    MbIterTerminal t;
    if (pipe == NULL || out_var == NULL || out_var[0] == '\0' ||
        pred_tmpl == NULL || pred_tmpl[0] == '\0') {
        return ci_err(MB_CI_ERR_INVALID_ARG, "Any requires out_var and pred_tmpl");
    }
    memset(&t, 0, sizeof(t));
    t.kind = MB_ITER_TERM_ANY;
    t.out_var = ci_strdup(out_var);
    t.body_tmpl = ci_strdup(pred_tmpl);
    if (t.out_var == NULL || t.body_tmpl == NULL) {
        ci_free_terminal(&t);
        return ci_err(MB_CI_ERR_OOM, "OOM setting Any");
    }
    ci_free_terminal(&pipe->terminal);
    pipe->terminal = t;
    return ci_ok();
}

MbCiResult mb_iter_term_all(MbIterPipeline *pipe,
                            const char *out_var,
                            const char *pred_tmpl) {
    MbIterTerminal t;
    if (pipe == NULL || out_var == NULL || out_var[0] == '\0' ||
        pred_tmpl == NULL || pred_tmpl[0] == '\0') {
        return ci_err(MB_CI_ERR_INVALID_ARG, "All requires out_var and pred_tmpl");
    }
    memset(&t, 0, sizeof(t));
    t.kind = MB_ITER_TERM_ALL;
    t.out_var = ci_strdup(out_var);
    t.body_tmpl = ci_strdup(pred_tmpl);
    if (t.out_var == NULL || t.body_tmpl == NULL) {
        ci_free_terminal(&t);
        return ci_err(MB_CI_ERR_OOM, "OOM setting All");
    }
    ci_free_terminal(&pipe->terminal);
    pipe->terminal = t;
    return ci_ok();
}

MbCiResult mb_iter_term_count(MbIterPipeline *pipe, const char *out_var) {
    MbIterTerminal t;
    if (pipe == NULL || out_var == NULL || out_var[0] == '\0') {
        return ci_err(MB_CI_ERR_INVALID_ARG, "Count requires non-empty out_var");
    }
    memset(&t, 0, sizeof(t));
    t.kind = MB_ITER_TERM_COUNT;
    t.out_var = ci_strdup(out_var);
    if (t.out_var == NULL) {
        return ci_err(MB_CI_ERR_OOM, "OOM setting Count");
    }
    ci_free_terminal(&pipe->terminal);
    pipe->terminal = t;
    return ci_ok();
}

MbCiResult mb_iter_term_sum(MbIterPipeline *pipe,
                            const char *out_var,
                            const char *sum_c_type) {
    MbIterTerminal t;
    if (pipe == NULL || out_var == NULL || out_var[0] == '\0' ||
        sum_c_type == NULL || sum_c_type[0] == '\0') {
        return ci_err(MB_CI_ERR_INVALID_ARG, "Sum requires out_var and sum_c_type");
    }
    memset(&t, 0, sizeof(t));
    t.kind = MB_ITER_TERM_SUM;
    t.out_var = ci_strdup(out_var);
    t.acc_c_type = ci_strdup(sum_c_type);
    if (t.out_var == NULL || t.acc_c_type == NULL) {
        ci_free_terminal(&t);
        return ci_err(MB_CI_ERR_OOM, "OOM setting Sum");
    }
    ci_free_terminal(&pipe->terminal);
    pipe->terminal = t;
    return ci_ok();
}

MbCiResult mb_iter_term_min(MbIterPipeline *pipe,
                            const char *out_var,
                            const char *opt_c_type_opt,
                            const char *cmp_tmpl_opt) {
    return ci_set_opt_terminal(pipe, MB_ITER_TERM_MIN, out_var, opt_c_type_opt, cmp_tmpl_opt, NULL);
}

MbCiResult mb_iter_term_max(MbIterPipeline *pipe,
                            const char *out_var,
                            const char *opt_c_type_opt,
                            const char *cmp_tmpl_opt) {
    return ci_set_opt_terminal(pipe, MB_ITER_TERM_MAX, out_var, opt_c_type_opt, cmp_tmpl_opt, NULL);
}

MbCiResult mb_iter_term_nth(MbIterPipeline *pipe,
                            const char *out_var,
                            const char *opt_c_type_opt,
                            const char *n_expr) {
    if (n_expr == NULL || n_expr[0] == '\0') {
        return ci_err(MB_CI_ERR_INVALID_ARG, "Nth requires non-empty n_expr");
    }
    return ci_set_opt_terminal(pipe, MB_ITER_TERM_NTH, out_var, opt_c_type_opt, NULL, n_expr);
}

MbCiResult mb_iter_term_collect_to_vec(MbIterPipeline *pipe,
                                       const char *vec_expr,
                                       const char *push_fn_or_null,
                                       const char *data_field,
                                       const char *len_field,
                                       const char *cap_field) {
    MbIterTerminal t;
    if (pipe == NULL || vec_expr == NULL || vec_expr[0] == '\0') {
        return ci_err(MB_CI_ERR_INVALID_ARG, "CollectToVec requires non-empty vec_expr");
    }
    memset(&t, 0, sizeof(t));
    t.kind = MB_ITER_TERM_COLLECT_TO_VEC;
    t.out_var = ci_strdup(vec_expr);
    if (push_fn_or_null != NULL && push_fn_or_null[0] != '\0') {
        t.push_fn = ci_strdup(push_fn_or_null);
    } else {
        t.data_field = ci_strdup((data_field != NULL && data_field[0] != '\0') ? data_field : "data");
        t.len_field = ci_strdup((len_field != NULL && len_field[0] != '\0') ? len_field : "len");
        t.cap_field = ci_strdup((cap_field != NULL && cap_field[0] != '\0') ? cap_field : "cap");
    }
    if (t.out_var == NULL ||
        (push_fn_or_null != NULL && push_fn_or_null[0] != '\0' && t.push_fn == NULL) ||
        ((push_fn_or_null == NULL || push_fn_or_null[0] == '\0') &&
         (t.data_field == NULL || t.len_field == NULL || t.cap_field == NULL))) {
        ci_free_terminal(&t);
        return ci_err(MB_CI_ERR_OOM, "OOM setting CollectToVec");
    }
    ci_free_terminal(&pipe->terminal);
    pipe->terminal = t;
    return ci_ok();
}

MbCiResult mb_iter_term_collect_to_array(MbIterPipeline *pipe,
                                         const char *arr_var,
                                         const char *len_var,
                                         const char *arr_cap_expr) {
    MbIterTerminal t;
    if (pipe == NULL || arr_var == NULL || arr_var[0] == '\0' ||
        len_var == NULL || len_var[0] == '\0' ||
        arr_cap_expr == NULL || arr_cap_expr[0] == '\0') {
        return ci_err(MB_CI_ERR_INVALID_ARG, "CollectToArray requires arr_var, len_var, arr_cap_expr");
    }
    memset(&t, 0, sizeof(t));
    t.kind = MB_ITER_TERM_COLLECT_TO_ARRAY;
    t.out_var = ci_strdup(arr_var);
    t.len_var = ci_strdup(len_var);
    t.arr_cap_expr = ci_strdup(arr_cap_expr);
    if (t.out_var == NULL || t.len_var == NULL || t.arr_cap_expr == NULL) {
        ci_free_terminal(&t);
        return ci_err(MB_CI_ERR_OOM, "OOM setting CollectToArray");
    }
    ci_free_terminal(&pipe->terminal);
    pipe->terminal = t;
    return ci_ok();
}

/* =========================================================================
 * Validation & Direction Propagation
 * ========================================================================= */

static MbCiResult ci_validate_recursive(MbIterPipeline *pipe, uint32_t depth, bool need_terminal) {
    bool de = false;
    bool es = false;
    size_t i;

    if (pipe == NULL) {
        return ci_err(MB_CI_ERR_INVALID_ARG, "pipeline is NULL");
    }
    if (depth > CI_MAX_PIPELINE_DEPTH) {
        return ci_err(MB_CI_ERR_INVALID_ARG, "pipeline nesting exceeds maximum depth (possible cycle)");
    }
    if (pipe->source.kind == MB_ITER_SRC_NONE) {
        return ci_err(MB_CI_ERR_MISSING_SOURCE, "iterator pipeline has no source");
    }
    if (need_terminal && pipe->terminal.kind == MB_ITER_TERM_NONE) {
        return ci_err(MB_CI_ERR_MISSING_TERMINAL, "iterator pipeline has no terminal consumer");
    }

    switch (pipe->source.kind) {
    case MB_ITER_SRC_SLICE:
    case MB_ITER_SRC_SLICE_MUT:
    case MB_ITER_SRC_RANGE:
    case MB_ITER_SRC_CHUNKS_EXACT:
    case MB_ITER_SRC_CHUNKS_EXACT_MUT:
    case MB_ITER_SRC_WINDOWS:
    case MB_ITER_SRC_STR_BYTES:
    case MB_ITER_SRC_ONCE:
        de = true;
        es = true;
        break;
    case MB_ITER_SRC_CUSTOM:
        de = false;
        es = false;
        break;
    case MB_ITER_SRC_STR_CHARS:
    case MB_ITER_SRC_REPEAT:
        de = true;
        es = false;
        break;
    case MB_ITER_SRC_NONE:
        return ci_err(MB_CI_ERR_MISSING_SOURCE, "missing source");
    }

    if ((pipe->source.kind == MB_ITER_SRC_CHUNKS_EXACT ||
         pipe->source.kind == MB_ITER_SRC_CHUNKS_EXACT_MUT ||
         pipe->source.kind == MB_ITER_SRC_WINDOWS) &&
        pipe->source.has_static_size && pipe->source.static_size == UINT64_C(0)) {
        return ci_err(MB_CI_ERR_INVALID_STEP_OR_CHUNK, "chunk/window size must be > 0");
    }

    for (i = 0u; i < pipe->adapter_count; i += 1u) {
        MbIterAdapter *a = &pipe->adapters[i];
        switch (a->kind) {
        case MB_ITER_ADAPT_MAP:
        case MB_ITER_ADAPT_COPIED:
        case MB_ITER_ADAPT_CLONED:
            break;
        case MB_ITER_ADAPT_FILTER:
        case MB_ITER_ADAPT_FILTER_MAP:
            es = false;
            break;
        case MB_ITER_ADAPT_ENUMERATE:
        case MB_ITER_ADAPT_TAKE:
        case MB_ITER_ADAPT_SKIP:
            de = de && es;
            break;
        case MB_ITER_ADAPT_STEP_BY:
            if (a->has_static_step && a->static_step == UINT64_C(0)) {
                return ci_err(MB_CI_ERR_INVALID_STEP_OR_CHUNK, "step_by step must be > 0");
            }
            de = de && es;
            break;
        case MB_ITER_ADAPT_TAKE_WHILE:
        case MB_ITER_ADAPT_SKIP_WHILE:
            de = false;
            es = false;
            break;
        case MB_ITER_ADAPT_ZIP: {
            MbCiResult r;
            if (a->other == NULL || a->other == pipe) {
                return ci_err(MB_CI_ERR_INVALID_ARG, "invalid Zip secondary pipeline");
            }
            r = ci_validate_recursive(a->other, depth + 1u, false);
            if (r.err != MB_CI_OK) {
                return r;
            }
            de = (de && es) && (a->other->is_double_ended && a->other->is_exact_size);
            es = es && a->other->is_exact_size;
            break;
        }
        case MB_ITER_ADAPT_CHAIN: {
            MbCiResult r;
            if (a->other == NULL || a->other == pipe) {
                return ci_err(MB_CI_ERR_INVALID_ARG, "invalid Chain secondary pipeline");
            }
            r = ci_validate_recursive(a->other, depth + 1u, false);
            if (r.err != MB_CI_OK) {
                return r;
            }
            de = de && a->other->is_double_ended;
            es = es && a->other->is_exact_size;
            break;
        }
        case MB_ITER_ADAPT_REV:
            if (!de) {
                return ci_err(MB_CI_ERR_NON_REVERSIBLE,
                              "Rev applied to non-DoubleEndedIterator pipeline");
            }
            break;
        }
        a->is_double_ended = de;
        a->is_exact_size = es;
    }

    pipe->is_double_ended = de;
    pipe->is_exact_size = es;
    pipe->validated = true;
    return ci_ok();
}

static void ci_propagate_rev(MbIterPipeline *pipe, bool outer_rev) {
    bool cur_rev = outer_rev;
    size_t i = pipe->adapter_count;
    while (i > 0u) {
        MbIterAdapter *a;
        i -= 1u;
        a = &pipe->adapters[i];
        if (a->kind == MB_ITER_ADAPT_REV) {
            a->stage_rev = cur_rev;
            cur_rev = !cur_rev;
        } else {
            a->stage_rev = cur_rev;
            if (a->kind == MB_ITER_ADAPT_ZIP || a->kind == MB_ITER_ADAPT_CHAIN) {
                ci_propagate_rev(a->other, cur_rev);
            }
        }
    }
    pipe->source_rev = cur_rev;
}

MbCiResult mb_iter_validate(MbIterPipeline *pipe) {
    MbCiResult r = ci_validate_recursive(pipe, 0u, true);
    if (r.err != MB_CI_OK) {
        return r;
    }
    ci_propagate_rev(pipe, false);
    return ci_ok();
}

/* =========================================================================
 * C99 Template Substitution & Loop Fusion Code Generator
 * ========================================================================= */

static void ci_emit_tmpl(MbCiBuf *out,
                         const char *tmpl,
                         const char *item_var,
                         const char *acc_var,
                         const char *a_var,
                         const char *b_var) {
    size_t i = 0u;
    size_t len;
    if (tmpl == NULL) {
        return;
    }
    len = strlen(tmpl);
    while (i < len) {
        if (tmpl[i] == '{') {
            if (i + 1u < len && tmpl[i + 1u] == '{') {
                mb_ci_buf_putc(out, '{');
                i += 2u;
                continue;
            }
            if (item_var != NULL && len - i >= 6u && memcmp(tmpl + i, "{item}", 6u) == 0) {
                mb_ci_buf_puts(out, item_var);
                i += 6u;
                continue;
            }
            if (acc_var != NULL && len - i >= 5u && memcmp(tmpl + i, "{acc}", 5u) == 0) {
                mb_ci_buf_puts(out, acc_var);
                i += 5u;
                continue;
            }
            if (a_var != NULL && len - i >= 3u && memcmp(tmpl + i, "{a}", 3u) == 0) {
                mb_ci_buf_puts(out, a_var);
                i += 3u;
                continue;
            }
            if (b_var != NULL && len - i >= 3u && memcmp(tmpl + i, "{b}", 3u) == 0) {
                mb_ci_buf_puts(out, b_var);
                i += 3u;
                continue;
            }
        } else if (tmpl[i] == '}' && i + 1u < len && tmpl[i + 1u] == '}') {
            mb_ci_buf_putc(out, '}');
            i += 2u;
            continue;
        }
        mb_ci_buf_putc(out, tmpl[i]);
        i += 1u;
    }
}

/* Emit prefix "__it<uid>_" */
static void ci_put_uid_prefix(MbCiBuf *out, uint32_t uid) {
    mb_ci_buf_puts(out, "__it");
    mb_ci_buf_put_u32(out, uid);
    mb_ci_buf_putc(out, '_');
}

static char *ci_make_stage_var(uint32_t uid, size_t stage_idx, const char *suffix) {
    MbCiBuf b;
    char *res;
    mb_ci_buf_init(&b);
    ci_put_uid_prefix(&b, uid);
    mb_ci_buf_putc(&b, 's');
    mb_ci_buf_put_u64(&b, (uint64_t)stage_idx);
    mb_ci_buf_putc(&b, '_');
    mb_ci_buf_puts(&b, suffix);
    res = b.oom ? NULL : ci_strdup(mb_ci_buf_cstr(&b));
    mb_ci_buf_free(&b);
    return res;
}

static char *ci_make_uid_var(uint32_t uid, const char *suffix) {
    MbCiBuf b;
    char *res;
    mb_ci_buf_init(&b);
    ci_put_uid_prefix(&b, uid);
    mb_ci_buf_puts(&b, suffix);
    res = b.oom ? NULL : ci_strdup(mb_ci_buf_cstr(&b));
    mb_ci_buf_free(&b);
    return res;
}

/*
 * Each instantiated pipeline (root or sub-pipeline inside Zip/Chain) gets its
 * own unique `uid` so local C99 variables never collide or shadow each other.
 */
typedef struct CiEmitNode {
    const MbIterPipeline *pipe;
    uint32_t uid;
    struct CiEmitNode **child_nodes; /* parallel to pipe->adapters */
    bool need_source_len;
    bool *need_elen;                 /* parallel to pipe->adapters: whether s<i>_elen is read */
} CiEmitNode;

static void ci_free_emit_tree(CiEmitNode *node);

static CiEmitNode *ci_build_emit_tree(const MbIterPipeline *pipe, uint32_t *next_uid) {
    CiEmitNode *node = (CiEmitNode *)calloc(1u, sizeof(CiEmitNode));
    size_t i;
    if (node == NULL) {
        return NULL;
    }
    node->pipe = pipe;
    node->uid = *next_uid;
    *next_uid += 1u;
    if (pipe->adapter_count > 0u) {
        node->child_nodes = (CiEmitNode **)calloc(pipe->adapter_count, sizeof(CiEmitNode *));
        node->need_elen = (bool *)calloc(pipe->adapter_count, sizeof(bool));
        if (node->child_nodes == NULL || node->need_elen == NULL) {
            ci_free_emit_tree(node);
            return NULL;
        }
        for (i = 0u; i < pipe->adapter_count; i += 1u) {
            const MbIterAdapter *a = &pipe->adapters[i];
            if ((a->kind == MB_ITER_ADAPT_ZIP || a->kind == MB_ITER_ADAPT_CHAIN) &&
                a->other != NULL) {
                node->child_nodes[i] = ci_build_emit_tree(a->other, next_uid);
                if (node->child_nodes[i] == NULL) {
                    ci_free_emit_tree(node);
                    return NULL;
                }
            }
        }
    }
    return node;
}

static void ci_free_emit_tree(CiEmitNode *node) {
    size_t i;
    if (node == NULL) {
        return;
    }
    if (node->child_nodes != NULL) {
        for (i = 0u; i < node->pipe->adapter_count; i += 1u) {
            ci_free_emit_tree(node->child_nodes[i]);
        }
        free(node->child_nodes);
    }
    free(node->need_elen);
    free(node);
}

/* Mark which exact-size stages actually need their `_elen` variable emitted */
static void ci_mark_need_elen(CiEmitNode *node, bool need_output_len) {
    const MbIterPipeline *pipe = node->pipe;
    bool cur_need = need_output_len;
    size_t i = pipe->adapter_count;
    while (i > 0u) {
        const MbIterAdapter *a;
        bool need_up = false;
        bool need_child = false;
        i -= 1u;
        a = &pipe->adapters[i];
        switch (a->kind) {
        case MB_ITER_ADAPT_MAP:
        case MB_ITER_ADAPT_COPIED:
        case MB_ITER_ADAPT_CLONED:
        case MB_ITER_ADAPT_REV:
            need_up = cur_need;
            break;
        case MB_ITER_ADAPT_ENUMERATE:
            need_up = cur_need || a->stage_rev;
            break;
        case MB_ITER_ADAPT_TAKE:
        case MB_ITER_ADAPT_SKIP:
            if (cur_need || a->stage_rev) {
                node->need_elen[i] = true;
                need_up = true;
            }
            break;
        case MB_ITER_ADAPT_STEP_BY:
            if (cur_need) {
                node->need_elen[i] = true;
                need_up = true;
            } else if (a->stage_rev) {
                need_up = true;
            }
            break;
        case MB_ITER_ADAPT_ZIP:
            if (cur_need || a->stage_rev) {
                node->need_elen[i] = true;
                need_up = true;
                need_child = true;
            }
            ci_mark_need_elen(node->child_nodes[i], need_child);
            break;
        case MB_ITER_ADAPT_CHAIN:
            if (cur_need) {
                node->need_elen[i] = true;
                need_up = true;
                need_child = true;
            }
            ci_mark_need_elen(node->child_nodes[i], need_child);
            break;
        case MB_ITER_ADAPT_FILTER:
        case MB_ITER_ADAPT_FILTER_MAP:
        case MB_ITER_ADAPT_TAKE_WHILE:
        case MB_ITER_ADAPT_SKIP_WHILE:
            need_up = false;
            break;
        }
        cur_need = need_up;
    }
    node->need_source_len = cur_need;
}

/* Emit auto-synthesized typedefs (Enumerate/Zip pairs) at outer scope before result var */
static void ci_emit_auto_typedefs(const CiEmitNode *node, MbCiBuf *out, uint32_t indent) {
    size_t i;
    const MbIterPipeline *pipe = node->pipe;
    for (i = 0u; i < pipe->adapter_count; i += 1u) {
        const MbIterAdapter *a = &pipe->adapters[i];
        if (node->child_nodes != NULL && node->child_nodes[i] != NULL) {
            ci_emit_auto_typedefs(node->child_nodes[i], out, indent);
        }
        if (a->auto_type && a->kind == MB_ITER_ADAPT_ENUMERATE) {
            mb_ci_buf_put_indent(out, indent);
            mb_ci_buf_puts(out, "typedef struct ");
            mb_ci_buf_puts(out, a->out_c_type);
            mb_ci_buf_puts(out, " { size_t index; ");
            mb_ci_buf_puts(out, a->auto_rhs_type);
            mb_ci_buf_puts(out, " value; } ");
            mb_ci_buf_puts(out, a->out_c_type);
            mb_ci_buf_puts(out, ";\n");
        } else if (a->auto_type && a->kind == MB_ITER_ADAPT_ZIP) {
            mb_ci_buf_put_indent(out, indent);
            mb_ci_buf_puts(out, "typedef struct ");
            mb_ci_buf_puts(out, a->out_c_type);
            mb_ci_buf_puts(out, " { ");
            mb_ci_buf_puts(out, a->auto_lhs_type);
            mb_ci_buf_puts(out, " first; ");
            mb_ci_buf_puts(out, a->auto_rhs_type);
            mb_ci_buf_puts(out, " second; } ");
            mb_ci_buf_puts(out, a->out_c_type);
            mb_ci_buf_puts(out, ";\n");
        }
    }
}

/*
 * Emit exact-size `size_t` length expression for `node` through adapter range `[0..end_idx)`.
 * Only invoked when that prefix is validated `is_exact_size == true`.
 */
static void ci_emit_exact_len_expr(const CiEmitNode *node, size_t end_idx, MbCiBuf *out) {
    const MbIterPipeline *pipe = node->pipe;
    const MbIterSource *src = &pipe->source;
    if (end_idx == 0u) {
        switch (src->kind) {
        case MB_ITER_SRC_SLICE:
        case MB_ITER_SRC_SLICE_MUT:
        case MB_ITER_SRC_STR_BYTES:
            ci_put_uid_prefix(out, node->uid);
            mb_ci_buf_puts(out, "len");
            break;
        case MB_ITER_SRC_RANGE:
            ci_put_uid_prefix(out, node->uid);
            mb_ci_buf_puts(out, "range_len");
            break;
        case MB_ITER_SRC_CHUNKS_EXACT:
        case MB_ITER_SRC_CHUNKS_EXACT_MUT:
        case MB_ITER_SRC_WINDOWS:
            ci_put_uid_prefix(out, node->uid);
            mb_ci_buf_puts(out, "count");
            break;
        case MB_ITER_SRC_ONCE:
            mb_ci_buf_puts(out, "((size_t)1u)");
            break;
        default:
            mb_ci_buf_puts(out, "((size_t)0u)");
            break;
        }
        return;
    }

    {
        size_t prev = end_idx - 1u;
        const MbIterAdapter *a = &pipe->adapters[prev];
        /* Exact-size stages precompute their exact output length in `__it<uid>_s<prev>_elen` */
        switch (a->kind) {
        case MB_ITER_ADAPT_MAP:
        case MB_ITER_ADAPT_COPIED:
        case MB_ITER_ADAPT_CLONED:
        case MB_ITER_ADAPT_ENUMERATE:
        case MB_ITER_ADAPT_REV:
            ci_emit_exact_len_expr(node, prev, out);
            break;
        case MB_ITER_ADAPT_TAKE:
        case MB_ITER_ADAPT_SKIP:
        case MB_ITER_ADAPT_STEP_BY:
        case MB_ITER_ADAPT_ZIP:
        case MB_ITER_ADAPT_CHAIN:
            ci_put_uid_prefix(out, node->uid);
            mb_ci_buf_putc(out, 's');
            mb_ci_buf_put_u64(out, (uint64_t)prev);
            mb_ci_buf_puts(out, "_elen");
            break;
        default:
            mb_ci_buf_puts(out, "((size_t)0u)");
            break;
        }
    }
}

/* Inline C99 fragments need no caller-provided runtime or stdlib include.
 * A length that cannot fit size_t must never masquerade as an empty input. */
static const char ci_length_overflow[] = ") { extern void (abort)(void); (abort)(); }\n";

/* A leading take bounds the length before the inclusive +1. For a reversed
 * take the cursor can jump straight to the retained endpoint because no
 * adapter with observable effects precedes it. */
static void ci_emit_range_len(const CiEmitNode *node, MbCiBuf *out, uint32_t indent) {
    const MbIterPipeline *pipe = node->pipe;
    const MbIterSource *src = &pipe->source;
    bool bounded = pipe->adapter_count > 0u && pipe->adapters[0].kind == MB_ITER_ADAPT_TAKE;
    char *prefix = ci_make_uid_var(node->uid, "");
    if (prefix == NULL) {
        out->oom = true;
        return;
    }
    if (bounded) {
        mb_ci_buf_put_indent(out, indent);
        ci_emit_tmpl(out, "size_t {a}s0_lim = (size_t)(", NULL, NULL, prefix, NULL);
        mb_ci_buf_puts(out, pipe->adapters[0].count_expr);
        mb_ci_buf_puts(out, ");\n");
    }
    mb_ci_buf_put_indent(out, indent);
    ci_emit_tmpl(out, "size_t {a}range_len = 0u;\n", NULL, NULL, prefix, NULL);
    mb_ci_buf_put_indent(out, indent);
    ci_emit_tmpl(out, src->inclusive ? "if ({a}end >= {a}start) {\n" : "if ({a}end > {a}start) {\n",
                 NULL, NULL, prefix, NULL);
    mb_ci_buf_put_indent(out, indent + 1u);
    ci_emit_tmpl(out, "uint64_t {a}span = (uint64_t){a}end - (uint64_t){a}start;\n",
                 NULL, NULL, prefix, NULL);
    mb_ci_buf_put_indent(out, indent + 1u);
    if (bounded) {
        ci_emit_tmpl(out, "{a}range_len = {a}span >= {a}s0_lim ? {a}s0_lim : (size_t){a}span",
                     NULL, NULL, prefix, NULL);
    } else {
        ci_emit_tmpl(out, src->inclusive ? "if ({a}span >= SIZE_MAX" : "if ({a}span > SIZE_MAX",
                     NULL, NULL, prefix, NULL);
        mb_ci_buf_puts(out, ci_length_overflow);
        mb_ci_buf_put_indent(out, indent + 1u);
        ci_emit_tmpl(out, "{a}range_len = (size_t){a}span", NULL, NULL, prefix, NULL);
    }
    mb_ci_buf_puts(out, src->inclusive ? " + 1u;\n" : ";\n");
    if (bounded && pipe->source_rev) {
        mb_ci_buf_put_indent(out, indent + 1u);
        ci_emit_tmpl(out, "if ({a}range_len != 0u) { {a}cur = ({b})((uint64_t){a}start + ",
                     NULL, NULL, prefix, src->elem_c_type);
        ci_emit_tmpl(out, src->inclusive ? "({a}range_len - 1u)); }\n" : "{a}range_len); }\n",
                     NULL, NULL, prefix, NULL);
    }
    mb_ci_buf_put_indent(out, indent);
    mb_ci_buf_puts(out, "}\n");
    free(prefix);
}

/* Pre-loop state declarations for a node and all its sub-pipelines */
static void ci_emit_node_decls(const CiEmitNode *node, MbCiBuf *out, uint32_t indent) {
    const MbIterPipeline *pipe = node->pipe;
    const MbIterSource *src = &pipe->source;
    uint32_t uid = node->uid;
    size_t i;

    /* 1. Source state */
    switch (src->kind) {
    case MB_ITER_SRC_SLICE:
    case MB_ITER_SRC_SLICE_MUT:
        mb_ci_buf_put_indent(out, indent);
        if (src->kind == MB_ITER_SRC_SLICE) {
            mb_ci_buf_puts(out, "const ");
        }
        mb_ci_buf_puts(out, src->elem_c_type);
        mb_ci_buf_puts(out, " *");
        ci_put_uid_prefix(out, uid);
        mb_ci_buf_puts(out, "ptr = (");
        mb_ci_buf_puts(out, src->ptr_expr);
        mb_ci_buf_puts(out, ");\n");

        mb_ci_buf_put_indent(out, indent);
        mb_ci_buf_puts(out, "size_t ");
        ci_put_uid_prefix(out, uid);
        mb_ci_buf_puts(out, "len = (size_t)(");
        mb_ci_buf_puts(out, src->len_expr);
        mb_ci_buf_puts(out, ");\n");

        mb_ci_buf_put_indent(out, indent);
        mb_ci_buf_puts(out, "size_t ");
        ci_put_uid_prefix(out, uid);
        if (!pipe->source_rev) {
            mb_ci_buf_puts(out, "idx = 0u;\n");
        } else {
            mb_ci_buf_puts(out, "idx = ");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "len;\n");
        }
        break;

    case MB_ITER_SRC_RANGE:
        mb_ci_buf_put_indent(out, indent);
        mb_ci_buf_puts(out, src->elem_c_type);
        mb_ci_buf_putc(out, ' ');
        ci_put_uid_prefix(out, uid);
        mb_ci_buf_puts(out, "start = (");
        mb_ci_buf_puts(out, src->elem_c_type);
        mb_ci_buf_puts(out, ")(");
        mb_ci_buf_puts(out, src->start_expr);
        mb_ci_buf_puts(out, ");\n");

        mb_ci_buf_put_indent(out, indent);
        mb_ci_buf_puts(out, src->elem_c_type);
        mb_ci_buf_putc(out, ' ');
        ci_put_uid_prefix(out, uid);
        mb_ci_buf_puts(out, "end = (");
        mb_ci_buf_puts(out, src->elem_c_type);
        mb_ci_buf_puts(out, ")(");
        mb_ci_buf_puts(out, src->end_expr);
        mb_ci_buf_puts(out, ");\n");

        mb_ci_buf_put_indent(out, indent);
        mb_ci_buf_puts(out, src->elem_c_type);
        mb_ci_buf_putc(out, ' ');
        ci_put_uid_prefix(out, uid);
        if (!pipe->source_rev) {
            mb_ci_buf_puts(out, "cur = ");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "start;\n");
        } else {
            mb_ci_buf_puts(out, "cur = ");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "end;\n");
        }
        if (src->inclusive) {
            mb_ci_buf_put_indent(out, indent);
            mb_ci_buf_puts(out, "bool ");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "done = (");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "start > ");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "end);\n");
        }
        if (node->need_source_len) {
            ci_emit_range_len(node, out, indent);
        }
        break;

    case MB_ITER_SRC_CHUNKS_EXACT:
    case MB_ITER_SRC_CHUNKS_EXACT_MUT:
        mb_ci_buf_put_indent(out, indent);
        if (src->kind == MB_ITER_SRC_CHUNKS_EXACT) {
            mb_ci_buf_puts(out, "const ");
        }
        mb_ci_buf_puts(out, src->elem_c_type);
        mb_ci_buf_puts(out, " *");
        ci_put_uid_prefix(out, uid);
        mb_ci_buf_puts(out, "ptr = (");
        mb_ci_buf_puts(out, src->ptr_expr);
        mb_ci_buf_puts(out, ");\n");

        mb_ci_buf_put_indent(out, indent);
        mb_ci_buf_puts(out, "size_t ");
        ci_put_uid_prefix(out, uid);
        mb_ci_buf_puts(out, "csize = (size_t)(");
        mb_ci_buf_puts(out, src->size_expr);
        mb_ci_buf_puts(out, ");\n");

        mb_ci_buf_put_indent(out, indent);
        mb_ci_buf_puts(out, "size_t ");
        ci_put_uid_prefix(out, uid);
        mb_ci_buf_puts(out, "count = (");
        ci_put_uid_prefix(out, uid);
        mb_ci_buf_puts(out, "csize > 0u) ? ((size_t)(");
        mb_ci_buf_puts(out, src->len_expr);
        mb_ci_buf_puts(out, ") / ");
        ci_put_uid_prefix(out, uid);
        mb_ci_buf_puts(out, "csize) : 0u;\n");

        mb_ci_buf_put_indent(out, indent);
        mb_ci_buf_puts(out, "size_t ");
        ci_put_uid_prefix(out, uid);
        if (!pipe->source_rev) {
            mb_ci_buf_puts(out, "idx = 0u;\n");
        } else {
            mb_ci_buf_puts(out, "idx = ");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "count;\n");
        }
        break;

    case MB_ITER_SRC_WINDOWS:
        mb_ci_buf_put_indent(out, indent);
        mb_ci_buf_puts(out, "const ");
        mb_ci_buf_puts(out, src->elem_c_type);
        mb_ci_buf_puts(out, " *");
        ci_put_uid_prefix(out, uid);
        mb_ci_buf_puts(out, "ptr = (");
        mb_ci_buf_puts(out, src->ptr_expr);
        mb_ci_buf_puts(out, ");\n");

        mb_ci_buf_put_indent(out, indent);
        mb_ci_buf_puts(out, "size_t ");
        ci_put_uid_prefix(out, uid);
        mb_ci_buf_puts(out, "wsize = (size_t)(");
        mb_ci_buf_puts(out, src->size_expr);
        mb_ci_buf_puts(out, ");\n");

        mb_ci_buf_put_indent(out, indent);
        mb_ci_buf_puts(out, "size_t ");
        ci_put_uid_prefix(out, uid);
        mb_ci_buf_puts(out, "slen = (size_t)(");
        mb_ci_buf_puts(out, src->len_expr);
        mb_ci_buf_puts(out, ");\n");

        mb_ci_buf_put_indent(out, indent);
        mb_ci_buf_puts(out, "size_t ");
        ci_put_uid_prefix(out, uid);
        mb_ci_buf_puts(out, "count = (");
        ci_put_uid_prefix(out, uid);
        mb_ci_buf_puts(out, "wsize > 0u && ");
        ci_put_uid_prefix(out, uid);
        mb_ci_buf_puts(out, "slen >= ");
        ci_put_uid_prefix(out, uid);
        mb_ci_buf_puts(out, "wsize) ? (");
        ci_put_uid_prefix(out, uid);
        mb_ci_buf_puts(out, "slen - ");
        ci_put_uid_prefix(out, uid);
        mb_ci_buf_puts(out, "wsize + 1u) : 0u;\n");

        mb_ci_buf_put_indent(out, indent);
        mb_ci_buf_puts(out, "size_t ");
        ci_put_uid_prefix(out, uid);
        if (!pipe->source_rev) {
            mb_ci_buf_puts(out, "idx = 0u;\n");
        } else {
            mb_ci_buf_puts(out, "idx = ");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "count;\n");
        }
        break;

    case MB_ITER_SRC_STR_BYTES:
        mb_ci_buf_put_indent(out, indent);
        mb_ci_buf_puts(out, "const uint8_t *");
        ci_put_uid_prefix(out, uid);
        mb_ci_buf_puts(out, "ptr = (const uint8_t *)(");
        mb_ci_buf_puts(out, src->ptr_expr);
        mb_ci_buf_puts(out, ");\n");

        mb_ci_buf_put_indent(out, indent);
        mb_ci_buf_puts(out, "size_t ");
        ci_put_uid_prefix(out, uid);
        mb_ci_buf_puts(out, "len = (size_t)(");
        mb_ci_buf_puts(out, src->len_expr);
        mb_ci_buf_puts(out, ");\n");

        mb_ci_buf_put_indent(out, indent);
        mb_ci_buf_puts(out, "size_t ");
        ci_put_uid_prefix(out, uid);
        if (!pipe->source_rev) {
            mb_ci_buf_puts(out, "idx = 0u;\n");
        } else {
            mb_ci_buf_puts(out, "idx = ");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "len;\n");
        }
        break;

    case MB_ITER_SRC_STR_CHARS:
        mb_ci_buf_put_indent(out, indent);
        mb_ci_buf_puts(out, "const uint8_t *");
        ci_put_uid_prefix(out, uid);
        mb_ci_buf_puts(out, "ptr = (const uint8_t *)(");
        mb_ci_buf_puts(out, src->ptr_expr);
        mb_ci_buf_puts(out, ");\n");

        mb_ci_buf_put_indent(out, indent);
        mb_ci_buf_puts(out, "size_t ");
        ci_put_uid_prefix(out, uid);
        mb_ci_buf_puts(out, "len = (size_t)(");
        mb_ci_buf_puts(out, src->len_expr);
        mb_ci_buf_puts(out, ");\n");

        mb_ci_buf_put_indent(out, indent);
        mb_ci_buf_puts(out, "size_t ");
        ci_put_uid_prefix(out, uid);
        if (!pipe->source_rev) {
            mb_ci_buf_puts(out, "pos = 0u;\n");
        } else {
            mb_ci_buf_puts(out, "end = ");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "len;\n");
        }
        break;

    case MB_ITER_SRC_REPEAT:
    case MB_ITER_SRC_ONCE:
        /* Initialization also works for struct values, which C99 cannot cast. */
        mb_ci_buf_put_indent(out, indent);
        mb_ci_buf_puts(out, src->elem_c_type);
        mb_ci_buf_putc(out, ' ');
        ci_put_uid_prefix(out, uid);
        mb_ci_buf_puts(out, src->kind == MB_ITER_SRC_REPEAT ? "rep_val = (" : "once_val = (");
        mb_ci_buf_puts(out, src->val_expr);
        mb_ci_buf_puts(out, ");\n");
        if (src->kind == MB_ITER_SRC_REPEAT) {
            break;
        }

        mb_ci_buf_put_indent(out, indent);
        mb_ci_buf_puts(out, "bool ");
        ci_put_uid_prefix(out, uid);
        mb_ci_buf_puts(out, "once_done = false;\n");
        break;

    case MB_ITER_SRC_CUSTOM:
        mb_ci_buf_put_indent(out, indent);
        mb_ci_buf_puts(out, src->state_c_type);
        mb_ci_buf_putc(out, ' ');
        ci_put_uid_prefix(out, uid);
        mb_ci_buf_puts(out, "state = ");
        mb_ci_buf_puts(out, src->val_expr);
        mb_ci_buf_puts(out, ";\n");
        break;

    case MB_ITER_SRC_NONE:
        break;
    }

    /* 2. Adapter states (and recursively child pipelines) */
    for (i = 0u; i < pipe->adapter_count; i += 1u) {
        const MbIterAdapter *a = &pipe->adapters[i];
        const CiEmitNode *child = (node->child_nodes != NULL) ? node->child_nodes[i] : NULL;

        if (child != NULL) {
            ci_emit_node_decls(child, out, indent);
        }

        switch (a->kind) {
        case MB_ITER_ADAPT_ENUMERATE:
            mb_ci_buf_put_indent(out, indent);
            mb_ci_buf_puts(out, "size_t ");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_putc(out, 's');
            mb_ci_buf_put_u64(out, (uint64_t)i);
            if (!a->stage_rev) {
                mb_ci_buf_puts(out, "_enum = 0u;\n");
            } else {
                mb_ci_buf_puts(out, "_enum = ");
                ci_emit_exact_len_expr(node, i, out);
                mb_ci_buf_puts(out, ";\n");
            }
            break;

        case MB_ITER_ADAPT_TAKE:
            if (node->need_elen[i] && i == 0u && src->kind == MB_ITER_SRC_RANGE) {
                mb_ci_buf_put_indent(out, indent);
                mb_ci_buf_puts(out, "size_t ");
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_puts(out, "s0_elen = ");
                ci_emit_exact_len_expr(node, i, out);
                mb_ci_buf_puts(out, ";\n");
            } else if (node->need_elen[i]) {
                mb_ci_buf_put_indent(out, indent);
                mb_ci_buf_puts(out, "size_t ");
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_putc(out, 's');
                mb_ci_buf_put_u64(out, (uint64_t)i);
                mb_ci_buf_puts(out, "_in_len = ");
                ci_emit_exact_len_expr(node, i, out);
                mb_ci_buf_puts(out, ";\n");

                mb_ci_buf_put_indent(out, indent);
                mb_ci_buf_puts(out, "size_t ");
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_putc(out, 's');
                mb_ci_buf_put_u64(out, (uint64_t)i);
                mb_ci_buf_puts(out, "_lim = (size_t)(");
                mb_ci_buf_puts(out, a->count_expr);
                mb_ci_buf_puts(out, ");\n");

                mb_ci_buf_put_indent(out, indent);
                mb_ci_buf_puts(out, "size_t ");
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_putc(out, 's');
                mb_ci_buf_put_u64(out, (uint64_t)i);
                mb_ci_buf_puts(out, "_elen = (");
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_putc(out, 's');
                mb_ci_buf_put_u64(out, (uint64_t)i);
                mb_ci_buf_puts(out, "_in_len < ");
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_putc(out, 's');
                mb_ci_buf_put_u64(out, (uint64_t)i);
                mb_ci_buf_puts(out, "_lim) ? ");
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_putc(out, 's');
                mb_ci_buf_put_u64(out, (uint64_t)i);
                mb_ci_buf_puts(out, "_in_len : ");
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_putc(out, 's');
                mb_ci_buf_put_u64(out, (uint64_t)i);
                mb_ci_buf_puts(out, "_lim;\n");
            }
            if (!a->stage_rev) {
                mb_ci_buf_put_indent(out, indent);
                mb_ci_buf_puts(out, "size_t ");
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_putc(out, 's');
                mb_ci_buf_put_u64(out, (uint64_t)i);
                if (node->need_elen[i]) {
                    mb_ci_buf_puts(out, "_rem = ");
                    ci_put_uid_prefix(out, uid);
                    mb_ci_buf_putc(out, 's');
                    mb_ci_buf_put_u64(out, (uint64_t)i);
                    mb_ci_buf_puts(out, "_lim;\n");
                } else {
                    mb_ci_buf_puts(out, "_rem = (size_t)(");
                    mb_ci_buf_puts(out, a->count_expr);
                    mb_ci_buf_puts(out, ");\n");
                }
            } else if (i != 0u || src->kind != MB_ITER_SRC_RANGE) {
                /* Reversed Take(n) skips (in_len - min(in_len, n)) items from the back */
                mb_ci_buf_put_indent(out, indent);
                mb_ci_buf_puts(out, "size_t ");
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_putc(out, 's');
                mb_ci_buf_put_u64(out, (uint64_t)i);
                mb_ci_buf_puts(out, "_rdrop = ");
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_putc(out, 's');
                mb_ci_buf_put_u64(out, (uint64_t)i);
                mb_ci_buf_puts(out, "_in_len - ");
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_putc(out, 's');
                mb_ci_buf_put_u64(out, (uint64_t)i);
                mb_ci_buf_puts(out, "_elen;\n");
            }
            break;

        case MB_ITER_ADAPT_SKIP:
            if (node->need_elen[i]) {
                mb_ci_buf_put_indent(out, indent);
                mb_ci_buf_puts(out, "size_t ");
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_putc(out, 's');
                mb_ci_buf_put_u64(out, (uint64_t)i);
                mb_ci_buf_puts(out, "_in_len = ");
                ci_emit_exact_len_expr(node, i, out);
                mb_ci_buf_puts(out, ";\n");

                mb_ci_buf_put_indent(out, indent);
                mb_ci_buf_puts(out, "size_t ");
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_putc(out, 's');
                mb_ci_buf_put_u64(out, (uint64_t)i);
                mb_ci_buf_puts(out, "_sk = (size_t)(");
                mb_ci_buf_puts(out, a->count_expr);
                mb_ci_buf_puts(out, ");\n");

                mb_ci_buf_put_indent(out, indent);
                mb_ci_buf_puts(out, "size_t ");
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_putc(out, 's');
                mb_ci_buf_put_u64(out, (uint64_t)i);
                mb_ci_buf_puts(out, "_elen = (");
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_putc(out, 's');
                mb_ci_buf_put_u64(out, (uint64_t)i);
                mb_ci_buf_puts(out, "_in_len > ");
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_putc(out, 's');
                mb_ci_buf_put_u64(out, (uint64_t)i);
                mb_ci_buf_puts(out, "_sk) ? (");
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_putc(out, 's');
                mb_ci_buf_put_u64(out, (uint64_t)i);
                mb_ci_buf_puts(out, "_in_len - ");
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_putc(out, 's');
                mb_ci_buf_put_u64(out, (uint64_t)i);
                mb_ci_buf_puts(out, "_sk) : 0u;\n");
            }
            if (!a->stage_rev) {
                mb_ci_buf_put_indent(out, indent);
                mb_ci_buf_puts(out, "size_t ");
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_putc(out, 's');
                mb_ci_buf_put_u64(out, (uint64_t)i);
                mb_ci_buf_puts(out, "_skip = (size_t)(");
                mb_ci_buf_puts(out, a->count_expr);
                mb_ci_buf_puts(out, ");\n");
            } else {
                /* Reversed Skip(n) takes max(in_len - n, 0) items from the back */
                mb_ci_buf_put_indent(out, indent);
                mb_ci_buf_puts(out, "size_t ");
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_putc(out, 's');
                mb_ci_buf_put_u64(out, (uint64_t)i);
                mb_ci_buf_puts(out, "_rtake = ");
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_putc(out, 's');
                mb_ci_buf_put_u64(out, (uint64_t)i);
                mb_ci_buf_puts(out, "_elen;\n");
            }
            break;

        case MB_ITER_ADAPT_SKIP_WHILE:
            mb_ci_buf_put_indent(out, indent);
            mb_ci_buf_puts(out, "bool ");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_putc(out, 's');
            mb_ci_buf_put_u64(out, (uint64_t)i);
            mb_ci_buf_puts(out, "_sw_done = false;\n");
            break;

        case MB_ITER_ADAPT_STEP_BY:
            mb_ci_buf_put_indent(out, indent);
            mb_ci_buf_puts(out, "size_t ");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_putc(out, 's');
            mb_ci_buf_put_u64(out, (uint64_t)i);
            mb_ci_buf_puts(out, "_step = (size_t)(");
            mb_ci_buf_puts(out, a->count_expr);
            mb_ci_buf_puts(out, ");\n");

            if (node->need_elen[i] || a->stage_rev) {
                mb_ci_buf_put_indent(out, indent);
                mb_ci_buf_puts(out, "size_t ");
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_putc(out, 's');
                mb_ci_buf_put_u64(out, (uint64_t)i);
                mb_ci_buf_puts(out, "_in_len = ");
                ci_emit_exact_len_expr(node, i, out);
                mb_ci_buf_puts(out, ";\n");
            }

            if (node->need_elen[i]) {
                mb_ci_buf_put_indent(out, indent);
                mb_ci_buf_puts(out, "size_t ");
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_putc(out, 's');
                mb_ci_buf_put_u64(out, (uint64_t)i);
                mb_ci_buf_puts(out, "_elen = (");
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_putc(out, 's');
                mb_ci_buf_put_u64(out, (uint64_t)i);
                mb_ci_buf_puts(out, "_in_len == 0u || ");
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_putc(out, 's');
                mb_ci_buf_put_u64(out, (uint64_t)i);
                mb_ci_buf_puts(out, "_step == 0u) ? 0u : (((");
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_putc(out, 's');
                mb_ci_buf_put_u64(out, (uint64_t)i);
                mb_ci_buf_puts(out, "_in_len - 1u) / ");
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_putc(out, 's');
                mb_ci_buf_put_u64(out, (uint64_t)i);
                mb_ci_buf_puts(out, "_step) + 1u);\n");
            }

            mb_ci_buf_put_indent(out, indent);
            mb_ci_buf_puts(out, "size_t ");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_putc(out, 's');
            mb_ci_buf_put_u64(out, (uint64_t)i);
            if (!a->stage_rev) {
                mb_ci_buf_puts(out, "_wait = 0u;\n");
            } else {
                mb_ci_buf_puts(out, "_wait = (");
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_putc(out, 's');
                mb_ci_buf_put_u64(out, (uint64_t)i);
                mb_ci_buf_puts(out, "_in_len == 0u || ");
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_putc(out, 's');
                mb_ci_buf_put_u64(out, (uint64_t)i);
                mb_ci_buf_puts(out, "_step == 0u) ? 0u : ((");
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_putc(out, 's');
                mb_ci_buf_put_u64(out, (uint64_t)i);
                mb_ci_buf_puts(out, "_in_len - 1u) % ");
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_putc(out, 's');
                mb_ci_buf_put_u64(out, (uint64_t)i);
                mb_ci_buf_puts(out, "_step);\n");
            }
            break;

        case MB_ITER_ADAPT_ZIP:
            if (node->need_elen[i]) {
                mb_ci_buf_put_indent(out, indent);
                mb_ci_buf_puts(out, "size_t ");
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_putc(out, 's');
                mb_ci_buf_put_u64(out, (uint64_t)i);
                mb_ci_buf_puts(out, "_la = ");
                ci_emit_exact_len_expr(node, i, out);
                mb_ci_buf_puts(out, ";\n");

                mb_ci_buf_put_indent(out, indent);
                mb_ci_buf_puts(out, "size_t ");
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_putc(out, 's');
                mb_ci_buf_put_u64(out, (uint64_t)i);
                mb_ci_buf_puts(out, "_lb = ");
                ci_emit_exact_len_expr(child, child->pipe->adapter_count, out);
                mb_ci_buf_puts(out, ";\n");

                mb_ci_buf_put_indent(out, indent);
                mb_ci_buf_puts(out, "size_t ");
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_putc(out, 's');
                mb_ci_buf_put_u64(out, (uint64_t)i);
                mb_ci_buf_puts(out, "_elen = (");
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_putc(out, 's');
                mb_ci_buf_put_u64(out, (uint64_t)i);
                mb_ci_buf_puts(out, "_la < ");
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_putc(out, 's');
                mb_ci_buf_put_u64(out, (uint64_t)i);
                mb_ci_buf_puts(out, "_lb) ? ");
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_putc(out, 's');
                mb_ci_buf_put_u64(out, (uint64_t)i);
                mb_ci_buf_puts(out, "_la : ");
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_putc(out, 's');
                mb_ci_buf_put_u64(out, (uint64_t)i);
                mb_ci_buf_puts(out, "_lb;\n");
            }
            if (a->stage_rev) {
                mb_ci_buf_put_indent(out, indent);
                mb_ci_buf_puts(out, "size_t ");
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_putc(out, 's');
                mb_ci_buf_put_u64(out, (uint64_t)i);
                mb_ci_buf_puts(out, "_drop_a = ");
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_putc(out, 's');
                mb_ci_buf_put_u64(out, (uint64_t)i);
                mb_ci_buf_puts(out, "_la - ");
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_putc(out, 's');
                mb_ci_buf_put_u64(out, (uint64_t)i);
                mb_ci_buf_puts(out, "_elen;\n");

                mb_ci_buf_put_indent(out, indent);
                mb_ci_buf_puts(out, "size_t ");
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_putc(out, 's');
                mb_ci_buf_put_u64(out, (uint64_t)i);
                mb_ci_buf_puts(out, "_drop_b = ");
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_putc(out, 's');
                mb_ci_buf_put_u64(out, (uint64_t)i);
                mb_ci_buf_puts(out, "_lb - ");
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_putc(out, 's');
                mb_ci_buf_put_u64(out, (uint64_t)i);
                mb_ci_buf_puts(out, "_elen;\n");
            }
            break;

        case MB_ITER_ADAPT_CHAIN:
            if (node->need_elen[i]) {
                mb_ci_buf_put_indent(out, indent);
                mb_ci_buf_puts(out, "size_t ");
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_putc(out, 's');
                mb_ci_buf_put_u64(out, (uint64_t)i);
                mb_ci_buf_puts(out, "_elen = ");
                ci_emit_exact_len_expr(node, i, out);
                mb_ci_buf_puts(out, ";\n");
                mb_ci_buf_put_indent(out, indent);
                mb_ci_buf_puts(out, "if (");
                ci_emit_exact_len_expr(child, child->pipe->adapter_count, out);
                mb_ci_buf_puts(out, " > SIZE_MAX - ");
                ci_emit_exact_len_expr(node, i + 1u, out);
                mb_ci_buf_puts(out, ci_length_overflow);
                mb_ci_buf_put_indent(out, indent);
                ci_emit_exact_len_expr(node, i + 1u, out);
                mb_ci_buf_puts(out, " += ");
                ci_emit_exact_len_expr(child, child->pipe->adapter_count, out);
                mb_ci_buf_puts(out, ";\n");
            }
            mb_ci_buf_put_indent(out, indent);
            mb_ci_buf_puts(out, "uint8_t ");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_putc(out, 's');
            mb_ci_buf_put_u64(out, (uint64_t)i);
            mb_ci_buf_puts(out, "_phase = 0u;\n");
            break;

        case MB_ITER_ADAPT_MAP:
        case MB_ITER_ADAPT_FILTER:
        case MB_ITER_ADAPT_FILTER_MAP:
        case MB_ITER_ADAPT_TAKE_WHILE:
        case MB_ITER_ADAPT_REV:
        case MB_ITER_ADAPT_COPIED:
        case MB_ITER_ADAPT_CLONED:
            break;
        }
    }
}

/* Determine C99 item type leaving stage `end_idx` (0 = source output) */
static const char *ci_item_type_at(const MbIterPipeline *pipe, size_t end_idx) {
    const char *cur = pipe->source.yield_c_type;
    size_t i;
    for (i = 0u; i < end_idx && i < pipe->adapter_count; i += 1u) {
        if (pipe->adapters[i].out_c_type != NULL && pipe->adapters[i].out_c_type[0] != '\0') {
            cur = pipe->adapters[i].out_c_type;
        }
    }
    return cur;
}

/* Emit pulling one raw item from `node->pipe->source` into `out_var` (already declared or declared here) */
static void ci_emit_source_pull(const CiEmitNode *node,
                                const char *out_var,
                                bool declare_var,
                                const char *on_exhaust,
                                MbCiBuf *out,
                                uint32_t indent) {
    const MbIterPipeline *pipe = node->pipe;
    const MbIterSource *src = &pipe->source;
    uint32_t uid = node->uid;

    switch (src->kind) {
    case MB_ITER_SRC_SLICE:
    case MB_ITER_SRC_SLICE_MUT:
        mb_ci_buf_put_indent(out, indent);
        if (!pipe->source_rev) {
            mb_ci_buf_puts(out, "if (");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "idx >= ");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "len) { ");
            mb_ci_buf_puts(out, on_exhaust);
            mb_ci_buf_puts(out, " }\n");

            mb_ci_buf_put_indent(out, indent);
            if (declare_var) {
                mb_ci_buf_puts(out, src->yield_c_type);
                mb_ci_buf_putc(out, ' ');
            }
            mb_ci_buf_puts(out, out_var);
            mb_ci_buf_puts(out, " = ");
            if (src->yield_ptr) {
                mb_ci_buf_puts(out, "&");
            }
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "ptr[");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "idx];\n");

            mb_ci_buf_put_indent(out, indent);
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "idx += 1u;\n");
        } else {
            mb_ci_buf_puts(out, "if (");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "idx == 0u) { ");
            mb_ci_buf_puts(out, on_exhaust);
            mb_ci_buf_puts(out, " }\n");

            mb_ci_buf_put_indent(out, indent);
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "idx -= 1u;\n");

            mb_ci_buf_put_indent(out, indent);
            if (declare_var) {
                mb_ci_buf_puts(out, src->yield_c_type);
                mb_ci_buf_putc(out, ' ');
            }
            mb_ci_buf_puts(out, out_var);
            mb_ci_buf_puts(out, " = ");
            if (src->yield_ptr) {
                mb_ci_buf_puts(out, "&");
            }
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "ptr[");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "idx];\n");
        }
        break;

    case MB_ITER_SRC_RANGE:
        if (!src->inclusive) {
            if (!pipe->source_rev) {
                mb_ci_buf_put_indent(out, indent);
                mb_ci_buf_puts(out, "if (");
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_puts(out, "cur >= ");
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_puts(out, "end) { ");
                mb_ci_buf_puts(out, on_exhaust);
                mb_ci_buf_puts(out, " }\n");

                mb_ci_buf_put_indent(out, indent);
                if (declare_var) {
                    mb_ci_buf_puts(out, src->yield_c_type);
                    mb_ci_buf_putc(out, ' ');
                }
                mb_ci_buf_puts(out, out_var);
                mb_ci_buf_puts(out, " = ");
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_puts(out, "cur;\n");

                mb_ci_buf_put_indent(out, indent);
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_puts(out, "cur = (");
                mb_ci_buf_puts(out, src->elem_c_type);
                mb_ci_buf_puts(out, ")(");
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_puts(out, "cur + (");
                mb_ci_buf_puts(out, src->elem_c_type);
                mb_ci_buf_puts(out, ")1);\n");
            } else {
                mb_ci_buf_put_indent(out, indent);
                mb_ci_buf_puts(out, "if (");
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_puts(out, "cur <= ");
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_puts(out, "start) { ");
                mb_ci_buf_puts(out, on_exhaust);
                mb_ci_buf_puts(out, " }\n");

                mb_ci_buf_put_indent(out, indent);
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_puts(out, "cur = (");
                mb_ci_buf_puts(out, src->elem_c_type);
                mb_ci_buf_puts(out, ")(");
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_puts(out, "cur - (");
                mb_ci_buf_puts(out, src->elem_c_type);
                mb_ci_buf_puts(out, ")1);\n");

                mb_ci_buf_put_indent(out, indent);
                if (declare_var) {
                    mb_ci_buf_puts(out, src->yield_c_type);
                    mb_ci_buf_putc(out, ' ');
                }
                mb_ci_buf_puts(out, out_var);
                mb_ci_buf_puts(out, " = ");
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_puts(out, "cur;\n");
            }
        } else {
            mb_ci_buf_put_indent(out, indent);
            mb_ci_buf_puts(out, "if (");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "done) { ");
            mb_ci_buf_puts(out, on_exhaust);
            mb_ci_buf_puts(out, " }\n");

            mb_ci_buf_put_indent(out, indent);
            if (declare_var) {
                mb_ci_buf_puts(out, src->yield_c_type);
                mb_ci_buf_putc(out, ' ');
            }
            mb_ci_buf_puts(out, out_var);
            mb_ci_buf_puts(out, " = ");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "cur;\n");

            mb_ci_buf_put_indent(out, indent);
            mb_ci_buf_puts(out, "if (");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "cur == ");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, pipe->source_rev ? "start) { " : "end) { ");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "done = true; } else { ");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "cur = (");
            mb_ci_buf_puts(out, src->elem_c_type);
            mb_ci_buf_puts(out, ")(");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, pipe->source_rev ? "cur - (" : "cur + (");
            mb_ci_buf_puts(out, src->elem_c_type);
            mb_ci_buf_puts(out, ")1); }\n");
        }
        break;

    case MB_ITER_SRC_CHUNKS_EXACT:
    case MB_ITER_SRC_CHUNKS_EXACT_MUT:
        mb_ci_buf_put_indent(out, indent);
        if (!pipe->source_rev) {
            mb_ci_buf_puts(out, "if (");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "idx >= ");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "count) { ");
            mb_ci_buf_puts(out, on_exhaust);
            mb_ci_buf_puts(out, " }\n");

            mb_ci_buf_put_indent(out, indent);
            if (declare_var) {
                mb_ci_buf_puts(out, src->yield_c_type);
                mb_ci_buf_putc(out, ' ');
            }
            mb_ci_buf_puts(out, out_var);
            mb_ci_buf_puts(out, " = ");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "ptr + (");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "idx * ");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "csize);\n");

            mb_ci_buf_put_indent(out, indent);
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "idx += 1u;\n");
        } else {
            mb_ci_buf_puts(out, "if (");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "idx == 0u) { ");
            mb_ci_buf_puts(out, on_exhaust);
            mb_ci_buf_puts(out, " }\n");

            mb_ci_buf_put_indent(out, indent);
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "idx -= 1u;\n");

            mb_ci_buf_put_indent(out, indent);
            if (declare_var) {
                mb_ci_buf_puts(out, src->yield_c_type);
                mb_ci_buf_putc(out, ' ');
            }
            mb_ci_buf_puts(out, out_var);
            mb_ci_buf_puts(out, " = ");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "ptr + (");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "idx * ");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "csize);\n");
        }
        break;

    case MB_ITER_SRC_WINDOWS:
        mb_ci_buf_put_indent(out, indent);
        if (!pipe->source_rev) {
            mb_ci_buf_puts(out, "if (");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "idx >= ");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "count) { ");
            mb_ci_buf_puts(out, on_exhaust);
            mb_ci_buf_puts(out, " }\n");

            mb_ci_buf_put_indent(out, indent);
            if (declare_var) {
                mb_ci_buf_puts(out, src->yield_c_type);
                mb_ci_buf_putc(out, ' ');
            }
            mb_ci_buf_puts(out, out_var);
            mb_ci_buf_puts(out, " = ");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "ptr + ");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "idx;\n");

            mb_ci_buf_put_indent(out, indent);
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "idx += 1u;\n");
        } else {
            mb_ci_buf_puts(out, "if (");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "idx == 0u) { ");
            mb_ci_buf_puts(out, on_exhaust);
            mb_ci_buf_puts(out, " }\n");

            mb_ci_buf_put_indent(out, indent);
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "idx -= 1u;\n");

            mb_ci_buf_put_indent(out, indent);
            if (declare_var) {
                mb_ci_buf_puts(out, src->yield_c_type);
                mb_ci_buf_putc(out, ' ');
            }
            mb_ci_buf_puts(out, out_var);
            mb_ci_buf_puts(out, " = ");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "ptr + ");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "idx;\n");
        }
        break;

    case MB_ITER_SRC_STR_BYTES:
        mb_ci_buf_put_indent(out, indent);
        if (!pipe->source_rev) {
            mb_ci_buf_puts(out, "if (");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "idx >= ");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "len) { ");
            mb_ci_buf_puts(out, on_exhaust);
            mb_ci_buf_puts(out, " }\n");

            mb_ci_buf_put_indent(out, indent);
            if (declare_var) {
                mb_ci_buf_puts(out, "uint8_t ");
            }
            mb_ci_buf_puts(out, out_var);
            mb_ci_buf_puts(out, " = ");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "ptr[");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "idx];\n");

            mb_ci_buf_put_indent(out, indent);
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "idx += 1u;\n");
        } else {
            mb_ci_buf_puts(out, "if (");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "idx == 0u) { ");
            mb_ci_buf_puts(out, on_exhaust);
            mb_ci_buf_puts(out, " }\n");

            mb_ci_buf_put_indent(out, indent);
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "idx -= 1u;\n");

            mb_ci_buf_put_indent(out, indent);
            if (declare_var) {
                mb_ci_buf_puts(out, "uint8_t ");
            }
            mb_ci_buf_puts(out, out_var);
            mb_ci_buf_puts(out, " = ");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "ptr[");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "idx];\n");
        }
        break;

    case MB_ITER_SRC_STR_CHARS:
        if (!pipe->source_rev) {
            mb_ci_buf_put_indent(out, indent);
            mb_ci_buf_puts(out, "if (");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "pos >= ");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "len) { ");
            mb_ci_buf_puts(out, on_exhaust);
            mb_ci_buf_puts(out, " }\n");

            mb_ci_buf_put_indent(out, indent);
            if (declare_var) {
                mb_ci_buf_puts(out, "uint32_t ");
            }
            mb_ci_buf_puts(out, out_var);
            mb_ci_buf_puts(out, " = 0u;\n");

            mb_ci_buf_put_indent(out, indent);
            mb_ci_buf_puts(out, "{\n");
            mb_ci_buf_put_indent(out, indent + 1u);
            mb_ci_buf_puts(out, "uint8_t __b0 = ");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "ptr[");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "pos];\n");

            mb_ci_buf_put_indent(out, indent + 1u);
            mb_ci_buf_puts(out, "if (__b0 < 0x80u) {\n");
            mb_ci_buf_put_indent(out, indent + 2u);
            mb_ci_buf_puts(out, out_var);
            mb_ci_buf_puts(out, " = (uint32_t)__b0;\n");
            mb_ci_buf_put_indent(out, indent + 2u);
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "pos += 1u;\n");

            mb_ci_buf_put_indent(out, indent + 1u);
            mb_ci_buf_puts(out, "} else if ((__b0 & 0xE0u) == 0xC0u && (");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "len - ");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "pos) >= 2u) {\n");
            mb_ci_buf_put_indent(out, indent + 2u);
            mb_ci_buf_puts(out, out_var);
            mb_ci_buf_puts(out, " = (((uint32_t)(__b0 & 0x1Fu)) << 6u) | (uint32_t)(");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "ptr[");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "pos + 1u] & 0x3Fu);\n");
            mb_ci_buf_put_indent(out, indent + 2u);
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "pos += 2u;\n");

            mb_ci_buf_put_indent(out, indent + 1u);
            mb_ci_buf_puts(out, "} else if ((__b0 & 0xF0u) == 0xE0u && (");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "len - ");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "pos) >= 3u) {\n");
            mb_ci_buf_put_indent(out, indent + 2u);
            mb_ci_buf_puts(out, out_var);
            mb_ci_buf_puts(out, " = (((uint32_t)(__b0 & 0x0Fu)) << 12u) | (((uint32_t)(");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "ptr[");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "pos + 1u] & 0x3Fu)) << 6u) | (uint32_t)(");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "ptr[");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "pos + 2u] & 0x3Fu);\n");
            mb_ci_buf_put_indent(out, indent + 2u);
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "pos += 3u;\n");

            mb_ci_buf_put_indent(out, indent + 1u);
            mb_ci_buf_puts(out, "} else if ((__b0 & 0xF8u) == 0xF0u && (");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "len - ");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "pos) >= 4u) {\n");
            mb_ci_buf_put_indent(out, indent + 2u);
            mb_ci_buf_puts(out, out_var);
            mb_ci_buf_puts(out, " = (((uint32_t)(__b0 & 0x07u)) << 18u) | (((uint32_t)(");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "ptr[");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "pos + 1u] & 0x3Fu)) << 12u) | (((uint32_t)(");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "ptr[");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "pos + 2u] & 0x3Fu)) << 6u) | (uint32_t)(");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "ptr[");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "pos + 3u] & 0x3Fu);\n");
            mb_ci_buf_put_indent(out, indent + 2u);
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "pos += 4u;\n");

            mb_ci_buf_put_indent(out, indent + 1u);
            mb_ci_buf_puts(out, "} else {\n");
            mb_ci_buf_put_indent(out, indent + 2u);
            mb_ci_buf_puts(out, out_var);
            mb_ci_buf_puts(out, " = UINT32_C(0xFFFD);\n");
            mb_ci_buf_put_indent(out, indent + 2u);
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "pos += 1u;\n");
            mb_ci_buf_put_indent(out, indent + 1u);
            mb_ci_buf_puts(out, "}\n");
            mb_ci_buf_put_indent(out, indent);
            mb_ci_buf_puts(out, "}\n");
        } else {
            mb_ci_buf_put_indent(out, indent);
            mb_ci_buf_puts(out, "if (");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "end == 0u) { ");
            mb_ci_buf_puts(out, on_exhaust);
            mb_ci_buf_puts(out, " }\n");

            mb_ci_buf_put_indent(out, indent);
            if (declare_var) {
                mb_ci_buf_puts(out, "uint32_t ");
            }
            mb_ci_buf_puts(out, out_var);
            mb_ci_buf_puts(out, " = 0u;\n");

            mb_ci_buf_put_indent(out, indent);
            mb_ci_buf_puts(out, "{\n");
            mb_ci_buf_put_indent(out, indent + 1u);
            mb_ci_buf_puts(out, "size_t __cs = ");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "end - 1u;\n");
            mb_ci_buf_put_indent(out, indent + 1u);
            mb_ci_buf_puts(out, "while (__cs > 0u && ((");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "ptr[__cs] & 0xC0u) == 0x80u)) { __cs -= 1u; }\n");
            mb_ci_buf_put_indent(out, indent + 1u);
            mb_ci_buf_puts(out, "size_t __clen = ");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "end - __cs;\n");
            mb_ci_buf_put_indent(out, indent + 1u);
            mb_ci_buf_puts(out, "uint8_t __b0 = ");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "ptr[__cs];\n");

            mb_ci_buf_put_indent(out, indent + 1u);
            mb_ci_buf_puts(out, "if (__b0 < 0x80u && __clen == 1u) {\n");
            mb_ci_buf_put_indent(out, indent + 2u);
            mb_ci_buf_puts(out, out_var);
            mb_ci_buf_puts(out, " = (uint32_t)__b0;\n");

            mb_ci_buf_put_indent(out, indent + 1u);
            mb_ci_buf_puts(out, "} else if ((__b0 & 0xE0u) == 0xC0u && __clen == 2u) {\n");
            mb_ci_buf_put_indent(out, indent + 2u);
            mb_ci_buf_puts(out, out_var);
            mb_ci_buf_puts(out, " = (((uint32_t)(__b0 & 0x1Fu)) << 6u) | (uint32_t)(");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "ptr[__cs + 1u] & 0x3Fu);\n");

            mb_ci_buf_put_indent(out, indent + 1u);
            mb_ci_buf_puts(out, "} else if ((__b0 & 0xF0u) == 0xE0u && __clen == 3u) {\n");
            mb_ci_buf_put_indent(out, indent + 2u);
            mb_ci_buf_puts(out, out_var);
            mb_ci_buf_puts(out, " = (((uint32_t)(__b0 & 0x0Fu)) << 12u) | (((uint32_t)(");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "ptr[__cs + 1u] & 0x3Fu)) << 6u) | (uint32_t)(");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "ptr[__cs + 2u] & 0x3Fu);\n");

            mb_ci_buf_put_indent(out, indent + 1u);
            mb_ci_buf_puts(out, "} else if ((__b0 & 0xF8u) == 0xF0u && __clen == 4u) {\n");
            mb_ci_buf_put_indent(out, indent + 2u);
            mb_ci_buf_puts(out, out_var);
            mb_ci_buf_puts(out, " = (((uint32_t)(__b0 & 0x07u)) << 18u) | (((uint32_t)(");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "ptr[__cs + 1u] & 0x3Fu)) << 12u) | (((uint32_t)(");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "ptr[__cs + 2u] & 0x3Fu)) << 6u) | (uint32_t)(");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "ptr[__cs + 3u] & 0x3Fu);\n");

            mb_ci_buf_put_indent(out, indent + 1u);
            mb_ci_buf_puts(out, "} else {\n");
            mb_ci_buf_put_indent(out, indent + 2u);
            mb_ci_buf_puts(out, out_var);
            mb_ci_buf_puts(out, " = UINT32_C(0xFFFD);\n");
            mb_ci_buf_put_indent(out, indent + 1u);
            mb_ci_buf_puts(out, "}\n");
            mb_ci_buf_put_indent(out, indent + 1u);
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_puts(out, "end = __cs;\n");
            mb_ci_buf_put_indent(out, indent);
            mb_ci_buf_puts(out, "}\n");
        }
        break;

    case MB_ITER_SRC_REPEAT:
        mb_ci_buf_put_indent(out, indent);
        if (declare_var) {
            mb_ci_buf_puts(out, src->yield_c_type);
            mb_ci_buf_putc(out, ' ');
        }
        mb_ci_buf_puts(out, out_var);
        mb_ci_buf_puts(out, " = ");
        ci_put_uid_prefix(out, uid);
        mb_ci_buf_puts(out, "rep_val;\n");
        break;

    case MB_ITER_SRC_ONCE:
        mb_ci_buf_put_indent(out, indent);
        mb_ci_buf_puts(out, "if (");
        ci_put_uid_prefix(out, uid);
        mb_ci_buf_puts(out, "once_done) { ");
        mb_ci_buf_puts(out, on_exhaust);
        mb_ci_buf_puts(out, " }\n");

        mb_ci_buf_put_indent(out, indent);
        ci_put_uid_prefix(out, uid);
        mb_ci_buf_puts(out, "once_done = true;\n");

        mb_ci_buf_put_indent(out, indent);
        if (declare_var) {
            mb_ci_buf_puts(out, src->yield_c_type);
            mb_ci_buf_putc(out, ' ');
        }
        mb_ci_buf_puts(out, out_var);
        mb_ci_buf_puts(out, " = ");
        ci_put_uid_prefix(out, uid);
        mb_ci_buf_puts(out, "once_val;\n");
        break;

    case MB_ITER_SRC_CUSTOM:
        mb_ci_buf_put_indent(out, indent);
        mb_ci_buf_puts(out, src->option_c_type);
        mb_ci_buf_putc(out, ' ');
        ci_put_uid_prefix(out, uid);
        mb_ci_buf_puts(out, "option = ");
        mb_ci_buf_puts(out, src->next_fn_name);
        mb_ci_buf_puts(out, "(&");
        ci_put_uid_prefix(out, uid);
        mb_ci_buf_puts(out, "state);\n");
        mb_ci_buf_put_indent(out, indent);
        mb_ci_buf_puts(out, "if (!");
        ci_put_uid_prefix(out, uid);
        mb_ci_buf_puts(out, "option.");
        mb_ci_buf_puts(out, src->option_tag);
        mb_ci_buf_puts(out, ") { ");
        mb_ci_buf_puts(out, on_exhaust);
        mb_ci_buf_puts(out, " }\n");
        mb_ci_buf_put_indent(out, indent);
        if (declare_var) {
            mb_ci_buf_puts(out, src->yield_c_type);
            mb_ci_buf_putc(out, ' ');
        }
        mb_ci_buf_puts(out, out_var);
        mb_ci_buf_puts(out, " = ");
        ci_put_uid_prefix(out, uid);
        mb_ci_buf_puts(out, "option.");
        mb_ci_buf_puts(out, src->option_payload);
        mb_ci_buf_puts(out, ";\n");
        break;

    case MB_ITER_SRC_NONE:
        break;
    }
}

/* Forward declaration for mutual recursion between Chain/Zip and pull step */
static bool ci_emit_pull_range(const CiEmitNode *node,
                               size_t end_idx,
                               const char *final_out_var,
                               bool assign_final_out,
                               const char *on_exhaust,
                               const char *on_reject,
                               MbCiBuf *out,
                               uint32_t indent,
                               char **out_cur_var_name);

/*
 * Emit a single pull step through `node` adapters `[0..end_idx)`.
 * If `assign_final_out` is true, assigns the resulting item into pre-declared `final_out_var`.
 * Otherwise sets `*out_cur_var_name` to a newly allocated C99 local identifier holding the item.
 */
static bool ci_emit_pull_range(const CiEmitNode *node,
                               size_t end_idx,
                               const char *final_out_var,
                               bool assign_final_out,
                               const char *on_exhaust,
                               const char *on_reject,
                               MbCiBuf *out,
                               uint32_t indent,
                               char **out_cur_var_name) {
    const MbIterPipeline *pipe = node->pipe;
    uint32_t uid = node->uid;
    size_t chain_idx = SIZE_MAX;
    size_t start_adapter = 0u;
    char *cur_var = NULL;
    size_t i;

    /* Find the last Chain in [0..end_idx) so prefix and other share one flat loop */
    for (i = 0u; i < end_idx; i += 1u) {
        if (pipe->adapters[i].kind == MB_ITER_ADAPT_CHAIN) {
            chain_idx = i;
            start_adapter = i + 1u;
        }
    }

    /* Take must stop before any upstream effects. A take inside a chain
     * branch belongs to that branch's recursive pull and exhaustion action.
     * Reversed takes already know whether their exact output is empty. */
    for (i = start_adapter; i < end_idx; i += 1u) {
        const MbIterAdapter *a = &pipe->adapters[i];
        if (a->kind == MB_ITER_ADAPT_TAKE) {
            mb_ci_buf_put_indent(out, indent);
            mb_ci_buf_puts(out, "if (");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_putc(out, 's');
            mb_ci_buf_put_u64(out, (uint64_t)i);
            mb_ci_buf_puts(out, a->stage_rev ? "_elen" : "_rem");
            mb_ci_buf_puts(out, " == 0u) { ");
            mb_ci_buf_puts(out, on_exhaust);
            mb_ci_buf_puts(out, " }\n");
        }
    }

    if (chain_idx != SIZE_MAX) {
        const MbIterAdapter *ca = &pipe->adapters[chain_idx];
        const CiEmitNode *other_node = node->child_nodes[chain_idx];
        char *chain_var = ci_make_stage_var(uid, chain_idx, "ch");
        char *phase_exhaust;
        MbCiBuf pb;
        if (chain_var == NULL) {
            return false;
        }
        mb_ci_buf_init(&pb);
        ci_put_uid_prefix(&pb, uid);
        mb_ci_buf_putc(&pb, 's');
        mb_ci_buf_put_u64(&pb, (uint64_t)chain_idx);
        mb_ci_buf_puts(&pb, "_phase = 1u; ");
        mb_ci_buf_puts(&pb, on_reject);
        phase_exhaust = pb.oom ? NULL : ci_strdup(mb_ci_buf_cstr(&pb));
        mb_ci_buf_free(&pb);
        if (phase_exhaust == NULL) {
            free(chain_var);
            return false;
        }

        mb_ci_buf_put_indent(out, indent);
        mb_ci_buf_puts(out, ca->out_c_type);
        mb_ci_buf_putc(out, ' ');
        mb_ci_buf_puts(out, chain_var);
        mb_ci_buf_puts(out, ";\n");

        mb_ci_buf_put_indent(out, indent);
        mb_ci_buf_puts(out, "if (");
        ci_put_uid_prefix(out, uid);
        mb_ci_buf_putc(out, 's');
        mb_ci_buf_put_u64(out, (uint64_t)chain_idx);
        mb_ci_buf_puts(out, "_phase == 0u) {\n");
        if (!ca->stage_rev) {
            if (!ci_emit_pull_range(node, chain_idx, chain_var, true,
                                    phase_exhaust, on_reject, out, indent + 1u, NULL)) {
                free(chain_var);
                free(phase_exhaust);
                return false;
            }
        } else {
            if (!ci_emit_pull_range(other_node, other_node->pipe->adapter_count, chain_var, true,
                                    phase_exhaust, on_reject, out, indent + 1u, NULL)) {
                free(chain_var);
                free(phase_exhaust);
                return false;
            }
        }
        mb_ci_buf_put_indent(out, indent);
        mb_ci_buf_puts(out, "} else {\n");
        if (!ca->stage_rev) {
            if (!ci_emit_pull_range(other_node, other_node->pipe->adapter_count, chain_var, true,
                                    on_exhaust, on_reject, out, indent + 1u, NULL)) {
                free(chain_var);
                free(phase_exhaust);
                return false;
            }
        } else {
            if (!ci_emit_pull_range(node, chain_idx, chain_var, true,
                                    on_exhaust, on_reject, out, indent + 1u, NULL)) {
                free(chain_var);
                free(phase_exhaust);
                return false;
            }
        }
        mb_ci_buf_put_indent(out, indent);
        mb_ci_buf_puts(out, "}\n");

        free(phase_exhaust);
        cur_var = chain_var;
    } else {
        cur_var = ci_make_uid_var(uid, "raw");
        if (cur_var == NULL) {
            return false;
        }
        ci_emit_source_pull(node, cur_var, true, on_exhaust, out, indent);
    }

    /* Emit adapters [start_adapter .. end_idx) */
    for (i = start_adapter; i < end_idx; i += 1u) {
        const MbIterAdapter *a = &pipe->adapters[i];
        switch (a->kind) {
        case MB_ITER_ADAPT_REV:
            /* Folded into upstream stage_rev / source_rev */
            break;

        case MB_ITER_ADAPT_MAP: {
            char *next_var = ci_make_stage_var(uid, i, "v");
            if (next_var == NULL) {
                free(cur_var);
                return false;
            }
            mb_ci_buf_put_indent(out, indent);
            mb_ci_buf_puts(out, a->out_c_type);
            mb_ci_buf_putc(out, ' ');
            mb_ci_buf_puts(out, next_var);
            mb_ci_buf_puts(out, " = (");
            ci_emit_tmpl(out, a->expr_tmpl, cur_var, NULL, NULL, NULL);
            mb_ci_buf_puts(out, ");\n");
            free(cur_var);
            cur_var = next_var;
            break;
        }

        case MB_ITER_ADAPT_FILTER:
            mb_ci_buf_put_indent(out, indent);
            mb_ci_buf_puts(out, "if (!(");
            ci_emit_tmpl(out, a->expr_tmpl, cur_var, NULL, NULL, NULL);
            mb_ci_buf_puts(out, ")) { ");
            mb_ci_buf_puts(out, on_reject);
            mb_ci_buf_puts(out, " }\n");
            break;

        case MB_ITER_ADAPT_FILTER_MAP: {
            char *next_var = ci_make_stage_var(uid, i, "v");
            if (next_var == NULL) {
                free(cur_var);
                return false;
            }
            if (a->opt_c_type != NULL) {
                char *opt_var = ci_make_stage_var(uid, i, "opt");
                if (opt_var == NULL) {
                    free(next_var);
                    free(cur_var);
                    return false;
                }
                mb_ci_buf_put_indent(out, indent);
                mb_ci_buf_puts(out, a->opt_c_type);
                mb_ci_buf_putc(out, ' ');
                mb_ci_buf_puts(out, opt_var);
                mb_ci_buf_puts(out, " = (");
                ci_emit_tmpl(out, a->expr_tmpl, cur_var, NULL, NULL, NULL);
                mb_ci_buf_puts(out, ");\n");

                mb_ci_buf_put_indent(out, indent);
                mb_ci_buf_puts(out, "if (!(");
                mb_ci_buf_puts(out, opt_var);
                mb_ci_buf_putc(out, '.');
                mb_ci_buf_puts(out, a->some_field);
                mb_ci_buf_puts(out, ")) { ");
                mb_ci_buf_puts(out, on_reject);
                mb_ci_buf_puts(out, " }\n");

                mb_ci_buf_put_indent(out, indent);
                mb_ci_buf_puts(out, a->out_c_type);
                mb_ci_buf_putc(out, ' ');
                mb_ci_buf_puts(out, next_var);
                mb_ci_buf_puts(out, " = ");
                mb_ci_buf_puts(out, opt_var);
                mb_ci_buf_putc(out, '.');
                mb_ci_buf_puts(out, a->val_field);
                mb_ci_buf_puts(out, ";\n");
                free(opt_var);
            } else {
                mb_ci_buf_put_indent(out, indent);
                mb_ci_buf_puts(out, "if (!(");
                ci_emit_tmpl(out, a->expr_tmpl, cur_var, NULL, NULL, NULL);
                mb_ci_buf_puts(out, ")) { ");
                mb_ci_buf_puts(out, on_reject);
                mb_ci_buf_puts(out, " }\n");

                mb_ci_buf_put_indent(out, indent);
                mb_ci_buf_puts(out, a->out_c_type);
                mb_ci_buf_putc(out, ' ');
                mb_ci_buf_puts(out, next_var);
                mb_ci_buf_puts(out, " = (");
                ci_emit_tmpl(out, a->val_tmpl, cur_var, NULL, NULL, NULL);
                mb_ci_buf_puts(out, ");\n");
            }
            free(cur_var);
            cur_var = next_var;
            break;
        }

        case MB_ITER_ADAPT_ENUMERATE: {
            char *next_var = ci_make_stage_var(uid, i, "v");
            if (next_var == NULL) {
                free(cur_var);
                return false;
            }
            if (a->stage_rev) {
                mb_ci_buf_put_indent(out, indent);
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_putc(out, 's');
                mb_ci_buf_put_u64(out, (uint64_t)i);
                mb_ci_buf_puts(out, "_enum -= 1u;\n");
            }
            mb_ci_buf_put_indent(out, indent);
            mb_ci_buf_puts(out, a->out_c_type);
            mb_ci_buf_putc(out, ' ');
            mb_ci_buf_puts(out, next_var);
            mb_ci_buf_puts(out, ";\n");

            mb_ci_buf_put_indent(out, indent);
            mb_ci_buf_puts(out, next_var);
            mb_ci_buf_puts(out, ".index = ");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_putc(out, 's');
            mb_ci_buf_put_u64(out, (uint64_t)i);
            mb_ci_buf_puts(out, "_enum;\n");

            mb_ci_buf_put_indent(out, indent);
            mb_ci_buf_puts(out, next_var);
            mb_ci_buf_puts(out, ".value = ");
            mb_ci_buf_puts(out, cur_var);
            mb_ci_buf_puts(out, ";\n");

            if (!a->stage_rev) {
                mb_ci_buf_put_indent(out, indent);
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_putc(out, 's');
                mb_ci_buf_put_u64(out, (uint64_t)i);
                mb_ci_buf_puts(out, "_enum += 1u;\n");
            }
            free(cur_var);
            cur_var = next_var;
            break;
        }

        case MB_ITER_ADAPT_TAKE:
            if (a->stage_rev && i == 0u && pipe->source.kind == MB_ITER_SRC_RANGE) {
                break; /* ci_emit_range_len already positioned the cursor. */
            }
            mb_ci_buf_put_indent(out, indent);
            if (!a->stage_rev) {
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_putc(out, 's');
                mb_ci_buf_put_u64(out, (uint64_t)i);
                mb_ci_buf_puts(out, "_rem -= 1u;\n");
            } else {
                mb_ci_buf_puts(out, "if (");
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_putc(out, 's');
                mb_ci_buf_put_u64(out, (uint64_t)i);
                mb_ci_buf_puts(out, "_rdrop > 0u) { ");
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_putc(out, 's');
                mb_ci_buf_put_u64(out, (uint64_t)i);
                mb_ci_buf_puts(out, "_rdrop -= 1u; ");
                mb_ci_buf_puts(out, on_reject);
                mb_ci_buf_puts(out, " }\n");
            }
            break;

        case MB_ITER_ADAPT_TAKE_WHILE:
            mb_ci_buf_put_indent(out, indent);
            mb_ci_buf_puts(out, "if (!(");
            ci_emit_tmpl(out, a->expr_tmpl, cur_var, NULL, NULL, NULL);
            mb_ci_buf_puts(out, ")) { ");
            mb_ci_buf_puts(out, on_exhaust);
            mb_ci_buf_puts(out, " }\n");
            break;

        case MB_ITER_ADAPT_SKIP:
            mb_ci_buf_put_indent(out, indent);
            if (!a->stage_rev) {
                mb_ci_buf_puts(out, "if (");
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_putc(out, 's');
                mb_ci_buf_put_u64(out, (uint64_t)i);
                mb_ci_buf_puts(out, "_skip > 0u) { ");
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_putc(out, 's');
                mb_ci_buf_put_u64(out, (uint64_t)i);
                mb_ci_buf_puts(out, "_skip -= 1u; ");
                mb_ci_buf_puts(out, on_reject);
                mb_ci_buf_puts(out, " }\n");
            } else {
                mb_ci_buf_puts(out, "if (");
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_putc(out, 's');
                mb_ci_buf_put_u64(out, (uint64_t)i);
                mb_ci_buf_puts(out, "_rtake == 0u) { ");
                mb_ci_buf_puts(out, on_exhaust);
                mb_ci_buf_puts(out, " }\n");

                mb_ci_buf_put_indent(out, indent);
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_putc(out, 's');
                mb_ci_buf_put_u64(out, (uint64_t)i);
                mb_ci_buf_puts(out, "_rtake -= 1u;\n");
            }
            break;

        case MB_ITER_ADAPT_SKIP_WHILE:
            mb_ci_buf_put_indent(out, indent);
            mb_ci_buf_puts(out, "if (!");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_putc(out, 's');
            mb_ci_buf_put_u64(out, (uint64_t)i);
            mb_ci_buf_puts(out, "_sw_done) { if (");
            ci_emit_tmpl(out, a->expr_tmpl, cur_var, NULL, NULL, NULL);
            mb_ci_buf_puts(out, ") { ");
            mb_ci_buf_puts(out, on_reject);
            mb_ci_buf_puts(out, " } ");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_putc(out, 's');
            mb_ci_buf_put_u64(out, (uint64_t)i);
            mb_ci_buf_puts(out, "_sw_done = true; }\n");
            break;

        case MB_ITER_ADAPT_COPIED: {
            char *next_var = ci_make_stage_var(uid, i, "v");
            if (next_var == NULL) {
                free(cur_var);
                return false;
            }
            mb_ci_buf_put_indent(out, indent);
            mb_ci_buf_puts(out, a->out_c_type);
            mb_ci_buf_putc(out, ' ');
            mb_ci_buf_puts(out, next_var);
            mb_ci_buf_puts(out, " = *(");
            mb_ci_buf_puts(out, cur_var);
            mb_ci_buf_puts(out, ");\n");
            free(cur_var);
            cur_var = next_var;
            break;
        }

        case MB_ITER_ADAPT_CLONED: {
            char *next_var = ci_make_stage_var(uid, i, "v");
            if (next_var == NULL) {
                free(cur_var);
                return false;
            }
            mb_ci_buf_put_indent(out, indent);
            mb_ci_buf_puts(out, a->out_c_type);
            mb_ci_buf_putc(out, ' ');
            mb_ci_buf_puts(out, next_var);
            mb_ci_buf_puts(out, " = ");
            if (a->expr_tmpl != NULL && a->expr_tmpl[0] != '\0') {
                mb_ci_buf_putc(out, '(');
                ci_emit_tmpl(out, a->expr_tmpl, cur_var, NULL, NULL, NULL);
                mb_ci_buf_putc(out, ')');
            } else {
                mb_ci_buf_puts(out, "*(");
                mb_ci_buf_puts(out, cur_var);
                mb_ci_buf_putc(out, ')');
            }
            mb_ci_buf_puts(out, ";\n");
            free(cur_var);
            cur_var = next_var;
            break;
        }

        case MB_ITER_ADAPT_STEP_BY:
            mb_ci_buf_put_indent(out, indent);
            mb_ci_buf_puts(out, "if (");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_putc(out, 's');
            mb_ci_buf_put_u64(out, (uint64_t)i);
            mb_ci_buf_puts(out, "_step == 0u) { ");
            mb_ci_buf_puts(out, on_exhaust);
            mb_ci_buf_puts(out, " }\n");

            mb_ci_buf_put_indent(out, indent);
            mb_ci_buf_puts(out, "if (");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_putc(out, 's');
            mb_ci_buf_put_u64(out, (uint64_t)i);
            mb_ci_buf_puts(out, "_wait > 0u) { ");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_putc(out, 's');
            mb_ci_buf_put_u64(out, (uint64_t)i);
            mb_ci_buf_puts(out, "_wait -= 1u; ");
            mb_ci_buf_puts(out, on_reject);
            mb_ci_buf_puts(out, " }\n");

            mb_ci_buf_put_indent(out, indent);
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_putc(out, 's');
            mb_ci_buf_put_u64(out, (uint64_t)i);
            mb_ci_buf_puts(out, "_wait = ");
            ci_put_uid_prefix(out, uid);
            mb_ci_buf_putc(out, 's');
            mb_ci_buf_put_u64(out, (uint64_t)i);
            mb_ci_buf_puts(out, "_step - 1u;\n");
            break;

        case MB_ITER_ADAPT_ZIP: {
            const CiEmitNode *other_node = node->child_nodes[i];
            const char *rhs_type = ci_item_type_at(other_node->pipe, other_node->pipe->adapter_count);
            char *rhs_var = ci_make_stage_var(uid, i, "rhs");
            char *ok_var = ci_make_stage_var(uid, i, "ok");
            char *next_var = ci_make_stage_var(uid, i, "v");
            if (rhs_var == NULL || ok_var == NULL || next_var == NULL) {
                free(rhs_var);
                free(ok_var);
                free(next_var);
                free(cur_var);
                return false;
            }
            if (a->stage_rev) {
                /* Drop excess tail items from lhs when lhs was longer than rhs */
                mb_ci_buf_put_indent(out, indent);
                mb_ci_buf_puts(out, "if (");
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_putc(out, 's');
                mb_ci_buf_put_u64(out, (uint64_t)i);
                mb_ci_buf_puts(out, "_drop_a > 0u) { ");
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_putc(out, 's');
                mb_ci_buf_put_u64(out, (uint64_t)i);
                mb_ci_buf_puts(out, "_drop_a -= 1u; ");
                mb_ci_buf_puts(out, on_reject);
                mb_ci_buf_puts(out, " }\n");
            }

            mb_ci_buf_put_indent(out, indent);
            mb_ci_buf_puts(out, "bool ");
            mb_ci_buf_puts(out, ok_var);
            mb_ci_buf_puts(out, " = false;\n");

            mb_ci_buf_put_indent(out, indent);
            mb_ci_buf_puts(out, rhs_type);
            mb_ci_buf_putc(out, ' ');
            mb_ci_buf_puts(out, rhs_var);
            mb_ci_buf_puts(out, ";\n");

            mb_ci_buf_put_indent(out, indent);
            mb_ci_buf_puts(out, "for (;;) {\n");
            if (!ci_emit_pull_range(other_node, other_node->pipe->adapter_count,
                                    rhs_var, true, "break;", "continue;",
                                    out, indent + 1u, NULL)) {
                free(rhs_var);
                free(ok_var);
                free(next_var);
                free(cur_var);
                return false;
            }
            if (a->stage_rev) {
                mb_ci_buf_put_indent(out, indent + 1u);
                mb_ci_buf_puts(out, "if (");
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_putc(out, 's');
                mb_ci_buf_put_u64(out, (uint64_t)i);
                mb_ci_buf_puts(out, "_drop_b > 0u) { ");
                ci_put_uid_prefix(out, uid);
                mb_ci_buf_putc(out, 's');
                mb_ci_buf_put_u64(out, (uint64_t)i);
                mb_ci_buf_puts(out, "_drop_b -= 1u; continue; }\n");
            }
            mb_ci_buf_put_indent(out, indent + 1u);
            mb_ci_buf_puts(out, ok_var);
            mb_ci_buf_puts(out, " = true;\n");
            mb_ci_buf_put_indent(out, indent + 1u);
            mb_ci_buf_puts(out, "break;\n");
            mb_ci_buf_put_indent(out, indent);
            mb_ci_buf_puts(out, "}\n");

            mb_ci_buf_put_indent(out, indent);
            mb_ci_buf_puts(out, "if (!");
            mb_ci_buf_puts(out, ok_var);
            mb_ci_buf_puts(out, ") { ");
            mb_ci_buf_puts(out, on_exhaust);
            mb_ci_buf_puts(out, " }\n");

            mb_ci_buf_put_indent(out, indent);
            mb_ci_buf_puts(out, a->out_c_type);
            mb_ci_buf_putc(out, ' ');
            mb_ci_buf_puts(out, next_var);
            mb_ci_buf_puts(out, ";\n");

            mb_ci_buf_put_indent(out, indent);
            mb_ci_buf_puts(out, next_var);
            mb_ci_buf_puts(out, ".first = ");
            mb_ci_buf_puts(out, cur_var);
            mb_ci_buf_puts(out, ";\n");

            mb_ci_buf_put_indent(out, indent);
            mb_ci_buf_puts(out, next_var);
            mb_ci_buf_puts(out, ".second = ");
            mb_ci_buf_puts(out, rhs_var);
            mb_ci_buf_puts(out, ";\n");

            free(rhs_var);
            free(ok_var);
            free(cur_var);
            cur_var = next_var;
            break;
        }

        case MB_ITER_ADAPT_CHAIN:
            /* Already handled by last-chain split above */
            break;
        }
    }

    if (assign_final_out) {
        mb_ci_buf_put_indent(out, indent);
        mb_ci_buf_puts(out, final_out_var);
        mb_ci_buf_puts(out, " = ");
        mb_ci_buf_puts(out, cur_var);
        mb_ci_buf_puts(out, ";\n");
        free(cur_var);
    } else if (out_cur_var_name != NULL) {
        *out_cur_var_name = cur_var;
    } else {
        free(cur_var);
    }
    return !out->oom;
}

MbCiResult mb_iter_emit_c99(MbIterPipeline *pipe, MbCiBuf *out, uint32_t base_indent) {
    MbCiResult r;
    uint32_t next_uid = 0u;
    CiEmitNode *root = NULL;
    const MbIterTerminal *term;
    const char *final_item_type;
    char *item_var = NULL;

    if (pipe == NULL || out == NULL) {
        return ci_err(MB_CI_ERR_INVALID_ARG, "pipe or out is NULL");
    }
    r = mb_iter_validate(pipe);
    if (r.err != MB_CI_OK) {
        return r;
    }

    term = &pipe->terminal;
    final_item_type = ci_item_type_at(pipe, pipe->adapter_count);
    if (final_item_type == NULL) {
        return ci_err(MB_CI_ERR_MISSING_SOURCE, "could not resolve final iterator item type");
    }

    root = ci_build_emit_tree(pipe, &next_uid);
    if (root == NULL) {
        return ci_err(MB_CI_ERR_OOM, "OOM building iterator emit tree");
    }
    ci_mark_need_elen(root, false);

    /* 1. Outer-scope auto-synthesized typedefs for pairs & terminal Option/Result */
    ci_emit_auto_typedefs(root, out, base_indent);

    if (term->auto_res_type) {
        if (term->kind == MB_ITER_TERM_TRY_FOLD) {
            mb_ci_buf_put_indent(out, base_indent);
            mb_ci_buf_puts(out, "typedef struct ");
            mb_ci_buf_puts(out, term->res_c_type);
            mb_ci_buf_puts(out, " { bool ");
            mb_ci_buf_puts(out, term->ok_check_field);
            mb_ci_buf_puts(out, "; ");
            mb_ci_buf_puts(out, term->acc_c_type);
            mb_ci_buf_putc(out, ' ');
            mb_ci_buf_puts(out, term->ok_val_field);
            mb_ci_buf_puts(out, "; ");
            mb_ci_buf_puts(out, term->err_c_type);
            mb_ci_buf_putc(out, ' ');
            mb_ci_buf_puts(out, term->err_val_field);
            mb_ci_buf_puts(out, "; } ");
            mb_ci_buf_puts(out, term->res_c_type);
            mb_ci_buf_puts(out, ";\n");
        } else if (term->kind == MB_ITER_TERM_POSITION) {
            mb_ci_buf_put_indent(out, base_indent);
            mb_ci_buf_puts(out, "typedef struct ");
            mb_ci_buf_puts(out, term->res_c_type);
            mb_ci_buf_puts(out, " { bool is_some; size_t val; } ");
            mb_ci_buf_puts(out, term->res_c_type);
            mb_ci_buf_puts(out, ";\n");
        } else if (term->kind == MB_ITER_TERM_FIND ||
                   term->kind == MB_ITER_TERM_MIN ||
                   term->kind == MB_ITER_TERM_MAX ||
                   term->kind == MB_ITER_TERM_NTH) {
            mb_ci_buf_put_indent(out, base_indent);
            mb_ci_buf_puts(out, "typedef struct ");
            mb_ci_buf_puts(out, term->res_c_type);
            mb_ci_buf_puts(out, " { bool is_some; ");
            mb_ci_buf_puts(out, final_item_type);
            mb_ci_buf_puts(out, " val; } ");
            mb_ci_buf_puts(out, term->res_c_type);
            mb_ci_buf_puts(out, ";\n");
        }
    }

    /* 2. Outer-scope result variable declaration / initialization */
    switch (term->kind) {
    case MB_ITER_TERM_FOR_EACH:
    case MB_ITER_TERM_COLLECT_TO_VEC:
        break;
    case MB_ITER_TERM_FOLD:
        mb_ci_buf_put_indent(out, base_indent);
        if (!term->out_already_declared) {
            mb_ci_buf_puts(out, term->acc_c_type);
            mb_ci_buf_putc(out, ' ');
        }
        mb_ci_buf_puts(out, term->out_var);
        mb_ci_buf_puts(out, " = (");
        mb_ci_buf_puts(out, term->init_expr);
        mb_ci_buf_puts(out, ");\n");
        break;
    case MB_ITER_TERM_TRY_FOLD:
        mb_ci_buf_put_indent(out, base_indent);
        if (!term->out_already_declared) {
            mb_ci_buf_puts(out, term->res_c_type);
            mb_ci_buf_putc(out, ' ');
            mb_ci_buf_puts(out, term->out_var);
            mb_ci_buf_puts(out, ";\n");
            mb_ci_buf_put_indent(out, base_indent);
        }
        mb_ci_buf_puts(out, term->out_var);
        mb_ci_buf_putc(out, '.');
        mb_ci_buf_puts(out, term->ok_check_field);
        mb_ci_buf_puts(out, " = true;\n");
        mb_ci_buf_put_indent(out, base_indent);
        mb_ci_buf_puts(out, term->out_var);
        mb_ci_buf_putc(out, '.');
        mb_ci_buf_puts(out, term->ok_val_field);
        mb_ci_buf_puts(out, " = (");
        mb_ci_buf_puts(out, term->init_expr);
        mb_ci_buf_puts(out, ");\n");
        break;
    case MB_ITER_TERM_FIND:
    case MB_ITER_TERM_POSITION:
    case MB_ITER_TERM_MIN:
    case MB_ITER_TERM_MAX:
    case MB_ITER_TERM_NTH:
        mb_ci_buf_put_indent(out, base_indent);
        if (!term->out_already_declared) {
            mb_ci_buf_puts(out, term->res_c_type);
            mb_ci_buf_putc(out, ' ');
            mb_ci_buf_puts(out, term->out_var);
            mb_ci_buf_puts(out, ";\n");
            mb_ci_buf_put_indent(out, base_indent);
        }
        mb_ci_buf_puts(out, term->out_var);
        mb_ci_buf_puts(out, ".is_some = false;\n");
        break;
    case MB_ITER_TERM_ANY:
        mb_ci_buf_put_indent(out, base_indent);
        if (!term->out_already_declared) {
            mb_ci_buf_puts(out, "bool ");
        }
        mb_ci_buf_puts(out, term->out_var);
        mb_ci_buf_puts(out, " = false;\n");
        break;
    case MB_ITER_TERM_ALL:
        mb_ci_buf_put_indent(out, base_indent);
        if (!term->out_already_declared) {
            mb_ci_buf_puts(out, "bool ");
        }
        mb_ci_buf_puts(out, term->out_var);
        mb_ci_buf_puts(out, " = true;\n");
        break;
    case MB_ITER_TERM_COUNT:
        mb_ci_buf_put_indent(out, base_indent);
        if (!term->out_already_declared) {
            mb_ci_buf_puts(out, "size_t ");
        }
        mb_ci_buf_puts(out, term->out_var);
        mb_ci_buf_puts(out, " = 0u;\n");
        break;
    case MB_ITER_TERM_SUM:
        mb_ci_buf_put_indent(out, base_indent);
        if (!term->out_already_declared) {
            mb_ci_buf_puts(out, term->acc_c_type);
            mb_ci_buf_putc(out, ' ');
        }
        mb_ci_buf_puts(out, term->out_var);
        mb_ci_buf_puts(out, " = (");
        mb_ci_buf_puts(out, term->acc_c_type);
        mb_ci_buf_puts(out, ")0;\n");
        break;
    case MB_ITER_TERM_COLLECT_TO_ARRAY: {
        const char *bound = term->arr_cap_expr;
        bool hex = bound[0] == '0' && (bound[1] == 'x' || bound[1] == 'X');
        const char *digits = hex ? bound + 2 : bound;
        bool literal = isxdigit((unsigned char)digits[0]) &&
                       digits[strspn(digits, hex ? "0123456789abcdefABCDEFuUlL" : "0123456789uUlL")] == '\0';
        /* Evaluate once and check the full integer before narrowing to size_t. */
        mb_ci_buf_put_indent(out, base_indent);
        mb_ci_buf_puts(out, "const uintmax_t ");
        ci_put_uid_prefix(out, pipe->id);
        mb_ci_buf_puts(out, "capacity = (uintmax_t)(");
        mb_ci_buf_puts(out, bound);
        mb_ci_buf_puts(out, ");\n");
        if (!literal || term->out_already_declared) {
            mb_ci_buf_put_indent(out, base_indent);
            mb_ci_buf_puts(out, "if (");
            ci_put_uid_prefix(out, pipe->id);
            mb_ci_buf_puts(out, "capacity > SIZE_MAX / sizeof(");
            mb_ci_buf_puts(out, final_item_type);
            mb_ci_buf_putc(out, ')');
            mb_ci_buf_puts(out, ci_length_overflow);
        }
        if (!term->out_already_declared) {
            mb_ci_buf_put_indent(out, base_indent);
            mb_ci_buf_puts(out, final_item_type);
            mb_ci_buf_putc(out, ' ');
            mb_ci_buf_puts(out, term->out_var);
            mb_ci_buf_putc(out, '[');
            if (literal) {
                /* Keep literal bounds constant on C11 compilers without VLAs. */
                mb_ci_buf_puts(out, strpbrk(digits, "123456789abcdefABCDEF") != NULL ? bound : "1");
            } else {
                ci_put_uid_prefix(out, pipe->id);
                mb_ci_buf_puts(out, "capacity ? (size_t)");
                ci_put_uid_prefix(out, pipe->id);
                mb_ci_buf_puts(out, "capacity : 1u");
            }
            mb_ci_buf_puts(out, "];\n");
            mb_ci_buf_put_indent(out, base_indent);
            mb_ci_buf_puts(out, "size_t ");
            mb_ci_buf_puts(out, term->len_var);
            mb_ci_buf_puts(out, " = 0u;\n");
        } else {
            mb_ci_buf_put_indent(out, base_indent);
            mb_ci_buf_puts(out, term->len_var);
            mb_ci_buf_puts(out, " = 0u;\n");
        }
        break;
    }
    case MB_ITER_TERM_NONE:
        ci_free_emit_tree(root);
        return ci_err(MB_CI_ERR_MISSING_TERMINAL, "missing terminal");
    }

    /* 3. Scoped flat loop block */
    mb_ci_buf_put_indent(out, base_indent);
    mb_ci_buf_puts(out, "{\n");

    ci_emit_node_decls(root, out, base_indent + 1u);

    if (term->kind == MB_ITER_TERM_POSITION) {
        mb_ci_buf_put_indent(out, base_indent + 1u);
        mb_ci_buf_puts(out, "size_t __term_pos = 0u;\n");
    } else if (term->kind == MB_ITER_TERM_NTH) {
        mb_ci_buf_put_indent(out, base_indent + 1u);
        mb_ci_buf_puts(out, "size_t __term_nth = (size_t)(");
        mb_ci_buf_puts(out, term->n_expr);
        mb_ci_buf_puts(out, ");\n");
    }

    mb_ci_buf_put_indent(out, base_indent + 1u);
    mb_ci_buf_puts(out, "for (;;) {\n");

    if (!ci_emit_pull_range(root, pipe->adapter_count, NULL, false,
                            "break;", "continue;", out, base_indent + 2u, &item_var)) {
        free(item_var);
        ci_free_emit_tree(root);
        return ci_err(MB_CI_ERR_OOM, "OOM emitting iterator loop");
    }

    /* 4. Terminal consumer body */
    switch (term->kind) {
    case MB_ITER_TERM_FOR_EACH:
        mb_ci_buf_put_indent(out, base_indent + 2u);
        ci_emit_tmpl(out, term->body_tmpl, item_var, NULL, NULL, NULL);
        mb_ci_buf_putc(out, '\n');
        break;

    case MB_ITER_TERM_FOLD:
        mb_ci_buf_put_indent(out, base_indent + 2u);
        mb_ci_buf_puts(out, term->out_var);
        mb_ci_buf_puts(out, " = (");
        ci_emit_tmpl(out, term->body_tmpl, item_var, term->out_var, NULL, NULL);
        mb_ci_buf_puts(out, ");\n");
        break;

    case MB_ITER_TERM_TRY_FOLD: {
        char *acc_expr = ci_str_concat3(term->out_var, ".", term->ok_val_field);
        if (acc_expr == NULL) {
            free(item_var);
            ci_free_emit_tree(root);
            return ci_err(MB_CI_ERR_OOM, "OOM building try_fold acc expr");
        }
        mb_ci_buf_put_indent(out, base_indent + 2u);
        mb_ci_buf_puts(out, term->res_c_type);
        mb_ci_buf_puts(out, " __tf_step = (");
        ci_emit_tmpl(out, term->body_tmpl, item_var, acc_expr, NULL, NULL);
        mb_ci_buf_puts(out, ");\n");

        mb_ci_buf_put_indent(out, base_indent + 2u);
        mb_ci_buf_puts(out, "if (!__tf_step.");
        mb_ci_buf_puts(out, term->ok_check_field);
        mb_ci_buf_puts(out, ") { ");
        mb_ci_buf_puts(out, term->out_var);
        mb_ci_buf_puts(out, " = __tf_step; break; }\n");

        mb_ci_buf_put_indent(out, base_indent + 2u);
        mb_ci_buf_puts(out, acc_expr);
        mb_ci_buf_puts(out, " = __tf_step.");
        mb_ci_buf_puts(out, term->ok_val_field);
        mb_ci_buf_puts(out, ";\n");
        free(acc_expr);
        break;
    }

    case MB_ITER_TERM_FIND:
        mb_ci_buf_put_indent(out, base_indent + 2u);
        mb_ci_buf_puts(out, "if (");
        ci_emit_tmpl(out, term->body_tmpl, item_var, NULL, NULL, NULL);
        mb_ci_buf_puts(out, ") { ");
        mb_ci_buf_puts(out, term->out_var);
        mb_ci_buf_puts(out, ".is_some = true; ");
        mb_ci_buf_puts(out, term->out_var);
        mb_ci_buf_puts(out, ".val = ");
        mb_ci_buf_puts(out, item_var);
        mb_ci_buf_puts(out, "; break; }\n");
        break;

    case MB_ITER_TERM_POSITION:
        mb_ci_buf_put_indent(out, base_indent + 2u);
        mb_ci_buf_puts(out, "if (");
        ci_emit_tmpl(out, term->body_tmpl, item_var, NULL, NULL, NULL);
        mb_ci_buf_puts(out, ") { ");
        mb_ci_buf_puts(out, term->out_var);
        mb_ci_buf_puts(out, ".is_some = true; ");
        mb_ci_buf_puts(out, term->out_var);
        mb_ci_buf_puts(out, ".val = __term_pos; break; }\n");
        mb_ci_buf_put_indent(out, base_indent + 2u);
        mb_ci_buf_puts(out, "__term_pos += 1u;\n");
        break;

    case MB_ITER_TERM_ANY:
        mb_ci_buf_put_indent(out, base_indent + 2u);
        mb_ci_buf_puts(out, "if (");
        ci_emit_tmpl(out, term->body_tmpl, item_var, NULL, NULL, NULL);
        mb_ci_buf_puts(out, ") { ");
        mb_ci_buf_puts(out, term->out_var);
        mb_ci_buf_puts(out, " = true; break; }\n");
        break;

    case MB_ITER_TERM_ALL:
        mb_ci_buf_put_indent(out, base_indent + 2u);
        mb_ci_buf_puts(out, "if (!(");
        ci_emit_tmpl(out, term->body_tmpl, item_var, NULL, NULL, NULL);
        mb_ci_buf_puts(out, ")) { ");
        mb_ci_buf_puts(out, term->out_var);
        mb_ci_buf_puts(out, " = false; break; }\n");
        break;

    case MB_ITER_TERM_COUNT:
        mb_ci_buf_put_indent(out, base_indent + 2u);
        mb_ci_buf_puts(out, "(void)");
        mb_ci_buf_puts(out, item_var);
        mb_ci_buf_puts(out, ";\n");
        mb_ci_buf_put_indent(out, base_indent + 2u);
        mb_ci_buf_puts(out, term->out_var);
        mb_ci_buf_puts(out, " += 1u;\n");
        break;

    case MB_ITER_TERM_SUM: {
        /* Do the addition in unsigned arithmetic for signed Rust integers.
         * The assignment converts the low bits back to the accumulator type. */
        const char *ty = term->acc_c_type;
        bool wrap = strcmp(ty, "int8_t") == 0 || strcmp(ty, "int16_t") == 0 ||
                    strcmp(ty, "int32_t") == 0 || strcmp(ty, "int64_t") == 0 ||
                    strcmp(ty, "intptr_t") == 0 || strcmp(ty, "ptrdiff_t") == 0 ||
                    strcmp(ty, "int") == 0 || strcmp(ty, "long") == 0 ||
                    strcmp(ty, "long long") == 0;
        mb_ci_buf_put_indent(out, base_indent + 2u);
        mb_ci_buf_puts(out, term->out_var);
        mb_ci_buf_puts(out, " = (");
        mb_ci_buf_puts(out, term->acc_c_type);
        mb_ci_buf_puts(out, ")(");
        if (wrap) {
            mb_ci_buf_puts(out, "(uintmax_t)");
        }
        mb_ci_buf_puts(out, term->out_var);
        mb_ci_buf_puts(out, wrap ? " + (uintmax_t)(" : " + (");
        mb_ci_buf_puts(out, term->acc_c_type);
        mb_ci_buf_puts(out, ")(");
        mb_ci_buf_puts(out, item_var);
        mb_ci_buf_puts(out, "));\n");
        break;
    }

    case MB_ITER_TERM_MIN:
    case MB_ITER_TERM_MAX: {
        char *best_expr = ci_str_concat2(term->out_var, ".val");
        if (best_expr == NULL) {
            free(item_var);
            ci_free_emit_tree(root);
            return ci_err(MB_CI_ERR_OOM, "OOM building min/max expr");
        }
        mb_ci_buf_put_indent(out, base_indent + 2u);
        mb_ci_buf_puts(out, "if (!");
        mb_ci_buf_puts(out, term->out_var);
        mb_ci_buf_puts(out, ".is_some) {\n");
        mb_ci_buf_put_indent(out, base_indent + 3u);
        mb_ci_buf_puts(out, term->out_var);
        mb_ci_buf_puts(out, ".is_some = true;\n");
        mb_ci_buf_put_indent(out, base_indent + 3u);
        mb_ci_buf_puts(out, best_expr);
        mb_ci_buf_puts(out, " = ");
        mb_ci_buf_puts(out, item_var);
        mb_ci_buf_puts(out, ";\n");
        mb_ci_buf_put_indent(out, base_indent + 2u);
        mb_ci_buf_puts(out, "} else if (");
        if (term->body_tmpl != NULL && term->body_tmpl[0] != '\0') {
            mb_ci_buf_putc(out, '(');
            ci_emit_tmpl(out, term->body_tmpl, item_var, NULL, item_var, best_expr);
            mb_ci_buf_puts(out, (term->kind == MB_ITER_TERM_MIN) ? ") < 0" : ") >= 0");
        } else {
            mb_ci_buf_puts(out, item_var);
            mb_ci_buf_puts(out, (term->kind == MB_ITER_TERM_MIN) ? " < " : " >= ");
            mb_ci_buf_puts(out, best_expr);
        }
        mb_ci_buf_puts(out, ") {\n");
        mb_ci_buf_put_indent(out, base_indent + 3u);
        mb_ci_buf_puts(out, best_expr);
        mb_ci_buf_puts(out, " = ");
        mb_ci_buf_puts(out, item_var);
        mb_ci_buf_puts(out, ";\n");
        mb_ci_buf_put_indent(out, base_indent + 2u);
        mb_ci_buf_puts(out, "}\n");
        free(best_expr);
        break;
    }

    case MB_ITER_TERM_NTH:
        mb_ci_buf_put_indent(out, base_indent + 2u);
        mb_ci_buf_puts(out, "if (__term_nth == 0u) { ");
        mb_ci_buf_puts(out, term->out_var);
        mb_ci_buf_puts(out, ".is_some = true; ");
        mb_ci_buf_puts(out, term->out_var);
        mb_ci_buf_puts(out, ".val = ");
        mb_ci_buf_puts(out, item_var);
        mb_ci_buf_puts(out, "; break; }\n");
        mb_ci_buf_put_indent(out, base_indent + 2u);
        mb_ci_buf_puts(out, "__term_nth -= 1u;\n");
        break;

    case MB_ITER_TERM_COLLECT_TO_VEC:
        mb_ci_buf_put_indent(out, base_indent + 2u);
        if (term->push_fn != NULL) {
            mb_ci_buf_puts(out, term->push_fn);
            mb_ci_buf_putc(out, '(');
            mb_ci_buf_puts(out, term->out_var);
            mb_ci_buf_puts(out, ", ");
            mb_ci_buf_puts(out, item_var);
            mb_ci_buf_puts(out, ");\n");
        } else {
            mb_ci_buf_puts(out, "if ((");
            mb_ci_buf_puts(out, term->out_var);
            mb_ci_buf_puts(out, ").");
            mb_ci_buf_puts(out, term->len_field);
            mb_ci_buf_puts(out, " < (");
            mb_ci_buf_puts(out, term->out_var);
            mb_ci_buf_puts(out, ").");
            mb_ci_buf_puts(out, term->cap_field);
            mb_ci_buf_puts(out, ") { (");
            mb_ci_buf_puts(out, term->out_var);
            mb_ci_buf_puts(out, ").");
            mb_ci_buf_puts(out, term->data_field);
            mb_ci_buf_puts(out, "[(");
            mb_ci_buf_puts(out, term->out_var);
            mb_ci_buf_puts(out, ").");
            mb_ci_buf_puts(out, term->len_field);
            mb_ci_buf_puts(out, "] = ");
            mb_ci_buf_puts(out, item_var);
            mb_ci_buf_puts(out, "; (");
            mb_ci_buf_puts(out, term->out_var);
            mb_ci_buf_puts(out, ").");
            mb_ci_buf_puts(out, term->len_field);
            mb_ci_buf_puts(out, " += 1u; }\n");
        }
        break;

    case MB_ITER_TERM_COLLECT_TO_ARRAY:
        mb_ci_buf_put_indent(out, base_indent + 2u);
        mb_ci_buf_puts(out, "if (");
        mb_ci_buf_puts(out, term->len_var);
        mb_ci_buf_puts(out, " < ");
        ci_put_uid_prefix(out, pipe->id);
        mb_ci_buf_puts(out, "capacity) { ");
        mb_ci_buf_puts(out, term->out_var);
        mb_ci_buf_putc(out, '[');
        mb_ci_buf_puts(out, term->len_var);
        mb_ci_buf_puts(out, "] = ");
        mb_ci_buf_puts(out, item_var);
        mb_ci_buf_puts(out, "; ");
        mb_ci_buf_puts(out, term->len_var);
        mb_ci_buf_puts(out, " += 1u; } else { break; }\n");
        break;

    case MB_ITER_TERM_NONE:
        break;
    }

    mb_ci_buf_put_indent(out, base_indent + 1u);
    mb_ci_buf_puts(out, "}\n");
    mb_ci_buf_put_indent(out, base_indent);
    mb_ci_buf_puts(out, "}\n");

    free(item_var);
    ci_free_emit_tree(root);
    return out->oom ? ci_err(MB_CI_ERR_OOM, "buffer OOM") : ci_ok();
}
