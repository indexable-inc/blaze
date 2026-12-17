#if !defined(_WIN32) && !defined(_XOPEN_SOURCE)
#define _XOPEN_SOURCE 700
#endif

#include "macro.h"
#include "ast.h"
#include "const_eval.h"
#include "diag.h"
#include "workspace.h"

#include <ctype.h>
#include <errno.h>
#include <limits.h>
#include <stdarg.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>

#define MB_MACRO_MAX_DEPTH 256u
#define MB_MACRO_MAX_REP_DEPTH 16u

static void m_diag_report(FILE *err_out, const char *filename,
                          const MbSpan *span, const char *fmt, ...) {
    MbDiagSink *sink = mb_diag_active();
    va_list args;
    va_start(args, fmt);
    if (sink != NULL) {
        char msg[MB_DIAG_MSG_CAP];
        va_list record_args;
        va_copy(record_args, args);
        int n = vsnprintf(msg, sizeof(msg), fmt, record_args);
        va_end(record_args);
        if (n >= 0 && (size_t)n >= sizeof(msg)) {
            memcpy(msg + sizeof(msg) - sizeof("..."), "...", sizeof("..."));
        }
        if (!mb_diag_record(sink, MB_DIAG_MACRO, filename,
                            span != NULL ? span->line : 0u,
                            span != NULL ? span->col : 0u,
                            n < 0 ? "failed to format macro diagnostic" : msg) ||
            sink->suppress_stream) {
            va_end(args);
            return;
        }
    }
    if (err_out != NULL) {
        if (span != NULL) {
            (void)fprintf(err_out, "%s:%lu:%lu: macro error: ",
                          filename != NULL ? filename : "<input>",
                          (unsigned long)span->line, (unsigned long)span->col);
        } else {
            (void)fprintf(err_out, "%s: macro error: ",
                          filename != NULL ? filename : "<input>");
        }
        (void)vfprintf(err_out, fmt, args);
        (void)fputc('\n', err_out);
    }
    va_end(args);
}

typedef struct MbTokVec {
    MbToken *items;
    size_t len;
    size_t cap;
} MbTokVec;

static void tv_init(MbTokVec *v) {
    v->items = NULL;
    v->len = 0u;
    v->cap = 0u;
}

static void tv_free(MbTokVec *v) {
    free(v->items);
    v->items = NULL;
    v->len = 0u;
    v->cap = 0u;
}

static size_t macro_grow_count(size_t count, size_t extra, size_t elem_size) {
    if (extra > SIZE_MAX / elem_size || count > SIZE_MAX / elem_size - extra) {
        (void)fprintf(stderr, "mblaze error: macro array size overflow\n");
        abort();
    }
    return count + extra;
}

static void tv_push(MbTokVec *v, MbToken tok) {
    if (v->len == v->cap) {
        size_t ncap = macro_grow_count(v->cap, v->cap ? v->cap : 64u, sizeof(*v->items));
        MbToken *nitems = (MbToken *)realloc(v->items, ncap * sizeof(MbToken));
        if (nitems == NULL) {
            (void)fprintf(stderr, "mblaze error: out of memory in macro expander\n");
            abort();
        }
        v->items = nitems;
        v->cap = ncap;
    }
    v->items[v->len] = tok;
    v->len += 1u;
}

static void tv_push_slice(MbTokVec *v, const MbToken *src, size_t n) {
    size_t i;
    for (i = 0u; i < n; i += 1u) {
        tv_push(v, src[i]);
    }
}

static MbToken make_syn_tok(MbTokKind kind, const char *text, MbSpan span) {
    MbToken t = {0};
    t.kind = kind;
    t.span = span;
    t.text = mb_str_from_cstr(text);
    return t;
}

static MbToken make_str_tok(MbArena *arena, MbStr s, MbSpan span) {
    MbToken t = {0};
    t.kind = MB_TOK_STRING;
    t.span = span;
    t.text = mb_arena_copy_str(arena, s);
    t.str_val = t.text;
    return t;
}

static MbToken make_byte_str_tok(MbArena *arena, MbStr s, MbSpan span) {
    MbToken t = {0};
    t.kind = MB_TOK_BYTE_STRING;
    t.span = span;
    t.text = mb_arena_copy_str(arena, s);
    t.str_val = t.text;
    return t;
}

static MbToken make_int_tok(uint64_t val, const char *suffix, MbSpan span) {
    MbToken t = {0};
    t.kind = MB_TOK_INT;
    t.span = span;
    t.int_val = val;
    t.text = mb_str_from_cstr("0");
    if (suffix != NULL) {
        t.int_suffix = mb_str_from_cstr(suffix);
    }
    return t;
}

static bool macro_load_file(MbArena *arena, const char *path, char **out_buf, size_t *out_len);

static void resolve_rel_path(const char *cur_file, MbStr rel, MbStrBuf *out_sb) {
    mb_strbuf_init(out_sb);
    bool absolute = rel.len > 0u && rel.ptr[0] == '/';
#ifdef _WIN32
    absolute = absolute || (rel.len > 0u && rel.ptr[0] == '\\') ||
               (rel.len >= 3u && rel.ptr[1] == ':' &&
                (rel.ptr[2] == '/' || rel.ptr[2] == '\\'));
#endif
    if (absolute) {
        mb_strbuf_push_str(out_sb, rel);
        return;
    }
    if (cur_file != NULL) {
        const char *slash = strrchr(cur_file, '/');
#ifdef _WIN32
        const char *back = strrchr(cur_file, '\\');
        if (back != NULL && (slash == NULL || back > slash)) { slash = back; }
#endif
        if (slash != NULL) {
            MbStr dir_s;
            dir_s.ptr = cur_file;
            dir_s.len = (size_t)(slash - cur_file) + 1u;
            mb_strbuf_push_str(out_sb, dir_s);
        }
    }
    mb_strbuf_push_str(out_sb, rel);
}

/* An absolute result also keeps include_str! from prepending the source
 * directory a second time when the original filename was relative. */
static bool manifest_dir_token(MbArena *arena, const char *filename, MbSpan span,
                               MbTokVec *out, FILE *err_out) {
    MbStrBuf path;
    char *dir;
    size_t root = 1u;
    size_t len;
    resolve_rel_path(filename, mb_str_from_cstr("."), &path);
#ifdef _WIN32
    dir = _fullpath(NULL, path.data, 0u);
#else
    dir = realpath(path.data, NULL);
#endif
    if (dir == NULL) {
        m_diag_report(err_out, filename, &span, "cannot resolve '%s': %s",
                      path.data, strerror(errno));
        mb_strbuf_free(&path);
        return false;
    }
#ifdef _WIN32
    for (char *p = dir; *p != '\0'; ++p) {
        if (*p == '\\') { *p = '/'; }
    }
    if (dir[1] == ':') {
        root = 3u;
    } else if (dir[0] == '/' && dir[1] == '/') {
        const char *share = strchr(dir + 2, '/');
        const char *end = share != NULL ? strchr(share + 1, '/') : NULL;
        root = end != NULL ? (size_t)(end - dir) : strlen(dir);
    }
#endif
    len = strlen(dir);
    for (;;) {
        MbStr prefix = {dir, len};
#ifdef _WIN32
        struct _stat info;
#else
        struct stat info;
#endif
        mb_strbuf_clear(&path);
        mb_strbuf_push_str(&path, prefix);
        if (dir[len - 1u] != '/') { mb_strbuf_push_char(&path, '/'); }
        mb_strbuf_push_cstr(&path, "Cargo.toml");
#ifdef _WIN32
        if (_stat(path.data, &info) == 0) {
            if ((info.st_mode & _S_IFMT) == _S_IFREG) { break; }
#else
        if (stat(path.data, &info) == 0) {
            if (S_ISREG(info.st_mode)) { break; }
#endif
        } else if (errno != ENOENT) {
            m_diag_report(err_out, filename, &span, "cannot inspect '%s': %s",
                          path.data, strerror(errno));
            mb_strbuf_free(&path);
            free(dir);
            return false;
        }
        if (len <= root) {
            len = strlen(dir);
            break;
        }
        while (len > root && dir[len - 1u] != '/') { --len; }
        if (len > root) { --len; }
    }
    dir[len] = '\0';
    tv_push(out, make_str_tok(arena, mb_str_from_cstr(dir), span));
    mb_strbuf_free(&path);
    free(dir);
    return true;
}

static const char *const *g_active_features = NULL;
static size_t g_active_feature_count = 0u;

void mb_set_active_features(const char *const *features, size_t count) {
    g_active_features = features;
    g_active_feature_count = count;
}

void mb_macro_env_init(MbMacroEnv *env) {
    env->target_arch = mb_target_cfg_host().target_arch;
    env->defs = NULL;
    env->count = 0u;
    env->cap = 0u;
    env->current_crate = mb_str_empty();
}

void mb_macro_env_free(MbMacroEnv *env) {
    free(env->defs);
    env->defs = NULL;
    env->count = 0u;
    env->cap = 0u;
    env->current_crate = mb_str_empty();
}

void mb_macro_env_set_current_crate(MbMacroEnv *env, MbStr crate_name) {
    if (env == NULL) {
        return;
    }
    env->current_crate = crate_name;
}

static bool is_self_forwarding_macro(const MbMacroDef *def) {
    size_t k;
    if (def->arm_count != 1u || def->arms == NULL) {
        return false;
    }
    for (k = 0u; k + 1u < def->arms[0].tmpl_len; k += 1u) {
        if (mb_str_eq(def->arms[0].tmpl[k].text, def->name) &&
            def->arms[0].tmpl[k + 1u].kind == MB_TOK_BANG) {
            return true;
        }
    }
    return false;
}

static void macro_env_add(MbMacroEnv *env, MbMacroDef def) {
    size_t i;
    bool has_existing_name = false;
    for (i = 0u; i < env->count; i += 1u) {
        if (mb_str_eq(env->defs[i].name, def.name)) {
            has_existing_name = true;
            if (mb_str_eq(env->defs[i].def_crate, def.def_crate)) {
                if (is_self_forwarding_macro(&def)) {
                    return;
                }
                env->defs[i] = def;
                return;
            }
        }
    }
    if (has_existing_name && is_self_forwarding_macro(&def)) {
        return;
    }
    if (env->count == env->cap) {
        size_t ncap = macro_grow_count(env->cap, env->cap ? env->cap : 16u, sizeof(*env->defs));
        MbMacroDef *ndefs = (MbMacroDef *)realloc(env->defs, ncap * sizeof(MbMacroDef));
        if (ndefs == NULL) {
            (void)fprintf(stderr, "mblaze error: out of memory in macro env\n");
            abort();
        }
        env->defs = ndefs;
        env->cap = ncap;
    }
    env->defs[env->count] = def;
    env->count += 1u;
}

static const MbMacroDef *macro_env_find_in_crate(
    const MbMacroEnv *env,
    MbStr def_crate,
    MbStr name
) {
    size_t i;
    if (env == NULL) {
        return NULL;
    }
    for (i = env->count; i > 0u; i -= 1u) {
        const MbMacroDef *d = &env->defs[i - 1u];
        if (mb_str_eq(d->name, name) && mb_str_eq(d->def_crate, def_crate)) {
            return d;
        }
    }
    return NULL;
}

static const MbMacroDef *macro_env_find(const MbMacroEnv *env, MbStr name) {
    size_t i;
    if (env == NULL) {
        return NULL;
    }
    {
        const MbMacroDef *local = macro_env_find_in_crate(env, env->current_crate, name);
        if (local != NULL) {
            return local;
        }
    }
    for (i = env->count; i > 0u; i -= 1u) {
        if (mb_str_eq(env->defs[i - 1u].name, name)) {
            return &env->defs[i - 1u];
        }
    }
    return NULL;
}

static bool is_open_delim(MbTokKind k) {
    return k == MB_TOK_LPAREN || k == MB_TOK_LBRACKET || k == MB_TOK_LBRACE;
}

static MbTokKind matching_close(MbTokKind k) {
    if (k == MB_TOK_LPAREN) { return MB_TOK_RPAREN; }
    if (k == MB_TOK_LBRACKET) { return MB_TOK_RBRACKET; }
    if (k == MB_TOK_LBRACE) { return MB_TOK_RBRACE; }
    return MB_TOK_EOF;
}

/* Given toks[open_idx] is '(', '[', or '{', return index of matching closer, or len on error. */
static size_t find_matching_delim(const MbToken *toks, size_t len, size_t open_idx) {
    MbTokKind local[32];
    MbTokKind *stack = local;
    size_t cap = sizeof(local) / sizeof(local[0]);
    size_t depth = 0u;
    size_t result = len;
    size_t i;
    if (open_idx >= len || !is_open_delim(toks[open_idx].kind)) {
        return len;
    }
    for (i = open_idx; i < len; i += 1u) {
        MbTokKind kind = toks[i].kind;
        if (is_open_delim(kind)) {
            if (depth == cap) {
                MbTokKind *grown;
                cap = macro_grow_count(cap, cap, sizeof(*stack));
                grown = (MbTokKind *)malloc(cap * sizeof(*stack));
                if (grown == NULL) {
                    (void)fprintf(stderr, "mblaze error: out of memory matching delimiters\n");
                    abort();
                }
                memcpy(grown, stack, depth * sizeof(*stack));
                if (stack != local) { free(stack); }
                stack = grown;
            }
            stack[depth++] = matching_close(kind);
        } else if (kind == MB_TOK_RPAREN || kind == MB_TOK_RBRACKET || kind == MB_TOK_RBRACE) {
            if (stack[--depth] != kind) { break; }
            if (depth == 0u) {
                result = i;
                break;
            }
        }
    }
    if (stack != local) { free(stack); }
    return result;
}

/* -------------------------------------------------------------------------
 * #[cfg(...)] / cfg!(...) predicate evaluator
 * ------------------------------------------------------------------------- */

/* Stage 0 deliberately detects intrinsic dispatch before evaluating cfg:
 * the arch import itself can be inside a target_arch-gated SIMD branch.
 * Prescan and expansion must both select the portable implementation.
 * Match only path tokens, never literal contents. */
static const char *module_arch(const MbTokenList *in) {
    for (size_t i = 0u; i + 3u < in->len; ++i) {
        if (in->items[i].kind == MB_TOK_IDENT &&
            in->items[i + 1u].kind == MB_TOK_COLONCOLON &&
            in->items[i + 2u].kind == MB_TOK_IDENT &&
            in->items[i + 3u].kind == MB_TOK_COLONCOLON &&
            mb_str_eq_cstr(in->items[i + 2u].text, "arch") &&
            (mb_str_eq_cstr(in->items[i].text, "core") || mb_str_eq_cstr(in->items[i].text, "std"))) {
            return "c99";
        }
    }
    return mb_target_cfg_host().target_arch;
}

/* A valid predicate always advances the cursor, even when false. Leave it
 * untouched on error so not(...) cannot invert a recursion failure. */
static bool eval_cfg(const MbToken *toks, size_t len, size_t *pos_io, const char *arch,
                     uint32_t depth) {
    size_t p = *pos_io;
    if (p >= len || depth > MB_MACRO_MAX_DEPTH) {
        return false;
    }
    if (toks[p].kind == MB_TOK_IDENT || toks[p].kind == MB_TOK_KW_TRUE || toks[p].kind == MB_TOK_KW_FALSE) {
        MbStr name = toks[p].text;
        p += 1u;
        if (p < len && toks[p].kind == MB_TOK_LPAREN) {
            size_t close_idx = find_matching_delim(toks, len, p);
            size_t cur = p + 1u;
            if (close_idx >= len) {
                return false;
            }
            if (mb_str_eq_cstr(name, "not")) {
                bool inner = eval_cfg(toks, close_idx, &cur, arch, depth + 1u);
                if (cur == p + 1u) { return false; }
                if (cur < close_idx && toks[cur].kind == MB_TOK_COMMA) { ++cur; }
                if (cur != close_idx) { return false; }
                *pos_io = close_idx + 1u;
                return !inner;
            }
            if (mb_str_eq_cstr(name, "all") || mb_str_eq_cstr(name, "any")) {
                bool all = mb_str_eq_cstr(name, "all");
                bool acc = all;
                while (cur < close_idx) {
                    size_t before = cur;
                    bool sub = eval_cfg(toks, close_idx, &cur, arch, depth + 1u);
                    if (cur == before) { return false; }
                    acc = all ? (acc && sub) : (acc || sub);
                    if (cur < close_idx) {
                        if (toks[cur].kind != MB_TOK_COMMA) { return false; }
                        ++cur;
                    }
                }
                *pos_io = close_idx + 1u;
                return acc;
            }
            *pos_io = close_idx + 1u;
            return false;
        }
        if (p < len && toks[p].kind == MB_TOK_EQ && p + 1u < len && toks[p + 1u].kind == MB_TOK_STRING) {
            MbStr val = toks[p + 1u].str_val;
            *pos_io = p + 2u;
            MbTargetCfg cfg = mb_target_cfg_host();
            if (mb_str_eq_cstr(name, "target_pointer_width")) { return mb_str_eq_cstr(val, cfg.target_pointer_width); }
            if (mb_str_eq_cstr(name, "target_has_atomic")) { return mb_target_has_atomic(&cfg, val.ptr, val.len); }
            if (mb_str_eq_cstr(name, "target_endian")) { return mb_str_eq_cstr(val, cfg.target_endian); }
            if (mb_str_eq_cstr(name, "target_os")) { return mb_str_eq_cstr(val, cfg.target_os); }
            if (mb_str_eq_cstr(name, "target_arch")) { return mb_str_eq_cstr(val, arch); }
            if (mb_str_eq_cstr(name, "target_vendor")) { return mb_str_eq_cstr(val, cfg.target_vendor); }
            if (mb_str_eq_cstr(name, "target_family")) { return mb_str_eq_cstr(val, cfg.target_family); }
            if (mb_str_eq_cstr(name, "feature")) {
                if (g_active_features != NULL) {
                    size_t fi;
                    for (fi = 0u; fi < g_active_feature_count; fi += 1u) {
                        if (g_active_features[fi] != NULL && mb_str_eq_cstr(val, g_active_features[fi])) {
                            return true;
                        }
                    }
                }
                return false;
            }
            return false;
        }
        *pos_io = p;
        if (mb_str_eq_cstr(name, "unix") || mb_str_eq_cstr(name, "windows")) {
            return mb_str_eq_cstr(name, mb_target_cfg_host().target_family);
        }
        if (mb_str_eq_cstr(name, "true") || mb_str_eq_cstr(name, "mblaze")) {
            return true;
        }
        if (mb_str_eq_cstr(name, "test") || mb_str_eq_cstr(name, "blaze_check") ||
            mb_str_eq_cstr(name, "false") ||
            mb_str_eq_cstr(name, "debug_assertions") || mb_str_eq_cstr(name, "miri") ||
            mb_str_eq_cstr(name, "doc")) {
            return false;
        }
        return false;
    }
    return false;
}

/* Project an outer meta item back into #[...] tokens so the parser sees
 * exactly the same repr, derive and path attributes as in unconditional code.
 * A selected cfg(false) removes the whole item, including earlier attributes. */
static bool expand_outer_meta(const MbToken *toks, size_t start, size_t end,
                              size_t hash, size_t close, const char *arch,
                              MbTokVec *out, MbStr *mod_path, uint32_t depth, bool *keep) {
    size_t pos = start + 2u;
    if (start >= end || depth > MB_MACRO_MAX_DEPTH) { return false; }
    if (toks[start].kind == MB_TOK_IDENT) {
        MbStr name = toks[start].text;
        if (start + 1u == end && mb_str_eq_cstr(name, "test")) {
            *keep = false;
            return true;
        }
        if (pos < end && toks[start + 1u].kind == MB_TOK_LPAREN &&
            (mb_str_eq_cstr(name, "cfg") || mb_str_eq_cstr(name, "cfg_attr"))) {
            size_t limit = end - 1u;
            bool active;
            if (toks[limit].kind != MB_TOK_RPAREN || pos >= limit) { return false; }
            active = eval_cfg(toks, limit, &pos, arch, depth);
            if (pos == start + 2u) { return false; }
            if (mb_str_eq_cstr(name, "cfg")) {
                if (pos < limit && toks[pos].kind == MB_TOK_COMMA) { ++pos; }
                if (pos != limit) { return false; }
                *keep = active;
                return true;
            }
            if (pos >= limit || toks[pos].kind != MB_TOK_COMMA) { return false; }
            if (!active) { return true; }
            while (++pos < limit) {
                size_t first = pos;
                while (pos < limit && toks[pos].kind != MB_TOK_COMMA) {
                    if (is_open_delim(toks[pos].kind)) {
                        pos = find_matching_delim(toks, limit, pos);
                        if (pos >= limit) { return false; }
                    }
                    ++pos;
                }
                if (!expand_outer_meta(toks, first, pos, hash, close, arch,
                                       out, mod_path, depth + 1u, keep)) { return false; }
                if (!*keep) { break; }
            }
            return true;
        }
    }
    if (mod_path != NULL && end - start == 3u && toks[start].kind == MB_TOK_IDENT &&
        mb_str_eq_cstr(toks[start].text, "path") && toks[start + 1u].kind == MB_TOK_EQ &&
        toks[pos].kind == MB_TOK_STRING) {
        *mod_path = toks[pos].str_val;
    }
    if (out != NULL) {
        tv_push_slice(out, toks + hash, 2u);
        tv_push_slice(out, toks + start, end - start);
        tv_push(out, toks[close]);
    }
    return true;
}

/* Skip one item starting at toks[i] (after attributes), returning next index */
static bool tok_is_ident_like(MbTokKind k);

static size_t skip_one_item_tokens(const MbToken *toks, size_t len, size_t i) {
    bool ends_at_semi = false;
    bool is_comma_elem = false;
    bool is_if_stmt = false;
    while (i < len && toks[i].kind == MB_TOK_HASH) {
        size_t br = i + 1u;
        if (br < len && toks[br].kind == MB_TOK_BANG) { br += 1u; }
        if (br < len && toks[br].kind == MB_TOK_LBRACKET) {
            size_t cl = find_matching_delim(toks, len, br);
            if (cl >= len) { return len; }
            i = cl + 1u;
        } else {
            break;
        }
    }
    /* Peek past optional `pub[(...)]` visibility to classify item vs comma-delimited field/arm/variant. */
    {
        size_t p = i;
        if (p < len && toks[p].kind == MB_TOK_KW_PUB) {
            p += 1u;
            if (p < len && toks[p].kind == MB_TOK_LPAREN) {
                size_t cl = find_matching_delim(toks, len, p);
                p = (cl < len) ? (cl + 1u) : len;
            }
        }
        if (p < len) {
            MbTokKind fk = toks[p].kind;
            if (fk == MB_TOK_KW_USE || fk == MB_TOK_KW_TYPE || fk == MB_TOK_KW_STATIC ||
                fk == MB_TOK_KW_LET ||
                (fk == MB_TOK_KW_CONST && p + 1u < len &&
                 toks[p + 1u].kind != MB_TOK_KW_FN && toks[p + 1u].kind != MB_TOK_KW_UNSAFE)) {
                ends_at_semi = true;
            } else if (fk == MB_TOK_LBRACE) {
                size_t cl = find_matching_delim(toks, len, p);
                return (cl < len) ? (cl + 1u) : len;
            } else if (fk == MB_TOK_KW_IF) {
                is_if_stmt = true;
            } else if (fk == MB_TOK_KW_FN || fk == MB_TOK_KW_STRUCT || fk == MB_TOK_KW_ENUM ||
                       fk == MB_TOK_KW_TRAIT || fk == MB_TOK_KW_IMPL || fk == MB_TOK_KW_MOD ||
                       fk == MB_TOK_KW_UNSAFE || fk == MB_TOK_KW_EXTERN ||
                       fk == MB_TOK_KW_CONST || fk == MB_TOK_KW_WHILE || fk == MB_TOK_KW_FOR ||
                       fk == MB_TOK_KW_LOOP || fk == MB_TOK_KW_MATCH ||
                       (fk == MB_TOK_IDENT && mb_str_eq_cstr(toks[p].text, "macro_rules"))) {
                /* Block/semi-terminated item or statement */
            } else if (fk == MB_TOK_IDENT && p + 1u < len && toks[p + 1u].kind == MB_TOK_BANG) {
                /* Macro invocation item/stmt */
            } else {
                /* Check for path-qualified macro invocation, e.g. `std::thread_local! { ... }` */
                size_t mp = p;
                bool is_path_macro = false;
                if (mp < len && toks[mp].kind == MB_TOK_COLONCOLON) {
                    mp += 1u;
                }
                if (mp < len && tok_is_ident_like(toks[mp].kind)) {
                    mp += 1u;
                    while (mp + 1u < len && toks[mp].kind == MB_TOK_COLONCOLON &&
                           tok_is_ident_like(toks[mp + 1u].kind)) {
                        mp += 2u;
                    }
                    if (mp < len && toks[mp].kind == MB_TOK_BANG) {
                        is_path_macro = true;
                    }
                }
                if (!is_path_macro) {
                    /* Struct field, struct literal field, match arm, enum variant, etc. */
                    is_comma_elem = true;
                }
            }
        }
    }
    if (is_comma_elem) {
        size_t angle = 0u;
        size_t after_block = len;
        while (i < len && toks[i].kind != MB_TOK_EOF) {
            MbTokKind k = toks[i].kind;
            /* Tokens such as (x, y), [x] and &x can also start the next
             * pattern. Its top-level arrow disambiguates a comma-less arm. */
            if (k == MB_TOK_FATARROW && after_block < len) { return after_block; }
            if (k == MB_TOK_LPAREN || k == MB_TOK_LBRACKET || k == MB_TOK_LBRACE) {
                size_t cl = find_matching_delim(toks, len, i);
                if (cl >= len) { return len; }
                if (angle == 0u && k == MB_TOK_LBRACE && i > 0u &&
                    toks[i - 1u].kind == MB_TOK_FATARROW) {
                    /* A direct block arm may omit its comma, unless the block
                     * is the start of a larger postfix/infix expression. */
                    MbTokKind next = (cl + 1u < len) ? toks[cl + 1u].kind : MB_TOK_EOF;
                    after_block = cl + 1u;
                    switch (next) {
                        case MB_TOK_LT:
                            /* This is a comparison, not generic arguments. */
                            i = cl + 2u;
                            continue;
                        case MB_TOK_DOT: case MB_TOK_QUESTION:
                        case MB_TOK_LPAREN: case MB_TOK_LBRACKET:
                        case MB_TOK_KW_AS:
                        case MB_TOK_PLUS: case MB_TOK_MINUS: case MB_TOK_STAR:
                        case MB_TOK_SLASH: case MB_TOK_PERCENT:
                        case MB_TOK_EQ: case MB_TOK_EQEQ: case MB_TOK_NE:
                        case MB_TOK_LE: case MB_TOK_GT: case MB_TOK_GE:
                        case MB_TOK_ANDAND: case MB_TOK_OROR:
                        case MB_TOK_AMP: case MB_TOK_PIPE: case MB_TOK_CARET:
                        case MB_TOK_SHL: case MB_TOK_SHR:
                        case MB_TOK_PLUS_EQ: case MB_TOK_MINUS_EQ: case MB_TOK_STAR_EQ:
                        case MB_TOK_SLASH_EQ: case MB_TOK_PERCENT_EQ:
                        case MB_TOK_AMP_EQ: case MB_TOK_PIPE_EQ: case MB_TOK_CARET_EQ:
                        case MB_TOK_SHL_EQ: case MB_TOK_SHR_EQ:
                        case MB_TOK_DOTDOT: case MB_TOK_DOTDOTEQ:
                            break;
                        default:
                            return cl + ((next == MB_TOK_COMMA) ? 2u : 1u);
                    }
                }
                i = cl + 1u;
                continue;
            }
            if (k == MB_TOK_LT) { angle += 1u; i += 1u; continue; }
            if (k == MB_TOK_GT && angle > 0u) { angle -= 1u; i += 1u; continue; }
            if (k == MB_TOK_SHR && angle > 0u) { angle = (angle >= 2u) ? (angle - 2u) : 0u; i += 1u; continue; }
            if (angle == 0u) {
                if (k == MB_TOK_COMMA) {
                    return i + 1u;
                }
                if (k == MB_TOK_SEMI) {
                    return i + 1u;
                }
                if (k == MB_TOK_RBRACE || k == MB_TOK_RPAREN || k == MB_TOK_RBRACKET) {
                    return i;
                }
            }
            i += 1u;
        }
        return i;
    }
    while (i < len && toks[i].kind != MB_TOK_EOF) {
        MbTokKind k = toks[i].kind;
        if (k == MB_TOK_SEMI) {
            return i + 1u;
        }
        if (k == MB_TOK_LBRACE) {
            size_t cl = find_matching_delim(toks, len, i);
            if (cl >= len) { return len; }
            if (ends_at_semi) {
                i = cl + 1u;
                continue;
            }
            if (is_if_stmt && cl + 1u < len && toks[cl + 1u].kind == MB_TOK_KW_ELSE) {
                i = cl + 2u;
                continue;
            }
            if (cl + 1u < len && (toks[cl + 1u].kind == MB_TOK_DOT || toks[cl + 1u].kind == MB_TOK_QUESTION)) {
                ends_at_semi = true;
                i = cl + 1u;
                continue;
            }
            if (cl + 1u < len && toks[cl + 1u].kind == MB_TOK_SEMI) {
                return cl + 2u;
            }
            return cl + 1u;
        }
        if (k == MB_TOK_LPAREN || k == MB_TOK_LBRACKET) {
            size_t cl = find_matching_delim(toks, len, i);
            if (cl >= len) { return len; }
            i = cl + 1u;
            continue;
        }
        i += 1u;
    }
    return i;
}

/* -------------------------------------------------------------------------
 * macro_rules! pattern matching & template substitution
 * ------------------------------------------------------------------------- */

typedef struct MbMacroCapture {
    MbStr name;
    bool is_rep;
    bool compound_expr;
    /* Single capture: slice in arg tokens */
    const MbToken *toks;
    size_t len;
    /* Repeated capture: array of single captures */
    struct MbMacroCapture *reps;
    size_t rep_count;
} MbMacroCapture;

typedef struct MbMacroBindings {
    MbMacroCapture *items;
    size_t count;
    size_t cap;
} MbMacroBindings;

static void bind_init(MbMacroBindings *b) {
    b->items = NULL;
    b->count = 0u;
    b->cap = 0u;
}

static void bind_free_cap(MbMacroCapture *c) {
    size_t i;
    if (c->reps != NULL) {
        for (i = 0u; i < c->rep_count; i += 1u) {
            bind_free_cap(&c->reps[i]);
        }
        free(c->reps);
    }
}

static void bind_free(MbMacroBindings *b) {
    size_t i;
    for (i = 0u; i < b->count; i += 1u) {
        bind_free_cap(&b->items[i]);
    }
    free(b->items);
    b->items = NULL;
    b->count = 0u;
    b->cap = 0u;
}

static MbMacroCapture *bind_find(MbMacroBindings *b, MbStr name) {
    size_t i;
    for (i = 0u; i < b->count; i += 1u) {
        if (mb_str_eq(b->items[i].name, name)) {
            return &b->items[i];
        }
    }
    return NULL;
}

static MbMacroCapture *bind_add(MbMacroBindings *b, MbStr name) {
    if (b->count == b->cap) {
        size_t ncap = macro_grow_count(b->cap, b->cap ? b->cap : 16u, sizeof(*b->items));
        MbMacroCapture *nitems = (MbMacroCapture *)realloc(b->items, ncap * sizeof(MbMacroCapture));
        if (nitems == NULL) {
            (void)fprintf(stderr, "mblaze error: out of memory in macro bindings\n");
            abort();
        }
        b->items = nitems;
        b->cap = ncap;
    }
    b->items[b->count] = (MbMacroCapture){ .name = name };
    b->count += 1u;
    return &b->items[b->count - 1u];
}

static void bind_append_rep(MbMacroBindings *b, MbStr name, MbMacroCapture elem) {
    MbMacroCapture *slot = bind_find(b, name);
    MbMacroCapture *nreps;
    if (slot == NULL) {
        slot = bind_add(b, name);
        slot->is_rep = true;
    }
    size_t count = macro_grow_count(slot->rep_count, 1u, sizeof(*nreps));
    nreps = (MbMacroCapture *)realloc(slot->reps, count * sizeof(*nreps));
    if (nreps == NULL) {
        (void)fprintf(stderr, "mblaze error: out of memory in macro rep bindings\n");
        abort();
    }
    slot->reps = nreps;
    slot->reps[slot->rep_count] = elem;
    slot->rep_count = count;
}

static bool tok_eq_literal(const MbToken *a, const MbToken *b) {
    if (a->kind != b->kind) {
        return false;
    }
    if (a->kind == MB_TOK_IDENT || a->kind == MB_TOK_INT || a->kind == MB_TOK_FLOAT ||
        a->kind == MB_TOK_CHAR || a->kind == MB_TOK_STRING ||
        a->kind == MB_TOK_BYTE_STRING || a->kind == MB_TOK_LIFETIME) {
        return mb_str_eq(a->text, b->text);
    }
    return true;
}

static bool tok_is_ident_like(MbTokKind k) {
    if (k == MB_TOK_IDENT) { return true; }
    return k >= MB_TOK_KW_FN && k <= MB_TOK_KW_EXTERN;
}

static bool match_fragment(
    MbStr frag,
    const MbToken *args,
    size_t arg_len,
    size_t *arg_pos_io,
    MbTokKind follow_kind,
    bool has_follow,
    size_t *out_start,
    size_t *out_end
) {
    size_t p = *arg_pos_io;
    /* Private visibility may consume no tokens, including at the end of a group. */
    bool vis = mb_str_eq_cstr(frag, "vis");
    if (p > arg_len || (p == arg_len && !vis)) {
        return false;
    }
    *out_start = p;

    if (mb_str_eq_cstr(frag, "ident")) {
        if (!tok_is_ident_like(args[p].kind)) {
            return false;
        }
        *out_end = p + 1u;
        *arg_pos_io = p + 1u;
        return true;
    }
    if (mb_str_eq_cstr(frag, "lifetime")) {
        if (args[p].kind != MB_TOK_LIFETIME) {
            return false;
        }
        *out_end = p + 1u;
        *arg_pos_io = p + 1u;
        return true;
    }
    if (mb_str_eq_cstr(frag, "tt")) {
        if (is_open_delim(args[p].kind)) {
            size_t cl = find_matching_delim(args, arg_len, p);
            if (cl >= arg_len) { return false; }
            *out_end = cl + 1u;
            *arg_pos_io = cl + 1u;
            return true;
        }
        *out_end = p + 1u;
        *arg_pos_io = p + 1u;
        return true;
    }
    if (mb_str_eq_cstr(frag, "block")) {
        size_t cl;
        if (args[p].kind != MB_TOK_LBRACE) { return false; }
        cl = find_matching_delim(args, arg_len, p);
        if (cl >= arg_len) { return false; }
        *out_end = cl + 1u;
        *arg_pos_io = cl + 1u;
        return true;
    }
    if (mb_str_eq_cstr(frag, "literal")) {
        if (args[p].kind == MB_TOK_MINUS && p + 1u < arg_len &&
            (args[p + 1u].kind == MB_TOK_INT || args[p + 1u].kind == MB_TOK_FLOAT)) {
            *out_end = p + 2u;
            *arg_pos_io = p + 2u;
            return true;
        }
        if (args[p].kind == MB_TOK_INT || args[p].kind == MB_TOK_FLOAT ||
            args[p].kind == MB_TOK_CHAR ||
            args[p].kind == MB_TOK_STRING || args[p].kind == MB_TOK_BYTE_STRING ||
            args[p].kind == MB_TOK_KW_TRUE || args[p].kind == MB_TOK_KW_FALSE) {
            *out_end = p + 1u;
            *arg_pos_io = p + 1u;
            return true;
        }
        return false;
    }
    if (vis) {
        if (p < arg_len && args[p].kind == MB_TOK_KW_PUB) {
            p += 1u;
            if (p < arg_len && args[p].kind == MB_TOK_LPAREN) {
                size_t cl = find_matching_delim(args, arg_len, p);
                if (cl < arg_len) { p = cl + 1u; }
            }
        }
        *out_end = p;
        *arg_pos_io = p;
        return true;
    }
    if (mb_str_eq_cstr(frag, "path")) {
        if (args[p].kind == MB_TOK_COLONCOLON) { p += 1u; }
        if (p >= arg_len || !tok_is_ident_like(args[p].kind)) { return false; }
        p += 1u;
        while (p + 1u < arg_len && args[p].kind == MB_TOK_COLONCOLON) {
            if (tok_is_ident_like(args[p + 1u].kind)) {
                p += 2u;
            } else if (args[p + 1u].kind == MB_TOK_LT) {
                size_t angle = 1u;
                p += 2u;
                while (p < arg_len && angle > 0u) {
                    if (args[p].kind == MB_TOK_LT) { angle += 1u; }
                    else if (args[p].kind == MB_TOK_GT) { angle -= 1u; }
                    else if (args[p].kind == MB_TOK_SHR) { angle = (angle >= 2u) ? (angle - 2u) : 0u; }
                    p += 1u;
                }
            } else {
                break;
            }
        }
        *out_end = p;
        *arg_pos_io = p;
        return true;
    }
    if (mb_str_eq_cstr(frag, "ty")) {
        size_t angle = 0u;
        while (p < arg_len) {
            MbTokKind k = args[p].kind;
            if (angle == 0u && has_follow && k == follow_kind) {
                break;
            }
            if (angle == 0u && (k == MB_TOK_COMMA || k == MB_TOK_SEMI || k == MB_TOK_FATARROW ||
                                k == MB_TOK_EQ || k == MB_TOK_LBRACE || k == MB_TOK_RPAREN ||
                                k == MB_TOK_RBRACKET || k == MB_TOK_RBRACE)) {
                break;
            }
            if (is_open_delim(k)) {
                size_t cl = find_matching_delim(args, arg_len, p);
                if (cl >= arg_len) { return false; }
                p = cl + 1u;
                continue;
            }
            if (k == MB_TOK_LT || k == MB_TOK_SHL) {
                /* Container<<T as Trait>::Item, U> has two opens in one token. */
                angle += k == MB_TOK_SHL ? 2u : 1u;
            }
            else if (k == MB_TOK_GT) {
                if (angle == 0u) { break; }
                angle -= 1u;
            } else if (k == MB_TOK_SHR) {
                if (angle == 0u) { break; }
                angle = (angle >= 2u) ? (angle - 2u) : 0u;
            }
            p += 1u;
        }
        if (p == *out_start) { return false; }
        *out_end = p;
        *arg_pos_io = p;
        return true;
    }
    bool pat_param = mb_str_eq_cstr(frag, "pat_param");
    if (mb_str_eq_cstr(frag, "expr") || mb_str_eq_cstr(frag, "pat") || pat_param ||
        mb_str_eq_cstr(frag, "meta") || mb_str_eq_cstr(frag, "stmt")) {
        size_t angle = 0u;
        while (p < arg_len) {
            MbTokKind k = args[p].kind;
            if (angle == 0u && has_follow && k == follow_kind) {
                break;
            }
            if (angle == 0u && pat_param && (k == MB_TOK_PIPE || k == MB_TOK_OROR)) {
                break;
            }
            if ((angle == 0u && k == MB_TOK_COMMA) || k == MB_TOK_SEMI || k == MB_TOK_FATARROW ||
                k == MB_TOK_RPAREN || k == MB_TOK_RBRACKET || k == MB_TOK_RBRACE) {
                break;
            }
            if (is_open_delim(k)) {
                size_t cl = find_matching_delim(args, arg_len, p);
                if (cl >= arg_len) { return false; }
                p = cl + 1u;
                continue;
            }
            /* Commas inside ::<T, U> belong to the captured expression. */
            if ((k == MB_TOK_LT || k == MB_TOK_SHL) && (angle != 0u ||
                (p > *out_start && args[p - 1u].kind == MB_TOK_COLONCOLON))) {
                /* The lexer joins the two opens in ::<<T as Trait>::Item, U>. */
                angle += k == MB_TOK_SHL ? 2u : 1u;
            } else if (angle != 0u && k == MB_TOK_GT) {
                angle -= 1u;
            } else if (angle != 0u && k == MB_TOK_SHR) {
                angle = angle > 1u ? angle - 2u : 0u;
            }
            p += 1u;
        }
        if (p == *out_start || angle != 0u) { return false; }
        *out_end = p;
        *arg_pos_io = p;
        return true;
    }
    if (mb_str_eq_cstr(frag, "item")) {
        size_t next_i = skip_one_item_tokens(args, arg_len, p);
        if (next_i == p) { return false; }
        *out_end = next_i;
        *arg_pos_io = next_i;
        return true;
    }
    return false;
}

/* The arithmetic, comparison and bitwise operators are contiguous in lexer.h.
 * Assignment itself is a boundary (let x = $e), not a reason to group an RHS. */
static bool expr_operator(MbTokKind k) {
    return (k >= MB_TOK_PLUS && k <= MB_TOK_SHR && k != MB_TOK_EQ) ||
           k == MB_TOK_DOTDOT || k == MB_TOK_DOTDOTEQ;
}

static bool compound_expr_capture(const MbToken *t, size_t n) {
    size_t i;
    bool question = false;
    bool in_header;
    if (n < 2u) { return false; }
    if (t[0].kind == MB_TOK_KW_MOVE || t[0].kind == MB_TOK_PIPE ||
        t[0].kind == MB_TOK_OROR) {
        return false;
    }
    /* Ignore operators in a control-flow header. Skip its body like any
     * other balanced block, then inspect operators after the expression. */
    in_header = t[0].kind == MB_TOK_KW_IF || t[0].kind == MB_TOK_KW_MATCH ||
                t[0].kind == MB_TOK_KW_WHILE || t[0].kind == MB_TOK_KW_FOR;
    for (i = 0u; i < n; ++i) {
        MbTokKind k = t[i].kind;
        if (is_open_delim(k)) {
            if (k == MB_TOK_LBRACE) { in_header = false; }
            i = find_matching_delim(t, n, i);
        } else if (k == MB_TOK_KW_IF && i > 0u && t[i - 1u].kind == MB_TOK_KW_ELSE) {
            in_header = true;
        } else if (in_header) {
            continue;
        } else if ((k == MB_TOK_LT || k == MB_TOK_SHL) &&
                   i > 0u && t[i - 1u].kind == MB_TOK_COLONCOLON) {
            /* A turbofish on a path or method is not a comparison. */
            size_t depth = k == MB_TOK_SHL ? 2u : 1u;
            while (depth > 0u && i + 1u < n) {
                k = t[++i].kind;
                if (is_open_delim(k)) { i = find_matching_delim(t, n, i); }
                else if (k == MB_TOK_LT) { ++depth; }
                else if (k == MB_TOK_SHL) { depth += 2u; }
                else if (k == MB_TOK_GT) { --depth; }
                else if (k == MB_TOK_SHR) { depth = depth > 1u ? depth - 2u : 0u; }
            }
        } else if (expr_operator(k) || k == MB_TOK_KW_AS ||
                   (i == 0u && k == MB_TOK_BANG) || (question && k == MB_TOK_COLON)) {
            return true;
        } else if (k == MB_TOK_QUESTION) {
            question = true;
        }
    }
    return false;
}

static bool match_pat_seq(
    const MbToken *pat,
    size_t pat_len,
    const MbToken *args,
    size_t arg_len,
    size_t *arg_pos_io,
    MbMacroBindings *binds,
    uint32_t depth,
    bool *depth_exceeded
) {
    size_t pi = 0u;
    if (depth > MB_MACRO_MAX_DEPTH) {
        *depth_exceeded = true;
        return false;
    }
    while (pi < pat_len) {
        if (pat[pi].kind == MB_TOK_DOLLAR && pi + 1u < pat_len) {
            /* Repetition: $( ... ) [sep] (* | + | ?) */
            if (pat[pi + 1u].kind == MB_TOK_LPAREN) {
                size_t close_p = find_matching_delim(pat, pat_len, pi + 1u);
                size_t sub_start = pi + 2u;
                size_t sub_len;
                bool has_sep = false;
                MbToken sep_tok;
                MbTokKind rep_op;
                size_t after_rep;
                size_t iter_count = 0u;

                memset(&sep_tok, 0, sizeof(sep_tok));
                if (close_p >= pat_len || close_p + 1u >= pat_len) {
                    return false;
                }
                sub_len = close_p - sub_start;
                after_rep = close_p + 1u;
                if (pat[after_rep].kind != MB_TOK_STAR &&
                    pat[after_rep].kind != MB_TOK_PLUS &&
                    pat[after_rep].kind != MB_TOK_QUESTION) {
                    has_sep = true;
                    sep_tok = pat[after_rep];
                    after_rep += 1u;
                    if (after_rep >= pat_len) {
                        return false;
                    }
                }
                rep_op = pat[after_rep].kind;
                if (rep_op != MB_TOK_STAR && rep_op != MB_TOK_PLUS && rep_op != MB_TOK_QUESTION) {
                    return false;
                }
                pi = after_rep + 1u;

                /* Record any metavars inside sub-pattern as empty reps if 0 iterations */
                {
                    size_t si;
                    for (si = 0u; si + 2u < sub_len; si += 1u) {
                        if (pat[sub_start + si].kind == MB_TOK_DOLLAR &&
                            tok_is_ident_like(pat[sub_start + si + 1u].kind) &&
                            pat[sub_start + si + 2u].kind == MB_TOK_COLON) {
                            MbMacroCapture *slot = bind_find(binds, pat[sub_start + si + 1u].text);
                            if (slot == NULL) {
                                slot = bind_add(binds, pat[sub_start + si + 1u].text);
                                slot->is_rep = true;
                            }
                        }
                    }
                }

                for (;;) {
                    size_t save_arg = *arg_pos_io;
                    MbMacroBindings sub_b;
                    size_t bi;

                    if (iter_count > 0u && rep_op == MB_TOK_QUESTION) {
                        break;
                    }
                    if (iter_count > 0u && has_sep) {
                        if (*arg_pos_io >= arg_len || !tok_eq_literal(&args[*arg_pos_io], &sep_tok)) {
                            break;
                        }
                        *arg_pos_io += 1u;
                    }
                    bind_init(&sub_b);
                    if (!match_pat_seq(pat + sub_start, sub_len, args, arg_len, arg_pos_io,
                                       &sub_b, depth + 1u, depth_exceeded)) {
                        bind_free(&sub_b);
                        if (*depth_exceeded) { return false; }
                        *arg_pos_io = save_arg;
                        break;
                    }
                    for (bi = 0u; bi < sub_b.count; bi += 1u) {
                        bind_append_rep(binds, sub_b.items[bi].name, sub_b.items[bi]);
                        /* Transfer ownership of reps pointer */
                        sub_b.items[bi].reps = NULL;
                        sub_b.items[bi].rep_count = 0u;
                    }
                    bind_free(&sub_b);
                    iter_count += 1u;
                    if (*arg_pos_io == save_arg) {
                        break;
                    }
                }
                if (rep_op == MB_TOK_PLUS && iter_count == 0u) {
                    return false;
                }
                continue;
            }
            /* Metavariable: $name:frag */
            if (tok_is_ident_like(pat[pi + 1u].kind) &&
                pi + 3u < pat_len &&
                pat[pi + 2u].kind == MB_TOK_COLON &&
                tok_is_ident_like(pat[pi + 3u].kind)) {
                MbStr var_name = pat[pi + 1u].text;
                MbStr frag = pat[pi + 3u].text;
                bool has_follow = (pi + 4u < pat_len) && (pat[pi + 4u].kind != MB_TOK_DOLLAR);
                MbTokKind follow_kind = has_follow ? pat[pi + 4u].kind : MB_TOK_EOF;
                size_t s_idx = 0u;
                size_t e_idx = 0u;
                MbMacroCapture *cap;

                if (!match_fragment(frag, args, arg_len, arg_pos_io, follow_kind, has_follow, &s_idx, &e_idx)) {
                    return false;
                }
                cap = bind_add(binds, var_name);
                cap->is_rep = false;
                cap->toks = args + s_idx;
                cap->len = e_idx - s_idx;
                cap->compound_expr = mb_str_eq_cstr(frag, "expr") &&
                                     compound_expr_capture(cap->toks, cap->len);
                pi += 4u;
                continue;
            }
        }

        /* Delimited sub-group in pattern */
        if (is_open_delim(pat[pi].kind)) {
            size_t pat_cl = find_matching_delim(pat, pat_len, pi);
            size_t arg_cl;
            size_t inner_pos;
            if (pat_cl >= pat_len) { return false; }
            if (*arg_pos_io >= arg_len || args[*arg_pos_io].kind != pat[pi].kind) {
                return false;
            }
            arg_cl = find_matching_delim(args, arg_len, *arg_pos_io);
            if (arg_cl >= arg_len) { return false; }
            inner_pos = *arg_pos_io + 1u;
            if (!match_pat_seq(pat + pi + 1u, pat_cl - (pi + 1u), args, arg_cl,
                               &inner_pos, binds, depth + 1u, depth_exceeded)) {
                return false;
            }
            if (inner_pos != arg_cl) {
                return false;
            }
            *arg_pos_io = arg_cl + 1u;
            pi = pat_cl + 1u;
            continue;
        }

        /* Literal token match */
        if (*arg_pos_io >= arg_len || !tok_eq_literal(&pat[pi], &args[*arg_pos_io])) {
            return false;
        }
        *arg_pos_io += 1u;
        pi += 1u;
    }
    return true;
}

static const MbMacroCapture *resolve_cap_at(
    const MbMacroCapture *c,
    const size_t *rep_stack,
    size_t rep_depth
) {
    size_t d = 0u;
    const MbMacroCapture *cur = c;
    while (cur != NULL && cur->is_rep && d < rep_depth) {
        size_t idx = rep_stack[d];
        if (idx >= cur->rep_count) {
            return NULL;
        }
        cur = &cur->reps[idx];
        d += 1u;
    }
    return cur;
}

static bool find_rep_len_in_tmpl(
    const MbToken *tmpl,
    size_t tmpl_len,
    MbMacroBindings *binds,
    const size_t *rep_stack,
    size_t rep_depth,
    size_t *out_len
) {
    size_t i;
    for (i = 0u; i < tmpl_len; i += 1u) {
        if (tmpl[i].kind == MB_TOK_DOLLAR && i + 1u < tmpl_len && tok_is_ident_like(tmpl[i + 1u].kind)) {
            const MbMacroCapture *c = bind_find(binds, tmpl[i + 1u].text);
            const MbMacroCapture *resolved = resolve_cap_at(c, rep_stack, rep_depth);
            if (resolved != NULL && resolved->is_rep) {
                *out_len = resolved->rep_count;
                return true;
            }
        }
    }
    return false;
}

typedef struct MbSubstContext {
    MbTokKind before;
    MbTokKind after;
    bool opaque;
} MbSubstContext;

/* Only group where an operand can bind to surrounding syntax. Standalone
 * statements, function arguments, and captures already inside ($e) need no
 * change. Keep pattern boundaries intact even beside reference/or/range ops. */
static bool expr_operand(MbTokKind left, MbTokKind right) {
    if (left == MB_TOK_KW_LET || left == MB_TOK_KW_FOR || left == MB_TOK_AT ||
        right == MB_TOK_FATARROW || right == MB_TOK_KW_IF || right == MB_TOK_KW_IN ||
        right == MB_TOK_AT || right == MB_TOK_EQ) {
        return false;
    }
    return expr_operator(left) || left == MB_TOK_BANG || left == MB_TOK_KW_MUT ||
           expr_operator(right) || right == MB_TOK_KW_AS || right == MB_TOK_DOT ||
           right == MB_TOK_QUESTION || right == MB_TOK_LPAREN || right == MB_TOK_LBRACKET;
}

static bool builtin_expr_args(MbStr name) {
    return mb_str_eq_cstr(name, "vec") || mb_str_eq_cstr(name, "dbg") ||
           mb_str_eq_cstr(name, "pin") || mb_str_eq_cstr(name, "matches") ||
           mb_str_eq_cstr(name, "assert") || mb_str_eq_cstr(name, "assert_eq") ||
           mb_str_eq_cstr(name, "assert_ne") || mb_str_eq_cstr(name, "debug_assert") ||
           mb_str_eq_cstr(name, "debug_assert_eq") || mb_str_eq_cstr(name, "debug_assert_ne") ||
           mb_str_eq_cstr(name, "format") || mb_str_eq_cstr(name, "format_args") ||
           mb_str_eq_cstr(name, "print") || mb_str_eq_cstr(name, "println") ||
           mb_str_eq_cstr(name, "write") || mb_str_eq_cstr(name, "writeln") ||
           mb_str_eq_cstr(name, "addr_of") || mb_str_eq_cstr(name, "addr_of_mut");
}

static bool substitute_tmpl(
    const MbToken *tmpl,
    size_t tmpl_len,
    MbMacroBindings *binds,
    size_t *rep_stack,
    size_t rep_depth,
    MbSubstContext ctx,
    MbStr def_crate,
    MbStr current_crate,
    MbTokVec *out
) {
    size_t i = 0u;
    size_t opaque_end = ctx.opaque ? tmpl_len : 0u;
    size_t checked_end = 0u;
    while (i < tmpl_len) {
        /* Preserve raw token trees and attributes across repetitions.
         * Builtins such as vec! parse operands, so keep grouping there. */
        if (i >= opaque_end && is_open_delim(tmpl[i].kind) && out->len > 0u) {
            MbTokKind prev = out->items[out->len - 1u].kind;
            MbTokKind head = out->len > 1u ? out->items[out->len - 2u].kind : MB_TOK_EOF;
            if ((prev == MB_TOK_BANG && (head == MB_TOK_HASH ||
                 (head == MB_TOK_IDENT && !builtin_expr_args(out->items[out->len - 2u].text)))) ||
                (prev == MB_TOK_HASH && tmpl[i].kind == MB_TOK_LBRACKET)) {
                opaque_end = find_matching_delim(tmpl, tmpl_len, i);
            }
        }
        if (tmpl[i].kind == MB_TOK_DOLLAR && i + 1u < tmpl_len) {
            if (tmpl[i + 1u].kind == MB_TOK_LPAREN) {
                MbSubstContext sub = ctx;
                size_t close_p = find_matching_delim(tmpl, tmpl_len, i + 1u);
                size_t sub_start = i + 2u;
                size_t sub_len;
                bool has_sep = false;
                MbToken sep_tok;
                size_t after_rep;
                size_t rep_n = 0u;
                size_t k;

                memset(&sep_tok, 0, sizeof(sep_tok));
                if (close_p >= tmpl_len || close_p + 1u >= tmpl_len) {
                    i += 1u;
                    continue;
                }
                sub.opaque = i < opaque_end;
                sub_len = close_p - sub_start;
                after_rep = close_p + 1u;
                if (tmpl[after_rep].kind != MB_TOK_STAR &&
                    tmpl[after_rep].kind != MB_TOK_PLUS &&
                    tmpl[after_rep].kind != MB_TOK_QUESTION) {
                    has_sep = true;
                    sep_tok = tmpl[after_rep];
                    after_rep += 1u;
                }
                i = (after_rep < tmpl_len) ? (after_rep + 1u) : tmpl_len;

                if (find_rep_len_in_tmpl(tmpl + sub_start, sub_len, binds, rep_stack, rep_depth, &rep_n)) {
                    for (k = 0u; k < rep_n; k += 1u) {
                        if (k > 0u && has_sep) {
                            tv_push(out, sep_tok);
                        }
                        if (rep_depth >= MB_MACRO_MAX_REP_DEPTH) {
                            return false;
                        }
                        rep_stack[rep_depth] = k;
                        sub.after = i < tmpl_len ? tmpl[i].kind : ctx.after;
                        if (k + 1u < rep_n && sub_len > 0u) {
                            sub.after = has_sep ? sep_tok.kind : tmpl[sub_start].kind;
                        }
                        if (!substitute_tmpl(tmpl + sub_start, sub_len, binds, rep_stack, rep_depth + 1u,
                                             sub, def_crate, current_crate, out)) {
                            return false;
                        }
                    }
                }
                continue;
            }
            if (tmpl[i + 1u].kind == MB_TOK_KW_CRATE) {
                /* `$crate` (or `$ crate`) -> defining extern crate when expanded across crates,
                 * or `crate` when expanded within the same/root crate. */
                if (def_crate.len > 0u && !mb_str_eq(def_crate, current_crate)) {
                    MbToken ct = {0};
                    ct.kind = MB_TOK_IDENT;
                    ct.span = tmpl[i + 1u].span;
                    ct.text = def_crate;
                    tv_push(out, ct);
                } else {
                    tv_push(out, tmpl[i + 1u]);
                }
                i += 2u;
                continue;
            }
            if (tok_is_ident_like(tmpl[i + 1u].kind)) {
                const MbMacroCapture *c = bind_find(binds, tmpl[i + 1u].text);
                const MbMacroCapture *resolved = resolve_cap_at(c, rep_stack, rep_depth);
                if (resolved != NULL && !resolved->is_rep) {
                    MbTokKind left = out->len > 0u ? out->items[out->len - 1u].kind : ctx.before;
                    MbTokKind right = i + 2u < tmpl_len ? tmpl[i + 2u].kind : ctx.after;
                    bool group = resolved->compound_expr && i >= opaque_end;
                    /* $head $(+ $tail)* has an operator across the repetition boundary. */
                    if (group && right == MB_TOK_DOLLAR && i + 4u < tmpl_len &&
                        tmpl[i + 3u].kind == MB_TOK_LPAREN) {
                        right = tmpl[i + 4u].kind;
                    }
                    /* A range or | can also be part of a match pattern. Inspect
                     * each run once, stopping before the guard or arm body. */
                    if (group && i >= checked_end && (right == MB_TOK_PIPE ||
                        right == MB_TOK_DOTDOT || right == MB_TOK_DOTDOTEQ)) {
                        size_t p = i + 2u;
                        for (; p < tmpl_len; ++p) {
                            MbTokKind k = tmpl[p].kind;
                            if (k == MB_TOK_FATARROW || k == MB_TOK_KW_IF ||
                                k == MB_TOK_EQ || k == MB_TOK_KW_IN) {
                                opaque_end = p;
                                break;
                            }
                            if (k == MB_TOK_COMMA || k == MB_TOK_SEMI || k == MB_TOK_RBRACE ||
                                k == MB_TOK_RPAREN || k == MB_TOK_RBRACKET) { break; }
                            if (is_open_delim(k)) { p = find_matching_delim(tmpl, tmpl_len, p); }
                        }
                        checked_end = p;
                    }
                    group = group && i >= opaque_end && expr_operand(left, right);
                    if (group) {
                        tv_push(out, make_syn_tok(MB_TOK_LPAREN, "(", resolved->toks[0].span));
                    }
                    tv_push_slice(out, resolved->toks, resolved->len);
                    if (group) {
                        tv_push(out, make_syn_tok(MB_TOK_RPAREN, ")", resolved->toks[resolved->len - 1u].span));
                    }
                    i += 2u;
                    continue;
                }
            }
        }
        tv_push(out, tmpl[i]);
        i += 1u;
    }
    return true;
}

/* Parse `macro_rules! name { (pat) => { tmpl }; ... }` starting at `macro_rules`.
 * Returns next token index after definition, or len on failure. */
static size_t parse_macro_rules_def(
    MbArena *arena,
    const MbToken *toks,
    size_t len,
    size_t idx,
    MbMacroEnv *env,
    const char *filename,
    FILE *err_out,
    bool *ok_out
) {
    MbStr mname;
    size_t body_open;
    size_t body_close;
    size_t p;
    MbMacroArm *arms = NULL;
    size_t arm_count = 0u;
    size_t arm_cap = 0u;
    MbMacroDef def;

    *ok_out = false;
    if (idx + 3u >= len || toks[idx + 1u].kind != MB_TOK_BANG ||
        !tok_is_ident_like(toks[idx + 2u].kind) || !is_open_delim(toks[idx + 3u].kind)) {
        m_diag_report(err_out, filename, &toks[idx].span,
                      "malformed macro_rules! definition");
        return len;
    }
    mname = toks[idx + 2u].text;
    body_open = idx + 3u;
    body_close = find_matching_delim(toks, len, body_open);
    if (body_close >= len) {
        m_diag_report(err_out, filename, &toks[idx].span,
                      "unterminated macro_rules! body");
        return len;
    }

    p = body_open + 1u;
    while (p < body_close) {
        size_t pat_close;
        size_t tmpl_open;
        size_t tmpl_close;
        MbMacroArm arm;
        /* Support Rust nightly `macro_attr` arm prefix: `attr(...) (...) => { ... };` */
        if (toks[p].kind == MB_TOK_IDENT && mb_str_eq_cstr(toks[p].text, "attr") &&
            p + 1u < body_close && is_open_delim(toks[p + 1u].kind)) {
            size_t acl = find_matching_delim(toks, body_close, p + 1u);
            if (acl < body_close) {
                p = acl + 1u;
            }
        }
        if (p >= body_close) {
            break;
        }
        if (!is_open_delim(toks[p].kind)) {
            m_diag_report(err_out, filename, &toks[p].span,
                          "expected rule pattern delimiter");
            free(arms);
            return len;
        }
        pat_close = find_matching_delim(toks, body_close, p);
        if (pat_close >= body_close || pat_close + 2u >= body_close ||
            toks[pat_close + 1u].kind != MB_TOK_FATARROW ||
            !is_open_delim(toks[pat_close + 2u].kind)) {
            m_diag_report(err_out, filename, &toks[p].span,
                          "expected '=>' and template delimiter in macro_rules!");
            free(arms);
            return len;
        }
        tmpl_open = pat_close + 2u;
        tmpl_close = find_matching_delim(toks, body_close, tmpl_open);
        if (tmpl_close >= body_close) {
            free(arms);
            return len;
        }
        arm.pat = toks + p + 1u;
        arm.pat_len = pat_close - (p + 1u);
        arm.tmpl = toks + tmpl_open + 1u;
        arm.tmpl_len = tmpl_close - (tmpl_open + 1u);
        if (arm_count == arm_cap) {
            size_t ncap = macro_grow_count(arm_cap, arm_cap ? arm_cap : 4u, sizeof(*arms));
            MbMacroArm *narms = (MbMacroArm *)realloc(arms, ncap * sizeof(MbMacroArm));
            if (narms == NULL) {
                free(arms);
                (void)fprintf(stderr, "mblaze error: out of memory in macro arms\n");
                abort();
            }
            arms = narms;
            arm_cap = ncap;
        }
        arms[arm_count] = arm;
        arm_count += 1u;
        p = tmpl_close + 1u;
        if (p < body_close && toks[p].kind == MB_TOK_SEMI) {
            p += 1u;
        }
    }

    def.name = mname;
    def.def_crate = (env->current_crate.len > 0u)
        ? mb_arena_copy_str(arena, env->current_crate)
        : mb_str_empty();
    def.arm_count = arm_count;
    def.arms = NULL;
    if (arm_count > 0u) {
        /* Generated definitions outlive the temporary expansion vector. Keep
         * both slices of every arm in one arena-owned copy of the body. */
        const MbToken *body = toks + body_open + 1u;
        size_t body_len = body_close - body_open - 1u;
        MbToken *saved = mb_arena_alloc_array(arena, body_len, sizeof(*saved), 8u);
        size_t a;
        memcpy(saved, body, body_len * sizeof(*saved));
        def.arms = (MbMacroArm *)mb_arena_alloc_array(arena, arm_count, sizeof(MbMacroArm), 8u);
        for (a = 0u; a < arm_count; a += 1u) {
            def.arms[a] = arms[a];
            def.arms[a].pat = saved + (arms[a].pat - body);
            def.arms[a].tmpl = saved + (arms[a].tmpl - body);
        }
    }
    free(arms);
    macro_env_add(env, def);
    *ok_out = true;

    p = body_close + 1u;
    if (p < len && toks[p].kind == MB_TOK_SEMI) {
        p += 1u;
    }
    return p;
}

/* Split top-level comma-separated argument slices inside [0..len) */
static size_t split_top_commas(
    const MbToken *args,
    size_t len,
    size_t *starts,
    size_t *ends,
    size_t max_parts
) {
    size_t count = 0u;
    size_t cur_start = 0u;
    size_t i = 0u;
    size_t turbo_depth = 0u;
    if (len == 0u) {
        return 0u;
    }
    while (i < len) {
        if (is_open_delim(args[i].kind)) {
            size_t cl = find_matching_delim(args, len, i);
            i = (cl < len) ? (cl + 1u) : len;
            continue;
        }
        if (args[i].kind == MB_TOK_COLONCOLON && i + 1u < len && args[i + 1u].kind == MB_TOK_LT) {
            turbo_depth += 1u;
            i += 2u;
            continue;
        }
        if (turbo_depth > 0u) {
            if (args[i].kind == MB_TOK_LT) {
                turbo_depth += 1u;
                i += 1u;
                continue;
            }
            if (args[i].kind == MB_TOK_GT) {
                turbo_depth -= 1u;
                i += 1u;
                continue;
            }
            if (args[i].kind == MB_TOK_SHR) {
                turbo_depth = (turbo_depth >= 2u) ? (turbo_depth - 2u) : 0u;
                i += 1u;
                continue;
            }
        }
        if (args[i].kind == MB_TOK_COMMA && turbo_depth == 0u) {
            if (count < max_parts) {
                starts[count] = cur_start;
                ends[count] = i;
                count += 1u;
            }
            cur_start = i + 1u;
        }
        i += 1u;
    }
    if (cur_start <= len && count < max_parts) {
        starts[count] = cur_start;
        ends[count] = len;
        count += 1u;
    }
    return count;
}

static bool expand_tokens_rec(
    MbArena *arena,
    const char *filename,
    const MbToken *toks,
    size_t len,
    MbMacroEnv *env,
    MbTokVec *out,
    uint32_t depth,
    FILE *err_out
);

static size_t format_name_bucket(MbStr name, size_t count) {
    uint64_t hash = UINT64_C(14695981039346656037);
    size_t i;
    for (i = 0u; i < name.len; ++i) {
        hash = (hash ^ (unsigned char)name.ptr[i]) * UINT64_C(1099511628211);
    }
    return (size_t)hash % count;
}

/* Encode the arguments once, in source order, followed by alternating
 * literal pieces and placeholders encoding an argument index and format kind. */
static bool expand_format_args(
    MbArena *arena, const char *filename, const MbToken *args, size_t arg_len,
    MbMacroEnv *env, MbTokVec *out, MbSpan span, uint32_t depth, FILE *err_out, bool newline
) {
    size_t *starts = mb_arena_alloc_array(arena, arg_len + 1u, sizeof(*starts), 8u);
    size_t *ends = mb_arena_alloc_array(arena, arg_len + 1u, sizeof(*ends), 8u);
    bool *used = mb_arena_alloc_array(arena, arg_len + 1u, sizeof(*used), 8u);
    size_t count = split_top_commas(args, arg_len, starts, ends, arg_len + 1u);
    size_t *named = NULL;
    size_t *links = NULL;
    size_t captures = 0u;
    size_t next = 1u;
    size_t i = 0u;
    size_t j;
    MbStr format;
    MbStrBuf literal;
    MbTokVec pieces;
    MbTokVec captured;
    bool valid = false;
    bool expanded = true;
    if (count > 0u && starts[count - 1u] == ends[count - 1u]) { count -= 1u; }
    if (count == 0u || ends[0] != 1u || args[0].kind != MB_TOK_STRING) {
        tv_push(out, make_syn_tok(MB_TOK_IDENT, "__mb_unsupported_format_args", span));
        tv_push(out, make_syn_tok(MB_TOK_LPAREN, "(", span));
        tv_push(out, make_syn_tok(MB_TOK_RPAREN, ")", span));
        return true;
    }
    /* Zero is the format literal's index and terminates each chain. */
    for (j = count - 1u; j > 0u; --j) {
        size_t first = starts[j];
        if (ends[j] - first >= 3u && args[first + 1u].kind == MB_TOK_EQ) {
            if (args[first].text.ptr == NULL) {
                m_diag_report(err_out, filename, &span, "missing format argument name");
                return false;
            }
            size_t bucket = format_name_bucket(args[first].text, count);
            if (named == NULL) {
                named = mb_arena_alloc_array(arena, count, sizeof(*named), 8u);
                links = mb_arena_alloc_array(arena, count, sizeof(*links), 8u);
            }
            links[j] = named[bucket];
            named[bucket] = j;
        }
    }
    format = args[0].str_val;
    if (format.len != 0u && format.ptr == NULL) {
        m_diag_report(err_out, filename, &span, "missing format literal data");
        return false;
    }
    tv_init(&pieces);
    tv_init(&captured);
    mb_strbuf_init(&literal);
    while (i < format.len) {
        char ch = format.ptr[i++];
        if ((ch == '{' || ch == '}') && i < format.len && format.ptr[i] == ch) {
            mb_strbuf_push_char(&literal, ch);
            i += 1u;
        } else if (ch == '{') {
            size_t start = i;
            size_t end;
            size_t index = 0u;
            MbFormatKind kind = MB_FMT_DISPLAY;
            uint32_t width = 0u;
            bool zero_pad = false;
            uint64_t flags = 0u;
            while (i < format.len && format.ptr[i] != '}' && format.ptr[i] != ':') { i += 1u; }
            end = i;
            if (i < format.len && format.ptr[i] == ':') {
                size_t spec_start = ++i;
                MbStr spec;
                while (i < format.len && format.ptr[i] != '}') { i += 1u; }
                spec = (MbStr){ format.ptr + spec_start, i - spec_start };
                if (mb_str_eq_cstr(spec, "?")) { kind = MB_FMT_DEBUG; }
                else if (mb_str_eq_cstr(spec, "#?")) { kind = MB_FMT_DEBUG_ALTERNATE; }
                else if (spec.len != 0u) {
                    size_t first = 0u;
                    if (spec.ptr[0] == '<' || spec.ptr[0] == '>') {
                        flags = spec.ptr[0] == '<' ? MB_FMT_LEFT : MB_FMT_RIGHT;
                        ++first;
                    }
                    if (first < spec.len && spec.ptr[first] == '#') { flags |= MB_FMT_PREFIX; ++first; }
                    if (first < spec.len && spec.ptr[first] == '.') { flags |= MB_FMT_PRECISION; ++first; }
                    if (spec.len >= 2u && spec.ptr[spec.len - 1u] == '?' &&
                        spec.ptr[spec.len - 2u] == 'x') { flags |= MB_FMT_HEX_DEBUG; --spec.len; }
                    if (spec.ptr[spec.len - 1u] == 'x' || spec.ptr[spec.len - 1u] == 'X') {
                        kind = spec.ptr[spec.len - 1u] == 'x' ? MB_FMT_LOWER_HEX : MB_FMT_UPPER_HEX;
                        --spec.len;
                    }
                    if ((flags & MB_FMT_PREFIX) && kind == MB_FMT_DISPLAY) { goto done; }
                    if ((flags & MB_FMT_PRECISION) && (kind != MB_FMT_DISPLAY || first == spec.len)) { goto done; }
                    zero_pad = first < spec.len && spec.ptr[first] == '0';
                    for (j = first; j < spec.len; j += 1u) {
                        uint32_t digit;
                        if (!isdigit((unsigned char)spec.ptr[j])) { goto done; }
                        digit = (uint32_t)(spec.ptr[j] - '0');
                        if (width > (MB_FMT_WIDTH_MAX - digit) / 10u) { goto done; }
                        width = width * 10u + digit;
                    }
                }
            }
            if (i == format.len) { goto done; }
            if (end == start) {
                index = next++;
                if (index >= count || (ends[index] - starts[index] >= 2u &&
                    args[starts[index] + 1u].kind == MB_TOK_EQ)) { goto done; }
            } else if (isdigit((unsigned char)format.ptr[start])) {
                for (j = start; j < end; j += 1u) {
                    if (!isdigit((unsigned char)format.ptr[j]) || index >= count ||
                        index > (SIZE_MAX - 9u) / 10u) { goto done; }
                    index = index * 10u + (size_t)(format.ptr[j] - '0');
                }
                index += 1u;
                if (index >= count || (ends[index] - starts[index] >= 2u &&
                    args[starts[index] + 1u].kind == MB_TOK_EQ)) { goto done; }
            } else {
                MbStr name = { format.ptr + start, end - start };
                MbToken ident;
                if (!isalpha((unsigned char)name.ptr[0]) && name.ptr[0] != '_') { goto done; }
                for (j = 1u; j < name.len; j += 1u) {
                    if (!isalnum((unsigned char)name.ptr[j]) && name.ptr[j] != '_') { goto done; }
                }
                if (named != NULL) {
                    index = named[format_name_bucket(name, count)];
                    while (index != 0u && !mb_str_eq(args[starts[index]].text, name)) {
                        index = links[index];
                    }
                }
                if (index == 0u) {
                    index = count + captures++;
                    ident = make_syn_tok(MB_TOK_IDENT, "", span);
                    ident.text = mb_arena_copy_str(arena, name);
                    tv_push(&captured, make_syn_tok(MB_TOK_COMMA, ",", span));
                    tv_push(&captured, ident);
                }
            }
            if ((uint64_t)(index - 1u) > (UINT64_MAX >> MB_FMT_SPEC_BITS)) { goto done; }
            if (index < count) { used[index] = true; }
            tv_push(&pieces, make_syn_tok(MB_TOK_COMMA, ",", span));
            tv_push(&pieces, make_str_tok(arena, mb_strbuf_as_str(&literal), span));
            mb_strbuf_free(&literal);
            mb_strbuf_init(&literal);
            tv_push(&pieces, make_syn_tok(MB_TOK_COMMA, ",", span));
            tv_push(&pieces, make_int_tok(((uint64_t)(index - 1u) << MB_FMT_SPEC_BITS) |
                                          ((uint64_t)width << MB_FMT_WIDTH_SHIFT) | flags |
                                          (zero_pad ? MB_FMT_ZERO_PAD : UINT64_C(0)) | (uint64_t)kind,
                                          "u64", span));
            i += 1u;
        } else if (ch == '}') {
            goto done;
        } else {
            mb_strbuf_push_char(&literal, ch);
        }
    }
    for (j = 1u; j < count; j += 1u) {
        if (!used[j]) { goto done; }
    }
    valid = true;
done:
    tv_push(out, make_syn_tok(MB_TOK_IDENT,
        valid ? "__mb_format_args" : "__mb_unsupported_format_args", span));
    tv_push(out, make_syn_tok(MB_TOK_LPAREN, "(", span));
    if (valid) {
        tv_push(out, make_int_tok((uint64_t)(count - 1u + captures), "usize", span));
        for (j = 1u; j < count; j += 1u) {
            size_t first = starts[j];
            if (ends[j] - first >= 3u && args[first + 1u].kind == MB_TOK_EQ) { first += 2u; }
            tv_push(out, make_syn_tok(MB_TOK_COMMA, ",", span));
            if (!expand_tokens_rec(arena, filename, args + first, ends[j] - first,
                                   env, out, depth + 1u, err_out)) {
                expanded = false;
                break;
            }
        }
        if (newline) { mb_strbuf_push_char(&literal, '\n'); }
        tv_push_slice(out, captured.items, captured.len);
        tv_push_slice(out, pieces.items, pieces.len);
        tv_push(out, make_syn_tok(MB_TOK_COMMA, ",", span));
        tv_push(out, make_str_tok(arena, mb_strbuf_as_str(&literal), span));
    }
    tv_push(out, make_syn_tok(MB_TOK_RPAREN, ")", span));
    tv_free(&captured);
    tv_free(&pieces);
    mb_strbuf_free(&literal);
    return expanded;
}

/* The C panic sink accepts a literal. Keep the record! padding diagnostic
 * as tokens until the assertion's recursive pass expands concat!/stringify!. */
static void push_panic_message(MbArena *arena, MbTokVec *out, const MbToken *args,
                               size_t len, MbSpan span, MbStr default_msg) {
    size_t p = 0u;
    if (len > 0u && args[len - 1u].kind == MB_TOK_COMMA) { --len; }
    if (len == 1u && args[0].kind == MB_TOK_STRING) {
        tv_push(out, args[0]);
        return;
    }
    if (p < len && args[p].kind == MB_TOK_COLONCOLON) { ++p; }
    if (len - p >= 2u && (mb_str_eq_cstr(args[p].text, "core") ||
                          mb_str_eq_cstr(args[p].text, "std")) &&
        args[p + 1u].kind == MB_TOK_COLONCOLON) {
        p += 2u;
    }
    if (len - p >= 4u && (mb_str_eq_cstr(args[p].text, "concat") ||
                          mb_str_eq_cstr(args[p].text, "stringify")) &&
        args[p + 1u].kind == MB_TOK_BANG && is_open_delim(args[p + 2u].kind) &&
        find_matching_delim(args, len, p + 2u) == len - 1u) {
        tv_push_slice(out, args, len);
        return;
    }
    tv_push(out, make_str_tok(arena, default_msg, span));
}

static bool expand_builtin_macro(
    MbArena *arena,
    const char *filename,
    MbStr name,
    bool explicit_prelude,
    MbSpan span,
    const MbToken *args,
    size_t arg_len,
    MbMacroEnv *env,
    MbTokVec *out,
    uint32_t depth,
    FILE *err_out,
    bool *handled_out
) {
    *handled_out = false;

    /* Keep the expansion grouped so it remains an operand in statement position. */
    if (mb_str_eq_cstr(name, "matches")) {
        size_t s[4], e[4];
        size_t n = split_top_commas(args, arg_len, s, e, 4u);
        MbTokVec tmp;
        bool ok;
        *handled_out = true;
        if (n < 2u) {
            m_diag_report(err_out, filename, &span,
                          "matches! requires 2 arguments");
            return false;
        }
        tv_init(&tmp);
        tv_push(&tmp, make_syn_tok(MB_TOK_LPAREN, "(", span));
        tv_push(&tmp, make_syn_tok(MB_TOK_KW_MATCH, "match", span));
        tv_push(&tmp, make_syn_tok(MB_TOK_LPAREN, "(", span));
        tv_push_slice(&tmp, args + s[0], e[0] - s[0]);
        tv_push(&tmp, make_syn_tok(MB_TOK_RPAREN, ")", span));
        tv_push(&tmp, make_syn_tok(MB_TOK_LBRACE, "{", span));
        tv_push_slice(&tmp, args + s[1], e[1] - s[1]);
        tv_push(&tmp, make_syn_tok(MB_TOK_FATARROW, "=>", span));
        tv_push(&tmp, make_syn_tok(MB_TOK_KW_TRUE, "true", span));
        tv_push(&tmp, make_syn_tok(MB_TOK_COMMA, ",", span));
        tv_push(&tmp, make_syn_tok(MB_TOK_IDENT, "_", span));
        tv_push(&tmp, make_syn_tok(MB_TOK_FATARROW, "=>", span));
        tv_push(&tmp, make_syn_tok(MB_TOK_KW_FALSE, "false", span));
        tv_push(&tmp, make_syn_tok(MB_TOK_RBRACE, "}", span));
        tv_push(&tmp, make_syn_tok(MB_TOK_RPAREN, ")", span));
        ok = expand_tokens_rec(arena, filename, tmp.items, tmp.len, env, out, depth + 1u, err_out);
        tv_free(&tmp);
        return ok;
    }

    /* debug_assert*! is a no-op when cfg(debug_assertions) is false */
    if (mb_str_eq_cstr(name, "debug_assert") ||
        mb_str_eq_cstr(name, "debug_assert_eq") ||
        mb_str_eq_cstr(name, "debug_assert_ne")) {
        *handled_out = true;
        tv_push(out, make_syn_tok(MB_TOK_LBRACE, "{", span));
        tv_push(out, make_syn_tok(MB_TOK_RBRACE, "}", span));
        return true;
    }

    /* assert!(cond[, msg...]) */
    if (mb_str_eq_cstr(name, "assert")) {
        size_t s[4], e[4];
        size_t n = split_top_commas(args, arg_len, s, e, 4u);
        MbTokVec tmp;
        bool ok;
        *handled_out = true;
        if (n < 1u || e[0] <= s[0]) {
            return true;
        }
        tv_init(&tmp);
        tv_push(&tmp, make_syn_tok(MB_TOK_LBRACE, "{", span));
        tv_push(&tmp, make_syn_tok(MB_TOK_KW_IF, "if", span));
        tv_push(&tmp, make_syn_tok(MB_TOK_BANG, "!", span));
        tv_push(&tmp, make_syn_tok(MB_TOK_LPAREN, "(", span));
        tv_push_slice(&tmp, args + s[0], e[0] - s[0]);
        tv_push(&tmp, make_syn_tok(MB_TOK_RPAREN, ")", span));
        tv_push(&tmp, make_syn_tok(MB_TOK_LBRACE, "{", span));
        tv_push(&tmp, make_syn_tok(MB_TOK_IDENT, "__mb_panic", span));
        tv_push(&tmp, make_syn_tok(MB_TOK_LPAREN, "(", span));
        size_t msg = n > 1u ? s[1] : arg_len;
        push_panic_message(arena, &tmp, args + msg, arg_len - msg, span,
                           mb_str_from_cstr("assertion failed"));
        tv_push(&tmp, make_syn_tok(MB_TOK_RPAREN, ")", span));
        tv_push(&tmp, make_syn_tok(MB_TOK_SEMI, ";", span));
        tv_push(&tmp, make_syn_tok(MB_TOK_RBRACE, "}", span));
        tv_push(&tmp, make_syn_tok(MB_TOK_RBRACE, "}", span));
        ok = expand_tokens_rec(arena, filename, tmp.items, tmp.len, env, out, depth + 1u, err_out);
        tv_free(&tmp);
        return ok;
    }

    /* assert_eq!(a, b[, ...]) / assert_ne!(a, b[, ...]) */
    if (mb_str_eq_cstr(name, "assert_eq") || mb_str_eq_cstr(name, "debug_assert_eq") ||
        mb_str_eq_cstr(name, "assert_ne") || mb_str_eq_cstr(name, "debug_assert_ne")) {
        size_t s[4], e[4];
        size_t n = split_top_commas(args, arg_len, s, e, 4u);
        bool is_ne = mb_str_eq_cstr(name, "assert_ne") || mb_str_eq_cstr(name, "debug_assert_ne");
        MbTokVec tmp;
        bool ok;
        *handled_out = true;
        if (n < 2u) {
            return true;
        }
        tv_init(&tmp);
        tv_push(&tmp, make_syn_tok(MB_TOK_LBRACE, "{", span));
        tv_push(&tmp, make_syn_tok(MB_TOK_KW_IF, "if", span));
        tv_push(&tmp, make_syn_tok(MB_TOK_LPAREN, "(", span));
        tv_push_slice(&tmp, args + s[0], e[0] - s[0]);
        tv_push(&tmp, make_syn_tok(MB_TOK_RPAREN, ")", span));
        tv_push(&tmp, make_syn_tok(is_ne ? MB_TOK_EQEQ : MB_TOK_NE, is_ne ? "==" : "!=", span));
        tv_push(&tmp, make_syn_tok(MB_TOK_LPAREN, "(", span));
        tv_push_slice(&tmp, args + s[1], e[1] - s[1]);
        tv_push(&tmp, make_syn_tok(MB_TOK_RPAREN, ")", span));
        tv_push(&tmp, make_syn_tok(MB_TOK_LBRACE, "{", span));
        tv_push(&tmp, make_syn_tok(MB_TOK_IDENT, "__mb_panic", span));
        tv_push(&tmp, make_syn_tok(MB_TOK_LPAREN, "(", span));
        size_t msg = n > 2u ? s[2] : arg_len;
        push_panic_message(arena, &tmp, args + msg, arg_len - msg, span,
                           mb_str_from_cstr(is_ne ? "assert_ne failed" : "assert_eq failed"));
        tv_push(&tmp, make_syn_tok(MB_TOK_RPAREN, ")", span));
        tv_push(&tmp, make_syn_tok(MB_TOK_SEMI, ";", span));
        tv_push(&tmp, make_syn_tok(MB_TOK_RBRACE, "}", span));
        tv_push(&tmp, make_syn_tok(MB_TOK_RBRACE, "}", span));
        ok = expand_tokens_rec(arena, filename, tmp.items, tmp.len, env, out, depth + 1u, err_out);
        tv_free(&tmp);
        return ok;
    }

    /* panic!(...) / unreachable!(...) / todo!(...) / unimplemented!(...) */
    if (mb_str_eq_cstr(name, "panic") || mb_str_eq_cstr(name, "unreachable") ||
        mb_str_eq_cstr(name, "todo") || mb_str_eq_cstr(name, "unimplemented")) {
        *handled_out = true;
        tv_push(out, make_syn_tok(MB_TOK_IDENT, "__mb_panic", span));
        tv_push(out, make_syn_tok(MB_TOK_LPAREN, "(", span));
        MbTokVec message;
        tv_init(&message);
        push_panic_message(arena, &message, args, arg_len, span, name);
        bool ok = expand_tokens_rec(arena, filename, message.items, message.len,
                                    env, out, depth + 1u, err_out);
        tv_free(&message);
        if (!ok) { return false; }
        tv_push(out, make_syn_tok(MB_TOK_RPAREN, ")", span));
        return true;
    }

    /* Write to the receiver using the same format pieces as format_args!. */
    if (mb_str_eq_cstr(name, "write") || mb_str_eq_cstr(name, "writeln")) {
        size_t starts[2], ends[2];
        size_t n = split_top_commas(args, arg_len, starts, ends, 2u);
        bool newline = mb_str_eq_cstr(name, "writeln");
        MbToken empty = make_str_tok(arena, mb_str_from_cstr(""), span);
        *handled_out = true;
        tv_push(out, make_syn_tok(MB_TOK_IDENT, "__mb_fmt_write", span));
        tv_push(out, make_syn_tok(MB_TOK_LPAREN, "(", span));
        if (n > 0u && ends[0] > 0u &&
            !expand_tokens_rec(arena, filename, args, ends[0], env, out, depth + 1u, err_out)) {
            return false;
        }
        tv_push(out, make_syn_tok(MB_TOK_COMMA, ",", span));
        size_t first = n >= 2u ? starts[1] : arg_len;
        bool bare = newline && first == arg_len;
        if (first < arg_len && args[first].kind == MB_TOK_IDENT && mb_str_eq_cstr(args[first].text, "concat")) {
            MbTokVec expanded;
            tv_init(&expanded);
            bool ok = expand_tokens_rec(arena, filename, args + first, arg_len - first,
                                        env, &expanded, depth + 1u, err_out) &&
                      expand_format_args(arena, filename, expanded.items, expanded.len,
                                         env, out, span, depth, err_out, newline);
            tv_free(&expanded);
            if (!ok) { return false; }
        } else if (!expand_format_args(arena, filename, bare ? &empty : args + first,
                                bare ? 1u : arg_len - first, env, out, span, depth, err_out, newline)) {
            return false;
        }
        tv_push(out, make_syn_tok(MB_TOK_RPAREN, ")", span));
        return true;
    }

    /* cfg!(pred) -> true / false */
    if (mb_str_eq_cstr(name, "cfg")) {
        size_t pos = 0u;
        bool val = eval_cfg(args, arg_len, &pos, env->target_arch, 0u);
        *handled_out = true;
        if (pos == 0u || (pos < arg_len && (args[pos].kind != MB_TOK_COMMA || pos + 1u != arg_len))) {
            m_diag_report(err_out, filename, &span, "invalid or too deeply nested cfg! predicate");
            return false;
        }
        tv_push(out, make_syn_tok(val ? MB_TOK_KW_TRUE : MB_TOK_KW_FALSE, val ? "true" : "false", span));
        return true;
    }

    /* offset_of!(Type, field) -> __mb_offset_of::<Type>("field") */
    if (mb_str_eq_cstr(name, "offset_of")) {
        size_t pos = 0u, start, comma, k;
        size_t end = arg_len;
        bool want_field = true;
        MbStrBuf fsb;
        *handled_out = true;
        if (end > 0u && args[end - 1u].kind == MB_TOK_COMMA) { end -= 1u; }
        /* Type arguments can contain commas without a leading turbofish. */
        if (!match_fragment(mb_str_from_cstr("ty"), args, end, &pos,
                            MB_TOK_COMMA, true, &start, &comma) ||
            comma >= end || args[comma].kind != MB_TOK_COMMA) {
            m_diag_report(err_out, filename, &span, "offset_of! expects a type and a field path");
            return false;
        }
        for (k = comma + 1u; k < end; k += 1u) {
            MbTokKind kind = args[k].kind;
            /* The lexer may combine adjacent tuple indices as a float. */
            if (want_field ? !(tok_is_ident_like(kind) || kind == MB_TOK_INT || kind == MB_TOK_FLOAT)
                           : kind != MB_TOK_DOT) {
                m_diag_report(err_out, filename, &args[k].span, "invalid field path in offset_of!");
                return false;
            }
            if (kind == MB_TOK_INT || kind == MB_TOK_FLOAT) {
                MbStr index = args[k].text;
                size_t j;
                for (j = 0u; j < index.len; j += 1u) {
                    char c = index.ptr[j];
                    if (c == '.' && j > 0u && j + 1u < index.len) { continue; }
                    if (c < '0' || c > '9' ||
                        (c == '0' && (j == 0u || index.ptr[j - 1u] == '.') &&
                         j + 1u < index.len && index.ptr[j + 1u] != '.')) {
                        m_diag_report(err_out, filename, &args[k].span, "invalid tuple index in offset_of!");
                        return false;
                    }
                }
            }
            want_field = !want_field;
        }
        if (want_field) {
            m_diag_report(err_out, filename, &span, "missing field in offset_of!");
            return false;
        }
        mb_strbuf_init(&fsb);
        for (k = comma + 1u; k < end; k += 1u) {
            mb_strbuf_push_str(&fsb, args[k].text);
        }
        tv_push(out, make_syn_tok(MB_TOK_IDENT, "__mb_offset_of", span));
        tv_push(out, make_syn_tok(MB_TOK_COLONCOLON, "::", span));
        tv_push(out, make_syn_tok(MB_TOK_LT, "<", span));
        tv_push_slice(out, args + start, comma - start);
        tv_push(out, make_syn_tok(MB_TOK_GT, ">", span));
        tv_push(out, make_syn_tok(MB_TOK_LPAREN, "(", span));
        tv_push(out, make_str_tok(arena, mb_strbuf_as_str(&fsb), span));
        tv_push(out, make_syn_tok(MB_TOK_RPAREN, ")", span));
        mb_strbuf_free(&fsb);
        return true;
    }

    /* Lower empty and repeated vectors separately from element lists. */
    if (mb_str_eq_cstr(name, "vec")) {
        *handled_out = true;
        if (arg_len == 0u) {
            if (explicit_prelude) {
                tv_push(out, make_syn_tok(MB_TOK_IDENT, "alloc", span));
                tv_push(out, make_syn_tok(MB_TOK_COLONCOLON, "::", span));
                tv_push(out, make_syn_tok(MB_TOK_IDENT, "vec", span));
                tv_push(out, make_syn_tok(MB_TOK_COLONCOLON, "::", span));
            }
            tv_push(out, make_syn_tok(MB_TOK_IDENT, "Vec", span));
            tv_push(out, make_syn_tok(MB_TOK_COLONCOLON, "::", span));
            tv_push(out, make_syn_tok(MB_TOK_IDENT, "new", span));
            tv_push(out, make_syn_tok(MB_TOK_LPAREN, "(", span));
            tv_push(out, make_syn_tok(MB_TOK_RPAREN, ")", span));
        } else {
            size_t split = 0u;
            while (split < arg_len && args[split].kind != MB_TOK_SEMI) {
                if (is_open_delim(args[split].kind)) {
                    split = find_matching_delim(args, arg_len, split);
                    if (split == arg_len) { break; }
                }
                split += 1u;
            }
            if (split < arg_len) {
                tv_push(out, make_syn_tok(MB_TOK_IDENT,
                    explicit_prelude ? "__mb_std_vec_repeat" : "__mb_vec_repeat", span));
                tv_push(out, make_syn_tok(MB_TOK_LPAREN, "(", span));
                if (!expand_tokens_rec(arena, filename, args, split, env, out, depth + 1u, err_out)) {
                    return false;
                }
                tv_push(out, make_syn_tok(MB_TOK_COMMA, ",", span));
                if (!expand_tokens_rec(arena, filename, args + split + 1u, arg_len - split - 1u,
                                       env, out, depth + 1u, err_out)) {
                    return false;
                }
                tv_push(out, make_syn_tok(MB_TOK_RPAREN, ")", span));
                return true;
            }
            MbToken open = make_syn_tok(MB_TOK_LBRACKET, "[", span);
            open.is_vec_list = !explicit_prelude;
            tv_push(out, open);
            if (!expand_tokens_rec(arena, filename, args, arg_len, env, out, depth + 1u, err_out)) {
                return false;
            }
            tv_push(out, make_syn_tok(MB_TOK_RBRACKET, "]", span));
        }
        return true;
    }

    if (mb_str_eq_cstr(name, "format_args")) {
        *handled_out = true;
        return expand_format_args(arena, filename, args, arg_len, env, out, span, depth, err_out, false);
    }

    /* Share the format_args! parser and render its pieces into an owned String. */
    if (mb_str_eq_cstr(name, "format")) {
        *handled_out = true;
        tv_push(out, make_syn_tok(MB_TOK_IDENT, explicit_prelude ? "__mb_std_format" : "__mb_format", span));
        tv_push(out, make_syn_tok(MB_TOK_LPAREN, "(", span));
        if (!expand_format_args(arena, filename, args, arg_len, env, out, span, depth, err_out, false)) {
            return false;
        }
        tv_push(out, make_syn_tok(MB_TOK_RPAREN, ")", span));
        return true;
    }

    /* Tracing/logging macros (`info_span!`, `debug_span!`, `trace_span!`, `info!`, `debug!`, etc.) -> () */
    if (mb_str_eq_cstr(name, "info_span") || mb_str_eq_cstr(name, "debug_span") ||
        mb_str_eq_cstr(name, "trace_span") || mb_str_eq_cstr(name, "warn_span") ||
        mb_str_eq_cstr(name, "error_span") || mb_str_eq_cstr(name, "span") ||
        mb_str_eq_cstr(name, "info") || mb_str_eq_cstr(name, "debug") ||
        mb_str_eq_cstr(name, "trace") || mb_str_eq_cstr(name, "warn") ||
        mb_str_eq_cstr(name, "error") || mb_str_eq_cstr(name, "eprintln") ||
        mb_str_eq_cstr(name, "eprint")) {
        *handled_out = true;
        tv_push(out, make_syn_tok(MB_TOK_LPAREN, "(", span));
        tv_push(out, make_syn_tok(MB_TOK_RPAREN, ")", span));
        return true;
    }

    /* stringify!(tokens...) -> "..." */
    if (mb_str_eq_cstr(name, "stringify")) {
        MbStrBuf sb;
        size_t k;
        *handled_out = true;
        mb_strbuf_init(&sb);
        for (k = 0u; k < arg_len; k += 1u) {
            if (k > 0u) { mb_strbuf_push_char(&sb, ' '); }
            mb_strbuf_push_str(&sb, args[k].text);
        }
        tv_push(out, make_str_tok(arena, mb_strbuf_as_str(&sb), span));
        mb_strbuf_free(&sb);
        return true;
    }

    /* concat!(a, b, ...) -> recursively expand args and concatenate literals into one string */
    if (mb_str_eq_cstr(name, "concat")) {
        MbTokVec exp_args;
        MbStrBuf sb;
        size_t k;
        *handled_out = true;
        tv_init(&exp_args);
        if (!expand_tokens_rec(arena, filename, args, arg_len, env, &exp_args, depth + 1u, err_out)) {
            tv_free(&exp_args);
            return false;
        }
        mb_strbuf_init(&sb);
        for (k = 0u; k < exp_args.len; k += 1u) {
            const MbToken *arg = &exp_args.items[k];
            MbTokKind tk = arg->kind;
            if (tk == MB_TOK_COMMA) {
                continue;
            }
            if (tk == MB_TOK_STRING || tk == MB_TOK_CHAR) {
                mb_strbuf_push_str(&sb, arg->str_val);
            } else if (tk == MB_TOK_MINUS && k + 1u < exp_args.len &&
                       (exp_args.items[k + 1u].kind == MB_TOK_INT ||
                        exp_args.items[k + 1u].kind == MB_TOK_FLOAT)) {
                mb_strbuf_push_char(&sb, '-');
            } else if (tk == MB_TOK_INT) {
                if (arg->text.len >= 2u && arg->text.ptr[0] == 'b' && arg->text.ptr[1] == '\'') {
                    m_diag_report(err_out, filename, &arg->span, "byte character in concat!");
                    mb_strbuf_free(&sb);
                    tv_free(&exp_args);
                    return false;
                }
                /* Includes line! and column!, whose text is a placeholder. */
                MbConstVal value = mb_cval_u128(mb_u128_make(arg->int_val_hi, arg->int_val));
                mb_cval_format_into(&sb, &value);
            } else if (tk == MB_TOK_FLOAT) {
                /* Keep the original exponent case and trailing dot. */
                size_t end = arg->text.len;
                if (arg->int_suffix.len <= end) { end -= arg->int_suffix.len; }
                for (size_t j = 0u; j < end; ++j) {
                    if (arg->text.ptr[j] != '_') { mb_strbuf_push_char(&sb, arg->text.ptr[j]); }
                }
            } else if (tk == MB_TOK_KW_TRUE || tk == MB_TOK_KW_FALSE) {
                mb_strbuf_push_str(&sb, arg->text);
            }
        }
        tv_push(out, make_str_tok(arena, mb_strbuf_as_str(&sb), span));
        mb_strbuf_free(&sb);
        tv_free(&exp_args);
        return true;
    }

    /* These builtins accept one expanded string (including concat!) and
     * an optional trailing comma. Only active cfg branches reach here. */
    if (mb_str_eq_cstr(name, "include_str") || mb_str_eq_cstr(name, "include_bytes") ||
        mb_str_eq_cstr(name, "compile_error")) {
        bool is_bytes = mb_str_eq_cstr(name, "include_bytes");
        MbTokVec exp_args;
        MbStr value;
        MbStrBuf path;
        char *fdata = NULL;
        size_t flen = 0u;
        MbStr content = mb_str_empty();
        *handled_out = true;
        tv_init(&exp_args);
        if (!expand_tokens_rec(arena, filename, args, arg_len, env, &exp_args, depth + 1u, err_out)) {
            tv_free(&exp_args);
            return false;
        }
        if (!(exp_args.len == 1u ||
              (exp_args.len == 2u && exp_args.items[1].kind == MB_TOK_COMMA)) ||
            exp_args.items[0].kind != MB_TOK_STRING) {
            m_diag_report(err_out, filename, &span, "%.*s! requires one string literal",
                          (int)name.len, name.ptr);
            tv_free(&exp_args);
            return false;
        }
        value = exp_args.items[0].str_val;
        tv_free(&exp_args);
        if (value.len != 0u && value.ptr == NULL) {
            m_diag_report(err_out, filename, &span, "missing string literal data");
            return false;
        }
        if (mb_str_eq_cstr(name, "compile_error")) {
            size_t n = value.len < MB_DIAG_MSG_CAP ? value.len : MB_DIAG_MSG_CAP;
            m_diag_report(err_out, filename, &span, "compile_error!: %.*s",
                          (int)n, n == 0u ? "" : value.ptr);
            return false;
        }
        if (value.len == 0u || memchr(value.ptr, '\0', value.len) != NULL) {
            m_diag_report(err_out, filename, &span, "%.*s! requires a nonempty path without NUL",
                          (int)name.len, name.ptr);
            return false;
        }
        resolve_rel_path(filename, value, &path);
        if (!macro_load_file(arena, path.data, &fdata, &flen)) {
            m_diag_report(err_out, filename, &span, "%.*s! could not read '%s'",
                          (int)name.len, name.ptr, path.data);
            mb_strbuf_free(&path);
            return false;
        }
        mb_strbuf_free(&path);
        content.ptr = fdata;
        content.len = flen;
        if (is_bytes) {
            tv_push(out, make_byte_str_tok(arena, content, span));
        } else {
            tv_push(out, make_str_tok(arena, content, span));
        }
        return true;
    }

    /* Derive Cargo's manifest directory from the invocation, never getenv. */
    if (mb_str_eq_cstr(name, "option_env")) {
        *handled_out = true;
        tv_push(out, make_syn_tok(MB_TOK_IDENT, "None", span));
        return true;
    }
    if (mb_str_eq_cstr(name, "env") || mb_str_eq_cstr(name, "module_path")) {
        *handled_out = true;
        if (mb_str_eq_cstr(name, "env") && arg_len > 0u &&
            args[0].kind == MB_TOK_STRING &&
            mb_str_eq_cstr(args[0].str_val, "CARGO_MANIFEST_DIR")) {
            return manifest_dir_token(arena, filename, span, out, err_out);
        }
        tv_push(out, make_str_tok(arena, mb_str_empty(), span));
        return true;
    }
    if (mb_str_eq_cstr(name, "file")) {
        const char *base = (filename != NULL) ? filename : "<input>";
        const char *sl = strrchr(base, '/');
        if (sl != NULL) { base = sl + 1; }
        *handled_out = true;
        tv_push(out, make_str_tok(arena, mb_str_from_cstr(base), span));
        return true;
    }
    if (mb_str_eq_cstr(name, "line")) {
        *handled_out = true;
        tv_push(out, make_int_tok((uint64_t)span.line, "u32", span));
        return true;
    }
    if (mb_str_eq_cstr(name, "column")) {
        *handled_out = true;
        tv_push(out, make_int_tok((uint64_t)span.col, "u32", span));
        return true;
    }
    if (mb_str_eq_cstr(name, "addr_of") || mb_str_eq_cstr(name, "addr_of_mut")) {
        bool is_mut = mb_str_eq_cstr(name, "addr_of_mut");
        *handled_out = true;
        /* Postfix operators bind to the pointer produced by the macro. */
        tv_push(out, make_syn_tok(MB_TOK_LPAREN, "(", span));
        tv_push(out, make_syn_tok(MB_TOK_AMP, "&", span));
        tv_push(out, make_syn_tok(MB_TOK_IDENT, "raw", span));
        tv_push(out, make_syn_tok(is_mut ? MB_TOK_KW_MUT : MB_TOK_KW_CONST, is_mut ? "mut" : "const", span));
        tv_push(out, make_syn_tok(MB_TOK_LPAREN, "(", span));
        if (!expand_tokens_rec(arena, filename, args, arg_len, env, out, depth + 1u, err_out)) {
            return false;
        }
        tv_push(out, make_syn_tok(MB_TOK_RPAREN, ")", span));
        tv_push(out, make_syn_tok(MB_TOK_RPAREN, ")", span));
        return true;
    }
    if (mb_str_eq_cstr(name, "asm") || mb_str_eq_cstr(name, "naked_asm")) {
        *handled_out = true;
        tv_push(out, make_syn_tok(MB_TOK_LPAREN, "(", span));
        tv_push(out, make_syn_tok(MB_TOK_RPAREN, ")", span));
        return true;
    }
    if (mb_str_eq_cstr(name, "global_asm")) {
        *handled_out = true;
        return true;
    }
    if (mb_str_eq_cstr(name, "dbg") || mb_str_eq_cstr(name, "pin")) {
        *handled_out = true;
        tv_push(out, make_syn_tok(MB_TOK_LPAREN, "(", span));
        if (arg_len > 0u) {
            if (!expand_tokens_rec(arena, filename, args, arg_len, env, out, depth + 1u, err_out)) {
                return false;
            }
        }
        tv_push(out, make_syn_tok(MB_TOK_RPAREN, ")", span));
        return true;
    }

    /* thread_local! { [pub] static NAME: TY = [const {] INIT [}]; ... } */
    if (mb_str_eq_cstr(name, "thread_local")) {
        size_t p = 0u;
        *handled_out = true;
        while (p < arg_len) {
            bool is_pub = false;
            size_t ty_start;
            size_t ty_end;
            size_t init_start;
            size_t init_end;
            MbToken name_tok;
            while (p < arg_len && args[p].kind == MB_TOK_HASH) {
                size_t br = p + 1u;
                if (br < arg_len && args[br].kind == MB_TOK_LBRACKET) {
                    size_t cl = find_matching_delim(args, arg_len, br);
                    p = (cl < arg_len) ? (cl + 1u) : arg_len;
                } else {
                    break;
                }
            }
            if (p >= arg_len) { break; }
            if (args[p].kind == MB_TOK_KW_PUB) {
                is_pub = true;
                p += 1u;
                if (p < arg_len && args[p].kind == MB_TOK_LPAREN) {
                    size_t cl = find_matching_delim(args, arg_len, p);
                    p = (cl < arg_len) ? (cl + 1u) : arg_len;
                }
            }
            if (p >= arg_len || args[p].kind != MB_TOK_KW_STATIC) {
                p += 1u;
                continue;
            }
            p += 1u;
            if (p >= arg_len) { break; }
            name_tok = args[p];
            p += 1u;
            if (p >= arg_len || args[p].kind != MB_TOK_COLON) { break; }
            p += 1u;
            ty_start = p;
            while (p < arg_len && args[p].kind != MB_TOK_EQ) {
                if (is_open_delim(args[p].kind)) {
                    size_t cl = find_matching_delim(args, arg_len, p);
                    p = (cl < arg_len) ? (cl + 1u) : arg_len;
                } else {
                    p += 1u;
                }
            }
            ty_end = p;
            if (p >= arg_len) { break; }
            p += 1u; /* '=' */
            init_start = p;
            while (p < arg_len && args[p].kind != MB_TOK_SEMI) {
                if (is_open_delim(args[p].kind)) {
                    size_t cl = find_matching_delim(args, arg_len, p);
                    p = (cl < arg_len) ? (cl + 1u) : arg_len;
                } else {
                    p += 1u;
                }
            }
            init_end = p;
            if (p < arg_len && args[p].kind == MB_TOK_SEMI) { p += 1u; }
            /* Strip optional `const { ... }` wrapper around init */
            if (init_end - init_start >= 3u &&
                args[init_start].kind == MB_TOK_KW_CONST &&
                args[init_start + 1u].kind == MB_TOK_LBRACE &&
                args[init_end - 1u].kind == MB_TOK_RBRACE) {
                init_start += 2u;
                init_end -= 1u;
            }
            if (is_pub) { tv_push(out, make_syn_tok(MB_TOK_KW_PUB, "pub", span)); }
            tv_push(out, make_syn_tok(MB_TOK_KW_STATIC, "static", span));
            tv_push(out, name_tok);
            tv_push(out, make_syn_tok(MB_TOK_COLON, ":", span));
            tv_push(out, make_syn_tok(MB_TOK_IDENT, "MbThreadLocal", span));
            tv_push(out, make_syn_tok(MB_TOK_LT, "<", span));
            tv_push_slice(out, args + ty_start, ty_end - ty_start);
            tv_push(out, make_syn_tok(MB_TOK_GT, ">", span));
            tv_push(out, make_syn_tok(MB_TOK_EQ, "=", span));
            tv_push(out, make_syn_tok(MB_TOK_IDENT, "MbThreadLocal", span));
            tv_push(out, make_syn_tok(MB_TOK_LBRACE, "{", span));
            tv_push(out, make_syn_tok(MB_TOK_IDENT, "value", span));
            tv_push(out, make_syn_tok(MB_TOK_COLON, ":", span));
            tv_push_slice(out, args + init_start, init_end - init_start);
            tv_push(out, make_syn_tok(MB_TOK_RBRACE, "}", span));
            tv_push(out, make_syn_tok(MB_TOK_SEMI, ";", span));
        }
        return true;
    }

    /* cfg_if! { if #[cfg(p)] { ... } else if #[cfg(q)] { ... } else { ... } } */
    if (mb_str_eq_cstr(name, "cfg_if")) {
        size_t p = 0u;
        *handled_out = true;
        while (p < arg_len) {
            bool cond_ok = false;
            size_t blk_open;
            size_t blk_close;
            if (args[p].kind == MB_TOK_KW_IF) {
                p += 1u;
                if (p + 1u < arg_len && args[p].kind == MB_TOK_HASH && args[p + 1u].kind == MB_TOK_LBRACKET) {
                    size_t acl = find_matching_delim(args, arg_len, p + 1u);
                    if (acl < arg_len && p + 3u < acl &&
                        args[p + 2u].kind == MB_TOK_IDENT &&
                        mb_str_eq_cstr(args[p + 2u].text, "cfg") &&
                        args[p + 3u].kind == MB_TOK_LPAREN) {
                        size_t ccl = find_matching_delim(args, acl, p + 3u);
                        size_t cpos = p + 4u;
                        cond_ok = eval_cfg(args, ccl, &cpos, env->target_arch, 0u);
                        if (cpos == p + 4u) {
                            m_diag_report(err_out, filename, &span, "invalid or too deeply nested cfg_if! predicate");
                            return false;
                        }
                    }
                    p = (acl < arg_len) ? (acl + 1u) : arg_len;
                }
            } else if (args[p].kind == MB_TOK_KW_ELSE) {
                p += 1u;
                if (p < arg_len && args[p].kind == MB_TOK_KW_IF) {
                    continue;
                }
                cond_ok = true;
            } else {
                break;
            }
            if (p >= arg_len || args[p].kind != MB_TOK_LBRACE) {
                break;
            }
            blk_open = p;
            blk_close = find_matching_delim(args, arg_len, blk_open);
            if (blk_close >= arg_len) {
                break;
            }
            if (cond_ok) {
                return expand_tokens_rec(arena, filename, args + blk_open + 1u,
                                         blk_close - (blk_open + 1u), env, out, depth + 1u, err_out);
            }
            p = blk_close + 1u;
        }
        return true;
    }

    return true;
}

static bool expand_tokens_rec(
    MbArena *arena,
    const char *filename,
    const MbToken *toks,
    size_t len,
    MbMacroEnv *env,
    MbTokVec *out,
    uint32_t depth,
    FILE *err_out
) {
    size_t i = 0u;
    if (depth > MB_MACRO_MAX_DEPTH) {
        m_diag_report(err_out, filename, NULL, "recursion limit exceeded");
        return false;
    }

    while (i < len) {
        /* Inner attribute #![cfg(...)] */
        if (toks[i].kind == MB_TOK_HASH && i + 2u < len &&
            toks[i + 1u].kind == MB_TOK_BANG && toks[i + 2u].kind == MB_TOK_LBRACKET) {
            size_t acl = find_matching_delim(toks, len, i + 2u);
            if (acl < len && i + 4u < acl &&
                toks[i + 3u].kind == MB_TOK_IDENT &&
                mb_str_eq_cstr(toks[i + 3u].text, "cfg") &&
                toks[i + 4u].kind == MB_TOK_LPAREN) {
                size_t ccl = find_matching_delim(toks, acl, i + 4u);
                size_t cpos = i + 5u;
                if (!eval_cfg(toks, ccl, &cpos, env->target_arch, 0u)) {
                    if (cpos == i + 5u) {
                        m_diag_report(err_out, filename, &toks[i].span, "invalid or too deeply nested inner cfg predicate");
                        return false;
                    }
                    /* Entire file/module disabled by #![cfg(...)] */
                    return true;
                }
            }
            if (acl < len) {
                tv_push_slice(out, toks + i, (acl + 1u) - i);
                i = acl + 1u;
                continue;
            }
        }

        /* Stage 0 has no test harness. Filter before expanding test-only code. */
        if (toks[i].kind == MB_TOK_HASH && i + 1u < len && toks[i + 1u].kind == MB_TOK_LBRACKET) {
            size_t mark = out->len;
            do {
                bool keep = true;
                size_t acl = find_matching_delim(toks, len, i + 1u);
                if (acl >= len || !expand_outer_meta(toks, i + 2u, acl, i, acl,
                                                     env->target_arch, out, NULL, 0u, &keep)) {
                    m_diag_report(err_out, filename, &toks[i].span, "invalid or too deeply nested outer attribute");
                    return false;
                }
                i = acl + 1u;
                if (!keep) {
                    out->len = mark;
                    i = skip_one_item_tokens(toks, len, i);
                    break;
                }
            } while (i + 1u < len && toks[i].kind == MB_TOK_HASH && toks[i + 1u].kind == MB_TOK_LBRACKET);
            continue;
        }

        /* macro_rules! definition */
        if (toks[i].kind == MB_TOK_IDENT && mb_str_eq_cstr(toks[i].text, "macro_rules") &&
            i + 1u < len && toks[i + 1u].kind == MB_TOK_BANG) {
            bool ok = false;
            i = parse_macro_rules_def(arena, toks, len, i, env, filename, err_out, &ok);
            if (!ok) {
                return false;
            }
            continue;
        }

        /* Macro invocation: [::]ident! (...) or [::]path::ident! (...) */
        if (tok_is_ident_like(toks[i].kind) ||
            (toks[i].kind == MB_TOK_COLONCOLON && i + 1u < len && tok_is_ident_like(toks[i + 1u].kind))) {
            size_t first_seg = (toks[i].kind == MB_TOK_COLONCOLON) ? (i + 1u) : i;
            size_t p = first_seg;
            size_t last_ident = p;
            while (p + 2u < len && toks[p + 1u].kind == MB_TOK_COLONCOLON &&
                   tok_is_ident_like(toks[p + 2u].kind)) {
                p += 2u;
                last_ident = p;
            }
            if (mb_str_eq_cstr(toks[last_ident].text, "format_args") &&
                last_ident + 1u < len && toks[last_ident + 1u].kind == MB_TOK_BANG &&
                (last_ident + 2u >= len || !is_open_delim(toks[last_ident + 2u].kind))) {
                m_diag_report(err_out, filename, &toks[last_ident].span,
                              "format_args! requires delimited arguments");
                return false;
            }
            if (last_ident + 2u < len &&
                toks[last_ident + 1u].kind == MB_TOK_BANG &&
                is_open_delim(toks[last_ident + 2u].kind)) {
                MbStr mname = toks[last_ident].text;
                size_t open_idx = last_ident + 2u;
                size_t close_idx = find_matching_delim(toks, len, open_idx);
                if (close_idx == len) {
                    int name_prec = (int)(mname.len > MB_DIAG_MSG_CAP ? MB_DIAG_MSG_CAP : mname.len);
                    m_diag_report(err_out, filename, &toks[open_idx].span,
                                  "unclosed or mismatched delimiter in %.*s!",
                                  name_prec, mname.ptr != NULL ? mname.ptr : "");
                    return false;
                } else {
                    /* Leave [std::|core::]println! / print! intact (stripping path prefix) for the parser */
                    if (mb_str_eq_cstr(mname, "println") || mb_str_eq_cstr(mname, "print")) {
                        tv_push(out, toks[last_ident]);
                        i = last_ident + 1u;
                        continue;
                    }
                    /* Try built-in macro */
                    {
                        bool handled = false;
                        /* Preserve an explicit standard macro path even when a
                         * local capability container shadows Vec or String. */
                        bool explicit_prelude = first_seg < last_ident &&
                            (mb_str_eq_cstr(toks[first_seg].text, "std") ||
                             mb_str_eq_cstr(toks[first_seg].text, "alloc"));
                        if (!expand_builtin_macro(arena, filename, mname, explicit_prelude, toks[i].span,
                                                  toks + open_idx + 1u, close_idx - (open_idx + 1u),
                                                  env, out, depth, err_out, &handled)) {
                            return false;
                        }
                        if (handled) {
                            if (mb_str_eq_cstr(mname, "global_asm") &&
                                close_idx + 1u < len && toks[close_idx + 1u].kind == MB_TOK_SEMI) {
                                close_idx += 1u;
                            }
                            i = close_idx + 1u;
                            continue;
                        }
                    }
                    /* Try user-defined macro_rules! (preferring crate-qualified match when path-prefixed) */
                    {
                        const MbMacroDef *def = NULL;
                        if (first_seg < last_ident) {
                            if (toks[first_seg].kind == MB_TOK_KW_CRATE) {
                                def = macro_env_find_in_crate(env, env->current_crate, mname);
                            } else if (toks[first_seg].kind == MB_TOK_IDENT) {
                                def = macro_env_find_in_crate(env, toks[first_seg].text, mname);
                            }
                        }
                        if (def == NULL) {
                            def = macro_env_find(env, mname);
                        }
                        if (def != NULL) {
                            size_t a;
                            bool matched = false;
                            const MbToken *arg_toks = toks + open_idx + 1u;
                            size_t arg_n = close_idx - (open_idx + 1u);
                            MbStr def_crate = def->def_crate;
                            for (a = 0u; a < def->arm_count; a += 1u) {
                                MbMacroBindings binds;
                                size_t arg_pos = 0u;
                                bool depth_exceeded = false;
                                bind_init(&binds);
                                if (match_pat_seq(def->arms[a].pat, def->arms[a].pat_len,
                                                  arg_toks, arg_n, &arg_pos, &binds, 0u, &depth_exceeded) &&
                                    arg_pos == arg_n) {
                                    MbTokVec exp;
                                    MbSubstContext ctx;
                                    size_t rep_stack[MB_MACRO_MAX_REP_DEPTH];
                                    bool ok;
                                    size_t out_before = out->len;
                                    ctx.before = i > 0u ? toks[i - 1u].kind : MB_TOK_EOF;
                                    ctx.after = close_idx + 1u < len ? toks[close_idx + 1u].kind : MB_TOK_EOF;
                                    ctx.opaque = false;
                                    tv_init(&exp);
                                    ok = substitute_tmpl(def->arms[a].tmpl, def->arms[a].tmpl_len,
                                                         &binds, rep_stack, 0u, ctx,
                                                         def_crate, env->current_crate, &exp);
                                    bind_free(&binds);
                                    if (!ok) {
                                        tv_free(&exp);
                                        m_diag_report(err_out, filename, &toks[i].span,
                                                      "macro repetition depth limit (%u) exceeded",
                                                      MB_MACRO_MAX_REP_DEPTH);
                                        return false;
                                    }
                                    ok = expand_tokens_rec(arena, filename, exp.items, exp.len,
                                                           env, out, depth + 1u, err_out);
                                    tv_free(&exp);
                                    if (!ok) {
                                        return false;
                                    }
                                    matched = true;
                                    /* Consume trailing ';' ONLY if expansion emitted top-level item(s) */
                                    if (toks[open_idx].kind != MB_TOK_LBRACE &&
                                        close_idx + 1u < len && toks[close_idx + 1u].kind == MB_TOK_SEMI &&
                                        out->len > out_before) {
                                        MbTokKind fk = out->items[out_before].kind;
                                        if (fk == MB_TOK_KW_PUB || fk == MB_TOK_KW_FN ||
                                            fk == MB_TOK_KW_STRUCT || fk == MB_TOK_KW_ENUM ||
                                            fk == MB_TOK_KW_IMPL || fk == MB_TOK_KW_TRAIT ||
                                            fk == MB_TOK_KW_CONST || fk == MB_TOK_KW_STATIC ||
                                            fk == MB_TOK_KW_TYPE || fk == MB_TOK_KW_MOD ||
                                            fk == MB_TOK_KW_USE || fk == MB_TOK_KW_UNSAFE ||
                                            fk == MB_TOK_HASH) {
                                            close_idx += 1u;
                                        }
                                    }
                                    break;
                                }
                                bind_free(&binds);
                                if (depth_exceeded) {
                                    m_diag_report(err_out, filename, &toks[i].span,
                                                  "macro pattern nesting limit (%u) exceeded",
                                                  MB_MACRO_MAX_DEPTH);
                                    return false;
                                }
                            }
                            if (!matched) {
                                /* A negative precision would read past the token slice.
                                 * Leave room for the rest of the diagnostic as well. */
                                size_t n = mname.len > INT_MAX - MB_DIAG_MSG_CAP ? MB_DIAG_MSG_CAP : mname.len;
                                m_diag_report(err_out, filename, &toks[i].span,
                                              "no rule matched invocation of '%.*s%s!'",
                                              (int)n, n == 0u ? "" : mname.ptr,
                                              n < mname.len ? "..." : "");
                                return false;
                            }
                            i = close_idx + 1u;
                            continue;
                        }
                    }
                }
            }
        }

        tv_push(out, toks[i]);
        i += 1u;
    }
    return true;
}

static bool macro_load_file(MbArena *arena, const char *path, char **out_buf, size_t *out_len) {
    FILE *f;
    long sz;
    size_t len;
    char *buf;
    size_t nread;

    *out_buf = NULL;
    *out_len = 0u;
    f = fopen(path, "rb");
    if (f == NULL) {
        return false;
    }
    if (fseek(f, 0L, SEEK_END) != 0) {
        (void)fclose(f);
        return false;
    }
    sz = ftell(f);
    if (sz < 0L || (uintmax_t)sz >= (uintmax_t)PTRDIFF_MAX ||
        (uintmax_t)sz >= (uintmax_t)SIZE_MAX || fseek(f, 0L, SEEK_SET) != 0) {
        (void)fclose(f);
        return false;
    }
    len = (size_t)sz;
    buf = (char *)mb_arena_alloc(arena, len + 1u, 1u);
    nread = (len > 0u) ? fread(buf, 1u, len, f) : 0u;
    /* Probe even a zero-length file so a failed read is never mistaken
     * for a valid empty include. Reject changed sizes in either direction. */
    if (nread != len || fgetc(f) != EOF || ferror(f)) {
        (void)fclose(f);
        return false;
    }
    if (fclose(f) != 0) {
        return false;
    }
    buf[len] = '\0';
    *out_buf = buf;
    *out_len = len;
    return true;
}

static void prescan_macro_aliases(const MbTokenList *in, MbMacroEnv *env) {
    size_t i = 0u;
    if (in == NULL || env == NULL) {
        return;
    }
    while (i + 3u < in->len) {
        if (in->items[i].kind == MB_TOK_KW_USE) {
            /* Scan until `;` for `<Ident> as <Alias>` where `<Ident>` is a known macro */
            size_t j = i + 1u;
            while (j < in->len && in->items[j].kind != MB_TOK_SEMI && in->items[j].kind != MB_TOK_EOF) {
                if (j + 2u < in->len &&
                    tok_is_ident_like(in->items[j].kind) &&
                    in->items[j + 1u].kind == MB_TOK_KW_AS &&
                    tok_is_ident_like(in->items[j + 2u].kind)) {
                    const MbMacroDef *orig = NULL;
                    if (j >= 2u && in->items[j - 1u].kind == MB_TOK_COLONCOLON) {
                        size_t head = j;
                        while (head >= 2u && in->items[head - 1u].kind == MB_TOK_COLONCOLON &&
                               tok_is_ident_like(in->items[head - 2u].kind)) {
                            head -= 2u;
                        }
                        if (head < j) {
                            if (in->items[head].kind == MB_TOK_KW_CRATE) {
                                orig = macro_env_find_in_crate(env, env->current_crate, in->items[j].text);
                            } else if (in->items[head].kind == MB_TOK_IDENT) {
                                orig = macro_env_find_in_crate(env, in->items[head].text, in->items[j].text);
                            }
                        }
                    }
                    if (orig == NULL) {
                        orig = macro_env_find(env, in->items[j].text);
                    }
                    if (orig != NULL) {
                        MbMacroDef alias_def = *orig;
                        alias_def.name = in->items[j + 2u].text;
                        macro_env_add(env, alias_def);
                    }
                    j += 3u;
                    continue;
                }
                j += 1u;
            }
            i = (j < in->len) ? (j + 1u) : in->len;
            continue;
        }
        i += 1u;
    }
}

bool mb_eval_cfg_tokens(const MbToken *toks, size_t len, size_t *pos_io) {
    if (toks == NULL || pos_io == NULL) { return false; }
    return eval_cfg(toks, len, pos_io, mb_target_cfg_host().target_arch, 0u);
}

void mb_prescan_macros(
    MbArena *arena,
    const char *filename,
    const MbTokenList *in,
    MbMacroEnv *env
) {
    size_t i = 0u;
    MbDiagSink *diag;
    if (arena == NULL || in == NULL || in->items == NULL || env == NULL) {
        return;
    }
    /* A prescan may see syntax in a cfg-disabled item. Expansion reports real errors. */
    diag = mb_diag_active();
    mb_diag_set_active(NULL);
    while (i < in->len) {
        if (in->items[i].kind == MB_TOK_IDENT && mb_str_eq_cstr(in->items[i].text, "macro_rules") &&
            i + 1u < in->len && in->items[i + 1u].kind == MB_TOK_BANG) {
            bool ok = false;
            size_t next = parse_macro_rules_def(arena, in->items, in->len, i, env, filename, NULL, &ok);
            if (ok && next > i) {
                i = next;
                continue;
            }
        }
        i += 1u;
    }
    mb_diag_set_active(diag);
    prescan_macro_aliases(in, env);
}

static bool prescan_lex(MbArena *arena, const char *path, const char *src,
                        size_t src_len, MbTokenList *out) {
    MbDiagSink *diag = mb_diag_active();
    bool ok;
    mb_diag_set_active(NULL);
    ok = mb_lex_all(arena, path, src, src_len, out, NULL);
    mb_diag_set_active(diag);
    return ok;
}

static void prescan_mod_child(
    MbArena *arena,
    const char *parent_file,
    MbStr mod_name,
    MbStr custom_path,
    MbMacroEnv *env,
    uint32_t depth
) {
    const char *slash;
    const char *base_name;
    size_t dir_len = 0u;
    size_t stem_len = 0u;
    bool is_dir_root = false;
    int attempt;
    char *src = NULL;
    size_t src_len = 0u;
    const char *loaded_path = NULL;
    MbTokenList raw_toks;

    if (parent_file == NULL || env == NULL || depth > 16u) {
        return;
    }
    if (custom_path.len > 0u) {
        MbStrBuf psb;
        if (custom_path.ptr == NULL || memchr(custom_path.ptr, '\0', custom_path.len) != NULL) { return; }
        resolve_rel_path(parent_file, custom_path, &psb);
        if (psb.data != NULL && macro_load_file(arena, psb.data, &src, &src_len)) {
            loaded_path = mb_arena_strdup(arena, mb_strbuf_as_str(&psb));
        }
        mb_strbuf_free(&psb);
        if (loaded_path == NULL) {
            return;
        }
        memset(&raw_toks, 0, sizeof(raw_toks));
        if (!prescan_lex(arena, loaded_path, src, src_len, &raw_toks)) {
            return;
        }
        mb_prescan_mod_tree(arena, loaded_path, &raw_toks, env, depth + 1u);
        return;
    }
    slash = strrchr(parent_file, '/');
    if (slash != NULL) {
        dir_len = (size_t)(slash - parent_file) + 1u;
        base_name = slash + 1;
    } else {
        base_name = parent_file;
    }
    if (strcmp(base_name, "lib.rs") == 0 || strcmp(base_name, "mod.rs") == 0 || strcmp(base_name, "main.rs") == 0) {
        is_dir_root = true;
    } else {
        const char *dot = strrchr(base_name, '.');
        stem_len = (dot != NULL) ? (size_t)(dot - base_name) : strlen(base_name);
    }

    for (attempt = 0; attempt < 4; attempt += 1) {
        MbStrBuf path_sb;
        bool use_subdir = (!is_dir_root && stem_len > 0u && attempt < 2);
        const char *suffix = ((attempt % 2) == 0) ? ".rs" : "/mod.rs";
        if (is_dir_root && attempt >= 2) {
            break;
        }
        mb_strbuf_init(&path_sb);
        if (dir_len > 0u) {
            MbStr dir_s;
            dir_s.ptr = parent_file;
            dir_s.len = dir_len;
            mb_strbuf_push_str(&path_sb, dir_s);
        }
        if (use_subdir) {
            MbStr stem_s;
            stem_s.ptr = base_name;
            stem_s.len = stem_len;
            mb_strbuf_push_str(&path_sb, stem_s);
            mb_strbuf_push_char(&path_sb, '/');
        }
        mb_strbuf_push_str(&path_sb, mod_name);
        mb_strbuf_push_cstr(&path_sb, suffix);
        if (macro_load_file(arena, path_sb.data, &src, &src_len)) {
            loaded_path = mb_arena_strdup(arena, mb_strbuf_as_str(&path_sb));
            mb_strbuf_free(&path_sb);
            break;
        }
        mb_strbuf_free(&path_sb);
    }
    if (loaded_path == NULL) {
        return;
    }
    memset(&raw_toks, 0, sizeof(raw_toks));
    if (!prescan_lex(arena, loaded_path, src, src_len, &raw_toks)) {
        return;
    }
    mb_prescan_mod_tree(arena, loaded_path, &raw_toks, env, depth + 1u);
}

void mb_prescan_mod_tree(
    MbArena *arena,
    const char *filename,
    const MbTokenList *in,
    MbMacroEnv *env,
    uint32_t depth
) {
    size_t i = 0u;
    uint32_t bdepth = 0u;
    bool skip_next_mod = false;
    MbStr custom_mod_path = mb_str_empty();

    if (arena == NULL || in == NULL || in->items == NULL || env == NULL || depth > 16u) {
        return;
    }
    mb_prescan_macros(arena, filename, in, env);
    const char *arch = module_arch(in);

    while (i < in->len) {
        MbTokKind k = in->items[i].kind;
        if (k == MB_TOK_EOF) {
            break;
        }
        if (bdepth == 0u && k == MB_TOK_HASH && i + 1u < in->len && in->items[i + 1u].kind == MB_TOK_LBRACKET) {
            size_t cl = find_matching_delim(in->items, in->len, i + 1u);
            bool keep = true;
            /* Follow the same selected cfg and path as expansion. Invalid
             * attributes are diagnosed during expansion, never load a guess. */
            if (cl >= in->len || !expand_outer_meta(in->items, i + 2u, cl, i, cl, arch,
                                                     NULL, &custom_mod_path, 0u, &keep) || !keep) {
                skip_next_mod = true;
            }
            i = (cl < in->len) ? (cl + 1u) : in->len;
            continue;
        }
        if (k == MB_TOK_LBRACE) {
            bdepth += 1u;
            skip_next_mod = false;
            custom_mod_path = mb_str_empty();
        } else if (k == MB_TOK_RBRACE && bdepth > 0u) {
            bdepth -= 1u;
            skip_next_mod = false;
            custom_mod_path = mb_str_empty();
        } else if (bdepth == 0u && k == MB_TOK_KW_MOD &&
                   i + 2u < in->len &&
                   in->items[i + 1u].kind == MB_TOK_IDENT &&
                   in->items[i + 2u].kind == MB_TOK_SEMI) {
            if (!skip_next_mod) {
                prescan_mod_child(arena, filename, in->items[i + 1u].text, custom_mod_path, env, depth);
            }
            skip_next_mod = false;
            custom_mod_path = mb_str_empty();
            i += 3u;
            continue;
        } else if (bdepth == 0u && k == MB_TOK_SEMI) {
            skip_next_mod = false;
            custom_mod_path = mb_str_empty();
        }
        i += 1u;
    }

    /* Second alias pass after child modules are scanned (handles `pub use T_ as T;` where T_ is in child mod) */
    prescan_macro_aliases(in, env);
}

bool mb_expand_macros(
    MbArena *arena,
    const char *filename,
    const MbTokenList *in,
    MbTokenList *out,
    MbMacroEnv *env,
    FILE *err_out
) {
    MbTokVec tv;
    size_t content_len;
    MbToken eof_tok = {0};

    if (arena == NULL || in == NULL || out == NULL || env == NULL ||
        (in->len != 0u && in->items == NULL)) {
        return false;
    }
    content_len = in->len;
    env->target_arch = module_arch(in);
    eof_tok.kind = MB_TOK_EOF;
    if (content_len > 0u && in->items[content_len - 1u].kind == MB_TOK_EOF) {
        eof_tok = in->items[content_len - 1u];
        content_len -= 1u;
    }

    tv_init(&tv);
    if (!expand_tokens_rec(arena, filename, in->items, content_len, env, &tv, 0u, err_out)) {
        tv_free(&tv);
        return false;
    }
    tv_push(&tv, eof_tok);

    out->items = (MbToken *)mb_arena_alloc_array(arena, tv.len, sizeof(MbToken), 8u);
    if (tv.len > 0u) {
        memcpy(out->items, tv.items, tv.len * sizeof(MbToken));
    }
    out->len = tv.len;
    tv_free(&tv);
    return true;
}
