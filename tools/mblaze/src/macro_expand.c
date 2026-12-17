#include "macro_expand.h"

#include <limits.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MB_ME_MAX_TREE_DEPTH 512u

/* =========================================================================
 * Internal memory pool, byte buffer, and string helpers
 * ========================================================================= */

struct MbMeMemChunk {
    struct MbMeMemChunk *next;
    size_t cap;
    size_t used;
    unsigned char data[];
};

static void pool_init(MbMePool *p) {
    p->head = NULL;
}

static void pool_free(MbMePool *p) {
    MbMeMemChunk *cur = p->head;
    while (cur != NULL) {
        MbMeMemChunk *next = cur->next;
        free(cur);
        cur = next;
    }
    p->head = NULL;
}

/* Grow an array without publishing the new capacity on failure. */
static void *grow_array(void *items, size_t *cap, size_t initial, size_t elem_size) {
    size_t next;
    void *grown;
    if (*cap > SIZE_MAX / 2u) {
        return NULL;
    }
    next = *cap == 0u ? initial : *cap * 2u;
    if (next > SIZE_MAX / elem_size) {
        return NULL;
    }
    grown = realloc(items, next * elem_size);
    if (grown != NULL) {
        *cap = next;
    }
    return grown;
}

static size_t align_up_8(size_t n) {
    size_t rem = n & (size_t)7u;
    if (rem == 0u) {
        return n;
    }
    if (n > SIZE_MAX - ((size_t)8u - rem)) {
        return SIZE_MAX;
    }
    return n + ((size_t)8u - rem);
}

static void *pool_alloc(MbMePool *p, size_t size) {
    size_t need = align_up_8(size == 0u ? 1u : size);
    MbMeMemChunk *ch;
    size_t cap;
    void *ptr;

    if (need == SIZE_MAX) {
        return NULL;
    }
    ch = p->head;
    if (ch != NULL && ch->cap - ch->used >= need) {
        ptr = (void *)(ch->data + ch->used);
        ch->used += need;
        return ptr;
    }

    cap = need > 4096u ? need : 4096u;
    if (cap > SIZE_MAX - offsetof(MbMeMemChunk, data)) {
        return NULL;
    }
    ch = (MbMeMemChunk *)malloc(offsetof(MbMeMemChunk, data) + cap);
    if (ch == NULL) {
        return NULL;
    }
    ch->next = p->head;
    ch->cap = cap;
    ch->used = need;
    p->head = ch;
    return (void *)ch->data;
}

static char *pool_dup_n(MbMePool *p, const char *s, size_t len) {
    char *dst;
    if (len == SIZE_MAX || (len != 0u && s == NULL)) {
        return NULL;
    }
    dst = (char *)pool_alloc(p, len + 1u);
    if (dst == NULL) {
        return NULL;
    }
    if (len > 0u) {
        memcpy(dst, s, len);
    }
    dst[len] = '\0';
    return dst;
}

static char *pool_dup_cstr(MbMePool *p, const char *s) {
    if (s == NULL) {
        return pool_dup_n(p, "", 0u);
    }
    return pool_dup_n(p, s, strlen(s));
}

typedef struct MbBuf {
    char *data;
    size_t len;
    size_t cap;
    bool oom;
} MbBuf;

static void buf_init(MbBuf *b) {
    b->data = NULL;
    b->len = 0u;
    b->cap = 0u;
    b->oom = false;
}

static void buf_free(MbBuf *b) {
    free(b->data);
    b->data = NULL;
    b->len = 0u;
    b->cap = 0u;
    b->oom = false;
}

static bool buf_reserve(MbBuf *b, size_t extra) {
    size_t need;
    size_t ncap;
    char *ndata;
    if (b->oom) {
        return false;
    }
    if (extra > SIZE_MAX - b->len - 1u) {
        b->oom = true;
        return false;
    }
    need = b->len + extra + 1u;
    if (need <= b->cap) {
        return true;
    }
    ncap = b->cap == 0u ? 64u : b->cap;
    while (ncap < need) {
        if (ncap > SIZE_MAX / 2u) {
            ncap = need;
            break;
        }
        ncap *= 2u;
    }
    ndata = (char *)realloc(b->data, ncap);
    if (ndata == NULL) {
        b->oom = true;
        return false;
    }
    b->data = ndata;
    b->cap = ncap;
    return true;
}

static void buf_push_char(MbBuf *b, char c) {
    if (!buf_reserve(b, 1u)) {
        return;
    }
    b->data[b->len] = c;
    b->len += 1u;
    b->data[b->len] = '\0';
}

static void buf_push_mem(MbBuf *b, const char *s, size_t n) {
    if (n == 0u) {
        if (b->data == NULL) {
            (void)buf_reserve(b, 0u);
            if (b->data != NULL) {
                b->data[0] = '\0';
            }
        }
        return;
    }
    if (!buf_reserve(b, n)) {
        return;
    }
    if (s != NULL) {
        memcpy(b->data + b->len, s, n);
    }
    b->len += n;
    b->data[b->len] = '\0';
}

static void buf_push_cstr(MbBuf *b, const char *s) {
    if (s != NULL) {
        buf_push_mem(b, s, strlen(s));
    }
}

/* Divide four little-endian 32-bit limbs by ten per decimal digit.
 * The partial dividend is less than 10 * 2^32. */
static void buf_push_u128(MbBuf *b, uint32_t words[4]) {
    char digits[39];
    size_t pos = sizeof(digits);
    do {
        uint64_t rem = 0u;
        size_t j = 4u;
        while (j != 0u) {
            uint64_t n = (rem << 32) | words[--j];
            words[j] = (uint32_t)(n / 10u);
            rem = n % 10u;
        }
        digits[--pos] = (char)('0' + rem);
    } while ((words[0] | words[1] | words[2] | words[3]) != 0u);
    buf_push_mem(b, digits + pos, sizeof(digits) - pos);
}

static bool str_eq_n(const char *a, size_t alen, const char *b, size_t blen) {
    if (alen != blen) {
        return false;
    }
    if (alen == 0u) {
        return true;
    }
    if (a == NULL || b == NULL) {
        return false;
    }
    return memcmp(a, b, alen) == 0;
}

static bool str_eq_cstr(const char *a, size_t alen, const char *cstr) {
    if (cstr == NULL) {
        return false;
    }
    return str_eq_n(a, alen, cstr, strlen(cstr));
}

/* A negative printf precision would discard the slice bound. */
static int clamp_fmt_len(size_t n) {
    /* Include one excess byte so err_set can flag truncation. */
    return n > 256u ? 256 : (int)n;
}

static void err_clear(MbMeError *err) {
    if (err != NULL) {
        memset(err, 0, sizeof(*err));
        err->kind = MB_ME_OK;
    }
}

static void err_set(MbMeError *err, MbMeErrorKind kind, MbSpan span, const char *fmt, ...) {
    va_list ap;
    int n;
    if (err == NULL) {
        return;
    }
    err->kind = kind;
    err->span = span;
    va_start(ap, fmt);
    n = vsnprintf(err->message, sizeof(err->message), fmt, ap);
    va_end(ap);
    if (n < 0) {
        static const char failure[] = "failed to format macro diagnostic";
        memcpy(err->message, failure, sizeof(failure));
    } else if ((size_t)n >= sizeof(err->message)) {
        memcpy(err->message + sizeof(err->message) - sizeof("..."), "...", sizeof("..."));
    }
}

/* =========================================================================
 * Token stream helpers & delimiter linking
 * ========================================================================= */

static bool is_open_delim_kind(MbTokKind k) {
    return k == MB_TOK_LPAREN || k == MB_TOK_LBRACKET || k == MB_TOK_LBRACE;
}

static bool is_close_delim_kind(MbTokKind k) {
    return k == MB_TOK_RPAREN || k == MB_TOK_RBRACKET || k == MB_TOK_RBRACE;
}

static MbDelimKind open_delim_to_enum(MbTokKind k) {
    if (k == MB_TOK_LPAREN) {
        return MB_DELIM_PAREN;
    }
    if (k == MB_TOK_LBRACKET) {
        return MB_DELIM_BRACKET;
    }
    if (k == MB_TOK_LBRACE) {
        return MB_DELIM_BRACE;
    }
    return MB_DELIM_NONE;
}

static MbTokKind matching_close_kind(MbTokKind open_k) {
    if (open_k == MB_TOK_LPAREN) {
        return MB_TOK_RPAREN;
    }
    if (open_k == MB_TOK_LBRACKET) {
        return MB_TOK_RBRACKET;
    }
    if (open_k == MB_TOK_LBRACE) {
        return MB_TOK_RBRACE;
    }
    return MB_TOK_EOF;
}

static MbTokKind delim_open_tok_kind(MbDelimKind d) {
    if (d == MB_DELIM_PAREN) {
        return MB_TOK_LPAREN;
    }
    if (d == MB_DELIM_BRACKET) {
        return MB_TOK_LBRACKET;
    }
    if (d == MB_DELIM_BRACE) {
        return MB_TOK_LBRACE;
    }
    return MB_TOK_EOF;
}

static MbTokKind delim_close_tok_kind(MbDelimKind d) {
    if (d == MB_DELIM_PAREN) {
        return MB_TOK_RPAREN;
    }
    if (d == MB_DELIM_BRACKET) {
        return MB_TOK_RBRACKET;
    }
    if (d == MB_DELIM_BRACE) {
        return MB_TOK_RBRACE;
    }
    return MB_TOK_EOF;
}

static const char *delim_open_str(MbDelimKind d) {
    if (d == MB_DELIM_PAREN) {
        return "(";
    }
    if (d == MB_DELIM_BRACKET) {
        return "[";
    }
    if (d == MB_DELIM_BRACE) {
        return "{";
    }
    return "";
}

static const char *delim_close_str(MbDelimKind d) {
    if (d == MB_DELIM_PAREN) {
        return ")";
    }
    if (d == MB_DELIM_BRACKET) {
        return "]";
    }
    if (d == MB_DELIM_BRACE) {
        return "}";
    }
    return "";
}

void mb_tok_stream_init(MbTokStream *s) {
    s->items = NULL;
    s->len = 0u;
    s->cap = 0u;
    pool_init(&s->pool);
}

void mb_tok_stream_free(MbTokStream *s) {
    free(s->items);
    s->items = NULL;
    s->len = 0u;
    s->cap = 0u;
    pool_free(&s->pool);
}

static bool stream_push_raw(MbTokStream *s, MbTok tok) {
    if (s->len == s->cap) {
        size_t ncap = s->cap == 0u ? 64u : s->cap * 2u;
        MbTok *nitems;
        if (ncap < s->cap || ncap > SIZE_MAX / sizeof(MbTok)) {
            return false;
        }
        nitems = (MbTok *)realloc(s->items, ncap * sizeof(MbTok));
        if (nitems == NULL) {
            return false;
        }
        s->items = nitems;
        s->cap = ncap;
    }
    s->items[s->len] = tok;
    s->len += 1u;
    return true;
}

/* Push token, interning text and str_val into s->pool so s is self-owning. */
static bool stream_push_owned(MbTokStream *s, MbTok tok) {
    tok.text = pool_dup_n(&s->pool, tok.text, tok.text_len);
    if (tok.text == NULL) {
        return false;
    }
    if (tok.str_val != NULL || tok.str_val_len != 0u ||
        tok.kind == MB_TOK_STRING || tok.kind == MB_TOK_BYTE_STRING) {
        char *sv = pool_dup_n(&s->pool, tok.str_val, tok.str_val_len);
        if (sv == NULL) {
            return false;
        }
        tok.str_val = sv;
    }
    tok.match_idx = SIZE_MAX;
    return stream_push_raw(s, tok);
}

static bool stream_push_syn(
    MbTokStream *s,
    MbTokKind kind,
    const char *text,
    size_t text_len,
    MbSpan span,
    uint32_t hygiene_scope,
    uint32_t flags
) {
    MbTok t;
    memset(&t, 0, sizeof(t));
    t.kind = kind;
    t.span = span;
    t.text = text;
    t.text_len = text_len;
    t.hygiene_scope = hygiene_scope;
    t.flags = flags | MB_TOK_FLAG_SYNTHETIC;
    t.match_idx = SIZE_MAX;
    return stream_push_owned(s, t);
}

static bool stream_push_syn_cstr(
    MbTokStream *s,
    MbTokKind kind,
    const char *cstr,
    MbSpan span,
    uint32_t hygiene_scope
) {
    return stream_push_syn(s, kind, cstr, strlen(cstr), span, hygiene_scope, MB_TOK_FLAG_NONE);
}

/* Encode raw bytes as a Rust string literal ("...") or byte string literal (b"..."). */
static bool format_escaped_rust_str(const char *data, size_t len, bool is_byte, MbBuf *out) {
    size_t i;
    if (is_byte) {
        buf_push_char(out, 'b');
    }
    buf_push_char(out, '"');
    for (i = 0u; i < len; i += 1u) {
        unsigned char c = (unsigned char)data[i];
        if (c == (unsigned char)'"') {
            buf_push_cstr(out, "\\\"");
        } else if (c == (unsigned char)'\\') {
            buf_push_cstr(out, "\\\\");
        } else if (c == (unsigned char)'\n') {
            buf_push_cstr(out, "\\n");
        } else if (c == (unsigned char)'\r') {
            buf_push_cstr(out, "\\r");
        } else if (c == (unsigned char)'\t') {
            buf_push_cstr(out, "\\t");
        } else if (c == 0u) {
            buf_push_cstr(out, "\\0");
        } else if (c < 0x20u || c == 0x7Fu || (is_byte && c >= 0x80u)) {
            char hex[8];
            (void)snprintf(hex, sizeof(hex), "\\x%02x", (unsigned int)c);
            buf_push_cstr(out, hex);
        } else {
            buf_push_char(out, (char)c);
        }
    }
    buf_push_char(out, '"');
    return !out->oom;
}

static bool stream_push_str_lit(
    MbTokStream *s,
    const char *raw,
    size_t raw_len,
    bool is_byte,
    MbSpan span,
    uint32_t hygiene_scope
) {
    MbBuf esc;
    MbTok t;
    bool ok;

    buf_init(&esc);
    if (!format_escaped_rust_str(raw, raw_len, is_byte, &esc)) {
        buf_free(&esc);
        return false;
    }
    memset(&t, 0, sizeof(t));
    t.kind = is_byte ? MB_TOK_BYTE_STRING : MB_TOK_STRING;
    t.span = span;
    t.text = esc.data != NULL ? esc.data : "\"\"";
    t.text_len = esc.len;
    t.str_val = raw != NULL ? raw : "";
    t.str_val_len = raw_len;
    t.hygiene_scope = hygiene_scope;
    t.flags = MB_TOK_FLAG_SYNTHETIC | (is_byte ? MB_TOK_FLAG_BYTE : MB_TOK_FLAG_NONE);
    t.match_idx = SIZE_MAX;
    ok = stream_push_owned(s, t);
    buf_free(&esc);
    return ok;
}

/* A writable destination links the stream. External slices must already
 * have reciprocal links for exactly the pairs found by the same walk. */
static bool walk_delims(const MbTok *toks, size_t len, MbTok *dest, MbMeError *err) {
    size_t *stack = NULL;
    size_t sp = 0u;
    size_t cap = 0u;
    size_t i;

    if (len != 0u && toks == NULL) {
        err_set(err, MB_ME_ERR_LEX, (MbSpan){0}, "missing token storage");
        return false;
    }
    for (i = 0u; i < len; i += 1u) {
        MbTokKind k = toks[i].kind;
        if (dest != NULL) {
            dest[i].match_idx = SIZE_MAX;
        } else if (toks[i].text == NULL ||
                   (toks[i].str_val == NULL && toks[i].str_val_len != 0u)) {
            free(stack);
            err_set(err, MB_ME_ERR_LEX, toks[i].span, "missing token bytes");
            return false;
        }
        if (is_open_delim_kind(k)) {
            if (sp == cap) {
                size_t *nstack = grow_array(stack, &cap, 32u, sizeof(size_t));
                if (nstack == NULL) {
                    free(stack);
                    err_set(err, MB_ME_ERR_OOM, toks[i].span, "out of memory linking delimiters");
                    return false;
                }
                stack = nstack;
            }
            stack[sp] = i;
            sp += 1u;
        } else if (is_close_delim_kind(k)) {
            size_t open_idx;
            MbTokKind expected;
            if (sp == 0u) {
                free(stack);
                err_set(err, MB_ME_ERR_UNBALANCED_DELIM, toks[i].span,
                        "unmatched closing delimiter '%.*s'",
                        clamp_fmt_len(toks[i].text_len), toks[i].text != NULL ? toks[i].text : "");
                return false;
            }
            sp -= 1u;
            open_idx = stack[sp];
            expected = matching_close_kind(toks[open_idx].kind);
            if (k != expected) {
                free(stack);
                err_set(err, MB_ME_ERR_UNBALANCED_DELIM, toks[i].span,
                        "mismatched closing delimiter '%.*s' for '%.*s'",
                        clamp_fmt_len(toks[i].text_len), toks[i].text != NULL ? toks[i].text : "",
                        clamp_fmt_len(toks[open_idx].text_len), toks[open_idx].text != NULL ? toks[open_idx].text : "");
                return false;
            }
            if (dest != NULL) {
                dest[open_idx].match_idx = i;
                dest[i].match_idx = open_idx;
            } else if (toks[open_idx].match_idx != i || toks[i].match_idx != open_idx) {
                free(stack);
                err_set(err, MB_ME_ERR_UNBALANCED_DELIM, toks[i].span, "invalid delimiter link");
                return false;
            }
        }
    }

    if (sp > 0u) {
        size_t unclosed = stack[sp - 1u];
        MbSpan span = toks[unclosed].span;
        const char *txt = toks[unclosed].text;
        size_t tlen = toks[unclosed].text_len;
        free(stack);
        err_set(err, MB_ME_ERR_UNBALANCED_DELIM, span,
                "unclosed delimiter '%.*s'", clamp_fmt_len(tlen), txt != NULL ? txt : "");
        return false;
    }

    free(stack);
    return true;
}

static bool validate_tok_slice(const MbTok *toks, size_t len, MbMeError *err) {
    return walk_delims(toks, len, NULL, err);
}

bool mb_tok_stream_link_delims(MbTokStream *s, MbMeError *err) {
    err_clear(err);
    if (s == NULL) {
        err_set(err, MB_ME_ERR_LEX, (MbSpan){0}, "missing token storage");
        return false;
    }
    return walk_delims(s->items, s->len, s->items, err);
}

bool mb_tok_stream_from_token_list(const MbTokenList *in, MbTokStream *out, MbMeError *err) {
    size_t i;
    err_clear(err);
    if (out == NULL) {
        err_set(err, MB_ME_ERR_BUILTIN_ARGS, (MbSpan){0}, "missing output stream");
        return false;
    }
    mb_tok_stream_init(out);
    if (in == NULL) {
        return true;
    }
    if (in->len != 0u && in->items == NULL) {
        err_set(err, MB_ME_ERR_LEX, (MbSpan){0}, "missing token list storage");
        return false;
    }
    for (i = 0u; i < in->len; i += 1u) {
        const MbToken *src = &in->items[i];
        MbTok t;
        unsigned char byte;
        if (src->kind == MB_TOK_EOF) {
            continue;
        }
        memset(&t, 0, sizeof(t));
        t.kind = src->kind;
        t.span = src->span;
        t.text = src->text.ptr;
        t.text_len = src->text.len;
        if (src->kind == MB_TOK_INT && t.text != NULL && t.text_len >= 3u &&
            t.text[0] == 'b' && t.text[1] == '\'' && t.text[t.text_len - 1u] == '\'') {
            t.kind = MB_TOK_CHAR;
            t.flags = MB_TOK_FLAG_BYTE;
            byte = (unsigned char)src->int_val;
            t.str_val = (const char *)&byte; /* copied by stream_push_owned */
            t.str_val_len = 1u;
        } else if (src->kind == MB_TOK_FLOAT) {
            t.kind = MB_TOK_INT;
            t.flags = MB_TOK_FLAG_FLOAT;
        } else if (src->kind == MB_TOK_STRING || src->kind == MB_TOK_BYTE_STRING ||
                   src->kind == MB_TOK_CHAR) {
            if (src->kind == MB_TOK_BYTE_STRING) {
                t.flags = MB_TOK_FLAG_BYTE;
            }
            t.str_val = src->str_val.ptr;
            t.str_val_len = src->str_val.len;
        }
        t.hygiene_scope = 0u;
        t.match_idx = SIZE_MAX;
        if (!stream_push_owned(out, t)) {
            mb_tok_stream_free(out);
            err_set(err, MB_ME_ERR_OOM, src->span, "out of memory converting token list");
            return false;
        }
    }
    if (!mb_tok_stream_link_delims(out, err)) {
        mb_tok_stream_free(out);
        return false;
    }
    return true;
}

/* =========================================================================
 * Token-Tree conversion (MbTokStream <-> MbTokenTree)
 * ========================================================================= */

void mb_tt_init(MbTokenTree *tt) {
    memset(tt, 0, sizeof(*tt));
    tt->kind = MB_TT_GROUP;
    tt->delim = MB_DELIM_NONE;
    tt->tok.match_idx = SIZE_MAX;
    tt->close_tok.match_idx = SIZE_MAX;
}

void mb_tt_free(MbTokenTree *tt) {
    size_t i;
    if (tt == NULL) {
        return;
    }
    if (tt->kind == MB_TT_GROUP) {
        for (i = 0u; i < tt->child_count; i += 1u) {
            mb_tt_free(&tt->children[i]);
        }
        free(tt->children);
        tt->children = NULL;
        tt->child_count = 0u;
        tt->child_cap = 0u;
    }
    pool_free(&tt->pool);
}

static bool tt_push_child(MbTokenTree *parent, MbTokenTree child) {
    if (parent->child_count == parent->child_cap) {
        size_t ncap = parent->child_cap == 0u ? 16u : parent->child_cap * 2u;
        MbTokenTree *nchildren;
        if (ncap < parent->child_cap || ncap > SIZE_MAX / sizeof(MbTokenTree)) {
            return false;
        }
        nchildren = (MbTokenTree *)realloc(parent->children, ncap * sizeof(MbTokenTree));
        if (nchildren == NULL) {
            return false;
        }
        parent->children = nchildren;
        parent->child_cap = ncap;
    }
    parent->children[parent->child_count] = child;
    parent->child_count += 1u;
    return true;
}

static MbTok tt_clone_tok(MbMePool *pool, const MbTok *src, bool *oom) {
    MbTok dst = *src;
    dst.match_idx = SIZE_MAX;
    if (src->text != NULL) {
        dst.text = pool_dup_n(pool, src->text, src->text_len);
        if (dst.text == NULL) {
            *oom = true;
        }
    }
    if (src->str_val != NULL) {
        dst.str_val = pool_dup_n(pool, src->str_val, src->str_val_len);
        if (dst.str_val == NULL) {
            *oom = true;
        }
    }
    return dst;
}

static bool tt_build_range(
    MbMePool *pool,
    const MbTok *toks,
    size_t start,
    size_t end,
    MbTokenTree *parent,
    uint32_t depth,
    MbMeError *err
) {
    size_t i = start;
    if (depth > MB_ME_MAX_TREE_DEPTH) {
        MbSpan sp;
        memset(&sp, 0, sizeof(sp));
        if (start < end) {
            sp = toks[start].span;
        }
        err_set(err, MB_ME_ERR_UNBALANCED_DELIM, sp, "delimiter nesting depth exceeded");
        return false;
    }
    while (i < end) {
        if (is_open_delim_kind(toks[i].kind)) {
            size_t close_idx = toks[i].match_idx;
            MbTokenTree grp;
            bool oom = false;
            if (close_idx == SIZE_MAX || close_idx >= end || close_idx <= i) {
                err_set(err, MB_ME_ERR_UNBALANCED_DELIM, toks[i].span,
                        "unlinked or out-of-range delimiter in token stream");
                return false;
            }
            mb_tt_init(&grp);
            grp.kind = MB_TT_GROUP;
            grp.delim = open_delim_to_enum(toks[i].kind);
            grp.tok = tt_clone_tok(pool, &toks[i], &oom);
            grp.close_tok = tt_clone_tok(pool, &toks[close_idx], &oom);
            if (oom) {
                err_set(err, MB_ME_ERR_OOM, toks[i].span, "out of memory building token tree");
                return false;
            }
            if (!tt_build_range(pool, toks, i + 1u, close_idx, &grp, depth + 1u, err)) {
                mb_tt_free(&grp);
                return false;
            }
            if (!tt_push_child(parent, grp)) {
                mb_tt_free(&grp);
                err_set(err, MB_ME_ERR_OOM, toks[i].span, "out of memory building token tree");
                return false;
            }
            i = close_idx + 1u;
        } else if (is_close_delim_kind(toks[i].kind)) {
            err_set(err, MB_ME_ERR_UNBALANCED_DELIM, toks[i].span,
                    "unexpected closing delimiter in token tree");
            return false;
        } else {
            MbTokenTree leaf;
            bool oom = false;
            memset(&leaf, 0, sizeof(leaf));
            leaf.kind = MB_TT_TOKEN;
            leaf.tok = tt_clone_tok(pool, &toks[i], &oom);
            if (oom || !tt_push_child(parent, leaf)) {
                err_set(err, MB_ME_ERR_OOM, toks[i].span, "out of memory building token tree");
                return false;
            }
            i += 1u;
        }
    }
    return true;
}

bool mb_tt_from_stream(const MbTokStream *in, MbTokenTree *out_root, MbMeError *err) {
    err_clear(err);
    if (out_root == NULL) {
        err_set(err, MB_ME_ERR_BUILTIN_ARGS, (MbSpan){0}, "missing output tree");
        return false;
    }
    mb_tt_init(out_root);
    if (in == NULL || in->len == 0u) {
        return true;
    }
    if (!validate_tok_slice(in->items, in->len, err) ||
        !tt_build_range(&out_root->pool, in->items, 0u, in->len, out_root, 0u, err)) {
        mb_tt_free(out_root);
        return false;
    }
    return true;
}

static bool tt_flatten_node(const MbTokenTree *node, MbTokStream *out, uint32_t depth, MbMeError *err) {
    size_t i;
    if (depth > MB_ME_MAX_TREE_DEPTH) {
        err_set(err, MB_ME_ERR_UNBALANCED_DELIM, node->tok.span, "token tree nesting depth exceeded");
        return false;
    }
    if (node->kind == MB_TT_TOKEN) {
        if (!stream_push_owned(out, node->tok)) {
            err_set(err, MB_ME_ERR_OOM, node->tok.span, "out of memory flattening token tree");
            return false;
        }
        return true;
    }
    if (node->delim != MB_DELIM_NONE) {
        MbTok open_tok = node->tok;
        if (open_tok.kind == MB_TOK_EOF) {
            open_tok.kind = delim_open_tok_kind(node->delim);
            open_tok.text = delim_open_str(node->delim);
            open_tok.text_len = 1u;
        }
        if (!stream_push_owned(out, open_tok)) {
            err_set(err, MB_ME_ERR_OOM, open_tok.span, "out of memory flattening token tree");
            return false;
        }
    }
    if (node->child_count != 0u && node->children == NULL) {
        err_set(err, MB_ME_ERR_LEX, node->tok.span, "missing token tree children");
        return false;
    }
    for (i = 0u; i < node->child_count; i += 1u) {
        if (!tt_flatten_node(&node->children[i], out, depth + 1u, err)) {
            return false;
        }
    }
    if (node->delim != MB_DELIM_NONE) {
        MbTok close_tok = node->close_tok;
        if (close_tok.kind == MB_TOK_EOF) {
            close_tok.kind = delim_close_tok_kind(node->delim);
            close_tok.text = delim_close_str(node->delim);
            close_tok.text_len = 1u;
        }
        if (!stream_push_owned(out, close_tok)) {
            err_set(err, MB_ME_ERR_OOM, close_tok.span, "out of memory flattening token tree");
            return false;
        }
    }
    return true;
}

bool mb_tt_to_stream(const MbTokenTree *root, MbTokStream *out, MbMeError *err) {
    err_clear(err);
    if (out == NULL) {
        err_set(err, MB_ME_ERR_BUILTIN_ARGS, (MbSpan){0}, "missing output stream");
        return false;
    }
    mb_tok_stream_init(out);
    if (root == NULL) {
        return true;
    }
    if (!tt_flatten_node(root, out, 0u, err)) {
        mb_tok_stream_free(out);
        return false;
    }
    if (!mb_tok_stream_link_delims(out, err)) {
        mb_tok_stream_free(out);
        return false;
    }
    return true;
}

/* =========================================================================
 * Standalone ISO C99 Rust Lexer (including doc-comment desugaring, raw
 * strings, byte strings/chars, floats, lifetimes, all Rust operators)
 * ========================================================================= */

typedef struct MbMeLexer {
    const char *src;
    size_t len;
    size_t pos;
    uint32_t line;
    uint32_t col;
    bool position_overflow;
    MbTokStream *out;
    MbMeError *err;
} MbMeLexer;

static bool ch_is_alpha(unsigned char c) {
    return (c >= (unsigned char)'a' && c <= (unsigned char)'z') ||
           (c >= (unsigned char)'A' && c <= (unsigned char)'Z');
}

static bool ch_is_digit(unsigned char c) {
    return c >= (unsigned char)'0' && c <= (unsigned char)'9';
}

static bool ch_is_ident_start(unsigned char c) {
    return ch_is_alpha(c) || c == (unsigned char)'_';
}

static bool ch_is_ident_cont(unsigned char c) {
    return ch_is_alpha(c) || ch_is_digit(c) || c == (unsigned char)'_';
}

static int ch_hex_val(unsigned char c) {
    if (c >= (unsigned char)'0' && c <= (unsigned char)'9') {
        return (int)(c - (unsigned char)'0');
    }
    if (c >= (unsigned char)'a' && c <= (unsigned char)'f') {
        return 10 + (int)(c - (unsigned char)'a');
    }
    if (c >= (unsigned char)'A' && c <= (unsigned char)'F') {
        return 10 + (int)(c - (unsigned char)'A');
    }
    return -1;
}

static unsigned char lx_peek(const MbMeLexer *lx, size_t ahead) {
    if (lx->pos >= lx->len || ahead >= lx->len - lx->pos) {
        return 0u;
    }
    return (unsigned char)lx->src[lx->pos + ahead];
}

static unsigned char lx_advance(MbMeLexer *lx) {
    unsigned char c;
    if (lx->pos >= lx->len) {
        return 0u;
    }
    c = (unsigned char)lx->src[lx->pos];
    lx->pos += 1u;
    if ((c == (unsigned char)'\n' ? lx->line : lx->col) == UINT32_MAX) {
        lx->position_overflow = true;
        lx->len = lx->pos;
    } else if (c == (unsigned char)'\n') {
        lx->line += 1u;
        lx->col = 1u;
    } else {
        lx->col += 1u;
    }
    return c;
}

static MbSpan lx_span(const MbMeLexer *lx, uint32_t line, uint32_t col, size_t start) {
    MbSpan sp;
    sp.line = line;
    sp.col = col;
    sp.offset = start;
    sp.len = lx->pos - start;
    return sp;
}

static bool valid_scalar(uint32_t cp) {
    return cp <= 0x10FFFFu && (cp < 0xD800u || cp > 0xDFFFu);
}

/* The lead byte has already been consumed. */
static bool lx_utf8_tail(MbMeLexer *lx, unsigned char lead) {
    unsigned int count = lead < 0xE0u ? 1u : lead < 0xF0u ? 2u : 3u;
    uint32_t minimum = count == 1u ? 0x80u : count == 2u ? 0x800u : 0x10000u;
    uint32_t cp = lead & (0x3Fu >> count);
    if (lead < 0xC2u || lead > 0xF4u) {
        return false;
    }
    while (count > 0u) {
        if ((lx_peek(lx, 0u) & 0xC0u) != 0x80u) {
            return false;
        }
        cp = (cp << 6u) | (lx_advance(lx) & 0x3Fu);
        count -= 1u;
    }
    return cp >= minimum && valid_scalar(cp);
}

static void push_utf8(MbBuf *b, uint32_t cp) {
    if (cp <= 0x7Fu) {
        buf_push_char(b, (char)(uint8_t)cp);
    } else if (cp <= 0x7FFu) {
        buf_push_char(b, (char)(uint8_t)(0xC0u | (cp >> 6u)));
        buf_push_char(b, (char)(uint8_t)(0x80u | (cp & 0x3Fu)));
    } else if (cp <= 0xFFFFu) {
        buf_push_char(b, (char)(uint8_t)(0xE0u | (cp >> 12u)));
        buf_push_char(b, (char)(uint8_t)(0x80u | ((cp >> 6u) & 0x3Fu)));
        buf_push_char(b, (char)(uint8_t)(0x80u | (cp & 0x3Fu)));
    } else if (cp <= 0x10FFFFu) {
        buf_push_char(b, (char)(uint8_t)(0xF0u | (cp >> 18u)));
        buf_push_char(b, (char)(uint8_t)(0x80u | ((cp >> 12u) & 0x3Fu)));
        buf_push_char(b, (char)(uint8_t)(0x80u | ((cp >> 6u) & 0x3Fu)));
        buf_push_char(b, (char)(uint8_t)(0x80u | (cp & 0x3Fu)));
    }
}

static MbTokKind classify_keyword(const char *s, size_t len) {
    if (str_eq_cstr(s, len, "fn"))       { return MB_TOK_KW_FN; }
    if (str_eq_cstr(s, len, "struct"))   { return MB_TOK_KW_STRUCT; }
    if (str_eq_cstr(s, len, "enum"))     { return MB_TOK_KW_ENUM; }
    if (str_eq_cstr(s, len, "impl"))     { return MB_TOK_KW_IMPL; }
    if (str_eq_cstr(s, len, "trait"))    { return MB_TOK_KW_TRAIT; }
    if (str_eq_cstr(s, len, "mod"))      { return MB_TOK_KW_MOD; }
    if (str_eq_cstr(s, len, "use"))      { return MB_TOK_KW_USE; }
    if (str_eq_cstr(s, len, "type"))     { return MB_TOK_KW_TYPE; }
    if (str_eq_cstr(s, len, "static"))   { return MB_TOK_KW_STATIC; }
    if (str_eq_cstr(s, len, "let"))      { return MB_TOK_KW_LET; }
    if (str_eq_cstr(s, len, "mut"))      { return MB_TOK_KW_MUT; }
    if (str_eq_cstr(s, len, "const"))    { return MB_TOK_KW_CONST; }
    if (str_eq_cstr(s, len, "pub"))      { return MB_TOK_KW_PUB; }
    if (str_eq_cstr(s, len, "if"))       { return MB_TOK_KW_IF; }
    if (str_eq_cstr(s, len, "else"))     { return MB_TOK_KW_ELSE; }
    if (str_eq_cstr(s, len, "while"))    { return MB_TOK_KW_WHILE; }
    if (str_eq_cstr(s, len, "for"))      { return MB_TOK_KW_FOR; }
    if (str_eq_cstr(s, len, "in"))       { return MB_TOK_KW_IN; }
    if (str_eq_cstr(s, len, "loop"))     { return MB_TOK_KW_LOOP; }
    if (str_eq_cstr(s, len, "break"))    { return MB_TOK_KW_BREAK; }
    if (str_eq_cstr(s, len, "continue")) { return MB_TOK_KW_CONTINUE; }
    if (str_eq_cstr(s, len, "return"))   { return MB_TOK_KW_RETURN; }
    if (str_eq_cstr(s, len, "match"))    { return MB_TOK_KW_MATCH; }
    if (str_eq_cstr(s, len, "using"))    { return MB_TOK_KW_USING; }
    if (str_eq_cstr(s, len, "as"))       { return MB_TOK_KW_AS; }
    if (str_eq_cstr(s, len, "true"))     { return MB_TOK_KW_TRUE; }
    if (str_eq_cstr(s, len, "false"))    { return MB_TOK_KW_FALSE; }
    if (str_eq_cstr(s, len, "self"))     { return MB_TOK_KW_SELF_LOWER; }
    if (str_eq_cstr(s, len, "Self"))     { return MB_TOK_KW_SELF_UPPER; }
    if (str_eq_cstr(s, len, "crate"))    { return MB_TOK_KW_CRATE; }
    if (str_eq_cstr(s, len, "super"))    { return MB_TOK_KW_SUPER; }
    if (str_eq_cstr(s, len, "unsafe"))   { return MB_TOK_KW_UNSAFE; }
    if (str_eq_cstr(s, len, "where"))    { return MB_TOK_KW_WHERE; }
    if (str_eq_cstr(s, len, "move"))     { return MB_TOK_KW_MOVE; }
    if (str_eq_cstr(s, len, "dyn"))      { return MB_TOK_KW_DYN; }
    if (str_eq_cstr(s, len, "ref"))      { return MB_TOK_KW_REF; }
    if (str_eq_cstr(s, len, "extern"))   { return MB_TOK_KW_EXTERN; }
    return MB_TOK_IDENT;
}

static bool lx_emit_doc_attr(MbMeLexer *lx, bool inner, const char *doc, size_t doc_len, MbSpan sp) {
    if (!stream_push_syn_cstr(lx->out, MB_TOK_HASH, "#", sp, 0u)) {
        return false;
    }
    if (inner) {
        if (!stream_push_syn_cstr(lx->out, MB_TOK_BANG, "!", sp, 0u)) {
            return false;
        }
    }
    if (!stream_push_syn_cstr(lx->out, MB_TOK_LBRACKET, "[", sp, 0u) ||
        !stream_push_syn_cstr(lx->out, MB_TOK_IDENT, "doc", sp, 0u) ||
        !stream_push_syn_cstr(lx->out, MB_TOK_EQ, "=", sp, 0u) ||
        !stream_push_str_lit(lx->out, doc, doc_len, false, sp, 0u) ||
        !stream_push_syn_cstr(lx->out, MB_TOK_RBRACKET, "]", sp, 0u)) {
        return false;
    }
    return true;
}

static bool lx_lex_escape(MbMeLexer *lx, bool is_byte, MbBuf *val, MbSpan sp) {
    unsigned char esc;
    if (lx->pos >= lx->len) {
        err_set(lx->err, MB_ME_ERR_LEX, sp, "unterminated escape sequence");
        return false;
    }
    esc = lx_advance(lx);
    switch (esc) {
        case (unsigned char)'n':  buf_push_char(val, '\n'); return !val->oom;
        case (unsigned char)'r':  buf_push_char(val, '\r'); return !val->oom;
        case (unsigned char)'t':  buf_push_char(val, '\t'); return !val->oom;
        case (unsigned char)'\\': buf_push_char(val, '\\'); return !val->oom;
        case (unsigned char)'\'': buf_push_char(val, '\''); return !val->oom;
        case (unsigned char)'"':  buf_push_char(val, '"');  return !val->oom;
        case (unsigned char)'0':  buf_push_char(val, '\0'); return !val->oom;
        case (unsigned char)'\n':
        case (unsigned char)'\r': {
            /* String line continuation */
            if (esc == (unsigned char)'\r' && lx_peek(lx, 0u) == (unsigned char)'\n') {
                (void)lx_advance(lx);
            }
            while (lx->pos < lx->len) {
                unsigned char w = lx_peek(lx, 0u);
                if (w == (unsigned char)' ' || w == (unsigned char)'\t' ||
                    w == (unsigned char)'\r' || w == (unsigned char)'\n') {
                    (void)lx_advance(lx);
                } else {
                    break;
                }
            }
            return true;
        }
        case (unsigned char)'x': {
            int hi, lo;
            uint32_t bv;
            if (lx->len - lx->pos < 2u) {
                err_set(lx->err, MB_ME_ERR_LEX, sp, "incomplete \\xHH escape");
                return false;
            }
            hi = ch_hex_val(lx_advance(lx));
            lo = ch_hex_val(lx_advance(lx));
            if (hi < 0 || lo < 0) {
                err_set(lx->err, MB_ME_ERR_LEX, sp, "invalid hex escape");
                return false;
            }
            bv = (uint32_t)((hi << 4) | lo);
            if (!is_byte && bv > 0x7Fu) {
                err_set(lx->err, MB_ME_ERR_LEX, sp, "out-of-range \\xHH escape in string");
                return false;
            }
            buf_push_char(val, (char)(uint8_t)bv);
            return !val->oom;
        }
        case (unsigned char)'u': {
            uint32_t cp = 0u;
            size_t digits = 0u;
            if (is_byte) {
                err_set(lx->err, MB_ME_ERR_LEX, sp, "unicode escape not allowed in byte literal");
                return false;
            }
            if (lx_peek(lx, 0u) != (unsigned char)'{') {
                err_set(lx->err, MB_ME_ERR_LEX, sp, "expected '{' in \\u{...} escape");
                return false;
            }
            (void)lx_advance(lx);
            while (lx->pos < lx->len && lx_peek(lx, 0u) != (unsigned char)'}') {
                unsigned char c = lx_advance(lx);
                int d;
                if (c == (unsigned char)'_') {
                    continue;
                }
                d = ch_hex_val(c);
                if (d < 0 || digits >= 6u) {
                    err_set(lx->err, MB_ME_ERR_LEX, sp, "invalid \\u{...} unicode escape");
                    return false;
                }
                cp = (cp << 4u) | (uint32_t)d;
                digits += 1u;
            }
            if (lx_peek(lx, 0u) != (unsigned char)'}' || digits == 0u || !valid_scalar(cp)) {
                err_set(lx->err, MB_ME_ERR_LEX, sp, "invalid or unterminated \\u{...} escape");
                return false;
            }
            (void)lx_advance(lx);
            push_utf8(val, cp);
            return !val->oom;
        }
        default:
            err_set(lx->err, MB_ME_ERR_LEX, sp, "unknown escape sequence '\\%c'", (char)esc);
            return false;
    }
}

static bool lx_lex_string(MbMeLexer *lx, bool is_byte, uint32_t line, uint32_t col, size_t start) {
    MbBuf val;
    MbTok tok;
    MbSpan sp;
    bool ok;

    buf_init(&val);
    (void)lx_advance(lx); /* opening '"' */
    while (lx->pos < lx->len) {
        unsigned char c = lx_advance(lx);
        if (c == (unsigned char)'"') {
            sp = lx_span(lx, line, col, start);
            memset(&tok, 0, sizeof(tok));
            tok.kind = is_byte ? MB_TOK_BYTE_STRING : MB_TOK_STRING;
            tok.span = sp;
            tok.text = lx->src + start;
            tok.text_len = lx->pos - start;
            tok.str_val = val.data != NULL ? val.data : "";
            tok.str_val_len = val.len;
            tok.flags = is_byte ? MB_TOK_FLAG_BYTE : MB_TOK_FLAG_NONE;
            tok.match_idx = SIZE_MAX;
            ok = stream_push_owned(lx->out, tok);
            buf_free(&val);
            if (!ok) {
                err_set(lx->err, MB_ME_ERR_OOM, sp, "out of memory lexing string");
                return false;
            }
            return true;
        }
        if (c == (unsigned char)'\\') {
            sp = lx_span(lx, line, col, start);
            if (!lx_lex_escape(lx, is_byte, &val, sp)) {
                if (val.oom) {
                    err_set(lx->err, MB_ME_ERR_OOM, lx_span(lx, line, col, start), "out of memory");
                }
                buf_free(&val);
                return false;
            }
        } else {
            size_t first = lx->pos - 1u;
            if (c >= 0x80u && (is_byte || !lx_utf8_tail(lx, c))) {
                buf_free(&val);
                err_set(lx->err, MB_ME_ERR_LEX, lx_span(lx, line, col, start),
                        is_byte ? "non-ASCII byte string" : "invalid UTF-8 in string");
                return false;
            }
            buf_push_mem(&val, lx->src + first, lx->pos - first);
            if (val.oom) {
                buf_free(&val);
                err_set(lx->err, MB_ME_ERR_OOM, lx_span(lx, line, col, start), "out of memory");
                return false;
            }
        }
    }
    buf_free(&val);
    err_set(lx->err, MB_ME_ERR_LEX, lx_span(lx, line, col, start), "unterminated string literal");
    return false;
}

static bool lx_lex_raw_string(MbMeLexer *lx, bool is_byte, uint32_t line, uint32_t col, size_t start) {
    size_t hashes = 0u;
    size_t body_start;
    size_t body_end;
    MbTok tok;
    MbSpan sp;

    while (lx_peek(lx, 0u) == (unsigned char)'#') {
        (void)lx_advance(lx);
        hashes += 1u;
    }
    if (lx_peek(lx, 0u) != (unsigned char)'"') {
        err_set(lx->err, MB_ME_ERR_LEX, lx_span(lx, line, col, start),
                "expected '\"' in raw string literal");
        return false;
    }
    (void)lx_advance(lx);
    body_start = lx->pos;
    while (lx->pos < lx->len) {
        unsigned char c = lx_advance(lx);
        if (c >= 0x80u && (is_byte || !lx_utf8_tail(lx, c))) {
            err_set(lx->err, MB_ME_ERR_LEX, lx_span(lx, line, col, start),
                    is_byte ? "non-ASCII raw byte string" : "invalid UTF-8 in raw string");
            return false;
        }
        if (c == (unsigned char)'"') {
            size_t h = 0u;
            bool match = true;
            for (h = 0u; h < hashes; h += 1u) {
                if (lx_peek(lx, h) != (unsigned char)'#') {
                    match = false;
                    break;
                }
            }
            if (match) {
                body_end = lx->pos - 1u;
                for (h = 0u; h < hashes; h += 1u) {
                    (void)lx_advance(lx);
                }
                sp = lx_span(lx, line, col, start);
                memset(&tok, 0, sizeof(tok));
                tok.kind = is_byte ? MB_TOK_BYTE_STRING : MB_TOK_STRING;
                tok.span = sp;
                tok.text = lx->src + start;
                tok.text_len = lx->pos - start;
                tok.str_val = lx->src + body_start;
                tok.str_val_len = body_end - body_start;
                tok.flags = MB_TOK_FLAG_RAW | (is_byte ? MB_TOK_FLAG_BYTE : MB_TOK_FLAG_NONE);
                tok.match_idx = SIZE_MAX;
                if (!stream_push_owned(lx->out, tok)) {
                    err_set(lx->err, MB_ME_ERR_OOM, sp, "out of memory lexing raw string");
                    return false;
                }
                return true;
            }
        }
    }
    err_set(lx->err, MB_ME_ERR_LEX, lx_span(lx, line, col, start), "unterminated raw string literal");
    return false;
}

static bool lx_lex_char_or_lifetime(MbMeLexer *lx, bool is_byte, uint32_t line, uint32_t col, size_t start) {
    MbTok tok;
    MbSpan sp;

    (void)lx_advance(lx); /* '\'' */
    if (!is_byte && lx->pos < lx->len) {
        unsigned char c0 = lx_peek(lx, 0u);
        /* Check for lifetime: 'ident (not followed by closing '\'') */
        if (ch_is_ident_start(c0)) {
            size_t look = 1u;
            while (lx->pos + look < lx->len && ch_is_ident_cont(lx_peek(lx, look))) {
                look += 1u;
            }
            if (lx_peek(lx, look) != (unsigned char)'\'') {
                size_t k;
                for (k = 0u; k < look; k += 1u) {
                    (void)lx_advance(lx);
                }
                sp = lx_span(lx, line, col, start);
                memset(&tok, 0, sizeof(tok));
                tok.kind = MB_TOK_LIFETIME;
                tok.span = sp;
                tok.text = lx->src + start;
                tok.text_len = lx->pos - start;
                tok.match_idx = SIZE_MAX;
                if (!stream_push_owned(lx->out, tok)) {
                    err_set(lx->err, MB_ME_ERR_OOM, sp, "out of memory lexing lifetime");
                    return false;
                }
                return true;
            }
        }
    }

    /* Char or byte char literal */
    {
        MbBuf val;
        bool ok;
        buf_init(&val);
        if (lx->pos >= lx->len) {
            buf_free(&val);
            err_set(lx->err, MB_ME_ERR_LEX, lx_span(lx, line, col, start),
                    "unterminated character literal");
            return false;
        }
        if (lx_peek(lx, 0u) == (unsigned char)'\\') {
            (void)lx_advance(lx);
            if (lx_peek(lx, 0u) == '\n' || lx_peek(lx, 0u) == '\r') {
                buf_free(&val);
                err_set(lx->err, MB_ME_ERR_LEX, lx_span(lx, line, col, start),
                        "line continuation in character literal");
                return false;
            }
            if (!lx_lex_escape(lx, is_byte, &val, lx_span(lx, line, col, start))) {
                if (val.oom) {
                    err_set(lx->err, MB_ME_ERR_OOM, lx_span(lx, line, col, start), "out of memory");
                }
                buf_free(&val);
                return false;
            }
        } else {
            size_t first = lx->pos;
            unsigned char lead = lx_advance(lx);
            if (lead == '\'' || lead == '\n' || lead == '\r' ||
                (lead >= 0x80u && (is_byte || !lx_utf8_tail(lx, lead)))) {
                buf_free(&val);
                err_set(lx->err, MB_ME_ERR_LEX, lx_span(lx, line, col, start),
                        is_byte ? "invalid byte character" : "invalid character literal");
                return false;
            }
            buf_push_mem(&val, lx->src + first, lx->pos - first);
        }
        if (lx_peek(lx, 0u) != (unsigned char)'\'') {
            buf_free(&val);
            err_set(lx->err, MB_ME_ERR_LEX, lx_span(lx, line, col, start),
                    "unterminated character literal");
            return false;
        }
        (void)lx_advance(lx);
        sp = lx_span(lx, line, col, start);
        memset(&tok, 0, sizeof(tok));
        tok.kind = MB_TOK_CHAR;
        tok.span = sp;
        tok.text = lx->src + start;
        tok.text_len = lx->pos - start;
        tok.str_val = val.data != NULL ? val.data : "";
        tok.str_val_len = val.len;
        tok.flags = is_byte ? MB_TOK_FLAG_BYTE : MB_TOK_FLAG_NONE;
        tok.match_idx = SIZE_MAX;
        ok = !val.oom && stream_push_owned(lx->out, tok);
        buf_free(&val);
        if (!ok) {
            err_set(lx->err, MB_ME_ERR_OOM, sp, "out of memory lexing char literal");
            return false;
        }
        return true;
    }
}

static bool lx_lex_number(MbMeLexer *lx, uint32_t line, uint32_t col, size_t start) {
    bool is_float = false;
    bool is_hex = false;
    MbTok tok;
    MbSpan sp;

    if (lx_peek(lx, 0u) == (unsigned char)'0') {
        unsigned char p1 = lx_peek(lx, 1u);
        if (p1 == (unsigned char)'x' || p1 == (unsigned char)'X') {
            is_hex = true;
            (void)lx_advance(lx);
            (void)lx_advance(lx);
        } else if (p1 == (unsigned char)'b' || p1 == (unsigned char)'B' ||
                   p1 == (unsigned char)'o' || p1 == (unsigned char)'O') {
            (void)lx_advance(lx);
            (void)lx_advance(lx);
        }
    }

    while (lx->pos < lx->len) {
        unsigned char c = lx_peek(lx, 0u);
        if (c == (unsigned char)'_' || ch_is_digit(c) || (is_hex && ch_hex_val(c) >= 0)) {
            (void)lx_advance(lx);
        } else {
            break;
        }
    }

    /* Decimal float fraction: only when '.' is NOT followed by '.' or ident start */
    if (!is_hex && lx_peek(lx, 0u) == (unsigned char)'.') {
        unsigned char after = lx_peek(lx, 1u);
        if (after != (unsigned char)'.' && !ch_is_ident_start(after)) {
            is_float = true;
            (void)lx_advance(lx);
            while (lx->pos < lx->len && (ch_is_digit(lx_peek(lx, 0u)) || lx_peek(lx, 0u) == (unsigned char)'_')) {
                (void)lx_advance(lx);
            }
        }
    }

    /* Exponent for decimal floats */
    if (!is_hex && (lx_peek(lx, 0u) == (unsigned char)'e' || lx_peek(lx, 0u) == (unsigned char)'E')) {
        is_float = true;
        (void)lx_advance(lx);
        if (lx_peek(lx, 0u) == (unsigned char)'+' || lx_peek(lx, 0u) == (unsigned char)'-') {
            (void)lx_advance(lx);
        }
        while (lx->pos < lx->len && (ch_is_digit(lx_peek(lx, 0u)) || lx_peek(lx, 0u) == (unsigned char)'_')) {
            (void)lx_advance(lx);
        }
    }

    /* Optional type suffix (u32, usize, i64, f64, etc.) */
    if (lx->pos < lx->len && ch_is_ident_start(lx_peek(lx, 0u))) {
        size_t suf_start = lx->pos;
        while (lx->pos < lx->len && ch_is_ident_cont(lx_peek(lx, 0u))) {
            (void)lx_advance(lx);
        }
        if (str_eq_cstr(lx->src + suf_start, lx->pos - suf_start, "f32") ||
            str_eq_cstr(lx->src + suf_start, lx->pos - suf_start, "f64")) {
            is_float = true;
        }
    }

    sp = lx_span(lx, line, col, start);
    memset(&tok, 0, sizeof(tok));
    tok.kind = MB_TOK_INT;
    tok.span = sp;
    tok.text = lx->src + start;
    tok.text_len = lx->pos - start;
    tok.flags = is_float ? MB_TOK_FLAG_FLOAT : MB_TOK_FLAG_NONE;
    tok.match_idx = SIZE_MAX;
    if (!stream_push_owned(lx->out, tok)) {
        err_set(lx->err, MB_ME_ERR_OOM, sp, "out of memory lexing number");
        return false;
    }
    return true;
}

bool mb_tok_stream_lex(const char *src, size_t src_len, MbTokStream *out, MbMeError *err) {
    MbMeLexer lx;
    err_clear(err);
    if (out == NULL) {
        err_set(err, MB_ME_ERR_BUILTIN_ARGS, (MbSpan){0}, "missing output stream");
        return false;
    }
    mb_tok_stream_init(out);

    if (src == NULL && src_len != 0u) {
        err_set(err, MB_ME_ERR_LEX, (MbSpan){0}, "missing source bytes");
        return false;
    }
    lx.src = src;
    lx.len = src_len;
    lx.pos = 0u;
    lx.line = 1u;
    lx.col = 1u;
    lx.position_overflow = false;
    lx.out = out;
    lx.err = err;

    while (lx.pos < lx.len) {
        unsigned char c = lx_peek(&lx, 0u);
        unsigned char c1 = lx_peek(&lx, 1u);
        unsigned char c2 = lx_peek(&lx, 2u);
        uint32_t line = lx.line;
        uint32_t col = lx.col;
        size_t start = lx.pos;

        /* Whitespace */
        if (c == (unsigned char)' ' || c == (unsigned char)'\t' ||
            c == (unsigned char)'\r' || c == (unsigned char)'\n') {
            (void)lx_advance(&lx);
            continue;
        }

        /* Line comments & doc comments */
        if (c == (unsigned char)'/' && c1 == (unsigned char)'/') {
            bool is_outer_doc = (c2 == (unsigned char)'/' && lx_peek(&lx, 3u) != (unsigned char)'/');
            bool is_inner_doc = (c2 == (unsigned char)'!');
            size_t doc_start;
            size_t doc_end;
            (void)lx_advance(&lx);
            (void)lx_advance(&lx);
            if (is_outer_doc || is_inner_doc) {
                (void)lx_advance(&lx);
                doc_start = lx.pos;
                while (lx.pos < lx.len && lx_peek(&lx, 0u) != (unsigned char)'\n') {
                    (void)lx_advance(&lx);
                }
                doc_end = lx.pos;
                if (doc_end > doc_start && lx.src[doc_end - 1u] == '\r') {
                    doc_end -= 1u;
                }
                if (!lx_emit_doc_attr(&lx, is_inner_doc, lx.src + doc_start, doc_end - doc_start,
                                      lx_span(&lx, line, col, start))) {
                    err_set(err, MB_ME_ERR_OOM, lx_span(&lx, line, col, start), "out of memory");
                    mb_tok_stream_free(out);
                    return false;
                }
            } else {
                while (lx.pos < lx.len && lx_peek(&lx, 0u) != (unsigned char)'\n') {
                    (void)lx_advance(&lx);
                }
            }
            continue;
        }

        /* Block comments (nested) & block doc comments */
        if (c == (unsigned char)'/' && c1 == (unsigned char)'*') {
            bool is_outer_doc = (c2 == (unsigned char)'*' &&
                                 lx_peek(&lx, 3u) != (unsigned char)'*' &&
                                 lx_peek(&lx, 3u) != (unsigned char)'/');
            bool is_inner_doc = (c2 == (unsigned char)'!');
            size_t depth = 1u;
            size_t doc_start = 0u;
            size_t doc_end = 0u;
            (void)lx_advance(&lx);
            (void)lx_advance(&lx);
            if (is_outer_doc || is_inner_doc) {
                (void)lx_advance(&lx);
                doc_start = lx.pos;
            }
            while (lx.pos < lx.len && depth > 0u) {
                unsigned char a = lx_peek(&lx, 0u);
                unsigned char b = lx_peek(&lx, 1u);
                if (a == (unsigned char)'/' && b == (unsigned char)'*') {
                    (void)lx_advance(&lx);
                    (void)lx_advance(&lx);
                    depth += 1u;
                } else if (a == (unsigned char)'*' && b == (unsigned char)'/') {
                    if (depth == 1u) {
                        doc_end = lx.pos;
                    }
                    (void)lx_advance(&lx);
                    (void)lx_advance(&lx);
                    depth -= 1u;
                } else {
                    (void)lx_advance(&lx);
                }
            }
            if (depth != 0u) {
                err_set(err, MB_ME_ERR_LEX, lx_span(&lx, line, col, start),
                        "unterminated block comment");
                mb_tok_stream_free(out);
                return false;
            }
            if (is_outer_doc || is_inner_doc) {
                if (!lx_emit_doc_attr(&lx, is_inner_doc, lx.src + doc_start, doc_end - doc_start,
                                      lx_span(&lx, line, col, start))) {
                    err_set(err, MB_ME_ERR_OOM, lx_span(&lx, line, col, start), "out of memory");
                    mb_tok_stream_free(out);
                    return false;
                }
            }
            continue;
        }

        /* Raw byte string br"..." / br#"..."# */
        if (c == (unsigned char)'b' && c1 == (unsigned char)'r' &&
            (c2 == (unsigned char)'"' || c2 == (unsigned char)'#')) {
            (void)lx_advance(&lx);
            (void)lx_advance(&lx);
            if (!lx_lex_raw_string(&lx, true, line, col, start)) {
                mb_tok_stream_free(out);
                return false;
            }
            continue;
        }

        /* Byte string b"..." and byte char b'...' */
        if (c == (unsigned char)'b' && c1 == (unsigned char)'"') {
            (void)lx_advance(&lx);
            if (!lx_lex_string(&lx, true, line, col, start)) {
                mb_tok_stream_free(out);
                return false;
            }
            continue;
        }
        if (c == (unsigned char)'b' && c1 == (unsigned char)'\'') {
            (void)lx_advance(&lx);
            if (!lx_lex_char_or_lifetime(&lx, true, line, col, start)) {
                mb_tok_stream_free(out);
                return false;
            }
            continue;
        }

        /* Raw string r"..." / r#"..."# or raw ident r#ident */
        if (c == (unsigned char)'r') {
            if (c1 == (unsigned char)'"') {
                (void)lx_advance(&lx);
                if (!lx_lex_raw_string(&lx, false, line, col, start)) {
                    mb_tok_stream_free(out);
                    return false;
                }
                continue;
            }
            if (c1 == (unsigned char)'#') {
                if (ch_is_ident_start(c2)) {
                    MbTok tok;
                    MbSpan sp;
                    (void)lx_advance(&lx);
                    (void)lx_advance(&lx);
                    while (lx.pos < lx.len && ch_is_ident_cont(lx_peek(&lx, 0u))) {
                        (void)lx_advance(&lx);
                    }
                    sp = lx_span(&lx, line, col, start);
                    memset(&tok, 0, sizeof(tok));
                    tok.kind = MB_TOK_IDENT;
                    tok.span = sp;
                    tok.text = lx.src + start;
                    tok.text_len = lx.pos - start;
                    tok.flags = MB_TOK_FLAG_RAW;
                    tok.match_idx = SIZE_MAX;
                    if (!stream_push_owned(out, tok)) {
                        err_set(err, MB_ME_ERR_OOM, sp, "out of memory");
                        mb_tok_stream_free(out);
                        return false;
                    }
                    continue;
                }
                if (c2 == (unsigned char)'"' || c2 == (unsigned char)'#') {
                    (void)lx_advance(&lx);
                    if (!lx_lex_raw_string(&lx, false, line, col, start)) {
                        mb_tok_stream_free(out);
                        return false;
                    }
                    continue;
                }
            }
        }

        /* String literal */
        if (c == (unsigned char)'"') {
            if (!lx_lex_string(&lx, false, line, col, start)) {
                mb_tok_stream_free(out);
                return false;
            }
            continue;
        }

        /* Char literal or lifetime */
        if (c == (unsigned char)'\'') {
            if (!lx_lex_char_or_lifetime(&lx, false, line, col, start)) {
                mb_tok_stream_free(out);
                return false;
            }
            continue;
        }

        /* Numeric literal */
        if (ch_is_digit(c)) {
            if (!lx_lex_number(&lx, line, col, start)) {
                mb_tok_stream_free(out);
                return false;
            }
            continue;
        }

        /* Identifier or keyword */
        if (ch_is_ident_start(c)) {
            MbTok tok;
            MbSpan sp;
            while (lx.pos < lx.len && ch_is_ident_cont(lx_peek(&lx, 0u))) {
                (void)lx_advance(&lx);
            }
            sp = lx_span(&lx, line, col, start);
            memset(&tok, 0, sizeof(tok));
            tok.kind = classify_keyword(lx.src + start, lx.pos - start);
            tok.span = sp;
            tok.text = lx.src + start;
            tok.text_len = lx.pos - start;
            tok.match_idx = SIZE_MAX;
            if (!stream_push_owned(out, tok)) {
                err_set(err, MB_ME_ERR_OOM, sp, "out of memory");
                mb_tok_stream_free(out);
                return false;
            }
            continue;
        }

        /* Punctuation & delimiters */
        {
            MbTokKind pk = MB_TOK_ERROR;
            size_t adv = 1u;

            if (c == (unsigned char)'.' && c1 == (unsigned char)'.' && c2 == (unsigned char)'=') {
                pk = MB_TOK_DOTDOTEQ; adv = 3u;
            } else if (c == (unsigned char)'.' && c1 == (unsigned char)'.' && c2 == (unsigned char)'.') {
                pk = MB_TOK_DOTDOTDOT; adv = 3u;
            } else if (c == (unsigned char)'<' && c1 == (unsigned char)'<' && c2 == (unsigned char)'=') {
                pk = MB_TOK_SHL_EQ; adv = 3u;
            } else if (c == (unsigned char)'>' && c1 == (unsigned char)'>' && c2 == (unsigned char)'=') {
                pk = MB_TOK_SHR_EQ; adv = 3u;
            } else if (c == (unsigned char)'.' && c1 == (unsigned char)'.') {
                pk = MB_TOK_DOTDOT; adv = 2u;
            } else if (c == (unsigned char)':' && c1 == (unsigned char)':') {
                pk = MB_TOK_COLONCOLON; adv = 2u;
            } else if (c == (unsigned char)'-' && c1 == (unsigned char)'>') {
                pk = MB_TOK_ARROW; adv = 2u;
            } else if (c == (unsigned char)'=' && c1 == (unsigned char)'>') {
                pk = MB_TOK_FATARROW; adv = 2u;
            } else if (c == (unsigned char)'=' && c1 == (unsigned char)'=') {
                pk = MB_TOK_EQEQ; adv = 2u;
            } else if (c == (unsigned char)'!' && c1 == (unsigned char)'=') {
                pk = MB_TOK_NE; adv = 2u;
            } else if (c == (unsigned char)'<' && c1 == (unsigned char)'=') {
                pk = MB_TOK_LE; adv = 2u;
            } else if (c == (unsigned char)'>' && c1 == (unsigned char)'=') {
                pk = MB_TOK_GE; adv = 2u;
            } else if (c == (unsigned char)'&' && c1 == (unsigned char)'&') {
                pk = MB_TOK_ANDAND; adv = 2u;
            } else if (c == (unsigned char)'|' && c1 == (unsigned char)'|') {
                pk = MB_TOK_OROR; adv = 2u;
            } else if (c == (unsigned char)'<' && c1 == (unsigned char)'<') {
                pk = MB_TOK_SHL; adv = 2u;
            } else if (c == (unsigned char)'>' && c1 == (unsigned char)'>') {
                pk = MB_TOK_SHR; adv = 2u;
            } else if (c == (unsigned char)'+' && c1 == (unsigned char)'=') {
                pk = MB_TOK_PLUS_EQ; adv = 2u;
            } else if (c == (unsigned char)'-' && c1 == (unsigned char)'=') {
                pk = MB_TOK_MINUS_EQ; adv = 2u;
            } else if (c == (unsigned char)'*' && c1 == (unsigned char)'=') {
                pk = MB_TOK_STAR_EQ; adv = 2u;
            } else if (c == (unsigned char)'/' && c1 == (unsigned char)'=') {
                pk = MB_TOK_SLASH_EQ; adv = 2u;
            } else if (c == (unsigned char)'%' && c1 == (unsigned char)'=') {
                pk = MB_TOK_PERCENT_EQ; adv = 2u;
            } else if (c == (unsigned char)'&' && c1 == (unsigned char)'=') {
                pk = MB_TOK_AMP_EQ; adv = 2u;
            } else if (c == (unsigned char)'|' && c1 == (unsigned char)'=') {
                pk = MB_TOK_PIPE_EQ; adv = 2u;
            } else if (c == (unsigned char)'^' && c1 == (unsigned char)'=') {
                pk = MB_TOK_CARET_EQ; adv = 2u;
            } else {
                switch (c) {
                    case (unsigned char)'(': pk = MB_TOK_LPAREN;   break;
                    case (unsigned char)')': pk = MB_TOK_RPAREN;   break;
                    case (unsigned char)'{': pk = MB_TOK_LBRACE;   break;
                    case (unsigned char)'}': pk = MB_TOK_RBRACE;   break;
                    case (unsigned char)'[': pk = MB_TOK_LBRACKET; break;
                    case (unsigned char)']': pk = MB_TOK_RBRACKET; break;
                    case (unsigned char)',': pk = MB_TOK_COMMA;    break;
                    case (unsigned char)';': pk = MB_TOK_SEMI;     break;
                    case (unsigned char)'.': pk = MB_TOK_DOT;      break;
                    case (unsigned char)':': pk = MB_TOK_COLON;    break;
                    case (unsigned char)'!': pk = MB_TOK_BANG;     break;
                    case (unsigned char)'?': pk = MB_TOK_QUESTION; break;
                    case (unsigned char)'#': pk = MB_TOK_HASH;     break;
                    case (unsigned char)'$': pk = MB_TOK_DOLLAR;   break;
                    case (unsigned char)'@': pk = MB_TOK_AT;       break;
                    case (unsigned char)'~': pk = MB_TOK_TILDE;    break;
                    case (unsigned char)'+': pk = MB_TOK_PLUS;     break;
                    case (unsigned char)'-': pk = MB_TOK_MINUS;    break;
                    case (unsigned char)'*': pk = MB_TOK_STAR;     break;
                    case (unsigned char)'/': pk = MB_TOK_SLASH;    break;
                    case (unsigned char)'%': pk = MB_TOK_PERCENT;  break;
                    case (unsigned char)'=': pk = MB_TOK_EQ;       break;
                    case (unsigned char)'<': pk = MB_TOK_LT;       break;
                    case (unsigned char)'>': pk = MB_TOK_GT;       break;
                    case (unsigned char)'&': pk = MB_TOK_AMP;      break;
                    case (unsigned char)'|': pk = MB_TOK_PIPE;     break;
                    case (unsigned char)'^': pk = MB_TOK_CARET;    break;
                    default:
                        err_set(err, MB_ME_ERR_LEX, lx_span(&lx, line, col, start),
                                "unexpected character 0x%02x", (unsigned int)c);
                        mb_tok_stream_free(out);
                        return false;
                }
            }

            {
                size_t k;
                MbTok tok;
                MbSpan sp;
                for (k = 0u; k < adv; k += 1u) {
                    (void)lx_advance(&lx);
                }
                sp = lx_span(&lx, line, col, start);
                memset(&tok, 0, sizeof(tok));
                tok.kind = pk;
                tok.span = sp;
                tok.text = lx.src + start;
                tok.text_len = lx.pos - start;
                tok.match_idx = SIZE_MAX;
                if (!stream_push_owned(out, tok)) {
                    err_set(err, MB_ME_ERR_OOM, sp, "out of memory");
                    mb_tok_stream_free(out);
                    return false;
                }
            }
        }
    }

    if (lx.position_overflow) {
        err_set(err, MB_ME_ERR_LEX, lx_span(&lx, lx.line, lx.col, lx.pos - 1u),
                "source line or column exceeds u32");
        mb_tok_stream_free(out);
        return false;
    }
    if (!mb_tok_stream_link_delims(out, err)) {
        mb_tok_stream_free(out);
        return false;
    }
    return true;
}

/* =========================================================================
 * Token stream formatting (readable Rust source + stringify!)
 * ========================================================================= */

static bool tok_is_word_like(MbTokKind k) {
    if (k == MB_TOK_IDENT || k == MB_TOK_INT || k == MB_TOK_LIFETIME) {
        return true;
    }
    return k >= MB_TOK_KW_FN && k <= MB_TOK_KW_EXTERN;
}

static bool needs_space_between(MbTokKind prev, MbTokKind next) {
    /* Never glue tokens that would re-lex as a different multi-char token */
    if ((prev == MB_TOK_COLON || prev == MB_TOK_COLONCOLON) &&
        (next == MB_TOK_COLON || next == MB_TOK_COLONCOLON)) {
        return true;
    }
    if ((prev == MB_TOK_DOT || prev == MB_TOK_DOTDOT) &&
        (next == MB_TOK_DOT || next == MB_TOK_DOTDOT || next == MB_TOK_DOTDOTEQ ||
         next == MB_TOK_DOTDOTDOT || next == MB_TOK_EQ)) {
        return true;
    }
    if (prev == MB_TOK_AMP && (next == MB_TOK_AMP || next == MB_TOK_ANDAND || next == MB_TOK_EQ)) {
        return true;
    }
    if (prev == MB_TOK_BANG && next == MB_TOK_EQ) {
        return true;
    }
    if (prev == MB_TOK_COLONCOLON) {
        return false;
    }
    if (next == MB_TOK_COLONCOLON &&
        (prev == MB_TOK_IDENT || prev == MB_TOK_KW_CRATE || prev == MB_TOK_KW_SELF_LOWER ||
         prev == MB_TOK_KW_SELF_UPPER || prev == MB_TOK_KW_SUPER || prev == MB_TOK_GT)) {
        return false;
    }
    if (prev == MB_TOK_DOT || next == MB_TOK_DOT) {
        return false;
    }
    if (prev == MB_TOK_LPAREN || prev == MB_TOK_LBRACKET) {
        return false;
    }
    if (next == MB_TOK_RPAREN || next == MB_TOK_RBRACKET ||
        next == MB_TOK_COMMA || next == MB_TOK_SEMI || next == MB_TOK_QUESTION) {
        return false;
    }
    if (prev == MB_TOK_HASH || prev == MB_TOK_BANG) {
        return false;
    }
    if (next == MB_TOK_BANG && prev == MB_TOK_IDENT) {
        return false;
    }
    if (next == MB_TOK_LPAREN && (prev == MB_TOK_IDENT || prev == MB_TOK_KW_SELF_UPPER ||
                                  prev == MB_TOK_KW_SELF_LOWER || prev == MB_TOK_KW_PUB ||
                                  prev == MB_TOK_KW_FN)) {
        return false;
    }
    if (next == MB_TOK_LBRACKET && prev == MB_TOK_IDENT) {
        return false;
    }
    if (next == MB_TOK_COLON) {
        return false;
    }
    if (prev == MB_TOK_AMP && (tok_is_word_like(next) || next == MB_TOK_LPAREN ||
                               next == MB_TOK_LBRACKET)) {
        return false;
    }
    if (prev == MB_TOK_STAR && next == MB_TOK_IDENT) {
        return false;
    }
    if (prev == MB_TOK_DOLLAR) {
        return false;
    }
    return true;
}

static bool format_tok_slice(const MbTok *toks, size_t len, MbBuf *out) {
    size_t i;
    if (len != 0u && toks == NULL) {
        return false;
    }
    for (i = 0u; i < len; i += 1u) {
        if (toks[i].text_len != 0u && toks[i].text == NULL) {
            return false;
        }
        if (i > 0u && needs_space_between(toks[i - 1u].kind, toks[i].kind)) {
            buf_push_char(out, ' ');
        }
        buf_push_mem(out, toks[i].text, toks[i].text_len);
        if (out->oom) {
            return false;
        }
    }
    if (out->data == NULL) {
        buf_push_mem(out, "", 0u);
    }
    return !out->oom;
}

bool mb_tok_stream_format(const MbTokStream *s, char **out_buf, size_t *out_len) {
    MbBuf b;
    if (out_buf == NULL) {
        return false;
    }
    *out_buf = NULL;
    if (out_len != NULL) {
        *out_len = 0u;
    }
    buf_init(&b);
    if (s != NULL && !format_tok_slice(s->items, s->len, &b)) {
        buf_free(&b);
        return false;
    }
    if (b.data == NULL) {
        buf_push_mem(&b, "", 0u);
        if (b.oom) {
            buf_free(&b);
            return false;
        }
    }
    *out_buf = b.data;
    if (out_len != NULL) {
        *out_len = b.len;
    }
    return true;
}

/* =========================================================================
 * Compiled Pattern & Template IR for macro_rules!
 * ========================================================================= */

typedef enum MbRepKind {
    MB_REP_STAR = 0,
    MB_REP_PLUS,
    MB_REP_OPT
} MbRepKind;

typedef enum MbPatNodeKind {
    MB_PAT_LIT = 0,
    MB_PAT_GROUP,
    MB_PAT_METAVAR,
    MB_PAT_REP
} MbPatNodeKind;

typedef struct MbPatVarInfo {
    const char *name;
    size_t name_len;
    uint32_t rel_depth; /* relative nesting depth inside this repetition (0 = direct child) */
} MbPatVarInfo;

typedef struct MbPatNode MbPatNode;

struct MbPatNode {
    MbPatNodeKind kind;
    MbTok tok;                /* MB_PAT_LIT */
    MbDelimKind delim;        /* MB_PAT_GROUP */
    const char *var_name;     /* MB_PAT_METAVAR */
    size_t var_name_len;
    MbFragKind frag;          /* MB_PAT_METAVAR */
    MbPatNode *children;      /* MB_PAT_GROUP, MB_PAT_REP */
    size_t child_count;
    bool has_sep;             /* MB_PAT_REP */
    MbTok sep_tok;            /* MB_PAT_REP */
    MbRepKind rep_kind;       /* MB_PAT_REP */
    MbPatVarInfo *rep_vars;   /* MB_PAT_REP: all metavars inside this repetition */
    size_t rep_var_count;
};

typedef enum MbTmplNodeKind {
    MB_TMPL_LIT = 0,
    MB_TMPL_GROUP,
    MB_TMPL_METAVAR,
    MB_TMPL_CRATE,
    MB_TMPL_DOLLAR,
    MB_TMPL_REP
} MbTmplNodeKind;

typedef struct MbTmplNode MbTmplNode;

struct MbTmplNode {
    MbTmplNodeKind kind;
    MbTok tok;                /* MB_TMPL_LIT */
    MbDelimKind delim;        /* MB_TMPL_GROUP */
    const char *var_name;     /* MB_TMPL_METAVAR */
    size_t var_name_len;
    MbTmplNode *children;     /* MB_TMPL_GROUP, MB_TMPL_REP */
    size_t child_count;
    bool has_sep;             /* MB_TMPL_REP */
    MbTok sep_tok;            /* MB_TMPL_REP */
    MbRepKind rep_kind;       /* MB_TMPL_REP */
};

typedef struct MbMeMacroArm {
    MbPatNode *pat_nodes;
    size_t pat_count;
    MbTmplNode *tmpl_nodes;
    size_t tmpl_count;
} MbMeMacroArm;

struct MbMeMacroDef {
    const char *name;
    size_t name_len;
    const char *defining_crate;
    size_t defining_crate_len;
    bool is_exported;
    MbMeMacroArm *arms;
    size_t arm_count;
};

struct MbMeKvEntry {
    const char *key;
    size_t key_len;
    const char *val;       /* NULL for bare cfg flag */
    size_t val_len;
};

static void pat_node_free(MbPatNode *n) {
    size_t i;
    for (i = 0u; i < n->child_count; i += 1u) {
        pat_node_free(&n->children[i]);
    }
    free(n->children);
    free(n->rep_vars);
    n->children = NULL;
    n->rep_vars = NULL;
    n->child_count = 0u;
    n->rep_var_count = 0u;
}

static void tmpl_node_free(MbTmplNode *n) {
    size_t i;
    for (i = 0u; i < n->child_count; i += 1u) {
        tmpl_node_free(&n->children[i]);
    }
    free(n->children);
    n->children = NULL;
    n->child_count = 0u;
}

static void macro_def_free_contents(MbMeMacroDef *def) {
    size_t i, j;
    for (i = 0u; i < def->arm_count; i += 1u) {
        for (j = 0u; j < def->arms[i].pat_count; j += 1u) {
            pat_node_free(&def->arms[i].pat_nodes[j]);
        }
        free(def->arms[i].pat_nodes);
        for (j = 0u; j < def->arms[i].tmpl_count; j += 1u) {
            tmpl_node_free(&def->arms[i].tmpl_nodes[j]);
        }
        free(def->arms[i].tmpl_nodes);
    }
    free(def->arms);
    def->arms = NULL;
    def->arm_count = 0u;
}

static bool parse_frag_kind(const char *s, size_t len, MbFragKind *out) {
    if (str_eq_cstr(s, len, "ident"))     { *out = MB_FRAG_IDENT;     return true; }
    if (str_eq_cstr(s, len, "ty"))        { *out = MB_FRAG_TY;        return true; }
    if (str_eq_cstr(s, len, "expr"))      { *out = MB_FRAG_EXPR;      return true; }
    if (str_eq_cstr(s, len, "pat"))       { *out = MB_FRAG_PAT;       return true; }
    if (str_eq_cstr(s, len, "pat_param")) { *out = MB_FRAG_PAT_PARAM; return true; }
    if (str_eq_cstr(s, len, "stmt"))      { *out = MB_FRAG_STMT;      return true; }
    if (str_eq_cstr(s, len, "block"))     { *out = MB_FRAG_BLOCK;     return true; }
    if (str_eq_cstr(s, len, "item"))      { *out = MB_FRAG_ITEM;      return true; }
    if (str_eq_cstr(s, len, "literal"))   { *out = MB_FRAG_LITERAL;   return true; }
    if (str_eq_cstr(s, len, "tt"))        { *out = MB_FRAG_TT;        return true; }
    if (str_eq_cstr(s, len, "vis"))       { *out = MB_FRAG_VIS;       return true; }
    if (str_eq_cstr(s, len, "meta"))      { *out = MB_FRAG_META;      return true; }
    if (str_eq_cstr(s, len, "path"))      { *out = MB_FRAG_PATH;      return true; }
    if (str_eq_cstr(s, len, "lifetime"))  { *out = MB_FRAG_LIFETIME;  return true; }
    return false;
}

static bool tok_is_ident_or_kw(MbTokKind k) {
    if (k == MB_TOK_IDENT) {
        return true;
    }
    return k >= MB_TOK_KW_FN && k <= MB_TOK_KW_EXTERN;
}

static bool tok_is_rep_op(MbTokKind k, MbRepKind *out) {
    if (k == MB_TOK_STAR) {
        *out = MB_REP_STAR;
        return true;
    }
    if (k == MB_TOK_PLUS) {
        *out = MB_REP_PLUS;
        return true;
    }
    if (k == MB_TOK_QUESTION) {
        *out = MB_REP_OPT;
        return true;
    }
    return false;
}

typedef struct MbPatVarVec {
    MbPatVarInfo *items;
    size_t len;
    size_t cap;
} MbPatVarVec;

static bool pat_var_vec_add(MbPatVarVec *v, const char *name, size_t name_len, uint32_t rel_depth) {
    size_t i;
    for (i = 0u; i < v->len; i += 1u) {
        if (str_eq_n(v->items[i].name, v->items[i].name_len, name, name_len)) {
            return true;
        }
    }
    if (v->len == v->cap) {
        MbPatVarInfo *nitems = grow_array(v->items, &v->cap, 8u, sizeof(MbPatVarInfo));
        if (nitems == NULL) {
            return false;
        }
        v->items = nitems;
    }
    v->items[v->len].name = name;
    v->items[v->len].name_len = name_len;
    v->items[v->len].rel_depth = rel_depth;
    v->len += 1u;
    return true;
}

static bool collect_pat_vars(const MbPatNode *nodes, size_t count, uint32_t rel_depth, MbPatVarVec *out) {
    size_t i;
    for (i = 0u; i < count; i += 1u) {
        if (nodes[i].kind == MB_PAT_METAVAR) {
            if (!pat_var_vec_add(out, nodes[i].var_name, nodes[i].var_name_len, rel_depth)) {
                return false;
            }
        } else if (nodes[i].kind == MB_PAT_GROUP) {
            if (!collect_pat_vars(nodes[i].children, nodes[i].child_count, rel_depth, out)) {
                return false;
            }
        } else if (nodes[i].kind == MB_PAT_REP) {
            if (!collect_pat_vars(nodes[i].children, nodes[i].child_count, rel_depth + 1u, out)) {
                return false;
            }
        }
    }
    return true;
}

static MbTok clone_tok_into_pool(MbMePool *pool, const MbTok *src, bool *oom) {
    MbTok dst = *src;
    dst.match_idx = SIZE_MAX;
    if (src->text != NULL) {
        dst.text = pool_dup_n(pool, src->text, src->text_len);
        if (dst.text == NULL) {
            *oom = true;
        }
    }
    if (src->str_val != NULL) {
        dst.str_val = pool_dup_n(pool, src->str_val, src->str_val_len);
        if (dst.str_val == NULL) {
            *oom = true;
        }
    }
    return dst;
}

static bool compile_pattern_range(
    MbMePool *pool,
    const MbTok *toks,
    size_t start,
    size_t end,
    uint32_t depth,
    MbPatNode **out_nodes,
    size_t *out_count,
    MbMeError *err
) {
    MbPatNode *nodes = NULL;
    size_t len = 0u;
    size_t cap = 0u;
    size_t i = start;

    *out_nodes = NULL;
    *out_count = 0u;
    if (depth > MB_ME_MAX_TREE_DEPTH) {
        err_set(err, MB_ME_ERR_RECURSION_LIMIT, toks[start - 1u].span,
                "macro pattern nesting depth exceeded");
        return false;
    }

    while (i < end) {
        MbPatNode node;
        memset(&node, 0, sizeof(node));

        if (toks[i].kind == MB_TOK_DOLLAR) {
            if (i + 1u >= end) {
                err_set(err, MB_ME_ERR_INVALID_DEF, toks[i].span,
                        "dangling '$' at end of macro pattern");
                goto fail;
            }
            if (toks[i + 1u].kind == MB_TOK_LPAREN) {
                /* Repetition: $( ... ) [sep] (*|+|?) */
                size_t open_idx = i + 1u;
                size_t close_idx = toks[open_idx].match_idx;
                size_t after;
                MbRepKind rk;
                MbPatVarVec vars;
                if (close_idx == SIZE_MAX || close_idx >= end) {
                    err_set(err, MB_ME_ERR_INVALID_DEF, toks[i].span,
                            "unclosed '$(...)' repetition in macro pattern");
                    goto fail;
                }
                after = close_idx + 1u;
                if (after >= end) {
                    err_set(err, MB_ME_ERR_INVALID_DEF, toks[close_idx].span,
                            "expected repetition operator (*, +, ?) after '$(...)'");
                    goto fail;
                }
                node.kind = MB_PAT_REP;
                if (tok_is_rep_op(toks[after].kind, &rk)) {
                    node.has_sep = false;
                    node.rep_kind = rk;
                    i = after + 1u;
                } else {
                    bool oom = false;
                    if (after + 1u >= end || !tok_is_rep_op(toks[after + 1u].kind, &rk)) {
                        err_set(err, MB_ME_ERR_INVALID_DEF, toks[after].span,
                                "expected repetition operator (*, +, ?) after separator");
                        goto fail;
                    }
                    if (rk == MB_REP_OPT) {
                        err_set(err, MB_ME_ERR_INVALID_DEF, toks[after].span,
                                "'?' repetition cannot have a separator token");
                        goto fail;
                    }
                    node.has_sep = true;
                    node.sep_tok = clone_tok_into_pool(pool, &toks[after], &oom);
                    if (oom) {
                        err_set(err, MB_ME_ERR_OOM, toks[after].span, "out of memory");
                        goto fail;
                    }
                    node.rep_kind = rk;
                    i = after + 2u;
                }
                if (!compile_pattern_range(pool, toks, open_idx + 1u,
                                           close_idx, depth + 1u, &node.children, &node.child_count, err)) {
                    goto fail;
                }
                memset(&vars, 0, sizeof(vars));
                if (!collect_pat_vars(node.children, node.child_count, 0u, &vars)) {
                    free(vars.items);
                    pat_node_free(&node);
                    err_set(err, MB_ME_ERR_OOM, toks[close_idx].span, "out of memory");
                    goto fail;
                }
                node.rep_vars = vars.items;
                node.rep_var_count = vars.len;
            } else if (tok_is_ident_or_kw(toks[i + 1u].kind) &&
                       i + 3u < end &&
                       toks[i + 2u].kind == MB_TOK_COLON &&
                       tok_is_ident_or_kw(toks[i + 3u].kind)) {
                /* Metavar: $name:frag */
                MbFragKind fk;
                char *vname;
                if (!parse_frag_kind(toks[i + 3u].text, toks[i + 3u].text_len, &fk)) {
                    err_set(err, MB_ME_ERR_INVALID_DEF, toks[i + 3u].span,
                            "unknown macro fragment specifier ':%.*s'",
                            clamp_fmt_len(toks[i + 3u].text_len), toks[i + 3u].text);
                    goto fail;
                }
                vname = pool_dup_n(pool, toks[i + 1u].text, toks[i + 1u].text_len);
                if (vname == NULL) {
                    err_set(err, MB_ME_ERR_OOM, toks[i].span, "out of memory");
                    goto fail;
                }
                node.kind = MB_PAT_METAVAR;
                node.var_name = vname;
                node.var_name_len = toks[i + 1u].text_len;
                node.frag = fk;
                i += 4u;
            } else {
                err_set(err, MB_ME_ERR_INVALID_DEF, toks[i].span,
                        "expected '$name:frag' or '$(...)' in macro pattern");
                goto fail;
            }
        } else if (is_open_delim_kind(toks[i].kind)) {
            size_t close_idx = toks[i].match_idx;
            if (close_idx == SIZE_MAX || close_idx >= end) {
                err_set(err, MB_ME_ERR_UNBALANCED_DELIM, toks[i].span,
                        "unclosed delimiter in macro pattern");
                goto fail;
            }
            node.kind = MB_PAT_GROUP;
            node.delim = open_delim_to_enum(toks[i].kind);
            if (!compile_pattern_range(pool, toks, i + 1u, close_idx, depth + 1u,
                                       &node.children, &node.child_count, err)) {
                goto fail;
            }
            i = close_idx + 1u;
        } else {
            bool oom = false;
            node.kind = MB_PAT_LIT;
            node.tok = clone_tok_into_pool(pool, &toks[i], &oom);
            if (oom) {
                err_set(err, MB_ME_ERR_OOM, toks[i].span, "out of memory");
                goto fail;
            }
            i += 1u;
        }

        if (len == cap) {
            MbPatNode *nnodes = grow_array(nodes, &cap, 16u, sizeof(MbPatNode));
            if (nnodes == NULL) {
                pat_node_free(&node);
                err_set(err, MB_ME_ERR_OOM, toks[start].span, "out of memory");
                goto fail;
            }
            nodes = nnodes;
        }
        nodes[len] = node;
        len += 1u;
    }

    *out_nodes = nodes;
    *out_count = len;
    return true;

fail:
    {
        size_t j;
        for (j = 0u; j < len; j += 1u) {
            pat_node_free(&nodes[j]);
        }
        free(nodes);
    }
    return false;
}

static bool compile_template_range(
    MbMePool *pool,
    const MbTok *toks,
    size_t start,
    size_t end,
    uint32_t depth,
    MbTmplNode **out_nodes,
    size_t *out_count,
    MbMeError *err
) {
    MbTmplNode *nodes = NULL;
    size_t len = 0u;
    size_t cap = 0u;
    size_t i = start;

    *out_nodes = NULL;
    *out_count = 0u;
    if (depth > MB_ME_MAX_TREE_DEPTH) {
        err_set(err, MB_ME_ERR_RECURSION_LIMIT, toks[start - 1u].span,
                "macro template nesting depth exceeded");
        return false;
    }

    while (i < end) {
        MbTmplNode node;
        memset(&node, 0, sizeof(node));

        if (toks[i].kind == MB_TOK_DOLLAR) {
            if (i + 1u >= end) {
                /* Literal trailing '$' */
                bool oom = false;
                node.kind = MB_TMPL_LIT;
                node.tok = clone_tok_into_pool(pool, &toks[i], &oom);
                if (oom) {
                    err_set(err, MB_ME_ERR_OOM, toks[i].span, "out of memory");
                    goto fail;
                }
                i += 1u;
            } else if (toks[i + 1u].kind == MB_TOK_DOLLAR) {
                /* $$ -> escaped literal '$' */
                node.kind = MB_TMPL_DOLLAR;
                i += 2u;
            } else if (toks[i + 1u].kind == MB_TOK_KW_CRATE) {
                /* $crate */
                node.kind = MB_TMPL_CRATE;
                i += 2u;
            } else if (toks[i + 1u].kind == MB_TOK_LPAREN) {
                /* Template repetition: $( ... ) [sep] (*|+|?) */
                size_t open_idx = i + 1u;
                size_t close_idx = toks[open_idx].match_idx;
                size_t after;
                MbRepKind rk;
                if (close_idx == SIZE_MAX || close_idx >= end) {
                    err_set(err, MB_ME_ERR_INVALID_DEF, toks[i].span,
                            "unclosed '$(...)' repetition in macro template");
                    goto fail;
                }
                after = close_idx + 1u;
                if (after >= end) {
                    err_set(err, MB_ME_ERR_INVALID_DEF, toks[close_idx].span,
                            "expected repetition operator (*, +, ?) in macro template");
                    goto fail;
                }
                node.kind = MB_TMPL_REP;
                if (tok_is_rep_op(toks[after].kind, &rk)) {
                    node.has_sep = false;
                    node.rep_kind = rk;
                    i = after + 1u;
                } else {
                    bool oom = false;
                    if (after + 1u >= end || !tok_is_rep_op(toks[after + 1u].kind, &rk)) {
                        err_set(err, MB_ME_ERR_INVALID_DEF, toks[after].span,
                                "expected repetition operator (*, +, ?) after template separator");
                        goto fail;
                    }
                    if (rk == MB_REP_OPT) {
                        err_set(err, MB_ME_ERR_INVALID_DEF, toks[after].span,
                                "'?' template repetition cannot have a separator token");
                        goto fail;
                    }
                    node.has_sep = true;
                    node.sep_tok = clone_tok_into_pool(pool, &toks[after], &oom);
                    if (oom) {
                        err_set(err, MB_ME_ERR_OOM, toks[after].span, "out of memory");
                        goto fail;
                    }
                    node.rep_kind = rk;
                    i = after + 2u;
                }
                if (!compile_template_range(pool, toks, open_idx + 1u, close_idx, depth + 1u,
                                            &node.children, &node.child_count, err)) {
                    goto fail;
                }
            } else if (tok_is_ident_or_kw(toks[i + 1u].kind)) {
                char *vname = pool_dup_n(pool, toks[i + 1u].text, toks[i + 1u].text_len);
                if (vname == NULL) {
                    err_set(err, MB_ME_ERR_OOM, toks[i].span, "out of memory");
                    goto fail;
                }
                node.kind = MB_TMPL_METAVAR;
                node.var_name = vname;
                node.var_name_len = toks[i + 1u].text_len;
                i += 2u;
            } else {
                bool oom = false;
                node.kind = MB_TMPL_LIT;
                node.tok = clone_tok_into_pool(pool, &toks[i], &oom);
                if (oom) {
                    err_set(err, MB_ME_ERR_OOM, toks[i].span, "out of memory");
                    goto fail;
                }
                i += 1u;
            }
        } else if (is_open_delim_kind(toks[i].kind)) {
            size_t close_idx = toks[i].match_idx;
            if (close_idx == SIZE_MAX || close_idx >= end) {
                err_set(err, MB_ME_ERR_UNBALANCED_DELIM, toks[i].span,
                        "unclosed delimiter in macro template");
                goto fail;
            }
            node.kind = MB_TMPL_GROUP;
            node.delim = open_delim_to_enum(toks[i].kind);
            if (!compile_template_range(pool, toks, i + 1u, close_idx, depth + 1u,
                                        &node.children, &node.child_count, err)) {
                goto fail;
            }
            i = close_idx + 1u;
        } else {
            bool oom = false;
            node.kind = MB_TMPL_LIT;
            node.tok = clone_tok_into_pool(pool, &toks[i], &oom);
            if (oom) {
                err_set(err, MB_ME_ERR_OOM, toks[i].span, "out of memory");
                goto fail;
            }
            i += 1u;
        }

        if (len == cap) {
            MbTmplNode *nnodes = grow_array(nodes, &cap, 16u, sizeof(MbTmplNode));
            if (nnodes == NULL) {
                tmpl_node_free(&node);
                err_set(err, MB_ME_ERR_OOM, toks[start].span, "out of memory");
                goto fail;
            }
            nodes = nnodes;
        }
        nodes[len] = node;
        len += 1u;
    }

    *out_nodes = nodes;
    *out_count = len;
    return true;

fail:
    {
        size_t j;
        for (j = 0u; j < len; j += 1u) {
            tmpl_node_free(&nodes[j]);
        }
        free(nodes);
    }
    return false;
}

/* =========================================================================
 * All 14 Rust macro_rules! Fragment Specifier Matchers
 * ========================================================================= */

static bool match_frag_ty_rec(const MbTok *toks, size_t pos, size_t end, size_t *out_next, uint32_t depth);
static bool match_frag_expr_rec(const MbTok *toks, size_t pos, size_t end, bool forbid_struct_lit,
                                size_t *out_next, uint32_t depth);
static bool match_frag_pat_rec(const MbTok *toks, size_t pos, size_t end, bool allow_or,
                               size_t *out_next, uint32_t depth);
static bool match_frag_item_rec(const MbTok *toks, size_t pos, size_t end, size_t *out_next, uint32_t depth);

static bool is_underscore_tok(const MbTok *t) {
    return t->kind == MB_TOK_IDENT && str_eq_cstr(t->text, t->text_len, "_");
}

static bool match_frag_ident(const MbTok *toks, size_t pos, size_t end, size_t *out_next) {
    if (pos >= end) {
        return false;
    }
    if (is_underscore_tok(&toks[pos])) {
        return false;
    }
    if (tok_is_ident_or_kw(toks[pos].kind)) {
        *out_next = pos + 1u;
        return true;
    }
    return false;
}

static bool match_frag_lifetime(const MbTok *toks, size_t pos, size_t end, size_t *out_next) {
    if (pos < end && toks[pos].kind == MB_TOK_LIFETIME) {
        *out_next = pos + 1u;
        return true;
    }
    return false;
}

static bool match_frag_literal(const MbTok *toks, size_t pos, size_t end, size_t *out_next) {
    if (pos >= end) {
        return false;
    }
    if (toks[pos].kind == MB_TOK_MINUS && pos + 1u < end && toks[pos + 1u].kind == MB_TOK_INT) {
        *out_next = pos + 2u;
        return true;
    }
    switch (toks[pos].kind) {
        case MB_TOK_INT:
        case MB_TOK_CHAR:
        case MB_TOK_STRING:
        case MB_TOK_BYTE_STRING:
        case MB_TOK_KW_TRUE:
        case MB_TOK_KW_FALSE:
            *out_next = pos + 1u;
            return true;
        default:
            return false;
    }
}

static bool match_frag_tt(const MbTok *toks, size_t pos, size_t end, size_t *out_next) {
    if (pos >= end) {
        return false;
    }
    if (is_open_delim_kind(toks[pos].kind)) {
        size_t close_idx = toks[pos].match_idx;
        if (close_idx == SIZE_MAX || close_idx >= end) {
            return false;
        }
        *out_next = close_idx + 1u;
        return true;
    }
    if (is_close_delim_kind(toks[pos].kind)) {
        return false;
    }
    *out_next = pos + 1u;
    return true;
}

static bool match_frag_block(const MbTok *toks, size_t pos, size_t end, size_t *out_next) {
    size_t p = pos;
    if (p + 2u < end && toks[p].kind == MB_TOK_LIFETIME && toks[p + 1u].kind == MB_TOK_COLON) {
        p += 2u;
    }
    if (p < end && toks[p].kind == MB_TOK_LBRACE &&
        toks[p].match_idx != SIZE_MAX && toks[p].match_idx < end) {
        *out_next = toks[p].match_idx + 1u;
        return true;
    }
    return false;
}

static bool match_frag_vis(const MbTok *toks, size_t pos, size_t end, size_t *out_next) {
    /* :vis can match 0 tokens (private visibility) */
    if (pos < end && toks[pos].kind == MB_TOK_KW_PUB) {
        if (pos + 1u < end && toks[pos + 1u].kind == MB_TOK_LPAREN &&
            toks[pos + 1u].match_idx != SIZE_MAX && toks[pos + 1u].match_idx < end) {
            *out_next = toks[pos + 1u].match_idx + 1u;
            return true;
        }
        *out_next = pos + 1u;
        return true;
    }
    *out_next = pos;
    return true;
}

/* Skip balanced generic angle brackets <...> (handling >> splitting). */
static bool skip_generic_angles(const MbTok *toks, size_t pos, size_t end, size_t *out_next) {
    size_t p = pos;
    uint32_t depth = 0u;
    if (p >= end || toks[p].kind != MB_TOK_LT) {
        return false;
    }
    p += 1u;
    depth = 1u;
    while (p < end && depth > 0u) {
        MbTokKind k = toks[p].kind;
        if (is_open_delim_kind(k)) {
            if (toks[p].match_idx == SIZE_MAX || toks[p].match_idx >= end) {
                return false;
            }
            p = toks[p].match_idx + 1u;
            continue;
        }
        if (k == MB_TOK_LT) {
            depth += 1u;
            p += 1u;
        } else if (k == MB_TOK_GT) {
            depth -= 1u;
            p += 1u;
        } else if (k == MB_TOK_SHR) {
            if (depth >= 2u) {
                depth -= 2u;
                p += 1u;
            } else {
                /* Closes this angle bracket, leaving one '>' for outer caller? */
                /* In flat token streams, we cannot split a single '>>' token across two */
                /* separate fragments unless it closes two nested angles inside this fragment. */
                return false;
            }
        } else if (k == MB_TOK_SEMI || k == MB_TOK_FATARROW) {
            return false;
        } else {
            p += 1u;
        }
    }
    if (depth != 0u) {
        return false;
    }
    *out_next = p;
    return true;
}

static bool is_path_seg_tok(const MbTok *t) {
    if (is_underscore_tok(t)) {
        return false;
    }
    return t->kind == MB_TOK_IDENT ||
           t->kind == MB_TOK_KW_SELF_LOWER ||
           t->kind == MB_TOK_KW_SELF_UPPER ||
           t->kind == MB_TOK_KW_CRATE ||
           t->kind == MB_TOK_KW_SUPER;
}

static bool match_frag_path_rec(const MbTok *toks, size_t pos, size_t end, bool type_path,
                                size_t *out_next, uint32_t depth) {
    size_t p = pos;
    if (depth > 64u || p >= end) {
        return false;
    }
    if (toks[p].kind == MB_TOK_COLONCOLON) {
        p += 1u;
    }
    if (p >= end || !is_path_seg_tok(&toks[p])) {
        return false;
    }
    p += 1u;

    for (;;) {
        if (type_path && p < end && toks[p].kind == MB_TOK_LT) {
            size_t next_p;
            if (skip_generic_angles(toks, p, end, &next_p)) {
                p = next_p;
            }
        } else if (type_path && p < end && toks[p].kind == MB_TOK_LPAREN &&
                   toks[p].match_idx != SIZE_MAX && toks[p].match_idx < end) {
            /* Fn(T) -> R style path segment */
            size_t after_p = toks[p].match_idx + 1u;
            /* Only consume as Fn-trait args if followed by -> or + or end/delim/where */
            if (after_p < end && toks[after_p].kind == MB_TOK_ARROW) {
                size_t ret_end;
                if (match_frag_ty_rec(toks, after_p + 1u, end, &ret_end, depth + 1u)) {
                    p = ret_end;
                }
            }
        }

        if (p < end && toks[p].kind == MB_TOK_COLONCOLON) {
            if (p + 1u < end && toks[p + 1u].kind == MB_TOK_LT) {
                size_t next_p;
                if (skip_generic_angles(toks, p + 1u, end, &next_p)) {
                    p = next_p;
                    continue;
                }
                break;
            }
            if (p + 1u < end && is_path_seg_tok(&toks[p + 1u])) {
                p += 2u;
                continue;
            }
        }
        break;
    }

    *out_next = p;
    return true;
}

static bool match_frag_meta(const MbTok *toks, size_t pos, size_t end, size_t *out_next) {
    size_t p = pos;
    if (!match_frag_path_rec(toks, p, end, false, &p, 0u)) {
        return false;
    }
    if (p < end && is_open_delim_kind(toks[p].kind) &&
        toks[p].match_idx != SIZE_MAX && toks[p].match_idx < end) {
        p = toks[p].match_idx + 1u;
    } else if (p < end && toks[p].kind == MB_TOK_EQ) {
        size_t expr_end;
        p += 1u;
        if (!match_frag_expr_rec(toks, p, end, false, &expr_end, 0u)) {
            return false;
        }
        p = expr_end;
    }
    *out_next = p;
    return true;
}

static bool match_ty_bounds(const MbTok *toks, size_t pos, size_t end, size_t *out_next, uint32_t depth) {
    size_t p = pos;
    while (p < end && toks[p].kind == MB_TOK_PLUS) {
        size_t q = p + 1u;
        if (q >= end) {
            break;
        }
        if (toks[q].kind == MB_TOK_LIFETIME) {
            p = q + 1u;
            continue;
        }
        if (toks[q].kind == MB_TOK_QUESTION && q + 1u < end) {
            q += 1u;
        }
        if (toks[q].kind == MB_TOK_KW_FOR && q + 1u < end && toks[q + 1u].kind == MB_TOK_LT) {
            size_t after_lt;
            if (skip_generic_angles(toks, q + 1u, end, &after_lt)) {
                q = after_lt;
            }
        }
        if (match_frag_path_rec(toks, q, end, true, &q, depth + 1u)) {
            p = q;
            continue;
        }
        break;
    }
    *out_next = p;
    return true;
}

static bool match_frag_ty_rec(const MbTok *toks, size_t pos, size_t end, size_t *out_next, uint32_t depth) {
    size_t p = pos;
    if (depth > 64u || p >= end) {
        return false;
    }

    /* Never type ! */
    if (toks[p].kind == MB_TOK_BANG) {
        *out_next = p + 1u;
        return true;
    }
    /* Infer type _ */
    if (is_underscore_tok(&toks[p])) {
        *out_next = p + 1u;
        return true;
    }
    /* Reference & / && [lifetime] [mut] ty */
    if (toks[p].kind == MB_TOK_AMP || toks[p].kind == MB_TOK_ANDAND) {
        p += 1u;
        if (p < end && toks[p].kind == MB_TOK_LIFETIME) {
            p += 1u;
        }
        if (p < end && toks[p].kind == MB_TOK_KW_MUT) {
            p += 1u;
        }
        return match_frag_ty_rec(toks, p, end, out_next, depth + 1u);
    }
    /* Raw pointer *const ty / *mut ty */
    if (toks[p].kind == MB_TOK_STAR) {
        p += 1u;
        if (p >= end || (toks[p].kind != MB_TOK_KW_CONST && toks[p].kind != MB_TOK_KW_MUT)) {
            return false;
        }
        return match_frag_ty_rec(toks, p + 1u, end, out_next, depth + 1u);
    }
    /* Slice / array [ty] or [ty; expr] */
    if (toks[p].kind == MB_TOK_LBRACKET && toks[p].match_idx != SIZE_MAX && toks[p].match_idx < end) {
        *out_next = toks[p].match_idx + 1u;
        return true;
    }
    /* Tuple / parenthesized type (...) */
    if (toks[p].kind == MB_TOK_LPAREN && toks[p].match_idx != SIZE_MAX && toks[p].match_idx < end) {
        *out_next = toks[p].match_idx + 1u;
        return true;
    }
    /* Qualified path <ty as path>::seg... */
    if (toks[p].kind == MB_TOK_LT) {
        size_t after_lt;
        if (!skip_generic_angles(toks, p, end, &after_lt)) {
            return false;
        }
        p = after_lt;
        if (p < end && toks[p].kind == MB_TOK_COLONCOLON) {
            if (!match_frag_path_rec(toks, p, end, true, &p, depth + 1u)) {
                return false;
            }
        }
        *out_next = p;
        return true;
    }
    /* dyn / impl Trait + ... */
    if (toks[p].kind == MB_TOK_KW_DYN || toks[p].kind == MB_TOK_KW_IMPL) {
        p += 1u;
        if (p < end && toks[p].kind == MB_TOK_KW_FOR && p + 1u < end && toks[p + 1u].kind == MB_TOK_LT) {
            size_t after_lt;
            if (skip_generic_angles(toks, p + 1u, end, &after_lt)) {
                p = after_lt;
            }
        }
        if (!match_frag_path_rec(toks, p, end, true, &p, depth + 1u)) {
            return false;
        }
        (void)match_ty_bounds(toks, p, end, &p, depth + 1u);
        *out_next = p;
        return true;
    }
    /* Function pointer: [for<...>] [unsafe] [extern ["ABI"]] fn(...) [-> ty] */
    {
        size_t fp = p;
        if (fp < end && toks[fp].kind == MB_TOK_KW_FOR && fp + 1u < end && toks[fp + 1u].kind == MB_TOK_LT) {
            size_t after_lt;
            if (skip_generic_angles(toks, fp + 1u, end, &after_lt)) {
                fp = after_lt;
            }
        }
        if (fp < end && toks[fp].kind == MB_TOK_KW_UNSAFE) {
            fp += 1u;
        }
        if (fp < end && toks[fp].kind == MB_TOK_KW_EXTERN) {
            fp += 1u;
            if (fp < end && toks[fp].kind == MB_TOK_STRING) {
                fp += 1u;
            }
        }
        if (fp < end && toks[fp].kind == MB_TOK_KW_FN &&
            fp + 1u < end && toks[fp + 1u].kind == MB_TOK_LPAREN &&
            toks[fp + 1u].match_idx != SIZE_MAX && toks[fp + 1u].match_idx < end) {
            fp = toks[fp + 1u].match_idx + 1u;
            if (fp < end && toks[fp].kind == MB_TOK_ARROW) {
                if (!match_frag_ty_rec(toks, fp + 1u, end, &fp, depth + 1u)) {
                    return false;
                }
            }
            *out_next = fp;
            return true;
        }
    }
    /* Path type (with optional macro call type `foo!(...)`) */
    if (match_frag_path_rec(toks, p, end, true, &p, depth + 1u)) {
        if (p < end && toks[p].kind == MB_TOK_BANG &&
            p + 1u < end && is_open_delim_kind(toks[p + 1u].kind) &&
            toks[p + 1u].match_idx != SIZE_MAX && toks[p + 1u].match_idx < end) {
            p = toks[p + 1u].match_idx + 1u;
        }
        *out_next = p;
        return true;
    }
    return false;
}

static bool match_pat_single(const MbTok *toks, size_t pos, size_t end, size_t *out_next, uint32_t depth) {
    size_t p = pos;
    if (depth > 64u || p >= end) {
        return false;
    }

    /* Wildcard _ */
    if (is_underscore_tok(&toks[p])) {
        *out_next = p + 1u;
        return true;
    }
    /* Rest .. or range ..=end / ..end */
    if (toks[p].kind == MB_TOK_DOTDOT || toks[p].kind == MB_TOK_DOTDOTEQ) {
        MbTokKind rk = toks[p].kind;
        p += 1u;
        if (rk == MB_TOK_DOTDOTEQ) {
            size_t rhs;
            if (match_frag_literal(toks, p, end, &rhs) ||
                match_frag_path_rec(toks, p, end, false, &rhs, depth + 1u)) {
                p = rhs;
            }
        }
        *out_next = p;
        return true;
    }
    /* Reference pattern & / && [mut] pat */
    if (toks[p].kind == MB_TOK_AMP || toks[p].kind == MB_TOK_ANDAND) {
        p += 1u;
        if (p < end && toks[p].kind == MB_TOK_KW_MUT) {
            p += 1u;
        }
        return match_pat_single(toks, p, end, out_next, depth + 1u);
    }
    /* Tuple / slice pattern (...) / [...] */
    if ((toks[p].kind == MB_TOK_LPAREN || toks[p].kind == MB_TOK_LBRACKET) &&
        toks[p].match_idx != SIZE_MAX && toks[p].match_idx < end) {
        *out_next = toks[p].match_idx + 1u;
        return true;
    }
    /* Literal (with optional range .. / ..= / ...) */
    {
        size_t lit_end;
        if (match_frag_literal(toks, p, end, &lit_end)) {
            p = lit_end;
            if (p < end && (toks[p].kind == MB_TOK_DOTDOT ||
                            toks[p].kind == MB_TOK_DOTDOTEQ ||
                            toks[p].kind == MB_TOK_DOTDOTDOT)) {
                size_t rhs;
                p += 1u;
                if (match_frag_literal(toks, p, end, &rhs) ||
                    match_frag_path_rec(toks, p, end, false, &rhs, depth + 1u)) {
                    p = rhs;
                }
            }
            *out_next = p;
            return true;
        }
    }
    /* [ref] [mut] ident [@ pat] */
    if (toks[p].kind == MB_TOK_KW_REF || toks[p].kind == MB_TOK_KW_MUT) {
        if (toks[p].kind == MB_TOK_KW_REF) {
            p += 1u;
        }
        if (p < end && toks[p].kind == MB_TOK_KW_MUT) {
            p += 1u;
        }
        if (p >= end || toks[p].kind != MB_TOK_IDENT) {
            return false;
        }
        p += 1u;
        if (p < end && toks[p].kind == MB_TOK_AT) {
            return match_pat_single(toks, p + 1u, end, out_next, depth + 1u);
        }
        *out_next = p;
        return true;
    }
    /* Path / tuple-struct / struct / binding@pat / range-const */
    if (match_frag_path_rec(toks, p, end, false, &p, depth + 1u)) {
        if (p < end && toks[p].kind == MB_TOK_AT) {
            return match_pat_single(toks, p + 1u, end, out_next, depth + 1u);
        }
        if (p < end && (toks[p].kind == MB_TOK_LPAREN || toks[p].kind == MB_TOK_LBRACE) &&
            toks[p].match_idx != SIZE_MAX && toks[p].match_idx < end) {
            p = toks[p].match_idx + 1u;
        } else if (p < end && (toks[p].kind == MB_TOK_DOTDOT ||
                               toks[p].kind == MB_TOK_DOTDOTEQ ||
                               toks[p].kind == MB_TOK_DOTDOTDOT)) {
            size_t rhs;
            p += 1u;
            if (match_frag_literal(toks, p, end, &rhs) ||
                match_frag_path_rec(toks, p, end, false, &rhs, depth + 1u)) {
                p = rhs;
            }
        }
        *out_next = p;
        return true;
    }
    return false;
}

static bool match_frag_pat_rec(const MbTok *toks, size_t pos, size_t end, bool allow_or,
                               size_t *out_next, uint32_t depth) {
    size_t p = pos;
    if (depth > 64u || p >= end) {
        return false;
    }
    if (allow_or && toks[p].kind == MB_TOK_PIPE) {
        p += 1u;
    }
    if (!match_pat_single(toks, p, end, &p, depth + 1u)) {
        return false;
    }
    if (allow_or) {
        while (p < end && toks[p].kind == MB_TOK_PIPE) {
            size_t next_p;
            if (!match_pat_single(toks, p + 1u, end, &next_p, depth + 1u)) {
                break;
            }
            p = next_p;
        }
    }
    *out_next = p;
    return true;
}

static bool is_expr_binary_op(MbTokKind k) {
    switch (k) {
        case MB_TOK_PLUS:
        case MB_TOK_MINUS:
        case MB_TOK_STAR:
        case MB_TOK_SLASH:
        case MB_TOK_PERCENT:
        case MB_TOK_EQ:
        case MB_TOK_EQEQ:
        case MB_TOK_NE:
        case MB_TOK_LT:
        case MB_TOK_LE:
        case MB_TOK_GT:
        case MB_TOK_GE:
        case MB_TOK_ANDAND:
        case MB_TOK_OROR:
        case MB_TOK_AMP:
        case MB_TOK_PIPE:
        case MB_TOK_CARET:
        case MB_TOK_SHL:
        case MB_TOK_SHR:
        case MB_TOK_PLUS_EQ:
        case MB_TOK_MINUS_EQ:
        case MB_TOK_STAR_EQ:
        case MB_TOK_SLASH_EQ:
        case MB_TOK_PERCENT_EQ:
        case MB_TOK_AMP_EQ:
        case MB_TOK_PIPE_EQ:
        case MB_TOK_CARET_EQ:
        case MB_TOK_SHL_EQ:
        case MB_TOK_SHR_EQ:
        case MB_TOK_DOTDOT:
        case MB_TOK_DOTDOTEQ:
            return true;
        default:
            return false;
    }
}

static bool match_expr_atom(const MbTok *toks, size_t pos, size_t end, bool forbid_struct_lit,
                            size_t *out_next, uint32_t depth) {
    size_t p = pos;
    if (depth > 64u || p >= end) {
        return false;
    }

    /* Skip leading outer attributes #[...] */
    while (p + 1u < end && toks[p].kind == MB_TOK_HASH && toks[p + 1u].kind == MB_TOK_LBRACKET &&
           toks[p + 1u].match_idx != SIZE_MAX && toks[p + 1u].match_idx < end) {
        p = toks[p + 1u].match_idx + 1u;
    }
    if (p >= end) {
        return false;
    }

    /* Prefix unary operators */
    if (toks[p].kind == MB_TOK_MINUS || toks[p].kind == MB_TOK_BANG || toks[p].kind == MB_TOK_STAR) {
        return match_expr_atom(toks, p + 1u, end, forbid_struct_lit, out_next, depth + 1u);
    }
    if (toks[p].kind == MB_TOK_AMP || toks[p].kind == MB_TOK_ANDAND) {
        p += 1u;
        if (p < end && toks[p].kind == MB_TOK_KW_MUT) {
            p += 1u;
        }
        return match_expr_atom(toks, p, end, forbid_struct_lit, out_next, depth + 1u);
    }
    /* Prefix range .. / ..= */
    if (toks[p].kind == MB_TOK_DOTDOT || toks[p].kind == MB_TOK_DOTDOTEQ) {
        size_t rhs;
        p += 1u;
        if (match_frag_expr_rec(toks, p, end, forbid_struct_lit, &rhs, depth + 1u)) {
            *out_next = rhs;
            return true;
        }
        *out_next = p;
        return true;
    }

    /* Optional loop label 'a: */
    if (p + 1u < end && toks[p].kind == MB_TOK_LIFETIME && toks[p + 1u].kind == MB_TOK_COLON) {
        p += 2u;
        if (p >= end) {
            return false;
        }
    }

    /* Delimited expressions: (...), [...], {...} */
    if (is_open_delim_kind(toks[p].kind) && toks[p].match_idx != SIZE_MAX && toks[p].match_idx < end) {
        p = toks[p].match_idx + 1u;
        goto postfix;
    }

    /* unsafe { ... } or const { ... } */
    if ((toks[p].kind == MB_TOK_KW_UNSAFE || toks[p].kind == MB_TOK_KW_CONST) &&
        p + 1u < end && toks[p + 1u].kind == MB_TOK_LBRACE &&
        toks[p + 1u].match_idx != SIZE_MAX && toks[p + 1u].match_idx < end) {
        p = toks[p + 1u].match_idx + 1u;
        goto postfix;
    }

    /* if cond { ... } [else if ... | else { ... }] */
    if (toks[p].kind == MB_TOK_KW_IF) {
        p += 1u;
        if (p < end && toks[p].kind == MB_TOK_KW_LET) {
            size_t pat_end;
            p += 1u;
            if (!match_frag_pat_rec(toks, p, end, true, &pat_end, depth + 1u)) {
                return false;
            }
            p = pat_end;
            if (p >= end || toks[p].kind != MB_TOK_EQ) {
                return false;
            }
            p += 1u;
        }
        if (!match_frag_expr_rec(toks, p, end, true, &p, depth + 1u)) {
            return false;
        }
        if (p >= end || toks[p].kind != MB_TOK_LBRACE ||
            toks[p].match_idx == SIZE_MAX || toks[p].match_idx >= end) {
            return false;
        }
        p = toks[p].match_idx + 1u;
        if (p < end && toks[p].kind == MB_TOK_KW_ELSE) {
            p += 1u;
            if (p < end && toks[p].kind == MB_TOK_KW_IF) {
                if (!match_expr_atom(toks, p, end, forbid_struct_lit, &p, depth + 1u)) {
                    return false;
                }
            } else if (p < end && toks[p].kind == MB_TOK_LBRACE &&
                       toks[p].match_idx != SIZE_MAX && toks[p].match_idx < end) {
                p = toks[p].match_idx + 1u;
            } else {
                return false;
            }
        }
        goto postfix;
    }

    /* match scrut { ... } */
    if (toks[p].kind == MB_TOK_KW_MATCH) {
        p += 1u;
        if (!match_frag_expr_rec(toks, p, end, true, &p, depth + 1u)) {
            return false;
        }
        if (p >= end || toks[p].kind != MB_TOK_LBRACE ||
            toks[p].match_idx == SIZE_MAX || toks[p].match_idx >= end) {
            return false;
        }
        p = toks[p].match_idx + 1u;
        goto postfix;
    }

    /* loop { ... } */
    if (toks[p].kind == MB_TOK_KW_LOOP) {
        p += 1u;
        if (p >= end || toks[p].kind != MB_TOK_LBRACE ||
            toks[p].match_idx == SIZE_MAX || toks[p].match_idx >= end) {
            return false;
        }
        p = toks[p].match_idx + 1u;
        goto postfix;
    }

    /* while cond { ... } */
    if (toks[p].kind == MB_TOK_KW_WHILE) {
        p += 1u;
        if (p < end && toks[p].kind == MB_TOK_KW_LET) {
            p += 1u;
            if (!match_frag_pat_rec(toks, p, end, true, &p, depth + 1u)) {
                return false;
            }
            if (p >= end || toks[p].kind != MB_TOK_EQ) {
                return false;
            }
            p += 1u;
        }
        if (!match_frag_expr_rec(toks, p, end, true, &p, depth + 1u)) {
            return false;
        }
        if (p >= end || toks[p].kind != MB_TOK_LBRACE ||
            toks[p].match_idx == SIZE_MAX || toks[p].match_idx >= end) {
            return false;
        }
        p = toks[p].match_idx + 1u;
        goto postfix;
    }

    /* for pat in iter { ... } */
    if (toks[p].kind == MB_TOK_KW_FOR) {
        p += 1u;
        if (!match_frag_pat_rec(toks, p, end, true, &p, depth + 1u)) {
            return false;
        }
        if (p >= end || toks[p].kind != MB_TOK_KW_IN) {
            return false;
        }
        p += 1u;
        if (!match_frag_expr_rec(toks, p, end, true, &p, depth + 1u)) {
            return false;
        }
        if (p >= end || toks[p].kind != MB_TOK_LBRACE ||
            toks[p].match_idx == SIZE_MAX || toks[p].match_idx >= end) {
            return false;
        }
        p = toks[p].match_idx + 1u;
        goto postfix;
    }

    /* return [expr], break ['label] [expr], continue ['label] */
    if (toks[p].kind == MB_TOK_KW_RETURN) {
        size_t rhs;
        p += 1u;
        if (match_frag_expr_rec(toks, p, end, forbid_struct_lit, &rhs, depth + 1u)) {
            p = rhs;
        }
        *out_next = p;
        return true;
    }
    if (toks[p].kind == MB_TOK_KW_BREAK) {
        size_t rhs;
        p += 1u;
        if (p < end && toks[p].kind == MB_TOK_LIFETIME) {
            p += 1u;
        }
        if (match_frag_expr_rec(toks, p, end, forbid_struct_lit, &rhs, depth + 1u)) {
            p = rhs;
        }
        *out_next = p;
        return true;
    }
    if (toks[p].kind == MB_TOK_KW_CONTINUE) {
        p += 1u;
        if (p < end && toks[p].kind == MB_TOK_LIFETIME) {
            p += 1u;
        }
        *out_next = p;
        return true;
    }

    /* Closure: [move] (|...| | ||) [-> ty] expr */
    if (toks[p].kind == MB_TOK_KW_MOVE || toks[p].kind == MB_TOK_PIPE || toks[p].kind == MB_TOK_OROR) {
        size_t cp = p;
        if (toks[cp].kind == MB_TOK_KW_MOVE) {
            cp += 1u;
        }
        if (cp < end && toks[cp].kind == MB_TOK_OROR) {
            cp += 1u;
            if (cp < end && toks[cp].kind == MB_TOK_ARROW) {
                if (!match_frag_ty_rec(toks, cp + 1u, end, &cp, depth + 1u)) {
                    return false;
                }
            }
            return match_frag_expr_rec(toks, cp, end, forbid_struct_lit, out_next, depth + 1u);
        }
        if (cp < end && toks[cp].kind == MB_TOK_PIPE) {
            cp += 1u;
            while (cp < end && toks[cp].kind != MB_TOK_PIPE) {
                if (is_open_delim_kind(toks[cp].kind) &&
                    toks[cp].match_idx != SIZE_MAX && toks[cp].match_idx < end) {
                    cp = toks[cp].match_idx + 1u;
                } else {
                    cp += 1u;
                }
            }
            if (cp >= end || toks[cp].kind != MB_TOK_PIPE) {
                return false;
            }
            cp += 1u;
            if (cp < end && toks[cp].kind == MB_TOK_ARROW) {
                if (!match_frag_ty_rec(toks, cp + 1u, end, &cp, depth + 1u)) {
                    return false;
                }
            }
            return match_frag_expr_rec(toks, cp, end, forbid_struct_lit, out_next, depth + 1u);
        }
    }

    /* Qualified path expression <T as Trait>::item */
    if (toks[p].kind == MB_TOK_LT) {
        size_t after_lt;
        if (!skip_generic_angles(toks, p, end, &after_lt)) {
            return false;
        }
        p = after_lt;
        if (p < end && toks[p].kind == MB_TOK_COLONCOLON) {
            if (!match_frag_path_rec(toks, p, end, false, &p, depth + 1u)) {
                return false;
            }
        }
        goto postfix;
    }

    /* Literals */
    if (match_frag_literal(toks, p, end, &p)) {
        goto postfix;
    }

    /* Wildcard _ (e.g. `_ = x`) */
    if (is_underscore_tok(&toks[p])) {
        p += 1u;
        goto postfix;
    }

    /* Path / macro call / struct literal */
    if (match_frag_path_rec(toks, p, end, false, &p, depth + 1u)) {
        if (p < end && toks[p].kind == MB_TOK_BANG &&
            p + 1u < end && is_open_delim_kind(toks[p + 1u].kind) &&
            toks[p + 1u].match_idx != SIZE_MAX && toks[p + 1u].match_idx < end) {
            p = toks[p + 1u].match_idx + 1u;
        } else if (!forbid_struct_lit && p < end && toks[p].kind == MB_TOK_LBRACE &&
                   toks[p].match_idx != SIZE_MAX && toks[p].match_idx < end) {
            p = toks[p].match_idx + 1u;
        }
        goto postfix;
    }

    return false;

postfix:
    while (p < end) {
        if (toks[p].kind == MB_TOK_DOT) {
            if (p + 1u < end && (toks[p + 1u].kind == MB_TOK_IDENT || toks[p + 1u].kind == MB_TOK_INT)) {
                p += 2u;
                if (p + 1u < end && toks[p].kind == MB_TOK_COLONCOLON && toks[p + 1u].kind == MB_TOK_LT) {
                    size_t after_lt;
                    if (skip_generic_angles(toks, p + 1u, end, &after_lt)) {
                        p = after_lt;
                    }
                }
                continue;
            }
            break;
        }
        if ((toks[p].kind == MB_TOK_LPAREN || toks[p].kind == MB_TOK_LBRACKET) &&
            toks[p].match_idx != SIZE_MAX && toks[p].match_idx < end) {
            p = toks[p].match_idx + 1u;
            continue;
        }
        if (toks[p].kind == MB_TOK_QUESTION) {
            p += 1u;
            continue;
        }
        if (toks[p].kind == MB_TOK_KW_AS) {
            size_t ty_end;
            if (match_frag_ty_rec(toks, p + 1u, end, &ty_end, depth + 1u)) {
                p = ty_end;
                continue;
            }
            break;
        }
        break;
    }

    *out_next = p;
    return true;
}

static bool match_frag_expr_rec(const MbTok *toks, size_t pos, size_t end, bool forbid_struct_lit,
                                size_t *out_next, uint32_t depth) {
    size_t p = pos;
    if (depth > 64u) {
        return false;
    }
    if (!match_expr_atom(toks, p, end, forbid_struct_lit, &p, depth + 1u)) {
        return false;
    }
    while (p < end && is_expr_binary_op(toks[p].kind)) {
        MbTokKind op = toks[p].kind;
        size_t rhs;
        p += 1u;
        if (match_expr_atom(toks, p, end, forbid_struct_lit, &rhs, depth + 1u)) {
            p = rhs;
        } else if (op == MB_TOK_DOTDOT) {
            /* Open-ended range `a..` */
            break;
        } else {
            return false;
        }
    }
    *out_next = p;
    return true;
}

static bool match_frag_item_rec(const MbTok *toks, size_t pos, size_t end, size_t *out_next, uint32_t depth) {
    size_t p = pos;
    if (depth > 32u || p >= end) {
        return false;
    }
    /* Outer attributes #[...] */
    while (p + 1u < end && toks[p].kind == MB_TOK_HASH && toks[p + 1u].kind == MB_TOK_LBRACKET &&
           toks[p + 1u].match_idx != SIZE_MAX && toks[p + 1u].match_idx < end) {
        p = toks[p + 1u].match_idx + 1u;
    }
    /* Optional visibility */
    (void)match_frag_vis(toks, p, end, &p);
    /* Optional qualifiers */
    while (p < end) {
        if (toks[p].kind == MB_TOK_KW_UNSAFE || toks[p].kind == MB_TOK_KW_CONST) {
            if (toks[p].kind == MB_TOK_KW_CONST && p + 1u < end && toks[p + 1u].kind != MB_TOK_KW_FN &&
                toks[p + 1u].kind != MB_TOK_KW_UNSAFE && toks[p + 1u].kind != MB_TOK_KW_EXTERN) {
                break; /* const ITEM, not const fn */
            }
            p += 1u;
        } else if (toks[p].kind == MB_TOK_KW_EXTERN) {
            p += 1u;
            if (p < end && toks[p].kind == MB_TOK_STRING) {
                p += 1u;
            }
            if (p < end && toks[p].kind == MB_TOK_LBRACE &&
                toks[p].match_idx != SIZE_MAX && toks[p].match_idx < end) {
                *out_next = toks[p].match_idx + 1u;
                return true;
            }
        } else {
            break;
        }
    }
    if (p >= end) {
        return false;
    }

    switch (toks[p].kind) {
        case MB_TOK_KW_FN:
        case MB_TOK_KW_STRUCT:
        case MB_TOK_KW_ENUM:
        case MB_TOK_KW_TRAIT:
        case MB_TOK_KW_IMPL:
        case MB_TOK_KW_MOD: {
            p += 1u;
            while (p < end) {
                if (toks[p].kind == MB_TOK_LBRACE &&
                    toks[p].match_idx != SIZE_MAX && toks[p].match_idx < end) {
                    *out_next = toks[p].match_idx + 1u;
                    return true;
                }
                if (toks[p].kind == MB_TOK_SEMI) {
                    *out_next = p + 1u;
                    return true;
                }
                if (is_open_delim_kind(toks[p].kind) &&
                    toks[p].match_idx != SIZE_MAX && toks[p].match_idx < end) {
                    p = toks[p].match_idx + 1u;
                } else {
                    p += 1u;
                }
            }
            return false;
        }
        case MB_TOK_KW_USE:
        case MB_TOK_KW_TYPE:
        case MB_TOK_KW_CONST:
        case MB_TOK_KW_STATIC: {
            p += 1u;
            while (p < end) {
                if (toks[p].kind == MB_TOK_SEMI) {
                    *out_next = p + 1u;
                    return true;
                }
                if (is_open_delim_kind(toks[p].kind) &&
                    toks[p].match_idx != SIZE_MAX && toks[p].match_idx < end) {
                    p = toks[p].match_idx + 1u;
                } else {
                    p += 1u;
                }
            }
            return false;
        }
        default: {
            /* macro_rules! name { ... } or item-level macro invocation path!(...); */
            size_t path_end;
            if (match_frag_path_rec(toks, p, end, false, &path_end, 0u) &&
                path_end < end && toks[path_end].kind == MB_TOK_BANG) {
                size_t q = path_end + 1u;
                if (q < end && toks[q].kind == MB_TOK_IDENT) {
                    q += 1u; /* macro_rules! name */
                }
                if (q < end && is_open_delim_kind(toks[q].kind) &&
                    toks[q].match_idx != SIZE_MAX && toks[q].match_idx < end) {
                    MbTokKind dk = toks[q].kind;
                    q = toks[q].match_idx + 1u;
                    if (dk != MB_TOK_LBRACE && q < end && toks[q].kind == MB_TOK_SEMI) {
                        q += 1u;
                    }
                    *out_next = q;
                    return true;
                }
            }
            return false;
        }
    }
}

static bool match_frag_stmt(const MbTok *toks, size_t pos, size_t end, size_t *out_next) {
    size_t p = pos;
    if (p >= end) {
        return false;
    }
    /* let pat [: ty] [= expr [else block]] (does not consume trailing ';') */
    if (toks[p].kind == MB_TOK_KW_LET) {
        p += 1u;
        if (!match_frag_pat_rec(toks, p, end, true, &p, 0u)) {
            return false;
        }
        if (p < end && toks[p].kind == MB_TOK_COLON) {
            if (!match_frag_ty_rec(toks, p + 1u, end, &p, 0u)) {
                return false;
            }
        }
        if (p < end && toks[p].kind == MB_TOK_EQ) {
            if (!match_frag_expr_rec(toks, p + 1u, end, false, &p, 0u)) {
                return false;
            }
            if (p < end && toks[p].kind == MB_TOK_KW_ELSE) {
                if (!match_frag_block(toks, p + 1u, end, &p)) {
                    return false;
                }
            }
        }
        *out_next = p;
        return true;
    }
    /* Item statement */
    if (match_frag_item_rec(toks, p, end, out_next, 0u)) {
        return true;
    }
    /* Expression statement */
    return match_frag_expr_rec(toks, p, end, false, out_next, 0u);
}

static bool match_fragment(
    MbFragKind frag,
    const MbTok *toks,
    size_t pos,
    size_t end,
    bool next_is_lbrace,
    size_t *out_next
) {
    switch (frag) {
        case MB_FRAG_IDENT:     return match_frag_ident(toks, pos, end, out_next);
        case MB_FRAG_LIFETIME:  return match_frag_lifetime(toks, pos, end, out_next);
        case MB_FRAG_LITERAL:   return match_frag_literal(toks, pos, end, out_next);
        case MB_FRAG_TT:        return match_frag_tt(toks, pos, end, out_next);
        case MB_FRAG_BLOCK:     return match_frag_block(toks, pos, end, out_next);
        case MB_FRAG_VIS:       return match_frag_vis(toks, pos, end, out_next);
        case MB_FRAG_PATH:      return match_frag_path_rec(toks, pos, end, true, out_next, 0u);
        case MB_FRAG_META:      return match_frag_meta(toks, pos, end, out_next);
        case MB_FRAG_TY:        return match_frag_ty_rec(toks, pos, end, out_next, 0u);
        case MB_FRAG_PAT:       return match_frag_pat_rec(toks, pos, end, true, out_next, 0u);
        case MB_FRAG_PAT_PARAM: return match_frag_pat_rec(toks, pos, end, false, out_next, 0u);
        case MB_FRAG_EXPR:      return match_frag_expr_rec(toks, pos, end, next_is_lbrace, out_next, 0u);
        case MB_FRAG_STMT:      return match_frag_stmt(toks, pos, end, out_next);
        case MB_FRAG_ITEM:      return match_frag_item_rec(toks, pos, end, out_next, 0u);
        default:                return false;
    }
}

/* =========================================================================
 * Recursive Tree Bindings (MbBindVal / MbBindEnv) for Arbitrary Nesting
 * ========================================================================= */

typedef struct MbBindVal MbBindVal;

struct MbBindVal {
    bool is_seq;
    const MbTok *toks;   /* leaf slice (non-owning pointer into input stream) */
    size_t tok_count;
    MbBindVal *elems;    /* seq children */
    size_t elem_count;
    size_t elem_cap;
};

typedef struct MbBindEntry {
    const char *name;
    size_t name_len;
    uint32_t depth;
    MbBindVal root;
} MbBindEntry;

typedef struct MbBindEnv {
    MbBindEntry *entries;
    size_t count;
    size_t cap;
} MbBindEnv;

static void bind_val_free(MbBindVal *v) {
    size_t i;
    if (v->is_seq) {
        for (i = 0u; i < v->elem_count; i += 1u) {
            bind_val_free(&v->elems[i]);
        }
        free(v->elems);
        v->elems = NULL;
        v->elem_count = 0u;
        v->elem_cap = 0u;
    }
}

static bool bind_val_clone(const MbBindVal *src, MbBindVal *dst) {
    size_t i;
    memset(dst, 0, sizeof(*dst));
    dst->is_seq = src->is_seq;
    if (!src->is_seq) {
        dst->toks = src->toks;
        dst->tok_count = src->tok_count;
        return true;
    }
    if (src->elem_count == 0u) {
        return true;
    }
    dst->elems = (MbBindVal *)calloc(src->elem_count, sizeof(MbBindVal));
    if (dst->elems == NULL) {
        return false;
    }
    dst->elem_cap = src->elem_count;
    for (i = 0u; i < src->elem_count; i += 1u) {
        if (!bind_val_clone(&src->elems[i], &dst->elems[i])) {
            dst->elem_count = i;
            bind_val_free(dst);
            return false;
        }
        dst->elem_count = i + 1u;
    }
    return true;
}

static bool bind_val_push_elem(MbBindVal *seq, MbBindVal child) {
    if (seq->elem_count == seq->elem_cap) {
        MbBindVal *nelems = grow_array(seq->elems, &seq->elem_cap, 4u, sizeof(MbBindVal));
        if (nelems == NULL) {
            return false;
        }
        seq->elems = nelems;
    }
    seq->elems[seq->elem_count] = child;
    seq->elem_count += 1u;
    return true;
}

static void bind_env_init(MbBindEnv *env) {
    env->entries = NULL;
    env->count = 0u;
    env->cap = 0u;
}

static void bind_env_free(MbBindEnv *env) {
    size_t i;
    for (i = 0u; i < env->count; i += 1u) {
        bind_val_free(&env->entries[i].root);
    }
    free(env->entries);
    env->entries = NULL;
    env->count = 0u;
    env->cap = 0u;
}

static bool bind_env_clone(const MbBindEnv *src, MbBindEnv *dst) {
    size_t i;
    bind_env_init(dst);
    if (src->count == 0u) {
        return true;
    }
    dst->entries = (MbBindEntry *)calloc(src->count, sizeof(MbBindEntry));
    if (dst->entries == NULL) {
        return false;
    }
    dst->cap = src->count;
    for (i = 0u; i < src->count; i += 1u) {
        dst->entries[i].name = src->entries[i].name;
        dst->entries[i].name_len = src->entries[i].name_len;
        dst->entries[i].depth = src->entries[i].depth;
        if (!bind_val_clone(&src->entries[i].root, &dst->entries[i].root)) {
            dst->count = i;
            bind_env_free(dst);
            return false;
        }
        dst->count = i + 1u;
    }
    return true;
}

static MbBindEntry *bind_env_find(MbBindEnv *env, const char *name, size_t name_len) {
    size_t i;
    for (i = 0u; i < env->count; i += 1u) {
        if (str_eq_n(env->entries[i].name, env->entries[i].name_len, name, name_len)) {
            return &env->entries[i];
        }
    }
    return NULL;
}

static const MbBindEntry *bind_env_find_const(const MbBindEnv *env, const char *name, size_t name_len) {
    size_t i;
    for (i = 0u; i < env->count; i += 1u) {
        if (str_eq_n(env->entries[i].name, env->entries[i].name_len, name, name_len)) {
            return &env->entries[i];
        }
    }
    return NULL;
}

static MbBindEntry *bind_env_get_or_create(MbBindEnv *env, const char *name, size_t name_len, uint32_t depth) {
    MbBindEntry *e = bind_env_find(env, name, name_len);
    if (e != NULL) {
        return e;
    }
    if (env->count == env->cap) {
        MbBindEntry *nentries = grow_array(env->entries, &env->cap, 8u, sizeof(MbBindEntry));
        if (nentries == NULL) {
            return NULL;
        }
        env->entries = nentries;
    }
    e = &env->entries[env->count];
    memset(e, 0, sizeof(*e));
    e->name = name;
    e->name_len = name_len;
    e->depth = depth;
    e->root.is_seq = (depth > 0u);
    env->count += 1u;
    return e;
}

static bool bind_env_set_leaf(MbBindEnv *env, const char *name, size_t name_len,
                              const MbTok *toks, size_t tok_count) {
    MbBindEntry *e = bind_env_get_or_create(env, name, name_len, 0u);
    if (e == NULL) {
        return false;
    }
    bind_val_free(&e->root);
    e->depth = 0u;
    e->root.is_seq = false;
    e->root.toks = toks;
    e->root.tok_count = tok_count;
    return true;
}

/* Append a single iteration's sub-environment into outer repetition environment. */
static bool bind_env_merge_rep_iter(MbBindEnv *outer, const MbBindEnv *iter_env) {
    size_t i;
    for (i = 0u; i < iter_env->count; i += 1u) {
        const MbBindEntry *ie = &iter_env->entries[i];
        MbBindEntry *oe = bind_env_get_or_create(outer, ie->name, ie->name_len, ie->depth + 1u);
        MbBindVal copy;
        if (oe == NULL) {
            return false;
        }
        oe->root.is_seq = true;
        if (!bind_val_clone(&ie->root, &copy)) {
            return false;
        }
        if (!bind_val_push_elem(&oe->root, copy)) {
            bind_val_free(&copy);
            return false;
        }
    }
    return true;
}

/* Ensure every metavar declared inside a 0-iteration repetition exists as an empty SEQ. */
static bool bind_env_ensure_empty_rep_vars(MbBindEnv *env, const MbPatNode *rep_node) {
    size_t i;
    for (i = 0u; i < rep_node->rep_var_count; i += 1u) {
        const MbPatVarInfo *vi = &rep_node->rep_vars[i];
        MbBindEntry *e = bind_env_get_or_create(env, vi->name, vi->name_len, vi->rel_depth + 1u);
        if (e == NULL) {
            return false;
        }
        e->root.is_seq = true;
    }
    return true;
}

/* =========================================================================
 * Backtracking Pattern Matcher
 * ========================================================================= */

typedef struct MbMatchCtx {
    const MbTok *toks;
    uint32_t steps;
    uint32_t max_steps;
    bool step_limit_hit;
    bool depth_limit_hit;
    bool oom;
} MbMatchCtx;

static bool tok_lit_matches(const MbTok *pat_tok, const MbTok *in_tok) {
    if (pat_tok->kind != in_tok->kind) {
        return false;
    }
    return str_eq_n(pat_tok->text, pat_tok->text_len, in_tok->text, in_tok->text_len);
}

static bool match_pat_seq(
    MbMatchCtx *ctx,
    uint32_t depth,
    const MbPatNode *nodes,
    size_t idx,
    size_t count,
    size_t in_pos,
    size_t in_end,
    MbBindEnv *env,
    size_t *out_pos
);

static bool match_pat_rep(
    MbMatchCtx *ctx,
    uint32_t depth,
    const MbPatNode *nodes,
    size_t idx,
    size_t count,
    size_t in_pos,
    size_t in_end,
    MbBindEnv *env,
    size_t *out_pos
) {
    const MbPatNode *rep = &nodes[idx];
    typedef struct RepStep {
        size_t pos_after;
        MbBindEnv env_after;
    } RepStep;

    RepStep *steps = NULL;
    size_t step_count = 0u;
    size_t step_cap = 0u;
    size_t cur_pos = in_pos;
    MbBindEnv acc_env;
    size_t min_k = (rep->rep_kind == MB_REP_PLUS) ? 1u : 0u;
    size_t max_iters = (rep->rep_kind == MB_REP_OPT) ? 1u : SIZE_MAX;
    size_t k;
    bool matched = false;

    bind_env_init(&acc_env);
    if (!bind_env_clone(env, &acc_env)) {
        ctx->oom = true;
        return false;
    }
    if (!bind_env_ensure_empty_rep_vars(&acc_env, rep)) {
        ctx->oom = true;
        bind_env_free(&acc_env);
        return false;
    }

    /* Record k = 0 state */
    steps = (RepStep *)calloc(8u, sizeof(RepStep));
    if (steps == NULL) {
        ctx->oom = true;
        bind_env_free(&acc_env);
        return false;
    }
    step_cap = 8u;
    steps[0].pos_after = cur_pos;
    if (!bind_env_clone(&acc_env, &steps[0].env_after)) {
        ctx->oom = true;
        free(steps);
        bind_env_free(&acc_env);
        return false;
    }
    step_count = 1u;

    /* Greedily match as many iterations as possible */
    for (k = 0u; k < max_iters; k += 1u) {
        size_t iter_start = cur_pos;
        size_t iter_end = cur_pos;
        MbBindEnv iter_env;

        if (k > 0u && rep->has_sep) {
            if (iter_start >= in_end || !tok_lit_matches(&rep->sep_tok, &ctx->toks[iter_start])) {
                break;
            }
            iter_start += 1u;
        }

        bind_env_init(&iter_env);
        if (!match_pat_seq(ctx, depth + 1u, rep->children, 0u, rep->child_count,
                           iter_start, in_end, &iter_env, &iter_end)) {
            bind_env_free(&iter_env);
            if (ctx->step_limit_hit || ctx->depth_limit_hit || ctx->oom) {
                goto cleanup;
            }
            break;
        }
        /* Guard against zero-width infinite repetition (e.g. $($v:vis)*) */
        if (iter_end == cur_pos && !rep->has_sep) {
            bind_env_free(&iter_env);
            break;
        }

        if (!bind_env_merge_rep_iter(&acc_env, &iter_env)) {
            bind_env_free(&iter_env);
            ctx->oom = true;
            goto cleanup;
        }
        bind_env_free(&iter_env);
        cur_pos = iter_end;

        if (step_count == step_cap) {
            RepStep *nsteps = grow_array(steps, &step_cap, 8u, sizeof(RepStep));
            if (nsteps == NULL) {
                ctx->oom = true;
                goto cleanup;
            }
            steps = nsteps;
        }
        steps[step_count].pos_after = cur_pos;
        if (!bind_env_clone(&acc_env, &steps[step_count].env_after)) {
            ctx->oom = true;
            goto cleanup;
        }
        step_count += 1u;
    }

    /* Try matching the remainder of the pattern from longest match down to min_k */
    if (step_count > min_k) {
        size_t try_idx = step_count;
        while (try_idx > min_k) {
            MbBindEnv trial_env;
            size_t final_pos = 0u;
            try_idx -= 1u;

            bind_env_init(&trial_env);
            if (!bind_env_clone(&steps[try_idx].env_after, &trial_env)) {
                ctx->oom = true;
                goto cleanup;
            }
            if (match_pat_seq(ctx, depth + 1u, nodes, idx + 1u, count,
                              steps[try_idx].pos_after, in_end, &trial_env, &final_pos)) {
                bind_env_free(env);
                *env = trial_env;
                *out_pos = final_pos;
                matched = true;
                goto cleanup;
            }
            bind_env_free(&trial_env);
            if (ctx->step_limit_hit || ctx->depth_limit_hit || ctx->oom) {
                goto cleanup;
            }
        }
    }

cleanup:
    bind_env_free(&acc_env);
    for (k = 0u; k < step_count; k += 1u) {
        bind_env_free(&steps[k].env_after);
    }
    free(steps);
    return matched;
}

static bool match_pat_seq(
    MbMatchCtx *ctx,
    uint32_t depth,
    const MbPatNode *nodes,
    size_t idx,
    size_t count,
    size_t in_pos,
    size_t in_end,
    MbBindEnv *env,
    size_t *out_pos
) {
    if (depth > MB_ME_MAX_TREE_DEPTH) {
        ctx->depth_limit_hit = true;
        return false;
    }

    /* Long flat patterns need one frame. Only a group or backtracking
     * repetition must retain the caller's position during a match. */
    for (;; ++idx) {
        if (ctx->steps >= ctx->max_steps) {
            ctx->step_limit_hit = true;
            return false;
        }
        ctx->steps += 1u;
        if (idx == count) {
            *out_pos = in_pos;
            return true;
        }
        const MbPatNode *n = &nodes[idx];
        switch (n->kind) {
            case MB_PAT_LIT:
                if (in_pos >= in_end || !tok_lit_matches(&n->tok, &ctx->toks[in_pos])) {
                    return false;
                }
                in_pos += 1u;
                break;

            case MB_PAT_GROUP: {
                size_t close_idx;
                size_t inner_end = 0u;
                if (in_pos >= in_end || open_delim_to_enum(ctx->toks[in_pos].kind) != n->delim) {
                    return false;
                }
                close_idx = ctx->toks[in_pos].match_idx;
                if (close_idx == SIZE_MAX || close_idx >= in_end) {
                    return false;
                }
                if (!match_pat_seq(ctx, depth + 1u, n->children, 0u, n->child_count,
                                   in_pos + 1u, close_idx, env, &inner_end)) {
                    return false;
                }
                if (inner_end != close_idx) {
                    return false;
                }
                in_pos = close_idx + 1u;
                break;
            }

            case MB_PAT_METAVAR: {
                size_t frag_end = in_pos;
                bool next_is_lbrace = (idx + 1u < count &&
                                       ((nodes[idx + 1u].kind == MB_PAT_GROUP &&
                                         nodes[idx + 1u].delim == MB_DELIM_BRACE) ||
                                        (nodes[idx + 1u].kind == MB_PAT_LIT &&
                                         nodes[idx + 1u].tok.kind == MB_TOK_LBRACE)));
                if (!match_fragment(n->frag, ctx->toks, in_pos, in_end, next_is_lbrace, &frag_end)) {
                    return false;
                }
                if (!bind_env_set_leaf(env, n->var_name, n->var_name_len,
                                       frag_end == in_pos ? NULL : ctx->toks + in_pos,
                                       frag_end - in_pos)) {
                    ctx->oom = true;
                    return false;
                }
                in_pos = frag_end;
                break;
            }

            case MB_PAT_REP:
                return match_pat_rep(ctx, depth, nodes, idx, count, in_pos, in_end, env, out_pos);
        }
    }
}

/* =========================================================================
 * Template Transcriber (Lockstep Multi-Capture + Arbitrary Nesting + Hygiene)
 * ========================================================================= */

typedef struct MbNameRef {
    const char *name;
    size_t name_len;
} MbNameRef;

typedef struct MbNameRefVec {
    MbNameRef *items;
    size_t len;
    size_t cap;
} MbNameRefVec;

static bool name_ref_vec_add(MbNameRefVec *v, const char *name, size_t name_len) {
    size_t i;
    for (i = 0u; i < v->len; i += 1u) {
        if (str_eq_n(v->items[i].name, v->items[i].name_len, name, name_len)) {
            return true;
        }
    }
    if (v->len == v->cap) {
        MbNameRef *nitems = grow_array(v->items, &v->cap, 8u, sizeof(MbNameRef));
        if (nitems == NULL) {
            return false;
        }
        v->items = nitems;
    }
    v->items[v->len].name = name;
    v->items[v->len].name_len = name_len;
    v->len += 1u;
    return true;
}

static bool collect_tmpl_vars(const MbTmplNode *nodes, size_t count, MbNameRefVec *out) {
    size_t i;
    for (i = 0u; i < count; i += 1u) {
        if (nodes[i].kind == MB_TMPL_METAVAR) {
            if (!name_ref_vec_add(out, nodes[i].var_name, nodes[i].var_name_len)) {
                return false;
            }
        } else if (nodes[i].kind == MB_TMPL_GROUP || nodes[i].kind == MB_TMPL_REP) {
            if (!collect_tmpl_vars(nodes[i].children, nodes[i].child_count, out)) {
                return false;
            }
        }
    }
    return true;
}

static const MbBindVal *resolve_bind_at_stack(
    const MbBindEntry *entry,
    const size_t *idx_stack,
    uint32_t walk_depth
) {
    const MbBindVal *cur = &entry->root;
    uint32_t d;
    for (d = 0u; d < walk_depth; d += 1u) {
        if (!cur->is_seq || idx_stack[d] >= cur->elem_count) {
            return NULL;
        }
        cur = &cur->elems[idx_stack[d]];
    }
    return cur;
}

static bool output_room(const MbTokStream *out, size_t count, uint32_t limit,
                        MbSpan span, MbMeError *err) {
    if (count != 0u && (out->len >= limit || count > limit - out->len)) {
        err_set(err, MB_ME_ERR_TOKEN_LIMIT, span,
                "macro expansion exceeded token limit (%lu)", (unsigned long)limit);
        return false;
    }
    return true;
}

static bool transcribe_nodes(
    const MbMeMacroDef *def,
    const MbTmplNode *nodes,
    size_t count,
    const MbBindEnv *env,
    size_t *idx_stack,
    uint32_t stack_depth,
    MbSpan call_span,
    uint32_t call_scope,
    uint32_t max_tokens,
    MbTokStream *out,
    MbMeError *err
) {
    size_t i;
    for (i = 0u; i < count; i += 1u) {
        const MbTmplNode *n = &nodes[i];
        /* A repetition or visibility capture may emit nothing at the limit. */
        if (n->kind != MB_TMPL_REP && n->kind != MB_TMPL_METAVAR &&
            !output_room(out, n->kind == MB_TMPL_GROUP ? 2u : 1u, max_tokens, call_span, err)) {
            return false;
        }

        switch (n->kind) {
            case MB_TMPL_LIT: {
                MbTok t = n->tok;
                t.span = call_span;
                t.hygiene_scope = call_scope;
                t.flags |= MB_TOK_FLAG_SYNTHETIC;
                if (!stream_push_owned(out, t)) {
                    err_set(err, MB_ME_ERR_OOM, call_span, "out of memory transcribing literal");
                    return false;
                }
                break;
            }

            case MB_TMPL_DOLLAR:
                if (!stream_push_syn_cstr(out, MB_TOK_DOLLAR, "$", call_span, call_scope)) {
                    err_set(err, MB_ME_ERR_OOM, call_span, "out of memory");
                    return false;
                }
                break;

            case MB_TMPL_CRATE:
                if (def->defining_crate != NULL && def->defining_crate_len > 0u &&
                    !str_eq_cstr(def->defining_crate, def->defining_crate_len, "crate")) {
                    if (!stream_push_syn(out, MB_TOK_IDENT, def->defining_crate,
                                         def->defining_crate_len, call_span, call_scope,
                                         MB_TOK_FLAG_NONE)) {
                        err_set(err, MB_ME_ERR_OOM, call_span, "out of memory");
                        return false;
                    }
                } else {
                    if (!stream_push_syn_cstr(out, MB_TOK_KW_CRATE, "crate", call_span, call_scope)) {
                        err_set(err, MB_ME_ERR_OOM, call_span, "out of memory");
                        return false;
                    }
                }
                break;

            case MB_TMPL_METAVAR: {
                const MbBindEntry *e = bind_env_find_const(env, n->var_name, n->var_name_len);
                const MbBindVal *leaf;
                size_t j;
                if (e == NULL) {
                    err_set(err, MB_ME_ERR_UNBOUND_METAVAR, call_span,
                            "unbound macro metavariable '$%.*s'",
                            clamp_fmt_len(n->var_name_len), n->var_name);
                    return false;
                }
                if (stack_depth < e->depth) {
                    err_set(err, MB_ME_ERR_LOCKSTEP_MISMATCH, call_span,
                            "metavariable '$%.*s' is still repeating at depth %lu",
                            clamp_fmt_len(n->var_name_len), n->var_name, (unsigned long)e->depth);
                    return false;
                }
                leaf = resolve_bind_at_stack(e, idx_stack, e->depth);
                if (leaf == NULL || leaf->is_seq) {
                    err_set(err, MB_ME_ERR_LOCKSTEP_MISMATCH, call_span,
                            "metavariable '$%.*s' did not resolve to leaf tokens",
                            clamp_fmt_len(n->var_name_len), n->var_name);
                    return false;
                }
                if (!output_room(out, leaf->tok_count, max_tokens, call_span, err)) {
                    return false;
                }
                /* Preserve original call-site hygiene_scope on captured tokens! */
                for (j = 0u; j < leaf->tok_count; j += 1u) {
                    if (!stream_push_owned(out, leaf->toks[j])) {
                        err_set(err, MB_ME_ERR_OOM, call_span, "out of memory");
                        return false;
                    }
                }
                break;
            }

            case MB_TMPL_GROUP:
                if (!stream_push_syn_cstr(out, delim_open_tok_kind(n->delim),
                                          delim_open_str(n->delim), call_span, call_scope)) {
                    err_set(err, MB_ME_ERR_OOM, call_span, "out of memory");
                    return false;
                }
                if (!transcribe_nodes(def, n->children, n->child_count, env, idx_stack, stack_depth,
                                      call_span, call_scope, max_tokens, out, err)) {
                    return false;
                }
                if (!output_room(out, 1u, max_tokens, call_span, err)) {
                    return false;
                }
                if (!stream_push_syn_cstr(out, delim_close_tok_kind(n->delim),
                                          delim_close_str(n->delim), call_span, call_scope)) {
                    err_set(err, MB_ME_ERR_OOM, call_span, "out of memory");
                    return false;
                }
                break;

            case MB_TMPL_REP: {
                MbNameRefVec refs;
                size_t r;
                bool has_len = false;
                size_t rep_len = 0u;
                size_t iter;

                if (stack_depth >= 32u) {
                    err_set(err, MB_ME_ERR_RECURSION_LIMIT, call_span,
                            "template repetition nesting exceeds 32 levels");
                    return false;
                }
                memset(&refs, 0, sizeof(refs));
                if (!collect_tmpl_vars(n->children, n->child_count, &refs)) {
                    free(refs.items);
                    err_set(err, MB_ME_ERR_OOM, call_span, "out of memory");
                    return false;
                }
                for (r = 0u; r < refs.len; r += 1u) {
                    const MbBindEntry *e = bind_env_find_const(env, refs.items[r].name, refs.items[r].name_len);
                    if (e == NULL) {
                        err_set(err, MB_ME_ERR_UNBOUND_METAVAR, call_span,
                                "unbound metavariable '$%.*s' in repetition",
                                clamp_fmt_len(refs.items[r].name_len), refs.items[r].name);
                        free(refs.items);
                        return false;
                    }
                    if (e->depth >= stack_depth + 1u) {
                        const MbBindVal *seq = resolve_bind_at_stack(e, idx_stack, stack_depth);
                        if (seq == NULL || !seq->is_seq) {
                            err_set(err, MB_ME_ERR_LOCKSTEP_MISMATCH, call_span,
                                    "internal repetition shape error for '$%.*s'",
                                    clamp_fmt_len(refs.items[r].name_len), refs.items[r].name);
                            free(refs.items);
                            return false;
                        }
                        if (!has_len) {
                            rep_len = seq->elem_count;
                            has_len = true;
                        } else if (seq->elem_count != rep_len) {
                            err_set(err, MB_ME_ERR_LOCKSTEP_MISMATCH, call_span,
                                    "lockstep repetition mismatch: '$%.*s' has %lu elements, expected %lu",
                                    clamp_fmt_len(refs.items[r].name_len), refs.items[r].name,
                                    (unsigned long)seq->elem_count, (unsigned long)rep_len);
                            free(refs.items);
                            return false;
                        }
                    }
                }
                free(refs.items);

                if (!has_len) {
                    err_set(err, MB_ME_ERR_LOCKSTEP_MISMATCH, call_span,
                            "template repetition contains no metavariable repeating at depth %lu",
                            (unsigned long)stack_depth + 1u);
                    return false;
                }
                if (n->rep_kind == MB_REP_OPT && rep_len > 1u) {
                    err_set(err, MB_ME_ERR_LOCKSTEP_MISMATCH, call_span,
                            "'?' template repetition received %lu elements (max 1)",
                            (unsigned long)rep_len);
                    return false;
                }

                for (iter = 0u; iter < rep_len; iter += 1u) {
                    if (iter > 0u && n->has_sep) {
                        MbTok sep = n->sep_tok;
                        if (!output_room(out, 1u, max_tokens, call_span, err)) {
                            return false;
                        }
                        sep.span = call_span;
                        sep.hygiene_scope = call_scope;
                        sep.flags |= MB_TOK_FLAG_SYNTHETIC;
                        if (!stream_push_owned(out, sep)) {
                            err_set(err, MB_ME_ERR_OOM, call_span, "out of memory");
                            return false;
                        }
                    }
                    idx_stack[stack_depth] = iter;
                    if (!transcribe_nodes(def, n->children, n->child_count, env, idx_stack,
                                          stack_depth + 1u, call_span, call_scope, max_tokens,
                                          out, err)) {
                        return false;
                    }
                }
                break;
            }
        }
    }
    return true;
}

/* =========================================================================
 * Built-in cfg!(...) Evaluator
 * ========================================================================= */

static bool eval_cfg_predicate(MbMacroExpander *me, const MbTok *toks, size_t len, size_t *pos_io, bool *out_val);

static bool lookup_cfg_flag_or_kv(
    MbMacroExpander *me,
    const char *key,
    size_t key_len,
    const char *val,
    size_t val_len
) {
    size_t i;
    if (me->cfg_fn != NULL) {
        return me->cfg_fn(me->cfg_ud, key, key_len, val, val_len);
    }
    for (i = 0u; i < me->cfg_count; i += 1u) {
        const MbMeKvEntry *e = &me->cfg_entries[i];
        if (!str_eq_n(e->key, e->key_len, key, key_len)) {
            continue;
        }
        if (val == NULL && e->val == NULL) {
            return true;
        }
        if (val != NULL && e->val != NULL && str_eq_n(e->val, e->val_len, val, val_len)) {
            return true;
        }
    }
    return false;
}

static bool eval_cfg_predicate(MbMacroExpander *me, const MbTok *toks, size_t len, size_t *pos_io, bool *out_val) {
    size_t p = *pos_io;
    if (p >= len) {
        err_set(&me->last_error, MB_ME_ERR_BUILTIN_ARGS, (MbSpan){0u, 0u, 0u, 0u},
                "empty cfg!(...) predicate");
        return false;
    }

    if (toks[p].kind == MB_TOK_KW_TRUE) {
        *pos_io = p + 1u;
        *out_val = true;
        return true;
    }
    if (toks[p].kind == MB_TOK_KW_FALSE) {
        *pos_io = p + 1u;
        *out_val = false;
        return true;
    }

    if (toks[p].kind != MB_TOK_IDENT) {
        err_set(&me->last_error, MB_ME_ERR_BUILTIN_ARGS, toks[p].span,
                "expected identifier in cfg!(...) predicate, got '%.*s'",
                clamp_fmt_len(toks[p].text_len), toks[p].text);
        return false;
    }

    /* all(...), any(...), not(...) */
    if (p + 1u < len && toks[p + 1u].kind == MB_TOK_LPAREN) {
        size_t close_idx = toks[p + 1u].match_idx;
        if (close_idx == SIZE_MAX || close_idx >= len) {
            err_set(&me->last_error, MB_ME_ERR_UNBALANCED_DELIM, toks[p + 1u].span,
                    "unclosed '(' in cfg!(...)");
            return false;
        }
        if (str_eq_cstr(toks[p].text, toks[p].text_len, "not")) {
            size_t sub_p = p + 2u;
            bool sub_v = false;
            if (!eval_cfg_predicate(me, toks, close_idx, &sub_p, &sub_v)) {
                return false;
            }
            if (sub_p < close_idx && toks[sub_p].kind == MB_TOK_COMMA) {
                sub_p += 1u;
            }
            if (sub_p != close_idx) {
                err_set(&me->last_error, MB_ME_ERR_BUILTIN_ARGS, toks[sub_p].span,
                        "unexpected trailing token in cfg!(not(...))");
                return false;
            }
            *pos_io = close_idx + 1u;
            *out_val = !sub_v;
            return true;
        }
        if (str_eq_cstr(toks[p].text, toks[p].text_len, "all") ||
            str_eq_cstr(toks[p].text, toks[p].text_len, "any")) {
            bool is_all = str_eq_cstr(toks[p].text, toks[p].text_len, "all");
            bool acc = is_all;
            size_t sub_p = p + 2u;
            while (sub_p < close_idx) {
                bool sub_v = false;
                if (!eval_cfg_predicate(me, toks, close_idx, &sub_p, &sub_v)) {
                    return false;
                }
                acc = is_all ? (acc && sub_v) : (acc || sub_v);
                if (sub_p < close_idx) {
                    if (toks[sub_p].kind != MB_TOK_COMMA) {
                        err_set(&me->last_error, MB_ME_ERR_BUILTIN_ARGS, toks[sub_p].span,
                                "expected ',' in cfg!(all/any(...))");
                        return false;
                    }
                    sub_p += 1u;
                }
            }
            *pos_io = close_idx + 1u;
            *out_val = acc;
            return true;
        }
        err_set(&me->last_error, MB_ME_ERR_BUILTIN_ARGS, toks[p].span,
                "unknown cfg!(...) combinator '%.*s'",
                clamp_fmt_len(toks[p].text_len), toks[p].text);
        return false;
    }

    /* key = "value" */
    if (p + 2u < len && toks[p + 1u].kind == MB_TOK_EQ && toks[p + 2u].kind == MB_TOK_STRING) {
        const char *val_s = toks[p + 2u].str_val != NULL ? toks[p + 2u].str_val : "";
        size_t val_len = toks[p + 2u].str_val_len;
        *out_val = lookup_cfg_flag_or_kv(me, toks[p].text, toks[p].text_len, val_s, val_len);
        *pos_io = p + 3u;
        return true;
    }

    /* bare flag */
    *out_val = lookup_cfg_flag_or_kv(me, toks[p].text, toks[p].text_len, NULL, 0u);
    *pos_io = p + 1u;
    return true;
}

/* Defaults are non-null. A failed void setter leaves its field pending
 * until that specific context string is successfully set again. */
static bool context_ready(MbMacroExpander *me) {
    if (me->crate_name == NULL || me->file_name == NULL || me->module_path == NULL) {
        err_set(&me->last_error, MB_ME_ERR_OOM, (MbSpan){0}, "out of memory setting source context");
        return false;
    }
    return true;
}

bool mb_me_eval_cfg(MbMacroExpander *me, const MbTok *toks, size_t len, bool *out_result) {
    size_t pos = 0u;
    err_clear(&me->last_error);
    if (!context_ready(me)) {
        return false;
    }
    if (out_result == NULL) {
        err_set(&me->last_error, MB_ME_ERR_BUILTIN_ARGS, (MbSpan){0}, "missing cfg result storage");
        return false;
    }
    if (!validate_tok_slice(toks, len, &me->last_error) ||
        !eval_cfg_predicate(me, toks, len, &pos, out_result)) {
        return false;
    }
    if (pos < len && toks[pos].kind == MB_TOK_COMMA) {
        pos += 1u;
    }
    if (pos != len) {
        err_set(&me->last_error, MB_ME_ERR_BUILTIN_ARGS, toks[pos].span,
                "unexpected trailing tokens in cfg!(...)");
        return false;
    }
    return true;
}

/* =========================================================================
 * Built-in Macro Implementations
 * ========================================================================= */

static bool expand_slice(
    MbMacroExpander *me,
    const MbTok *toks,
    size_t len,
    MbTokStream *out,
    uint32_t depth
);

/* Split top-level comma-separated argument slices (ignoring nested delimiters). */
typedef struct MbArgSlice {
    size_t start;
    size_t end;
} MbArgSlice;

static bool split_top_level_delim(
    const MbTok *toks,
    size_t len,
    MbTokKind sep_kind,
    MbArgSlice **out_slices,
    size_t *out_count
) {
    MbArgSlice *slices = NULL;
    size_t count = 0u;
    size_t cap = 0u;
    size_t seg_start = 0u;
    size_t i = 0u;

    *out_slices = NULL;
    *out_count = 0u;
    if (len == 0u) {
        return true;
    }

    while (i <= len) {
        if (i == len || toks[i].kind == sep_kind) {
            /* Skip empty trailing segment after a trailing comma */
            if (!(i == len && seg_start == len && sep_kind == MB_TOK_COMMA)) {
                if (count == cap) {
                    MbArgSlice *ns = grow_array(slices, &cap, 8u, sizeof(MbArgSlice));
                    if (ns == NULL) {
                        free(slices);
                        return false;
                    }
                    slices = ns;
                }
                slices[count].start = seg_start;
                slices[count].end = i;
                count += 1u;
            }
            seg_start = i + 1u;
            i += 1u;
        } else if (is_open_delim_kind(toks[i].kind) &&
                   toks[i].match_idx != SIZE_MAX && toks[i].match_idx < len) {
            i = toks[i].match_idx + 1u;
        } else {
            i += 1u;
        }
    }

    *out_slices = slices;
    *out_count = count;
    return true;
}

static bool lookup_env_val(
    MbMacroExpander *me,
    const char *name,
    size_t name_len,
    const char **out_val,
    size_t *out_len
) {
    size_t i;
    if (me->env_fn != NULL) {
        return me->env_fn(me->env_ud, name, name_len, out_val, out_len);
    }
    for (i = 0u; i < me->env_count; i += 1u) {
        if (str_eq_n(me->env_entries[i].key, me->env_entries[i].key_len, name, name_len)) {
            *out_val = me->env_entries[i].val;
            *out_len = me->env_entries[i].val_len;
            return true;
        }
    }
    return false;
}

static const char *resolve_include_path(MbMacroExpander *me, const char *path, size_t path_len) {
    const char *slash = NULL;
    size_t dir_len = 0u;
    char *resolved;

    if (path_len == 0u || memchr(path, '\0', path_len) != NULL) {
        return NULL;
    }
    if (path[0] != '/' && me->file_name != NULL && me->file_name[0] != '<') {
        slash = strrchr(me->file_name, '/');
        if (slash != NULL) {
            dir_len = (size_t)(slash - me->file_name) + 1u;
        }
    }
    if (path_len >= SIZE_MAX - dir_len) {
        return NULL;
    }
    resolved = (char *)pool_alloc(&me->pool, dir_len + path_len + 1u);
    if (resolved != NULL) {
        if (dir_len > 0u) {
            memcpy(resolved, me->file_name, dir_len);
        }
        memcpy(resolved + dir_len, path, path_len);
        resolved[dir_len + path_len] = '\0';
    }
    return resolved;
}

static bool read_include_file(MbMacroExpander *me, const char *path,
                              const char **out_data, size_t *out_len) {
    const size_t limit = 16u * 1024u * 1024u;
    char block[4096];
    MbBuf buf;
    size_t n;
    bool ok;
    FILE *file = fopen(path, "rb");

    if (file == NULL) {
        return false;
    }
    buf_init(&buf);
    while ((n = fread(block, 1u, sizeof(block), file)) != 0u) {
        if (n > limit - buf.len) {
            break;
        }
        buf_push_mem(&buf, block, n);
        if (buf.oom) {
            break;
        }
    }
    ok = n == 0u && feof(file) && !ferror(file);
    if (fclose(file) != 0) {
        ok = false;
    }
    if (ok) {
        *out_data = pool_dup_n(&me->pool, buf.data, buf.len);
        *out_len = buf.len;
        ok = *out_data != NULL;
    }
    buf_free(&buf);
    return ok;
}

static bool lookup_include_data(
    MbMacroExpander *me,
    const char *path,
    size_t path_len,
    const char **out_data,
    size_t *out_len,
    const char **out_path
) {
    size_t i;
    for (i = 0u; i < me->vfile_count; i += 1u) {
        if (str_eq_n(me->vfiles[i].key, me->vfiles[i].key_len, path, path_len)) {
            *out_data = me->vfiles[i].val;
            *out_len = me->vfiles[i].val_len;
            goto provided;
        }
    }
    if (me->include_fn != NULL) {
        if (me->include_fn(me->include_ud, me->file_name, path, path_len, out_data, out_len)) {
            goto provided;
        }
        return false;
    }
    if (me->file_name == NULL || me->file_name[0] == '\0' || me->file_name[0] == '<') {
        return false;
    }
    {
        const char *resolved = resolve_include_path(me, path, path_len);
        if (resolved == NULL || !read_include_file(me, resolved, out_data, out_len)) {
            return false;
        }
        if (out_path != NULL) {
            *out_path = resolved;
        }
    }
    return true;

provided:
    if (out_path != NULL) {
        *out_path = resolve_include_path(me, path, path_len);
    }
    return true;
}

/* Format numeric literal for concat!(...) (strips type suffix & underscores; converts radix). */
static bool concat_push_number(MbBuf *b, const MbTok *tok, MbMeError *err) {
    const char *s = tok->text;
    size_t len = tok->text_len;
    size_t end = len;
    uint32_t words[4] = {0u};
    bool has_digit = false;
    size_t pos;
    uint64_t base = 10u;
    size_t start = 0u;

    /* Check prefix */
    if (len >= 2u && s[0] == '0') {
        if (s[1] == 'x' || s[1] == 'X') { base = 16u; start = 2u; }
        else if (s[1] == 'b' || s[1] == 'B') { base = 2u; start = 2u; }
        else if (s[1] == 'o' || s[1] == 'O') { base = 8u; start = 2u; }
    }

    if (base == 10u && (tok->flags & MB_TOK_FLAG_FLOAT) != 0u &&
        len != 0u && ch_is_digit((unsigned char)s[0])) {
        size_t i;
        /* Strip trailing f32 / f64 */
        if (end >= 3u && (str_eq_cstr(s + end - 3u, 3u, "f32") ||
                          str_eq_cstr(s + end - 3u, 3u, "f64"))) {
            end -= 3u;
        }
        for (i = 0u; i < end; i += 1u) {
            if (s[i] != '_') {
                buf_push_char(b, s[i]);
            }
        }
        return true;
    }

    for (pos = start; pos < len; ++pos) {
        int digit;
        uint64_t carry;
        size_t j;
        if (s[pos] == '_') {
            continue;
        }
        if (s[pos] == 'u' || s[pos] == 'i') {
            const char *width = s + pos + 1u;
            size_t n = len - pos - 1u;
            if (str_eq_cstr(width, n, "8") || str_eq_cstr(width, n, "16") ||
                str_eq_cstr(width, n, "32") || str_eq_cstr(width, n, "64") ||
                str_eq_cstr(width, n, "128") || str_eq_cstr(width, n, "size")) {
                break;
            }
        }
        digit = ch_hex_val((unsigned char)s[pos]);
        if (digit < 0 || (uint64_t)digit >= base) {
            err_set(err, MB_ME_ERR_BUILTIN_ARGS, tok->span, "invalid integer in concat!");
            return false;
        }
        has_digit = true;
        carry = (uint64_t)digit;
        for (j = 0u; j < 4u; ++j) {
            carry += words[j] * base;
            words[j] = (uint32_t)carry;
            carry >>= 32;
        }
        if (carry != 0u) {
            err_set(err, MB_ME_ERR_BUILTIN_ARGS, tok->span, "integer in concat! exceeds u128");
            return false;
        }
    }
    if (!has_digit) {
        err_set(err, MB_ME_ERR_BUILTIN_ARGS, tok->span, "missing digits in concat! integer");
        return false;
    }
    buf_push_u128(b, words);
    return true;
}

static bool concat_push_byte(MbBuf *buf, const MbTok *tok) {
    size_t i = 0u;
    unsigned int base = 10u;
    unsigned int value = 0u;
    bool has_digit = false;

    if (tok->kind == MB_TOK_CHAR && (tok->flags & MB_TOK_FLAG_BYTE) != 0u &&
        tok->str_val_len == 1u) {
        buf_push_char(buf, tok->str_val[0]);
        return true;
    }
    if (tok->kind != MB_TOK_INT || (tok->flags & MB_TOK_FLAG_FLOAT) != 0u) {
        return false;
    }
    if (tok->text_len >= 2u && tok->text[0] == '0') {
        switch (tok->text[1]) {
            case 'x': case 'X': base = 16u; i = 2u; break;
            case 'o': case 'O': base = 8u; i = 2u; break;
            case 'b': case 'B': base = 2u; i = 2u; break;
            default: break;
        }
    }
    for (; i < tok->text_len; i += 1u) {
        int digit = ch_hex_val((unsigned char)tok->text[i]);
        if (tok->text[i] == '_') {
            continue;
        }
        if (digit < 0 || (unsigned int)digit >= base) {
            break;
        }
        has_digit = true;
        value = value * base + (unsigned int)digit;
        if (value > 255u) {
            return false;
        }
    }
    if (!has_digit || (i != tok->text_len &&
                       !str_eq_cstr(tok->text + i, tok->text_len - i, "u8"))) {
        return false;
    }
    buf_push_char(buf, (char)(unsigned char)value);
    return true;
}

static bool concat_push_byte_arg(MbBuf *buf, const MbTok *toks, size_t start, size_t end) {
    size_t i;
    if (start == end) {
        return false;
    }
    if (end - start == 1u) {
        if (toks[start].kind == MB_TOK_BYTE_STRING) {
            buf_push_mem(buf, toks[start].str_val, toks[start].str_val_len);
            return true;
        }
        return concat_push_byte(buf, &toks[start]);
    }
    if (toks[start].kind != MB_TOK_LBRACKET || toks[start].match_idx != end - 1u) {
        return false;
    }
    for (i = start + 1u; i < end - 1u; i += 1u) {
        if (!concat_push_byte(buf, &toks[i])) {
            return false;
        }
        i += 1u;
        if (i < end - 1u && toks[i].kind != MB_TOK_COMMA) {
            return false;
        }
    }
    return true;
}

static bool format_offset_field(MbBuf *buf, const MbTok *toks, size_t start, size_t end) {
    size_t i;
    bool want_field = true;
    for (i = start; i < end; i += 1u) {
        const MbTok *tok = &toks[i];
        size_t skip = 0u;
        if (want_field && tok->kind == MB_TOK_IDENT) {
            skip = (tok->flags & MB_TOK_FLAG_RAW) != 0u ? 2u : 0u;
        } else if (want_field && tok->kind == MB_TOK_INT) {
            size_t j;
            /* The lexer can combine two adjacent tuple indices as a float token. */
            for (j = 0u; j < tok->text_len; j += 1u) {
                if (tok->text[j] == '.' && j > 0u && j + 1u < tok->text_len) { continue; }
                if (!ch_is_digit((unsigned char)tok->text[j]) ||
                    (tok->text[j] == '0' && (j == 0u || tok->text[j - 1u] == '.') &&
                     j + 1u < tok->text_len && tok->text[j + 1u] != '.')) {
                    return false;
                }
            }
        } else if (want_field || tok->kind != MB_TOK_DOT) {
            return false;
        }
        if (tok->text_len <= skip) {
            return false;
        }
        buf_push_mem(buf, tok->text + skip, tok->text_len - skip);
        want_field = !want_field;
    }
    return !want_field;
}

static bool rebase_tok_slice(const MbTok *base, size_t start, size_t end, MbTokStream *out) {
    size_t k;
    mb_tok_stream_init(out);
    for (k = start; k < end; k += 1u) {
        MbTok t = base[k];
        if (t.match_idx != SIZE_MAX) {
            if (t.match_idx >= start && t.match_idx < end) {
                t.match_idx -= start;
            } else {
                t.match_idx = SIZE_MAX;
            }
        }
        if (!stream_push_raw(out, t)) {
            mb_tok_stream_free(out);
            return false;
        }
    }
    return true;
}

static bool expand_subslice(
    MbMacroExpander *me,
    const MbTok *base,
    size_t start,
    size_t end,
    MbTokStream *out,
    uint32_t depth
) {
    MbTokStream sub;
    bool ok;
    if (start >= end) {
        return true;
    }
    if (!rebase_tok_slice(base, start, end, &sub)) {
        err_set(&me->last_error, MB_ME_ERR_OOM, base[start].span, "out of memory");
        return false;
    }
    ok = expand_slice(me, sub.items, sub.len, out, depth);
    mb_tok_stream_free(&sub);
    return ok;
}

/* A push can fail on the token budget before any allocation is attempted. */
static void builtin_oom(MbMacroExpander *me, MbSpan span) {
    if (me->last_error.kind == MB_ME_OK) {
        err_set(&me->last_error, MB_ME_ERR_OOM, span, "out of memory");
    }
}

static bool emit_syn(MbMacroExpander *me, MbTokStream *out, MbTokKind kind,
                     const char *text, size_t len, MbSpan span, uint32_t scope, uint32_t flags) {
    return output_room(out, 1u, me->max_output_tokens, span, &me->last_error) &&
           stream_push_syn(out, kind, text, len, span, scope, flags);
}

static bool emit_tok(MbMacroExpander *me, MbTokStream *out, MbTokKind kind,
                     const char *text, MbSpan span, uint32_t scope) {
    return emit_syn(me, out, kind, text, strlen(text), span, scope, MB_TOK_FLAG_NONE);
}

static bool emit_str(MbMacroExpander *me, MbTokStream *out, const char *raw,
                     size_t len, bool is_byte, MbSpan span, uint32_t scope) {
    return output_room(out, 1u, me->max_output_tokens, span, &me->last_error) &&
           stream_push_str_lit(out, raw, len, is_byte, span, scope);
}

static bool push_tokens_slice(MbMacroExpander *me, MbTokStream *out,
                              const MbTok *toks, size_t start, size_t end) {
    size_t i;
    if (start < end && !output_room(out, end - start, me->max_output_tokens,
                                   toks[start].span, &me->last_error)) {
        return false;
    }
    for (i = start; i < end; i += 1u) {
        if (!stream_push_owned(out, toks[i])) {
            return false;
        }
    }
    return true;
}

/* Helper to emit a ::-separated path like `::core::option::Option::Some` */
static bool emit_path_cstrs(MbMacroExpander *me, MbTokStream *out, bool leading_cc,
                            const char *const *segs, size_t count, MbSpan sp, uint32_t scope) {
    size_t i;
    if (leading_cc) {
        if (!emit_tok(me, out, MB_TOK_COLONCOLON, "::", sp, scope)) {
            return false;
        }
    }
    for (i = 0u; i < count; i += 1u) {
        if (i > 0u) {
            if (!emit_tok(me, out, MB_TOK_COLONCOLON, "::", sp, scope)) {
                return false;
            }
        }
        if (!emit_tok(me, out, MB_TOK_IDENT, segs[i], sp, scope)) {
            return false;
        }
    }
    return true;
}

/* Format_args! skeleton: splits static literal pieces & format arguments (including {ident} captures) */
static bool builtin_format_args(
    MbMacroExpander *me,
    const MbTok *args,
    size_t arg_len,
    bool append_newline,
    MbSpan call_span,
    uint32_t call_scope,
    MbTokStream *out,
    uint32_t depth
) {
    MbTokStream expanded_args;
    MbArgSlice *slices = NULL;
    size_t slice_count = 0u;
    const char *fmt_str;
    size_t fmt_len;
    MbBuf full_fmt;
    size_t pos = 0u;

    typedef struct FmtArgSpec {
        const char *helper;      /* "new_display", "new_debug", "new_lower_hex", etc. */
        bool is_inline_ident;
        const char *ident_ptr;
        size_t ident_len;
        size_t expr_start;
        size_t expr_end;
    } FmtArgSpec;

    typedef struct FmtPiece {
        char *data;
        size_t len;
    } FmtPiece;

    FmtPiece *pieces = NULL;
    size_t piece_count = 0u;
    size_t piece_cap = 0u;
    FmtArgSpec *specs = NULL;
    size_t spec_count = 0u;
    size_t spec_cap = 0u;
    size_t next_pos_arg = 1u; /* index into slices (0 is fmt string) */
    MbBuf cur_piece;
    bool ok = false;
    size_t i;

    mb_tok_stream_init(&expanded_args);
    buf_init(&full_fmt);
    buf_init(&cur_piece);

    /* Eagerly expand macro calls inside arguments (e.g. concat! in format string) */
    if (!expand_slice(me, args, arg_len, &expanded_args, depth + 1u)) {
        goto cleanup;
    }
    if (!mb_tok_stream_link_delims(&expanded_args, &me->last_error)) {
        goto cleanup;
    }
    if (!split_top_level_delim(expanded_args.items, expanded_args.len, MB_TOK_COMMA, &slices, &slice_count)) {
        builtin_oom(me, call_span);
        goto cleanup;
    }
    if (slice_count == 0u || slices[0].end - slices[0].start != 1u ||
        expanded_args.items[slices[0].start].kind != MB_TOK_STRING) {
        err_set(&me->last_error, MB_ME_ERR_BUILTIN_ARGS, call_span,
                "format_args! expects a string literal as its first argument");
        goto cleanup;
    }

    fmt_str = expanded_args.items[slices[0].start].str_val;
    fmt_len = expanded_args.items[slices[0].start].str_val_len;
    if (fmt_str == NULL) {
        fmt_str = "";
        fmt_len = 0u;
    }
    buf_push_mem(&full_fmt, fmt_str, fmt_len);
    if (append_newline) {
        buf_push_char(&full_fmt, '\n');
    }
    if (full_fmt.oom) {
        builtin_oom(me, call_span);
        goto cleanup;
    }

    /* Parse format string into pieces & argument specs */
    while (pos < full_fmt.len) {
        char c = full_fmt.data[pos];
        if (c == '{') {
            if (pos + 1u < full_fmt.len && full_fmt.data[pos + 1u] == '{') {
                buf_push_char(&cur_piece, '{');
                pos += 2u;
                continue;
            }
            /* Flush current piece */
            {
                char *pdup = (char *)malloc(cur_piece.len + 1u);
                if (pdup == NULL) {
                    builtin_oom(me, call_span);
                    goto cleanup;
                }
                if (cur_piece.len > 0u) {
                    memcpy(pdup, cur_piece.data, cur_piece.len);
                }
                pdup[cur_piece.len] = '\0';
                if (piece_count == piece_cap) {
                    FmtPiece *np = grow_array(pieces, &piece_cap, 8u, sizeof(FmtPiece));
                    if (np == NULL) {
                        free(pdup);
                        builtin_oom(me, call_span);
                        goto cleanup;
                    }
                    pieces = np;
                }
                pieces[piece_count].data = pdup;
                pieces[piece_count].len = cur_piece.len;
                piece_count += 1u;
                cur_piece.len = 0u;
            }
            /* Parse placeholder {...} */
            {
                size_t ph_start = pos + 1u;
                size_t ph_end = ph_start;
                size_t colon_pos = SIZE_MAX;
                FmtArgSpec spec;
                memset(&spec, 0, sizeof(spec));
                spec.helper = "new_display";

                while (ph_end < full_fmt.len && full_fmt.data[ph_end] != '}') {
                    if (full_fmt.data[ph_end] == ':' && colon_pos == SIZE_MAX) {
                        colon_pos = ph_end;
                    }
                    ph_end += 1u;
                }
                if (ph_end >= full_fmt.len) {
                    err_set(&me->last_error, MB_ME_ERR_BUILTIN_ARGS, call_span,
                            "unclosed '{' in format_args! format string");
                    goto cleanup;
                }
                /* Inspect format specifier after ':' */
                if (colon_pos != SIZE_MAX && colon_pos + 1u < ph_end) {
                    char ty_ch = full_fmt.data[ph_end - 1u];
                    if (ty_ch == '?')      { spec.helper = "new_debug"; }
                    else if (ty_ch == 'x') { spec.helper = "new_lower_hex"; }
                    else if (ty_ch == 'X') { spec.helper = "new_upper_hex"; }
                    else if (ty_ch == 'b') { spec.helper = "new_binary"; }
                    else if (ty_ch == 'o') { spec.helper = "new_octal"; }
                    else if (ty_ch == 'p') { spec.helper = "new_pointer"; }
                }

                /* Inspect argument name / index before ':' */
                {
                    size_t name_end = (colon_pos != SIZE_MAX) ? colon_pos : ph_end;
                    size_t name_len = name_end - ph_start;
                    if (name_len == 0u) {
                        /* Positional implicit argument */
                        if (next_pos_arg >= slice_count) {
                            err_set(&me->last_error, MB_ME_ERR_BUILTIN_ARGS, call_span,
                                    "missing positional argument in format_args!");
                            goto cleanup;
                        }
                        spec.expr_start = slices[next_pos_arg].start;
                        spec.expr_end = slices[next_pos_arg].end;
                        next_pos_arg += 1u;
                    } else if (ch_is_digit((unsigned char)full_fmt.data[ph_start])) {
                        /* Explicit numeric index {0}, {1} */
                        size_t idx_val = 0u;
                        size_t d;
                        for (d = ph_start; d < name_end; d += 1u) {
                            if (!ch_is_digit((unsigned char)full_fmt.data[d])) {
                                err_set(&me->last_error, MB_ME_ERR_BUILTIN_ARGS, call_span,
                                        "invalid positional index in format_args!");
                                goto cleanup;
                            }
                            if (idx_val > (SIZE_MAX - (size_t)(full_fmt.data[d] - '0')) / 10u) {
                                err_set(&me->last_error, MB_ME_ERR_BUILTIN_ARGS, call_span,
                                        "positional argument index overflow in format_args!");
                                goto cleanup;
                            }
                            idx_val = idx_val * 10u + (size_t)(full_fmt.data[d] - '0');
                        }
                        if (idx_val >= slice_count - 1u) {
                            err_set(&me->last_error, MB_ME_ERR_BUILTIN_ARGS, call_span,
                                    "positional argument index out of bounds in format_args!");
                            goto cleanup;
                        }
                        spec.expr_start = slices[1u + idx_val].start;
                        spec.expr_end = slices[1u + idx_val].end;
                    } else {
                        /* Named argument: check explicit `name = expr` args first, else inline capture */
                        const char *nm = full_fmt.data + ph_start;
                        bool found_named = false;
                        size_t s_i;
                        for (s_i = 1u; s_i < slice_count; s_i += 1u) {
                            size_t ss = slices[s_i].start;
                            size_t se = slices[s_i].end;
                            if (se >= ss + 3u &&
                                expanded_args.items[ss].kind == MB_TOK_IDENT &&
                                expanded_args.items[ss + 1u].kind == MB_TOK_EQ &&
                                str_eq_n(expanded_args.items[ss].text,
                                         expanded_args.items[ss].text_len, nm, name_len)) {
                                spec.expr_start = ss + 2u;
                                spec.expr_end = se;
                                found_named = true;
                                break;
                            }
                        }
                        if (!found_named) {
                            spec.is_inline_ident = true;
                            spec.ident_ptr = nm;
                            spec.ident_len = name_len;
                        }
                    }
                }

                if (spec_count == spec_cap) {
                    FmtArgSpec *ns = grow_array(specs, &spec_cap, 8u, sizeof(FmtArgSpec));
                    if (ns == NULL) {
                        builtin_oom(me, call_span);
                        goto cleanup;
                    }
                    specs = ns;
                }
                specs[spec_count] = spec;
                spec_count += 1u;
                pos = ph_end + 1u;
            }
        } else if (c == '}' && pos + 1u < full_fmt.len && full_fmt.data[pos + 1u] == '}') {
            buf_push_char(&cur_piece, '}');
            pos += 2u;
        } else if (c == '}') {
            err_set(&me->last_error, MB_ME_ERR_BUILTIN_ARGS, call_span,
                    "unmatched '}' in format_args! format string");
            goto cleanup;
        } else {
            buf_push_char(&cur_piece, c);
            pos += 1u;
        }
    }

    if (cur_piece.oom) {
        builtin_oom(me, call_span);
        goto cleanup;
    }

    /* Flush final trailing piece */
    {
        char *pdup = (char *)malloc(cur_piece.len + 1u);
        if (pdup == NULL) {
            builtin_oom(me, call_span);
            goto cleanup;
        }
        if (cur_piece.len > 0u) {
            memcpy(pdup, cur_piece.data, cur_piece.len);
        }
        pdup[cur_piece.len] = '\0';
        if (piece_count == piece_cap) {
            FmtPiece *np = grow_array(pieces, &piece_cap, 8u, sizeof(FmtPiece));
            if (np == NULL) {
                free(pdup);
                builtin_oom(me, call_span);
                goto cleanup;
            }
            pieces = np;
        }
        pieces[piece_count].data = pdup;
        pieces[piece_count].len = cur_piece.len;
        piece_count += 1u;
    }

    /* Emit ::core::fmt::Arguments::new_const(&[...]) or ::core::fmt::Arguments::new_v1(&[...], &[...]) */
    {
        const char *const segs_const[4] = { "core", "fmt", "Arguments", "new_const" };
        const char *const segs_v1[4]    = { "core", "fmt", "Arguments", "new_v1" };
        if (!emit_path_cstrs(me, out, true, spec_count == 0u ? segs_const : segs_v1, 4u,
                             call_span, call_scope) ||
            !emit_tok(me, out, MB_TOK_LPAREN, "(", call_span, call_scope) ||
            !emit_tok(me, out, MB_TOK_AMP, "&", call_span, call_scope) ||
            !emit_tok(me, out, MB_TOK_LBRACKET, "[", call_span, call_scope)) {
            builtin_oom(me, call_span);
            goto cleanup;
        }
        for (i = 0u; i < piece_count; i += 1u) {
            if (i > 0u && !emit_tok(me, out, MB_TOK_COMMA, ",", call_span, call_scope)) {
                builtin_oom(me, call_span);
                goto cleanup;
            }
            if (!emit_str(me, out, pieces[i].data, pieces[i].len, false, call_span, call_scope)) {
                builtin_oom(me, call_span);
                goto cleanup;
            }
        }
        if (!emit_tok(me, out, MB_TOK_RBRACKET, "]", call_span, call_scope)) {
            builtin_oom(me, call_span);
            goto cleanup;
        }
        if (spec_count > 0u) {
            if (!emit_tok(me, out, MB_TOK_COMMA, ",", call_span, call_scope) ||
                !emit_tok(me, out, MB_TOK_AMP, "&", call_span, call_scope) ||
                !emit_tok(me, out, MB_TOK_LBRACKET, "[", call_span, call_scope)) {
                builtin_oom(me, call_span);
                goto cleanup;
            }
            for (i = 0u; i < spec_count; i += 1u) {
                const char *segs_arg[4];
                segs_arg[0] = "core";
                segs_arg[1] = "fmt";
                segs_arg[2] = "ArgumentV1";
                segs_arg[3] = specs[i].helper;
                if (i > 0u && !emit_tok(me, out, MB_TOK_COMMA, ",", call_span, call_scope)) {
                    builtin_oom(me, call_span);
                    goto cleanup;
                }
                if (!emit_path_cstrs(me, out, true, segs_arg, 4u, call_span, call_scope) ||
                    !emit_tok(me, out, MB_TOK_LPAREN, "(", call_span, call_scope) ||
                    !emit_tok(me, out, MB_TOK_AMP, "&", call_span, call_scope) ||
                    !emit_tok(me, out, MB_TOK_LPAREN, "(", call_span, call_scope)) {
                    builtin_oom(me, call_span);
                    goto cleanup;
                }
                if (specs[i].is_inline_ident) {
                    /* Inline capture {x} has call-site hygiene scope 0 */
                    if (!emit_syn(me, out, MB_TOK_IDENT, specs[i].ident_ptr, specs[i].ident_len,
                                         call_span, 0u, MB_TOK_FLAG_NONE)) {
                        builtin_oom(me, call_span);
                        goto cleanup;
                    }
                } else {
                    if (!push_tokens_slice(me, out, expanded_args.items, specs[i].expr_start, specs[i].expr_end)) {
                        builtin_oom(me, call_span);
                        goto cleanup;
                    }
                }
                if (!emit_tok(me, out, MB_TOK_RPAREN, ")", call_span, call_scope) ||
                    !emit_tok(me, out, MB_TOK_RPAREN, ")", call_span, call_scope)) {
                    builtin_oom(me, call_span);
                    goto cleanup;
                }
            }
            if (!emit_tok(me, out, MB_TOK_RBRACKET, "]", call_span, call_scope)) {
                builtin_oom(me, call_span);
                goto cleanup;
            }
        }
        if (!emit_tok(me, out, MB_TOK_RPAREN, ")", call_span, call_scope)) {
            builtin_oom(me, call_span);
            goto cleanup;
        }
    }

    ok = true;

cleanup:
    for (i = 0u; i < piece_count; i += 1u) {
        free(pieces[i].data);
    }
    free(pieces);
    free(specs);
    free(slices);
    buf_free(&cur_piece);
    buf_free(&full_fmt);
    mb_tok_stream_free(&expanded_args);
    return ok;
}

typedef enum MbBuiltinKind {
    MB_BI_NONE = 0,
    MB_BI_CFG,
    MB_BI_CONCAT,
    MB_BI_STRINGIFY,
    MB_BI_ENV,
    MB_BI_OPTION_ENV,
    MB_BI_INCLUDE_STR,
    MB_BI_INCLUDE_BYTES,
    MB_BI_INCLUDE,
    MB_BI_OFFSET_OF,
    MB_BI_COMPILE_ERROR,
    MB_BI_CONCAT_BYTES,
    MB_BI_LINE,
    MB_BI_COLUMN,
    MB_BI_FILE,
    MB_BI_MODULE_PATH,
    MB_BI_MATCHES,
    MB_BI_ASSERT,
    MB_BI_ASSERT_EQ,
    MB_BI_ASSERT_NE,
    MB_BI_DEBUG_ASSERT,
    MB_BI_DEBUG_ASSERT_EQ,
    MB_BI_DEBUG_ASSERT_NE,
    MB_BI_PANIC,
    MB_BI_UNREACHABLE,
    MB_BI_UNIMPLEMENTED,
    MB_BI_TODO,
    MB_BI_VEC,
    MB_BI_FORMAT_ARGS,
    MB_BI_WRITE,
    MB_BI_WRITELN
} MbBuiltinKind;

static MbBuiltinKind classify_builtin(const char *name, size_t len) {
    if (str_eq_cstr(name, len, "cfg"))             { return MB_BI_CFG; }
    if (str_eq_cstr(name, len, "concat"))          { return MB_BI_CONCAT; }
    if (str_eq_cstr(name, len, "stringify"))       { return MB_BI_STRINGIFY; }
    if (str_eq_cstr(name, len, "env"))             { return MB_BI_ENV; }
    if (str_eq_cstr(name, len, "option_env"))      { return MB_BI_OPTION_ENV; }
    if (str_eq_cstr(name, len, "include_str"))     { return MB_BI_INCLUDE_STR; }
    if (str_eq_cstr(name, len, "include_bytes"))   { return MB_BI_INCLUDE_BYTES; }
    if (str_eq_cstr(name, len, "include"))         { return MB_BI_INCLUDE; }
    if (str_eq_cstr(name, len, "offset_of"))       { return MB_BI_OFFSET_OF; }
    if (str_eq_cstr(name, len, "compile_error"))   { return MB_BI_COMPILE_ERROR; }
    if (str_eq_cstr(name, len, "concat_bytes"))    { return MB_BI_CONCAT_BYTES; }
    if (str_eq_cstr(name, len, "line"))            { return MB_BI_LINE; }
    if (str_eq_cstr(name, len, "column"))          { return MB_BI_COLUMN; }
    if (str_eq_cstr(name, len, "file"))            { return MB_BI_FILE; }
    if (str_eq_cstr(name, len, "module_path"))     { return MB_BI_MODULE_PATH; }
    if (str_eq_cstr(name, len, "matches"))         { return MB_BI_MATCHES; }
    if (str_eq_cstr(name, len, "assert"))          { return MB_BI_ASSERT; }
    if (str_eq_cstr(name, len, "assert_eq"))       { return MB_BI_ASSERT_EQ; }
    if (str_eq_cstr(name, len, "assert_ne"))       { return MB_BI_ASSERT_NE; }
    if (str_eq_cstr(name, len, "debug_assert"))    { return MB_BI_DEBUG_ASSERT; }
    if (str_eq_cstr(name, len, "debug_assert_eq")) { return MB_BI_DEBUG_ASSERT_EQ; }
    if (str_eq_cstr(name, len, "debug_assert_ne")) { return MB_BI_DEBUG_ASSERT_NE; }
    if (str_eq_cstr(name, len, "panic"))           { return MB_BI_PANIC; }
    if (str_eq_cstr(name, len, "unreachable"))     { return MB_BI_UNREACHABLE; }
    if (str_eq_cstr(name, len, "unimplemented"))   { return MB_BI_UNIMPLEMENTED; }
    if (str_eq_cstr(name, len, "todo"))            { return MB_BI_TODO; }
    if (str_eq_cstr(name, len, "vec"))             { return MB_BI_VEC; }
    if (str_eq_cstr(name, len, "format_args"))     { return MB_BI_FORMAT_ARGS; }
    if (str_eq_cstr(name, len, "write"))           { return MB_BI_WRITE; }
    if (str_eq_cstr(name, len, "writeln"))         { return MB_BI_WRITELN; }
    return MB_BI_NONE;
}

static bool emit_panic_call(
    MbMacroExpander *me,
    const MbTok *args,
    size_t arg_len,
    const char *default_msg,
    MbSpan call_span,
    uint32_t call_scope,
    MbTokStream *out,
    uint32_t depth
) {
    if (arg_len == 0u) {
        const char *const segs[3] = { "core", "panicking", "panic" };
        if (!emit_path_cstrs(me, out, true, segs, 3u, call_span, call_scope) ||
            !emit_tok(me, out, MB_TOK_LPAREN, "(", call_span, call_scope) ||
            !emit_str(me, out, default_msg, strlen(default_msg), false, call_span, call_scope) ||
            !emit_tok(me, out, MB_TOK_RPAREN, ")", call_span, call_scope)) {
            builtin_oom(me, call_span);
            return false;
        }
        return true;
    }
    /* ::core::panicking::panic_fmt(::core::fmt::Arguments::...) */
    {
        const char *const segs[3] = { "core", "panicking", "panic_fmt" };
        if (!emit_path_cstrs(me, out, true, segs, 3u, call_span, call_scope) ||
            !emit_tok(me, out, MB_TOK_LPAREN, "(", call_span, call_scope)) {
            builtin_oom(me, call_span);
            return false;
        }
        if (!builtin_format_args(me, args, arg_len, false, call_span, call_scope, out, depth)) {
            return false;
        }
        if (!emit_tok(me, out, MB_TOK_RPAREN, ")", call_span, call_scope)) {
            builtin_oom(me, call_span);
            return false;
        }
        return true;
    }
}

static bool expand_assert_cmp(
    MbMacroExpander *me,
    bool is_eq,
    const MbTok *args,
    size_t arg_len,
    MbSpan call_span,
    uint32_t call_scope,
    MbTokStream *out,
    uint32_t depth
) {
    MbArgSlice *slices = NULL;
    size_t sc = 0u;
    MbTokStream left_exp, right_exp;
    bool ok = false;

    mb_tok_stream_init(&left_exp);
    mb_tok_stream_init(&right_exp);

    if (!split_top_level_delim(args, arg_len, MB_TOK_COMMA, &slices, &sc)) {
        builtin_oom(me, call_span);
        goto cleanup;
    }
    if (sc < 2u) {
        err_set(&me->last_error, MB_ME_ERR_BUILTIN_ARGS, call_span,
                "%s! requires at least 2 arguments", is_eq ? "assert_eq" : "assert_ne");
        goto cleanup;
    }
    if (!expand_subslice(me, args, slices[0].start, slices[0].end, &left_exp, depth + 1u) ||
        !expand_subslice(me, args, slices[1].start, slices[1].end, &right_exp, depth + 1u)) {
        goto cleanup;
    }

    /* match (&(left), &(right)) { (left_val, right_val) => { if !(*left_val == *right_val) { panic } } } */
    if (!emit_tok(me, out, MB_TOK_KW_MATCH, "match", call_span, call_scope) ||
        !emit_tok(me, out, MB_TOK_LPAREN, "(", call_span, call_scope) ||
        !emit_tok(me, out, MB_TOK_AMP, "&", call_span, call_scope) ||
        !emit_tok(me, out, MB_TOK_LPAREN, "(", call_span, call_scope) ||
        !push_tokens_slice(me, out, left_exp.items, 0u, left_exp.len) ||
        !emit_tok(me, out, MB_TOK_RPAREN, ")", call_span, call_scope) ||
        !emit_tok(me, out, MB_TOK_COMMA, ",", call_span, call_scope) ||
        !emit_tok(me, out, MB_TOK_AMP, "&", call_span, call_scope) ||
        !emit_tok(me, out, MB_TOK_LPAREN, "(", call_span, call_scope) ||
        !push_tokens_slice(me, out, right_exp.items, 0u, right_exp.len) ||
        !emit_tok(me, out, MB_TOK_RPAREN, ")", call_span, call_scope) ||
        !emit_tok(me, out, MB_TOK_RPAREN, ")", call_span, call_scope) ||
        !emit_tok(me, out, MB_TOK_LBRACE, "{", call_span, call_scope) ||
        !emit_tok(me, out, MB_TOK_LPAREN, "(", call_span, call_scope) ||
        !emit_tok(me, out, MB_TOK_IDENT, "left_val", call_span, call_scope) ||
        !emit_tok(me, out, MB_TOK_COMMA, ",", call_span, call_scope) ||
        !emit_tok(me, out, MB_TOK_IDENT, "right_val", call_span, call_scope) ||
        !emit_tok(me, out, MB_TOK_RPAREN, ")", call_span, call_scope) ||
        !emit_tok(me, out, MB_TOK_FATARROW, "=>", call_span, call_scope) ||
        !emit_tok(me, out, MB_TOK_LBRACE, "{", call_span, call_scope) ||
        !emit_tok(me, out, MB_TOK_KW_IF, "if", call_span, call_scope)) {
        builtin_oom(me, call_span);
        goto cleanup;
    }

    if (is_eq) {
        if (!emit_tok(me, out, MB_TOK_BANG, "!", call_span, call_scope)) {
            builtin_oom(me, call_span);
            goto cleanup;
        }
    }
    if (!emit_tok(me, out, MB_TOK_LPAREN, "(", call_span, call_scope) ||
        !emit_tok(me, out, MB_TOK_STAR, "*", call_span, call_scope) ||
        !emit_tok(me, out, MB_TOK_IDENT, "left_val", call_span, call_scope) ||
        !emit_tok(me, out, MB_TOK_EQEQ, "==", call_span, call_scope) ||
        !emit_tok(me, out, MB_TOK_STAR, "*", call_span, call_scope) ||
        !emit_tok(me, out, MB_TOK_IDENT, "right_val", call_span, call_scope) ||
        !emit_tok(me, out, MB_TOK_RPAREN, ")", call_span, call_scope) ||
        !emit_tok(me, out, MB_TOK_LBRACE, "{", call_span, call_scope)) {
        builtin_oom(me, call_span);
        goto cleanup;
    }

    if (sc == 2u) {
        const char *msg = is_eq ? "assertion `left == right` failed" : "assertion `left != right` failed";
        if (!emit_panic_call(me, NULL, 0u, msg, call_span, call_scope, out, depth)) {
            goto cleanup;
        }
    } else {
        size_t rest_start = slices[2].start;
        MbTokStream rest_sub;
        bool p_ok;
        if (!rebase_tok_slice(args, rest_start, arg_len, &rest_sub)) {
            builtin_oom(me, call_span);
            goto cleanup;
        }
        p_ok = emit_panic_call(me, rest_sub.items, rest_sub.len,
                               is_eq ? "assertion `left == right` failed" : "assertion `left != right` failed",
                               call_span, call_scope, out, depth);
        mb_tok_stream_free(&rest_sub);
        if (!p_ok) {
            goto cleanup;
        }
    }

    if (!emit_tok(me, out, MB_TOK_SEMI, ";", call_span, call_scope) ||
        !emit_tok(me, out, MB_TOK_RBRACE, "}", call_span, call_scope) ||
        !emit_tok(me, out, MB_TOK_RBRACE, "}", call_span, call_scope) ||
        !emit_tok(me, out, MB_TOK_RBRACE, "}", call_span, call_scope)) {
        builtin_oom(me, call_span);
        goto cleanup;
    }

    ok = true;

cleanup:
    free(slices);
    mb_tok_stream_free(&left_exp);
    mb_tok_stream_free(&right_exp);
    return ok;
}

static bool expand_assert_cond(
    MbMacroExpander *me,
    const MbTok *args,
    size_t arg_len,
    MbSpan call_span,
    uint32_t call_scope,
    MbTokStream *out,
    uint32_t depth
) {
    MbArgSlice *slices = NULL;
    size_t sc = 0u;
    MbTokStream cond_exp;
    bool ok = false;

    mb_tok_stream_init(&cond_exp);
    if (!split_top_level_delim(args, arg_len, MB_TOK_COMMA, &slices, &sc)) {
        builtin_oom(me, call_span);
        goto cleanup;
    }
    if (sc == 0u || slices[0].end == slices[0].start) {
        err_set(&me->last_error, MB_ME_ERR_BUILTIN_ARGS, call_span,
                "assert! requires a condition expression");
        goto cleanup;
    }
    if (!expand_subslice(me, args, slices[0].start, slices[0].end, &cond_exp, depth + 1u)) {
        goto cleanup;
    }

    if (!emit_tok(me, out, MB_TOK_KW_IF, "if", call_span, call_scope) ||
        !emit_tok(me, out, MB_TOK_BANG, "!", call_span, call_scope) ||
        !emit_tok(me, out, MB_TOK_LPAREN, "(", call_span, call_scope) ||
        !push_tokens_slice(me, out, cond_exp.items, 0u, cond_exp.len) ||
        !emit_tok(me, out, MB_TOK_RPAREN, ")", call_span, call_scope) ||
        !emit_tok(me, out, MB_TOK_LBRACE, "{", call_span, call_scope)) {
        builtin_oom(me, call_span);
        goto cleanup;
    }

    if (sc == 1u) {
        MbBuf msg;
        buf_init(&msg);
        buf_push_cstr(&msg, "assertion failed: ");
        (void)format_tok_slice(args + slices[0].start, slices[0].end - slices[0].start, &msg);
        if (msg.oom) {
            buf_free(&msg);
            builtin_oom(me, call_span);
            goto cleanup;
        }
        {
            const char *const segs[3] = { "core", "panicking", "panic" };
            bool p_ok = emit_path_cstrs(me, out, true, segs, 3u, call_span, call_scope) &&
                        emit_tok(me, out, MB_TOK_LPAREN, "(", call_span, call_scope) &&
                        emit_str(me, out, msg.data, msg.len, false, call_span, call_scope) &&
                        emit_tok(me, out, MB_TOK_RPAREN, ")", call_span, call_scope);
            buf_free(&msg);
            if (!p_ok) {
                builtin_oom(me, call_span);
                goto cleanup;
            }
        }
    } else {
        size_t rest_start = slices[1].start;
        MbTokStream rest_sub;
        bool p_ok;
        if (!rebase_tok_slice(args, rest_start, arg_len, &rest_sub)) {
            builtin_oom(me, call_span);
            goto cleanup;
        }
        p_ok = emit_panic_call(me, rest_sub.items, rest_sub.len,
                               "assertion failed", call_span, call_scope, out, depth);
        mb_tok_stream_free(&rest_sub);
        if (!p_ok) {
            goto cleanup;
        }
    }

    if (!emit_tok(me, out, MB_TOK_SEMI, ";", call_span, call_scope) ||
        !emit_tok(me, out, MB_TOK_RBRACE, "}", call_span, call_scope)) {
        builtin_oom(me, call_span);
        goto cleanup;
    }
    ok = true;

cleanup:
    free(slices);
    mb_tok_stream_free(&cond_exp);
    return ok;
}

static bool expand_builtin(
    MbMacroExpander *me,
    MbBuiltinKind bi,
    const MbTok *args,
    size_t arg_len,
    MbSpan call_span,
    MbTokStream *out,
    uint32_t depth
) {
    uint32_t call_scope = me->next_hygiene_scope;
    me->next_hygiene_scope += 1u;

    switch (bi) {
        case MB_BI_CFG: {
            bool res = false;
            if (!mb_me_eval_cfg(me, args, arg_len, &res)) {
                return false;
            }
            if (!emit_tok(me, out, res ? MB_TOK_KW_TRUE : MB_TOK_KW_FALSE,
                                      res ? "true" : "false", call_span, call_scope)) {
                builtin_oom(me, call_span);
                return false;
            }
            return true;
        }

        case MB_BI_STRINGIFY: {
            MbBuf s;
            bool ok;
            buf_init(&s);
            if (!format_tok_slice(args, arg_len, &s)) {
                buf_free(&s);
                builtin_oom(me, call_span);
                return false;
            }
            ok = emit_str(me, out, s.data != NULL ? s.data : "", s.len, false, call_span, call_scope);
            buf_free(&s);
            if (!ok) {
                builtin_oom(me, call_span);
                return false;
            }
            return true;
        }

        case MB_BI_CONCAT:
        case MB_BI_CONCAT_BYTES: {
            MbTokStream exp_args;
            MbArgSlice *slices = NULL;
            size_t sc = 0u;
            MbBuf acc;
            size_t i;
            bool ok = false;

            mb_tok_stream_init(&exp_args);
            buf_init(&acc);
            if (!expand_slice(me, args, arg_len, &exp_args, depth + 1u)) {
                goto concat_done;
            }
            if (!mb_tok_stream_link_delims(&exp_args, &me->last_error)) {
                goto concat_done;
            }
            if (!split_top_level_delim(exp_args.items, exp_args.len, MB_TOK_COMMA, &slices, &sc)) {
                builtin_oom(me, call_span);
                goto concat_done;
            }
            for (i = 0u; i < sc; i += 1u) {
                size_t ss = slices[i].start;
                size_t se = slices[i].end;
                if (bi == MB_BI_CONCAT_BYTES) {
                    if (!concat_push_byte_arg(&acc, exp_args.items, ss, se)) {
                        err_set(&me->last_error, MB_ME_ERR_BUILTIN_ARGS, call_span,
                                "concat_bytes! expects byte literals, byte strings, or byte arrays");
                        goto concat_done;
                    }
                } else if (se == ss) {
                    continue;
                } else if (se - ss == 2u && exp_args.items[ss].kind == MB_TOK_MINUS &&
                           exp_args.items[ss + 1u].kind == MB_TOK_INT) {
                    buf_push_char(&acc, '-');
                    if (!concat_push_number(&acc, &exp_args.items[ss + 1u], &me->last_error)) {
                        goto concat_done;
                    }
                } else if (se - ss == 1u) {
                    const MbTok *t = &exp_args.items[ss];
                    if (t->kind == MB_TOK_STRING ||
                        (t->kind == MB_TOK_CHAR && (t->flags & MB_TOK_FLAG_BYTE) == 0u)) {
                        buf_push_mem(&acc, t->str_val, t->str_val_len);
                    } else if (t->kind == MB_TOK_INT) {
                        if (!concat_push_number(&acc, t, &me->last_error)) {
                            goto concat_done;
                        }
                    } else if (t->kind == MB_TOK_KW_TRUE) {
                        buf_push_cstr(&acc, "true");
                    } else if (t->kind == MB_TOK_KW_FALSE) {
                        buf_push_cstr(&acc, "false");
                    } else {
                        err_set(&me->last_error, MB_ME_ERR_BUILTIN_ARGS, t->span,
                                "concat! expects literal arguments, got '%.*s'",
                                clamp_fmt_len(t->text_len), t->text);
                        goto concat_done;
                    }
                } else {
                    err_set(&me->last_error, MB_ME_ERR_BUILTIN_ARGS, exp_args.items[ss].span,
                            "concat! expects a single literal per argument");
                    goto concat_done;
                }
                if (acc.oom) {
                    builtin_oom(me, call_span);
                    goto concat_done;
                }
            }
            ok = emit_str(me, out, acc.data != NULL ? acc.data : "", acc.len,
                                     bi == MB_BI_CONCAT_BYTES, call_span, call_scope);
            if (!ok) {
                builtin_oom(me, call_span);
            }
        concat_done:
            free(slices);
            buf_free(&acc);
            mb_tok_stream_free(&exp_args);
            return ok;
        }

        case MB_BI_ENV:
        case MB_BI_OPTION_ENV: {
            MbTokStream exp_args;
            MbArgSlice *slices = NULL;
            size_t sc = 0u;
            const char *var_name;
            size_t var_len;
            const char *val_ptr = NULL;
            size_t val_len = 0u;
            bool found = false;
            bool ok = false;

            mb_tok_stream_init(&exp_args);
            if (!expand_slice(me, args, arg_len, &exp_args, depth + 1u)) {
                goto env_done;
            }
            if (!mb_tok_stream_link_delims(&exp_args, &me->last_error)) {
                goto env_done;
            }
            if (!split_top_level_delim(exp_args.items, exp_args.len, MB_TOK_COMMA, &slices, &sc)) {
                builtin_oom(me, call_span);
                goto env_done;
            }
            if (sc < 1u || (bi == MB_BI_OPTION_ENV && sc > 1u) || (bi == MB_BI_ENV && sc > 2u) ||
                slices[0].end - slices[0].start != 1u ||
                exp_args.items[slices[0].start].kind != MB_TOK_STRING) {
                err_set(&me->last_error, MB_ME_ERR_BUILTIN_ARGS, call_span,
                        "%s! expects a string literal argument",
                        bi == MB_BI_ENV ? "env" : "option_env");
                goto env_done;
            }
            var_name = exp_args.items[slices[0].start].str_val;
            var_len = exp_args.items[slices[0].start].str_val_len;
            found = lookup_env_val(me, var_name, var_len, &val_ptr, &val_len);
            if (found && val_ptr == NULL && val_len != 0u) {
                err_set(&me->last_error, MB_ME_ERR_ENV_MISSING, call_span, "missing environment value bytes");
                goto env_done;
            }
            if (bi == MB_BI_ENV) {
                if (!found) {
                    if (sc == 2u && slices[1].end - slices[1].start == 1u &&
                        exp_args.items[slices[1].start].kind == MB_TOK_STRING) {
                        const MbTok *mt = &exp_args.items[slices[1].start];
                        err_set(&me->last_error, MB_ME_ERR_ENV_MISSING, call_span,
                                "%.*s", clamp_fmt_len(mt->str_val_len), mt->str_val);
                    } else {
                        err_set(&me->last_error, MB_ME_ERR_ENV_MISSING, call_span,
                                "environment variable `%.*s` not defined",
                                clamp_fmt_len(var_len), var_name != NULL ? var_name : "");
                    }
                    goto env_done;
                }
                ok = emit_str(me, out, val_ptr != NULL ? val_ptr : "", val_len, false, call_span, call_scope);
            } else {
                if (found) {
                    const char *const segs[4] = { "core", "option", "Option", "Some" };
                    ok = emit_path_cstrs(me, out, true, segs, 4u, call_span, call_scope) &&
                         emit_tok(me, out, MB_TOK_LPAREN, "(", call_span, call_scope) &&
                         emit_str(me, out, val_ptr != NULL ? val_ptr : "", val_len, false,
                                             call_span, call_scope) &&
                         emit_tok(me, out, MB_TOK_RPAREN, ")", call_span, call_scope);
                } else {
                    const char *const segs[4] = { "core", "option", "Option", "None" };
                    ok = emit_path_cstrs(me, out, true, segs, 4u, call_span, call_scope) &&
                         emit_tok(me, out, MB_TOK_COLONCOLON, "::", call_span, call_scope) &&
                         emit_tok(me, out, MB_TOK_LT, "<", call_span, call_scope) &&
                         emit_tok(me, out, MB_TOK_AMP, "&", call_span, call_scope) &&
                         emit_tok(me, out, MB_TOK_LIFETIME, "'static", call_span, call_scope) &&
                         emit_tok(me, out, MB_TOK_IDENT, "str", call_span, call_scope) &&
                         emit_tok(me, out, MB_TOK_GT, ">", call_span, call_scope);
                }
            }
            if (!ok) {
                builtin_oom(me, call_span);
            }
        env_done:
            free(slices);
            mb_tok_stream_free(&exp_args);
            return ok;
        }

        case MB_BI_INCLUDE_STR:
        case MB_BI_INCLUDE_BYTES:
        case MB_BI_INCLUDE:
        case MB_BI_COMPILE_ERROR: {
            MbTokStream exp_args;
            MbArgSlice *slices = NULL;
            size_t sc = 0u;
            const char *path;
            size_t path_len;
            const char *data = NULL;
            const char *included_path = NULL;
            size_t data_len = 0u;
            bool ok = false;
            const char *name = bi == MB_BI_INCLUDE_STR ? "include_str" :
                               bi == MB_BI_INCLUDE_BYTES ? "include_bytes" :
                               bi == MB_BI_INCLUDE ? "include" : "compile_error";

            mb_tok_stream_init(&exp_args);
            if (!expand_slice(me, args, arg_len, &exp_args, depth + 1u)) {
                goto inc_done;
            }
            if (!mb_tok_stream_link_delims(&exp_args, &me->last_error)) {
                goto inc_done;
            }
            if (!split_top_level_delim(exp_args.items, exp_args.len, MB_TOK_COMMA, &slices, &sc)) {
                builtin_oom(me, call_span);
                goto inc_done;
            }
            if (sc != 1u || slices[0].end - slices[0].start != 1u ||
                exp_args.items[slices[0].start].kind != MB_TOK_STRING) {
                err_set(&me->last_error, MB_ME_ERR_BUILTIN_ARGS, call_span,
                        "%s! expects a single string literal%s", name,
                        bi == MB_BI_COMPILE_ERROR ? "" : " path");
                goto inc_done;
            }
            path = exp_args.items[slices[0].start].str_val;
            path_len = exp_args.items[slices[0].start].str_val_len;
            if (bi == MB_BI_COMPILE_ERROR) {
                err_set(&me->last_error, MB_ME_ERR_COMPILE_ERROR, call_span,
                        "%.*s", clamp_fmt_len(path_len), path);
                goto inc_done;
            }
            if (!lookup_include_data(me, path, path_len, &data, &data_len,
                                     bi == MB_BI_INCLUDE ? &included_path : NULL) ||
                (data == NULL && data_len != 0u)) {
                err_set(&me->last_error, MB_ME_ERR_INCLUDE_MISSING, call_span,
                        "couldn't read `%.*s`: file not registered or found",
                        clamp_fmt_len(path_len), path);
                goto inc_done;
            }
            if (bi == MB_BI_INCLUDE) {
                MbTokStream included;
                const char *saved_file_name = me->file_name;
                if (!mb_tok_stream_lex(data, data_len, &included, &me->last_error)) {
                    goto inc_done;
                }
                if (included_path != NULL) {
                    me->file_name = included_path;
                }
                ok = expand_slice(me, included.items, included.len, out, depth + 1u);
                me->file_name = saved_file_name;
                mb_tok_stream_free(&included);
                goto inc_done;
            }
            ok = emit_str(me, out, data != NULL ? data : "", data_len,
                                     bi == MB_BI_INCLUDE_BYTES, call_span, call_scope);
            if (!ok) {
                builtin_oom(me, call_span);
            }
        inc_done:
            free(slices);
            mb_tok_stream_free(&exp_args);
            return ok;
        }

        case MB_BI_OFFSET_OF: {
            MbTokStream exp_args;
            MbBuf field;
            size_t comma;
            size_t end;
            bool ok = false;

            mb_tok_stream_init(&exp_args);
            buf_init(&field);
            if (!expand_slice(me, args, arg_len, &exp_args, depth + 1u) ||
                !mb_tok_stream_link_delims(&exp_args, &me->last_error)) {
                goto offset_done;
            }
            end = exp_args.len;
            if (end > 0u && exp_args.items[end - 1u].kind == MB_TOK_COMMA) {
                end -= 1u;
            }
            if (!match_frag_ty_rec(exp_args.items, 0u, end, &comma, 0u) ||
                comma >= end || exp_args.items[comma].kind != MB_TOK_COMMA ||
                !format_offset_field(&field, exp_args.items, comma + 1u, end)) {
                err_set(&me->last_error, MB_ME_ERR_BUILTIN_ARGS, call_span,
                        "offset_of! expects a type and a field path");
                goto offset_done;
            }
            ok = !field.oom &&
                 emit_tok(me, out, MB_TOK_IDENT, "__mb_offset_of", call_span, call_scope) &&
                 emit_tok(me, out, MB_TOK_COLONCOLON, "::", call_span, call_scope) &&
                 emit_tok(me, out, MB_TOK_LT, "<", call_span, call_scope) &&
                 push_tokens_slice(me, out, exp_args.items, 0u, comma) &&
                 emit_tok(me, out, MB_TOK_GT, ">", call_span, call_scope) &&
                 emit_tok(me, out, MB_TOK_LPAREN, "(", call_span, call_scope) &&
                 emit_str(me, out, field.data, field.len, false, call_span, call_scope) &&
                 emit_tok(me, out, MB_TOK_RPAREN, ")", call_span, call_scope);
            if (!ok) {
                builtin_oom(me, call_span);
            }
        offset_done:
            buf_free(&field);
            mb_tok_stream_free(&exp_args);
            return ok;
        }

        case MB_BI_LINE:
        case MB_BI_COLUMN: {
            char num[32];
            uint32_t val;
            int n;
            if (arg_len != 0u) {
                err_set(&me->last_error, MB_ME_ERR_BUILTIN_ARGS, call_span,
                        "%s! takes no arguments", bi == MB_BI_LINE ? "line" : "column");
                return false;
            }
            val = (bi == MB_BI_LINE) ? call_span.line : call_span.col;
            n = snprintf(num, sizeof(num), "%luu32", (unsigned long)val);
            if (n <= 0 || (size_t)n >= sizeof(num) ||
                !emit_syn(me, out, MB_TOK_INT, num, (size_t)n,
                                 call_span, call_scope, MB_TOK_FLAG_NONE)) {
                builtin_oom(me, call_span);
                return false;
            }
            return true;
        }

        case MB_BI_FILE:
        case MB_BI_MODULE_PATH: {
            const char *s = (bi == MB_BI_FILE) ? me->file_name : me->module_path;
            if (arg_len != 0u) {
                err_set(&me->last_error, MB_ME_ERR_BUILTIN_ARGS, call_span,
                        "%s! takes no arguments", bi == MB_BI_FILE ? "file" : "module_path");
                return false;
            }
            if (s == NULL) {
                s = "";
            }
            if (!emit_str(me, out, s, strlen(s), false, call_span, call_scope)) {
                builtin_oom(me, call_span);
                return false;
            }
            return true;
        }

        case MB_BI_MATCHES: {
            MbArgSlice *slices = NULL;
            size_t sc = 0u;
            size_t pat_start, pat_end, if_pos = SIZE_MAX, k;
            MbTokStream expr_exp, pat_exp, guard_exp;
            bool ok = false;

            mb_tok_stream_init(&expr_exp);
            mb_tok_stream_init(&pat_exp);
            mb_tok_stream_init(&guard_exp);

            if (!split_top_level_delim(args, arg_len, MB_TOK_COMMA, &slices, &sc)) {
                builtin_oom(me, call_span);
                goto matches_done;
            }
            if (sc != 2u || slices[0].end == slices[0].start || slices[1].end == slices[1].start) {
                err_set(&me->last_error, MB_ME_ERR_BUILTIN_ARGS, call_span,
                        "matches! expects `(expr, pat [if guard])`");
                goto matches_done;
            }
            pat_start = slices[1].start;
            pat_end = slices[1].end;
            /* Find top-level `if` guard inside second argument */
            k = pat_start;
            while (k < pat_end) {
                if (args[k].kind == MB_TOK_KW_IF) {
                    if_pos = k;
                    break;
                }
                if (is_open_delim_kind(args[k].kind) &&
                    args[k].match_idx != SIZE_MAX && args[k].match_idx < pat_end) {
                    k = args[k].match_idx + 1u;
                } else {
                    k += 1u;
                }
            }

            if (!expand_subslice(me, args, slices[0].start, slices[0].end,
                                 &expr_exp, depth + 1u)) {
                goto matches_done;
            }
            if (if_pos != SIZE_MAX) {
                if (!expand_subslice(me, args, pat_start, if_pos, &pat_exp, depth + 1u) ||
                    !expand_subslice(me, args, if_pos + 1u, pat_end, &guard_exp, depth + 1u)) {
                    goto matches_done;
                }
            } else {
                if (!expand_subslice(me, args, pat_start, pat_end, &pat_exp, depth + 1u)) {
                    goto matches_done;
                }
            }

            /* match (<expr>) { <pat> [if <guard>] => true, _ => false } */
            if (!emit_tok(me, out, MB_TOK_KW_MATCH, "match", call_span, call_scope) ||
                !emit_tok(me, out, MB_TOK_LPAREN, "(", call_span, call_scope) ||
                !push_tokens_slice(me, out, expr_exp.items, 0u, expr_exp.len) ||
                !emit_tok(me, out, MB_TOK_RPAREN, ")", call_span, call_scope) ||
                !emit_tok(me, out, MB_TOK_LBRACE, "{", call_span, call_scope) ||
                !push_tokens_slice(me, out, pat_exp.items, 0u, pat_exp.len)) {
                builtin_oom(me, call_span);
                goto matches_done;
            }
            if (if_pos != SIZE_MAX) {
                if (!emit_tok(me, out, MB_TOK_KW_IF, "if", call_span, call_scope) ||
                    !push_tokens_slice(me, out, guard_exp.items, 0u, guard_exp.len)) {
                    builtin_oom(me, call_span);
                    goto matches_done;
                }
            }
            if (!emit_tok(me, out, MB_TOK_FATARROW, "=>", call_span, call_scope) ||
                !emit_tok(me, out, MB_TOK_KW_TRUE, "true", call_span, call_scope) ||
                !emit_tok(me, out, MB_TOK_COMMA, ",", call_span, call_scope) ||
                !emit_tok(me, out, MB_TOK_IDENT, "_", call_span, call_scope) ||
                !emit_tok(me, out, MB_TOK_FATARROW, "=>", call_span, call_scope) ||
                !emit_tok(me, out, MB_TOK_KW_FALSE, "false", call_span, call_scope) ||
                !emit_tok(me, out, MB_TOK_RBRACE, "}", call_span, call_scope)) {
                builtin_oom(me, call_span);
                goto matches_done;
            }
            ok = true;
        matches_done:
            free(slices);
            mb_tok_stream_free(&expr_exp);
            mb_tok_stream_free(&pat_exp);
            mb_tok_stream_free(&guard_exp);
            return ok;
        }

        case MB_BI_ASSERT:
            return expand_assert_cond(me, args, arg_len, call_span, call_scope, out, depth);

        case MB_BI_ASSERT_EQ:
            return expand_assert_cmp(me, true, args, arg_len, call_span, call_scope, out, depth);

        case MB_BI_ASSERT_NE:
            return expand_assert_cmp(me, false, args, arg_len, call_span, call_scope, out, depth);

        case MB_BI_DEBUG_ASSERT:
        case MB_BI_DEBUG_ASSERT_EQ:
        case MB_BI_DEBUG_ASSERT_NE: {
            bool dbg = lookup_cfg_flag_or_kv(me, "debug_assertions", 16u, NULL, 0u);
            if (!dbg) {
                if (!emit_tok(me, out, MB_TOK_LBRACE, "{", call_span, call_scope) ||
                    !emit_tok(me, out, MB_TOK_RBRACE, "}", call_span, call_scope)) {
                    builtin_oom(me, call_span);
                    return false;
                }
                return true;
            }
            if (bi == MB_BI_DEBUG_ASSERT) {
                return expand_assert_cond(me, args, arg_len, call_span, call_scope, out, depth);
            }
            return expand_assert_cmp(me, bi == MB_BI_DEBUG_ASSERT_EQ, args, arg_len,
                                     call_span, call_scope, out, depth);
        }

        case MB_BI_PANIC:
            return emit_panic_call(me, args, arg_len, "explicit panic", call_span, call_scope, out, depth);

        case MB_BI_UNREACHABLE:
            return emit_panic_call(me, args, arg_len, "internal error: entered unreachable code",
                                   call_span, call_scope, out, depth);

        case MB_BI_UNIMPLEMENTED:
            return emit_panic_call(me, args, arg_len, "not implemented", call_span, call_scope, out, depth);

        case MB_BI_TODO:
            return emit_panic_call(me, args, arg_len, "not yet implemented", call_span, call_scope, out, depth);

        case MB_BI_VEC: {
            if (arg_len == 0u) {
                const char *const segs[4] = { "alloc", "vec", "Vec", "new" };
                if (!emit_path_cstrs(me, out, true, segs, 4u, call_span, call_scope) ||
                    !emit_tok(me, out, MB_TOK_LPAREN, "(", call_span, call_scope) ||
                    !emit_tok(me, out, MB_TOK_RPAREN, ")", call_span, call_scope)) {
                    builtin_oom(me, call_span);
                    return false;
                }
                return true;
            }
            /* Check for top-level ';' (vec![elem; count]) */
            {
                MbArgSlice *semi_slices = NULL;
                size_t semi_count = 0u;
                if (!split_top_level_delim(args, arg_len, MB_TOK_SEMI, &semi_slices, &semi_count)) {
                    builtin_oom(me, call_span);
                    return false;
                }
                if (semi_count == 2u) {
                    const char *const segs[3] = { "alloc", "vec", "from_elem" };
                    MbTokStream elem_exp, cnt_exp;
                    bool ok;
                    mb_tok_stream_init(&elem_exp);
                    mb_tok_stream_init(&cnt_exp);
                    ok = expand_subslice(me, args, semi_slices[0].start,
                                         semi_slices[0].end, &elem_exp, depth + 1u) &&
                         expand_subslice(me, args, semi_slices[1].start,
                                         semi_slices[1].end, &cnt_exp, depth + 1u) &&
                         emit_path_cstrs(me, out, true, segs, 3u, call_span, call_scope) &&
                         emit_tok(me, out, MB_TOK_LPAREN, "(", call_span, call_scope) &&
                         push_tokens_slice(me, out, elem_exp.items, 0u, elem_exp.len) &&
                         emit_tok(me, out, MB_TOK_COMMA, ",", call_span, call_scope) &&
                         push_tokens_slice(me, out, cnt_exp.items, 0u, cnt_exp.len) &&
                         emit_tok(me, out, MB_TOK_RPAREN, ")", call_span, call_scope);
                    mb_tok_stream_free(&elem_exp);
                    mb_tok_stream_free(&cnt_exp);
                    free(semi_slices);
                    return ok;
                }
                free(semi_slices);
            }
            /* Comma-separated elements -> ::alloc::vec::Vec::from([e1, e2, ...]) */
            {
                const char *const segs[4] = { "alloc", "vec", "Vec", "from" };
                MbTokStream elems_exp;
                bool ok;
                mb_tok_stream_init(&elems_exp);
                ok = expand_slice(me, args, arg_len, &elems_exp, depth + 1u) &&
                     emit_path_cstrs(me, out, true, segs, 4u, call_span, call_scope) &&
                     emit_tok(me, out, MB_TOK_LPAREN, "(", call_span, call_scope) &&
                     emit_tok(me, out, MB_TOK_LBRACKET, "[", call_span, call_scope) &&
                     push_tokens_slice(me, out, elems_exp.items, 0u, elems_exp.len) &&
                     emit_tok(me, out, MB_TOK_RBRACKET, "]", call_span, call_scope) &&
                     emit_tok(me, out, MB_TOK_RPAREN, ")", call_span, call_scope);
                mb_tok_stream_free(&elems_exp);
                return ok;
            }
        }

        case MB_BI_FORMAT_ARGS:
            return builtin_format_args(me, args, arg_len, false, call_span, call_scope, out, depth);

        case MB_BI_WRITE:
        case MB_BI_WRITELN: {
            MbArgSlice *slices = NULL;
            size_t sc = 0u;
            MbTokStream dst_exp;
            bool ok = false;

            mb_tok_stream_init(&dst_exp);
            if (!split_top_level_delim(args, arg_len, MB_TOK_COMMA, &slices, &sc)) {
                builtin_oom(me, call_span);
                goto write_done;
            }
            if (sc == 0u || slices[0].end == slices[0].start) {
                err_set(&me->last_error, MB_ME_ERR_BUILTIN_ARGS, call_span,
                        "%s! requires a destination writer as first argument",
                        bi == MB_BI_WRITE ? "write" : "writeln");
                goto write_done;
            }
            if (bi == MB_BI_WRITE && sc < 2u) {
                err_set(&me->last_error, MB_ME_ERR_BUILTIN_ARGS, call_span,
                        "write! requires a format string argument");
                goto write_done;
            }
            if (!expand_subslice(me, args, slices[0].start, slices[0].end,
                                 &dst_exp, depth + 1u)) {
                goto write_done;
            }

            if (bi == MB_BI_WRITELN && sc == 1u) {
                /* writeln!(dst) -> ::core::fmt::Write::write_str(&mut (dst), "\n") */
                const char *const segs[4] = { "core", "fmt", "Write", "write_str" };
                ok = emit_path_cstrs(me, out, true, segs, 4u, call_span, call_scope) &&
                     emit_tok(me, out, MB_TOK_LPAREN, "(", call_span, call_scope) &&
                     emit_tok(me, out, MB_TOK_AMP, "&", call_span, call_scope) &&
                     emit_tok(me, out, MB_TOK_KW_MUT, "mut", call_span, call_scope) &&
                     emit_tok(me, out, MB_TOK_LPAREN, "(", call_span, call_scope) &&
                     push_tokens_slice(me, out, dst_exp.items, 0u, dst_exp.len) &&
                     emit_tok(me, out, MB_TOK_RPAREN, ")", call_span, call_scope) &&
                     emit_tok(me, out, MB_TOK_COMMA, ",", call_span, call_scope) &&
                     emit_str(me, out, "\n", 1u, false, call_span, call_scope) &&
                     emit_tok(me, out, MB_TOK_RPAREN, ")", call_span, call_scope);
            } else {
                /* ::core::fmt::Write::write_fmt(&mut (dst), <format_args>) */
                const char *const segs[4] = { "core", "fmt", "Write", "write_fmt" };
                size_t fmt_start = slices[1].start;
                if (!emit_path_cstrs(me, out, true, segs, 4u, call_span, call_scope) ||
                    !emit_tok(me, out, MB_TOK_LPAREN, "(", call_span, call_scope) ||
                    !emit_tok(me, out, MB_TOK_AMP, "&", call_span, call_scope) ||
                    !emit_tok(me, out, MB_TOK_KW_MUT, "mut", call_span, call_scope) ||
                    !emit_tok(me, out, MB_TOK_LPAREN, "(", call_span, call_scope) ||
                    !push_tokens_slice(me, out, dst_exp.items, 0u, dst_exp.len) ||
                    !emit_tok(me, out, MB_TOK_RPAREN, ")", call_span, call_scope) ||
                    !emit_tok(me, out, MB_TOK_COMMA, ",", call_span, call_scope)) {
                    builtin_oom(me, call_span);
                    goto write_done;
                }
                {
                    MbTokStream fmt_sub;
                    bool fa_ok;
                    if (!rebase_tok_slice(args, fmt_start, arg_len, &fmt_sub)) {
                        builtin_oom(me, call_span);
                        goto write_done;
                    }
                    fa_ok = builtin_format_args(me, fmt_sub.items, fmt_sub.len,
                                                bi == MB_BI_WRITELN, call_span, call_scope, out, depth);
                    mb_tok_stream_free(&fmt_sub);
                    if (!fa_ok) {
                        goto write_done;
                    }
                }
                ok = emit_tok(me, out, MB_TOK_RPAREN, ")", call_span, call_scope);
            }
            if (!ok && me->last_error.kind == MB_ME_OK) {
                builtin_oom(me, call_span);
            }
        write_done:
            free(slices);
            mb_tok_stream_free(&dst_exp);
            return ok;
        }

        case MB_BI_NONE:
            return false;
    }
    return false;
}

/* =========================================================================
 * Macro Registration & Lookup (#[macro_export], $crate, local scope)
 * ========================================================================= */

static bool register_macro_def(MbMacroExpander *me, MbMeMacroDef def) {
    size_t i;
    /* Replace existing macro with same (name, defining_crate) */
    for (i = 0u; i < me->def_count; i += 1u) {
        if (str_eq_n(me->defs[i].name, me->defs[i].name_len, def.name, def.name_len) &&
            str_eq_n(me->defs[i].defining_crate, me->defs[i].defining_crate_len,
                     def.defining_crate, def.defining_crate_len)) {
            macro_def_free_contents(&me->defs[i]);
            me->defs[i] = def;
            return true;
        }
    }
    if (me->def_count == me->def_cap) {
        MbMeMacroDef *ndefs = grow_array(me->defs, &me->def_cap, 16u, sizeof(MbMeMacroDef));
        if (ndefs == NULL) {
            macro_def_free_contents(&def);
            err_set(&me->last_error, MB_ME_ERR_OOM, (MbSpan){0u, 0u, 0u, 0u}, "out of memory");
            return false;
        }
        me->defs = ndefs;
    }
    me->defs[me->def_count] = def;
    me->def_count += 1u;
    return true;
}

static bool parse_macro_rules_def(
    MbMacroExpander *me,
    const char *defining_crate,
    bool is_exported,
    const MbTok *toks,
    size_t len,
    size_t mr_pos,     /* index of `macro_rules` ident */
    size_t *out_next
) {
    size_t p = mr_pos;
    size_t body_open, body_close;
    MbMeMacroDef def;
    MbMeMacroArm *arms = NULL;
    size_t arm_count = 0u;
    size_t arm_cap = 0u;
    size_t ap;

    memset(&def, 0, sizeof(def));
    if (p + 3u >= len ||
        !str_eq_cstr(toks[p].text, toks[p].text_len, "macro_rules") ||
        toks[p + 1u].kind != MB_TOK_BANG ||
        !tok_is_ident_or_kw(toks[p + 2u].kind) ||
        !is_open_delim_kind(toks[p + 3u].kind)) {
        err_set(&me->last_error, MB_ME_ERR_INVALID_DEF, toks[p].span,
                "malformed macro_rules! definition");
        return false;
    }

    body_open = p + 3u;
    body_close = toks[body_open].match_idx;
    if (body_close == SIZE_MAX || body_close >= len) {
        err_set(&me->last_error, MB_ME_ERR_UNBALANCED_DELIM, toks[body_open].span,
                "unclosed macro_rules! body");
        return false;
    }

    def.name = pool_dup_n(&me->pool, toks[p + 2u].text, toks[p + 2u].text_len);
    def.name_len = toks[p + 2u].text_len;
    def.defining_crate = pool_dup_cstr(&me->pool, defining_crate != NULL ? defining_crate : "crate");
    def.defining_crate_len = def.defining_crate != NULL ? strlen(def.defining_crate) : 0u;
    def.is_exported = is_exported;
    if (def.name == NULL || def.defining_crate == NULL) {
        err_set(&me->last_error, MB_ME_ERR_OOM, toks[p].span, "out of memory");
        return false;
    }

    /* Parse arms inside body_open + 1 .. body_close */
    ap = body_open + 1u;
    while (ap < body_close) {
        size_t pat_open, pat_close, tmpl_open, tmpl_close;
        MbMeMacroArm arm;
        memset(&arm, 0, sizeof(arm));

        if (!is_open_delim_kind(toks[ap].kind)) {
            err_set(&me->last_error, MB_ME_ERR_INVALID_DEF, toks[ap].span,
                    "expected pattern delimiter in macro_rules! '%.*s'",
                    clamp_fmt_len(def.name_len), def.name);
            goto fail;
        }
        pat_open = ap;
        pat_close = toks[pat_open].match_idx;
        if (pat_close == SIZE_MAX || pat_close >= body_close) {
            err_set(&me->last_error, MB_ME_ERR_UNBALANCED_DELIM, toks[pat_open].span,
                    "unclosed pattern group in macro_rules! '%.*s'",
                    clamp_fmt_len(def.name_len), def.name);
            goto fail;
        }
        if (pat_close + 2u >= body_close || toks[pat_close + 1u].kind != MB_TOK_FATARROW ||
            !is_open_delim_kind(toks[pat_close + 2u].kind)) {
            err_set(&me->last_error, MB_ME_ERR_INVALID_DEF, toks[pat_close].span,
                    "expected '=> { ... }' after pattern in macro_rules! '%.*s'",
                    clamp_fmt_len(def.name_len), def.name);
            goto fail;
        }
        tmpl_open = pat_close + 2u;
        tmpl_close = toks[tmpl_open].match_idx;
        if (tmpl_close == SIZE_MAX || tmpl_close >= body_close) {
            err_set(&me->last_error, MB_ME_ERR_UNBALANCED_DELIM, toks[tmpl_open].span,
                    "unclosed template group in macro_rules! '%.*s'",
                    clamp_fmt_len(def.name_len), def.name);
            goto fail;
        }

        if (!compile_pattern_range(&me->pool, toks, pat_open + 1u, pat_close, 0u,
                                   &arm.pat_nodes, &arm.pat_count, &me->last_error)) {
            goto fail;
        }
        if (!compile_template_range(&me->pool, toks, tmpl_open + 1u, tmpl_close, 0u,
                                    &arm.tmpl_nodes, &arm.tmpl_count, &me->last_error)) {
            size_t j;
            for (j = 0u; j < arm.pat_count; j += 1u) {
                pat_node_free(&arm.pat_nodes[j]);
            }
            free(arm.pat_nodes);
            goto fail;
        }

        if (arm_count == arm_cap) {
            MbMeMacroArm *narms = grow_array(arms, &arm_cap, 4u, sizeof(MbMeMacroArm));
            if (narms == NULL) {
                size_t j;
                for (j = 0u; j < arm.pat_count; j += 1u) { pat_node_free(&arm.pat_nodes[j]); }
                free(arm.pat_nodes);
                for (j = 0u; j < arm.tmpl_count; j += 1u) { tmpl_node_free(&arm.tmpl_nodes[j]); }
                free(arm.tmpl_nodes);
                err_set(&me->last_error, MB_ME_ERR_OOM, toks[ap].span, "out of memory");
                goto fail;
            }
            arms = narms;
        }
        arms[arm_count] = arm;
        arm_count += 1u;

        ap = tmpl_close + 1u;
        if (ap < body_close && toks[ap].kind == MB_TOK_SEMI) {
            ap += 1u;
        } else if (ap < body_close) {
            err_set(&me->last_error, MB_ME_ERR_INVALID_DEF, toks[ap].span,
                    "expected ';' between macro_rules! arms in '%.*s'",
                    clamp_fmt_len(def.name_len), def.name);
            goto fail;
        }
    }

    def.arms = arms;
    def.arm_count = arm_count;
    if (!register_macro_def(me, def)) {
        return false;
    }

    *out_next = body_close + 1u;
    if (toks[body_open].kind != MB_TOK_LBRACE && *out_next < len && toks[*out_next].kind == MB_TOK_SEMI) {
        *out_next += 1u;
    }
    return true;

fail:
    {
        size_t i, j;
        for (i = 0u; i < arm_count; i += 1u) {
            for (j = 0u; j < arms[i].pat_count; j += 1u) { pat_node_free(&arms[i].pat_nodes[j]); }
            free(arms[i].pat_nodes);
            for (j = 0u; j < arms[i].tmpl_count; j += 1u) { tmpl_node_free(&arms[i].tmpl_nodes[j]); }
            free(arms[i].tmpl_nodes);
        }
        free(arms);
    }
    return false;
}

/* Check if toks[pos..] is optional outer attrs #[...] followed by `macro_rules! name <delim>`. */
static bool check_macro_rules_item(
    const MbTok *toks,
    size_t len,
    size_t pos,
    size_t *out_mr_pos,
    bool *out_is_exported
) {
    size_t p = pos;
    bool exported = false;

    while (p + 1u < len && toks[p].kind == MB_TOK_HASH && toks[p + 1u].kind == MB_TOK_LBRACKET &&
           toks[p + 1u].match_idx != SIZE_MAX && toks[p + 1u].match_idx < len) {
        size_t close_idx = toks[p + 1u].match_idx;
        if (close_idx == p + 3u && toks[p + 2u].kind == MB_TOK_IDENT &&
            str_eq_cstr(toks[p + 2u].text, toks[p + 2u].text_len, "macro_export")) {
            exported = true;
        }
        p = close_idx + 1u;
    }

    if (p + 3u < len &&
        toks[p].kind == MB_TOK_IDENT &&
        str_eq_cstr(toks[p].text, toks[p].text_len, "macro_rules") &&
        toks[p + 1u].kind == MB_TOK_BANG &&
        tok_is_ident_or_kw(toks[p + 2u].kind) &&
        is_open_delim_kind(toks[p + 3u].kind)) {
        *out_mr_pos = p;
        *out_is_exported = exported;
        return true;
    }
    return false;
}

static const MbMeMacroDef *lookup_macro_def(
    const MbMacroExpander *me,
    const char *crate_prefix,
    size_t crate_prefix_len,
    const char *macro_name,
    size_t macro_name_len
) {
    size_t i;
    const char *cur_crate = me->crate_name != NULL ? me->crate_name : "crate";
    size_t cur_crate_len = strlen(cur_crate);

    if (crate_prefix != NULL && crate_prefix_len > 0u) {
        bool is_self_crate = str_eq_cstr(crate_prefix, crate_prefix_len, "crate") ||
                             str_eq_cstr(crate_prefix, crate_prefix_len, "self") ||
                             str_eq_cstr(crate_prefix, crate_prefix_len, "super") ||
                             str_eq_n(crate_prefix, crate_prefix_len, cur_crate, cur_crate_len);

        /* Exact crate match (exported, or same-crate non-exported) */
        for (i = me->def_count; i > 0u; i -= 1u) {
            const MbMeMacroDef *d = &me->defs[i - 1u];
            if (!str_eq_n(d->name, d->name_len, macro_name, macro_name_len)) {
                continue;
            }
            if (str_eq_n(d->defining_crate, d->defining_crate_len, crate_prefix, crate_prefix_len)) {
                if (d->is_exported || is_self_crate) {
                    return d;
                }
            }
            if (is_self_crate && str_eq_n(d->defining_crate, d->defining_crate_len,
                                          cur_crate, cur_crate_len)) {
                return d;
            }
        }
        return NULL;
    }

    /* Unqualified lookup: prefer current crate definitions first, then exported macros */
    for (i = me->def_count; i > 0u; i -= 1u) {
        const MbMeMacroDef *d = &me->defs[i - 1u];
        if (str_eq_n(d->name, d->name_len, macro_name, macro_name_len) &&
            str_eq_n(d->defining_crate, d->defining_crate_len, cur_crate, cur_crate_len)) {
            return d;
        }
    }
    for (i = me->def_count; i > 0u; i -= 1u) {
        const MbMeMacroDef *d = &me->defs[i - 1u];
        if (d->is_exported && str_eq_n(d->name, d->name_len, macro_name, macro_name_len)) {
            return d;
        }
    }
    return NULL;
}

static bool expand_user_macro(
    MbMacroExpander *me,
    const MbMeMacroDef *def,
    const MbTok *arg_toks,
    size_t arg_len,
    MbSpan call_span,
    MbTokStream *out,
    uint32_t depth
) {
    size_t a;
    MbTokStream tmp;
    uint32_t call_scope;

    for (a = 0u; a < def->arm_count; a += 1u) {
        const MbMeMacroArm *arm = &def->arms[a];
        MbMatchCtx ctx;
        MbBindEnv env;
        size_t end_pos = 0u;

        memset(&ctx, 0, sizeof(ctx));
        ctx.toks = arg_toks;
        ctx.max_steps = me->max_match_steps;
        bind_env_init(&env);

        if (match_pat_seq(&ctx, 0u, arm->pat_nodes, 0u, arm->pat_count, 0u, arg_len, &env, &end_pos) &&
            end_pos == arg_len) {
            size_t idx_stack[32];
            bool ok;
            memset(idx_stack, 0, sizeof(idx_stack));
            call_scope = me->next_hygiene_scope;
            me->next_hygiene_scope += 1u;

            mb_tok_stream_init(&tmp);
            ok = transcribe_nodes(def, arm->tmpl_nodes, arm->tmpl_count, &env, idx_stack, 0u,
                                  call_span, call_scope, me->max_output_tokens, &tmp, &me->last_error);
            bind_env_free(&env);
            if (!ok) {
                mb_tok_stream_free(&tmp);
                return false;
            }
            if (!mb_tok_stream_link_delims(&tmp, &me->last_error)) {
                mb_tok_stream_free(&tmp);
                return false;
            }
            ok = expand_slice(me, tmp.items, tmp.len, out, depth + 1u);
            mb_tok_stream_free(&tmp);
            return ok;
        }

        bind_env_free(&env);
        if (ctx.oom) {
            err_set(&me->last_error, MB_ME_ERR_OOM, call_span, "out of memory matching macro '%.*s'",
                    clamp_fmt_len(def->name_len), def->name);
            return false;
        }
        if (ctx.depth_limit_hit) {
            err_set(&me->last_error, MB_ME_ERR_RECURSION_LIMIT, call_span,
                    "pattern match nesting depth exceeded in macro '%.*s!'",
                    clamp_fmt_len(def->name_len), def->name);
            return false;
        }
        if (ctx.step_limit_hit) {
            err_set(&me->last_error, MB_ME_ERR_MATCH_STEP_LIMIT, call_span,
                    "pattern match step limit exceeded in macro '%.*s'",
                    clamp_fmt_len(def->name_len), def->name);
            return false;
        }
    }

    err_set(&me->last_error, MB_ME_ERR_NO_MATCHING_ARM, call_span,
            "no rules expected the token stream in invocation of macro '%.*s!'",
            clamp_fmt_len(def->name_len), def->name);
    return false;
}

/* Detect macro invocation `[::] seg (:: seg)* ! <delim>` starting at pos. */
typedef struct MbMacroCallInfo {
    const char *crate_prefix;
    size_t crate_prefix_len;
    const char *macro_name;
    size_t macro_name_len;
    bool is_std_prefix;    /* core / std / alloc */
    size_t bang_pos;
    size_t delim_open;
    size_t delim_close;
} MbMacroCallInfo;

static bool is_macro_path_prefix_tok(const MbTok *t) {
    return t->kind == MB_TOK_IDENT ||
           t->kind == MB_TOK_KW_CRATE ||
           t->kind == MB_TOK_KW_SELF_LOWER ||
           t->kind == MB_TOK_KW_SUPER;
}

static bool detect_macro_call(const MbTok *toks, size_t len, size_t pos, MbMacroCallInfo *info) {
    size_t p = pos;
    size_t seg_count = 0u;
    const char *first_seg = NULL;
    size_t first_seg_len = 0u;
    const char *last_seg = NULL;
    size_t last_seg_len = 0u;
    MbTokKind last_kind = MB_TOK_EOF;

    memset(info, 0, sizeof(*info));
    if (p < len && toks[p].kind == MB_TOK_COLONCOLON) {
        p += 1u;
    }
    if (p >= len || !is_macro_path_prefix_tok(&toks[p])) {
        return false;
    }

    first_seg = toks[p].text;
    first_seg_len = toks[p].text_len;
    last_seg = first_seg;
    last_seg_len = first_seg_len;
    last_kind = toks[p].kind;
    seg_count = 1u;
    p += 1u;

    while (p + 1u < len && toks[p].kind == MB_TOK_COLONCOLON && is_macro_path_prefix_tok(&toks[p + 1u])) {
        last_seg = toks[p + 1u].text;
        last_seg_len = toks[p + 1u].text_len;
        last_kind = toks[p + 1u].kind;
        seg_count += 1u;
        p += 2u;
    }

    /* Final segment must be a genuine identifier (never a keyword like `for ! {}` or `crate!`) */
    if (last_kind != MB_TOK_IDENT || str_eq_cstr(last_seg, last_seg_len, "macro_rules")) {
        return false;
    }
    if (p + 1u >= len || toks[p].kind != MB_TOK_BANG || !is_open_delim_kind(toks[p + 1u].kind)) {
        return false;
    }
    if (toks[p + 1u].match_idx == SIZE_MAX || toks[p + 1u].match_idx >= len) {
        return false;
    }

    if (seg_count > 1u) {
        info->crate_prefix = first_seg;
        info->crate_prefix_len = first_seg_len;
        info->is_std_prefix = str_eq_cstr(first_seg, first_seg_len, "core") ||
                              str_eq_cstr(first_seg, first_seg_len, "std") ||
                              str_eq_cstr(first_seg, first_seg_len, "alloc");
    }
    info->macro_name = last_seg;
    info->macro_name_len = last_seg_len;
    info->bang_pos = p;
    info->delim_open = p + 1u;
    info->delim_close = toks[p + 1u].match_idx;
    return true;
}

static bool expand_slice(
    MbMacroExpander *me,
    const MbTok *toks,
    size_t len,
    MbTokStream *out,
    uint32_t depth
) {
    size_t i = 0u;

    if (depth > me->max_depth) {
        MbSpan sp;
        memset(&sp, 0, sizeof(sp));
        if (len > 0u) {
            sp = toks[0].span;
        }
        err_set(&me->last_error, MB_ME_ERR_RECURSION_LIMIT, sp,
                "macro recursion limit reached (%lu)", (unsigned long)me->max_depth);
        return false;
    }

    while (i < len) {
        size_t mr_pos = 0u;
        bool is_exported = false;
        MbMacroCallInfo call;

        /* 1. [#[attr]*] macro_rules! name { ... } */
        if (check_macro_rules_item(toks, len, i, &mr_pos, &is_exported)) {
            size_t next_pos = i;
            if (!parse_macro_rules_def(me, me->crate_name, is_exported, toks, len, mr_pos, &next_pos)) {
                return false;
            }
            i = next_pos;
            continue;
        }

        /* 2. Macro invocation: [::] path ! <delim> */
        if (detect_macro_call(toks, len, i, &call)) {
            const MbMeMacroDef *def = NULL;
            MbBuiltinKind bi = MB_BI_NONE;
            MbSpan call_span = toks[i].span;

            if (call.is_std_prefix) {
                bi = classify_builtin(call.macro_name, call.macro_name_len);
                if (bi == MB_BI_NONE) {
                    def = lookup_macro_def(me, call.crate_prefix, call.crate_prefix_len,
                                           call.macro_name, call.macro_name_len);
                }
            } else if (call.crate_prefix != NULL) {
                def = lookup_macro_def(me, call.crate_prefix, call.crate_prefix_len,
                                       call.macro_name, call.macro_name_len);
                /* The imported module spelling mem::offset_of! has no crate prefix. */
                if (def == NULL && call.bang_pos == i + 3u &&
                    str_eq_cstr(call.crate_prefix, call.crate_prefix_len, "mem") &&
                    str_eq_cstr(call.macro_name, call.macro_name_len, "offset_of")) {
                    bi = MB_BI_OFFSET_OF;
                }
            } else {
                def = lookup_macro_def(me, NULL, 0u, call.macro_name, call.macro_name_len);
                if (def == NULL) {
                    bi = classify_builtin(call.macro_name, call.macro_name_len);
                }
            }

            if (def != NULL) {
                MbTokStream arg_stream;
                bool ok;
                if (!rebase_tok_slice(toks, call.delim_open + 1u, call.delim_close, &arg_stream)) {
                    err_set(&me->last_error, MB_ME_ERR_OOM, call_span, "out of memory");
                    return false;
                }
                ok = expand_user_macro(me, def, arg_stream.items, arg_stream.len,
                                       call_span, out, depth);
                mb_tok_stream_free(&arg_stream);
                if (!ok) {
                    return false;
                }
                i = call.delim_close + 1u;
                continue;
            }

            if (bi != MB_BI_NONE) {
                MbTokStream arg_stream;
                bool ok;
                if (!rebase_tok_slice(toks, call.delim_open + 1u, call.delim_close, &arg_stream)) {
                    err_set(&me->last_error, MB_ME_ERR_OOM, call_span, "out of memory");
                    return false;
                }
                ok = expand_builtin(me, bi, arg_stream.items, arg_stream.len,
                                    call_span, out, depth);
                mb_tok_stream_free(&arg_stream);
                if (!ok) {
                    return false;
                }
                i = call.delim_close + 1u;
                continue;
            }

            if (me->error_on_unknown_macro) {
                err_set(&me->last_error, MB_ME_ERR_UNKNOWN_MACRO, call_span,
                        "unknown macro '%.*s!'", clamp_fmt_len(call.macro_name_len), call.macro_name);
                return false;
            }
            /* Non-strict mode: emit path + '!' untouched and continue into delimiter group */
            {
                size_t k;
                if (!output_room(out, call.bang_pos - i + 1u, me->max_output_tokens,
                                 call_span, &me->last_error)) {
                    return false;
                }
                for (k = i; k <= call.bang_pos; k += 1u) {
                    if (!stream_push_owned(out, toks[k])) {
                        err_set(&me->last_error, MB_ME_ERR_OOM, toks[k].span, "out of memory");
                        return false;
                    }
                }
                i = call.bang_pos + 1u;
                continue;
            }
        }

        /* 3. Regular token: pass through */
        if (!output_room(out, 1u, me->max_output_tokens, toks[i].span, &me->last_error)) {
            return false;
        }
        if (!stream_push_owned(out, toks[i])) {
            err_set(&me->last_error, MB_ME_ERR_OOM, toks[i].span, "out of memory");
            return false;
        }
        i += 1u;
    }

    return true;
}

/* =========================================================================
 * Expander Lifecycle, Configuration, and Public Entry Points
 * ========================================================================= */

void mb_me_init(MbMacroExpander *me) {
    memset(me, 0, sizeof(*me));
    pool_init(&me->pool);
    me->crate_name = "crate";
    me->file_name = "<input>";
    me->module_path = "crate";
    me->max_depth = MB_ME_DEFAULT_MAX_DEPTH;
    me->max_output_tokens = MB_ME_DEFAULT_MAX_OUTPUT_TOKENS;
    me->max_match_steps = MB_ME_DEFAULT_MAX_MATCH_STEPS;
    me->next_hygiene_scope = 1u;
    me->error_on_unknown_macro = false;
}

void mb_me_free(MbMacroExpander *me) {
    size_t i;
    if (me == NULL) {
        return;
    }
    for (i = 0u; i < me->def_count; i += 1u) {
        macro_def_free_contents(&me->defs[i]);
    }
    free(me->defs);
    free(me->cfg_entries);
    free(me->env_entries);
    free(me->vfiles);
    pool_free(&me->pool);
    memset(me, 0, sizeof(*me));
}

static void set_context_string(MbMacroExpander *me, const char **field, const char *value) {
    *field = pool_dup_cstr(&me->pool, value);
    (void)context_ready(me);
}

void mb_me_set_crate_name(MbMacroExpander *me, const char *crate_name) {
    set_context_string(me, &me->crate_name, crate_name != NULL ? crate_name : "crate");
}

void mb_me_set_file_name(MbMacroExpander *me, const char *file_name) {
    set_context_string(me, &me->file_name, file_name != NULL ? file_name : "<input>");
}

void mb_me_set_module_path(MbMacroExpander *me, const char *module_path) {
    set_context_string(me, &me->module_path, module_path != NULL ? module_path : "crate");
}

void mb_me_set_max_depth(MbMacroExpander *me, uint32_t max_depth) {
    me->max_depth = max_depth;
}

void mb_me_set_max_output_tokens(MbMacroExpander *me, uint32_t max_tokens) {
    me->max_output_tokens = max_tokens;
}

void mb_me_set_max_match_steps(MbMacroExpander *me, uint32_t max_steps) {
    me->max_match_steps = max_steps;
}

void mb_me_set_error_on_unknown_macro(MbMacroExpander *me, bool strict) {
    me->error_on_unknown_macro = strict;
}

static bool kv_push(
    MbMePool *pool,
    MbMeKvEntry **arr,
    size_t *count,
    size_t *cap,
    const char *key,
    const char *val,
    size_t val_len,
    bool has_val
) {
    MbMeKvEntry e;
    if (*count == *cap) {
        MbMeKvEntry *narr = grow_array(*arr, cap, 8u, sizeof(MbMeKvEntry));
        if (narr == NULL) {
            return false;
        }
        *arr = narr;
    }
    e.key = pool_dup_cstr(pool, key != NULL ? key : "");
    e.key_len = e.key != NULL ? strlen(e.key) : 0u;
    if (e.key == NULL) {
        return false;
    }
    if (has_val) {
        e.val = pool_dup_n(pool, val, val_len);
        e.val_len = val_len;
        if (e.val == NULL) {
            return false;
        }
    } else {
        e.val = NULL;
        e.val_len = 0u;
    }
    (*arr)[*count] = e;
    *count += 1u;
    return true;
}

void mb_me_set_cfg_callback(MbMacroExpander *me, MbCfgPredicateFn fn, void *user_data) {
    me->cfg_fn = fn;
    me->cfg_ud = user_data;
}

bool mb_me_add_cfg_flag(MbMacroExpander *me, const char *key) {
    return kv_push(&me->pool, &me->cfg_entries, &me->cfg_count, &me->cfg_cap,
                   key, NULL, 0u, false);
}

bool mb_me_add_cfg_kv(MbMacroExpander *me, const char *key, const char *value) {
    return kv_push(&me->pool, &me->cfg_entries, &me->cfg_count, &me->cfg_cap,
                   key, value, value != NULL ? strlen(value) : 0u, true);
}

void mb_me_set_env_callback(MbMacroExpander *me, MbEnvLookupFn fn, void *user_data) {
    me->env_fn = fn;
    me->env_ud = user_data;
}

bool mb_me_set_env(MbMacroExpander *me, const char *key, const char *value) {
    size_t i;
    size_t klen = key != NULL ? strlen(key) : 0u;
    size_t vlen = value != NULL ? strlen(value) : 0u;
    for (i = 0u; i < me->env_count; i += 1u) {
        if (str_eq_n(me->env_entries[i].key, me->env_entries[i].key_len, key, klen)) {
            char *vdup = pool_dup_n(&me->pool, value != NULL ? value : "", vlen);
            if (vdup == NULL) {
                return false;
            }
            me->env_entries[i].val = vdup;
            me->env_entries[i].val_len = vlen;
            return true;
        }
    }
    return kv_push(&me->pool, &me->env_entries, &me->env_count, &me->env_cap,
                   key, value, vlen, true);
}

void mb_me_set_include_callback(MbMacroExpander *me, MbIncludeLookupFn fn, void *user_data) {
    me->include_fn = fn;
    me->include_ud = user_data;
}

bool mb_me_add_virtual_file(MbMacroExpander *me, const char *path, const char *data, size_t len) {
    return kv_push(&me->pool, &me->vfiles, &me->vfile_count, &me->vfile_cap,
                   path, data, len, true);
}

bool mb_me_register_source(MbMacroExpander *me, const char *crate_name, const char *src, size_t src_len) {
    MbTokStream stream;
    size_t i = 0u;

    err_clear(&me->last_error);
    if (!context_ready(me)) {
        return false;
    }
    mb_tok_stream_init(&stream);
    if (!mb_tok_stream_lex(src, src_len, &stream, &me->last_error)) {
        return false;
    }

    while (i < stream.len) {
        size_t mr_pos = 0u;
        bool is_exported = false;
        if (check_macro_rules_item(stream.items, stream.len, i, &mr_pos, &is_exported)) {
            size_t next_pos = i;
            if (!parse_macro_rules_def(me, crate_name, is_exported, stream.items, stream.len,
                                       mr_pos, &next_pos)) {
                mb_tok_stream_free(&stream);
                return false;
            }
            i = next_pos;
            continue;
        }
        i += 1u;
    }

    mb_tok_stream_free(&stream);
    return true;
}

bool mb_me_expand_stream(MbMacroExpander *me, const MbTokStream *in, MbTokStream *out) {
    err_clear(&me->last_error);
    if (out == NULL || out == in) {
        err_set(&me->last_error, MB_ME_ERR_BUILTIN_ARGS, (MbSpan){0},
                "expansion requires a separate output stream");
        return false;
    }
    mb_tok_stream_init(out);
    if (!context_ready(me)) {
        return false;
    }
    if (in == NULL || in->len == 0u) {
        return true;
    }
    if (!validate_tok_slice(in->items, in->len, &me->last_error) ||
        !expand_slice(me, in->items, in->len, out, 0u)) {
        mb_tok_stream_free(out);
        return false;
    }
    if (!mb_tok_stream_link_delims(out, &me->last_error)) {
        mb_tok_stream_free(out);
        return false;
    }
    return true;
}

bool mb_me_expand_source(MbMacroExpander *me, const char *src, size_t src_len, MbTokStream *out) {
    MbTokStream in;
    bool ok;

    err_clear(&me->last_error);
    if (out == NULL) {
        err_set(&me->last_error, MB_ME_ERR_BUILTIN_ARGS, (MbSpan){0}, "missing output stream");
        return false;
    }
    mb_tok_stream_init(out);
    if (!context_ready(me)) {
        return false;
    }
    mb_tok_stream_init(&in);
    if (!mb_tok_stream_lex(src, src_len, &in, &me->last_error)) {
        return false;
    }
    ok = mb_me_expand_stream(me, &in, out);
    mb_tok_stream_free(&in);
    return ok;
}

bool mb_me_expand_tree(MbMacroExpander *me, const MbTokenTree *in_root, MbTokenTree *out_root) {
    MbTokStream in_s, out_s;
    bool ok;

    err_clear(&me->last_error);
    if (out_root == NULL || out_root == in_root) {
        err_set(&me->last_error, MB_ME_ERR_BUILTIN_ARGS, (MbSpan){0},
                "expansion requires a separate output tree");
        return false;
    }
    mb_tt_init(out_root);
    if (!context_ready(me)) {
        return false;
    }
    mb_tok_stream_init(&in_s);
    mb_tok_stream_init(&out_s);

    if (!mb_tt_to_stream(in_root, &in_s, &me->last_error)) {
        return false;
    }
    ok = mb_me_expand_stream(me, &in_s, &out_s);
    mb_tok_stream_free(&in_s);
    if (!ok) {
        return false;
    }
    ok = mb_tt_from_stream(&out_s, out_root, &me->last_error);
    mb_tok_stream_free(&out_s);
    return ok;
}

const MbMeError *mb_me_last_error(const MbMacroExpander *me) {
    return &me->last_error;
}

bool mb_me_has_exported_macro(const MbMacroExpander *me, const char *crate_name, const char *macro_name) {
    size_t i;
    size_t clen = crate_name != NULL ? strlen(crate_name) : 0u;
    size_t mlen = macro_name != NULL ? strlen(macro_name) : 0u;
    for (i = 0u; i < me->def_count; i += 1u) {
        const MbMeMacroDef *d = &me->defs[i];
        if (d->is_exported &&
            str_eq_n(d->defining_crate, d->defining_crate_len, crate_name, clen) &&
            str_eq_n(d->name, d->name_len, macro_name, mlen)) {
            return true;
        }
    }
    return false;
}
