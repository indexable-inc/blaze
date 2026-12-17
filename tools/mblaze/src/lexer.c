#include "lexer.h"
#include "diag.h"

#include <stdlib.h>
#include <string.h>

typedef struct MbLexer {
    MbArena *arena;
    const char *filename;
    const char *src;
    size_t len;
    size_t pos;
    uint32_t line;
    uint32_t col;
    FILE *err_out;
    bool had_error;
} MbLexer;

static bool mb_is_alpha(unsigned char c) {
    return (c >= (unsigned char)'a' && c <= (unsigned char)'z') ||
           (c >= (unsigned char)'A' && c <= (unsigned char)'Z');
}

static bool mb_is_digit(unsigned char c) {
    return c >= (unsigned char)'0' && c <= (unsigned char)'9';
}

static bool mb_is_ident_start(unsigned char c) {
    return mb_is_alpha(c) || c == (unsigned char)'_';
}

static bool mb_is_ident_cont(unsigned char c) {
    return mb_is_alpha(c) || mb_is_digit(c) || c == (unsigned char)'_';
}

static int mb_hex_digit(unsigned char c) {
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

static unsigned char lex_peek(const MbLexer *lx, size_t ahead) {
    if (lx->pos > lx->len || ahead >= lx->len - lx->pos) {
        return 0u;
    }
    return (unsigned char)lx->src[lx->pos + ahead];
}

static bool lex_eof(const MbLexer *lx) {
    return lx->pos >= lx->len;
}

static void lex_error(MbLexer *lx, uint32_t line, uint32_t col, const char *msg);

static unsigned char lex_advance(MbLexer *lx) {
    unsigned char c;
    if (lx->pos >= lx->len) {
        return 0u;
    }
    c = (unsigned char)lx->src[lx->pos];
    lx->pos += 1u;
    if ((c == (unsigned char)'\n' ? lx->line : lx->col) == UINT32_MAX) {
        if (!lx->had_error) {
            lex_error(lx, lx->line, lx->col, "source position exceeds 32-bit span");
        }
    } else if (c == (unsigned char)'\n') {
        lx->line += 1u;
        lx->col = 1u;
    } else {
        lx->col += 1u;
    }
    return c;
}

static void lex_error(MbLexer *lx, uint32_t line, uint32_t col, const char *msg) {
    MbDiagSink *sink = mb_diag_active();
    lx->had_error = true;
    if (sink != NULL &&
        (!mb_diag_record(sink, MB_DIAG_LEX, lx->filename, line, col, msg) ||
         sink->suppress_stream)) {
        return;
    }
    if (lx->err_out != NULL) {
        (void)fprintf(lx->err_out, "%s:%lu:%lu: lex error: %s\n",
                      lx->filename != NULL ? lx->filename : "<input>",
                      (unsigned long)line,
                      (unsigned long)col,
                      msg);
    }
}

static bool lex_skip_ws_and_comments(MbLexer *lx) {
    while (!lex_eof(lx)) {
        unsigned char c = lex_peek(lx, 0u);
        if (c == (unsigned char)' ' || c == (unsigned char)'\t' ||
            c == (unsigned char)'\r' || c == (unsigned char)'\n') {
            (void)lex_advance(lx);
            continue;
        }
        if (c == (unsigned char)'/' && lex_peek(lx, 1u) == (unsigned char)'/') {
            (void)lex_advance(lx);
            (void)lex_advance(lx);
            while (!lex_eof(lx) && lex_peek(lx, 0u) != (unsigned char)'\n') {
                (void)lex_advance(lx);
            }
            continue;
        }
        if (c == (unsigned char)'/' && lex_peek(lx, 1u) == (unsigned char)'*') {
            uint32_t start_line = lx->line;
            uint32_t start_col = lx->col;
            uint32_t depth = 1u;
            (void)lex_advance(lx);
            (void)lex_advance(lx);
            while (!lex_eof(lx) && depth > 0u) {
                unsigned char cur = lex_peek(lx, 0u);
                unsigned char nxt = lex_peek(lx, 1u);
                if (cur == (unsigned char)'/' && nxt == (unsigned char)'*') {
                    (void)lex_advance(lx);
                    (void)lex_advance(lx);
                    if (depth == UINT32_MAX) {
                        lex_error(lx, start_line, start_col, "block comment nesting overflow");
                        return false;
                    }
                    depth += 1u;
                } else if (cur == (unsigned char)'*' && nxt == (unsigned char)'/') {
                    (void)lex_advance(lx);
                    (void)lex_advance(lx);
                    depth -= 1u;
                } else {
                    (void)lex_advance(lx);
                }
            }
            if (depth > 0u) {
                lex_error(lx, start_line, start_col, "unterminated block comment");
                return false;
            }
            continue;
        }
        break;
    }
    return true;
}

static MbTokKind lex_keyword_or_ident(MbStr s) {
    if (mb_str_eq_cstr(s, "fn")) { return MB_TOK_KW_FN; }
    if (mb_str_eq_cstr(s, "struct")) { return MB_TOK_KW_STRUCT; }
    if (mb_str_eq_cstr(s, "enum")) { return MB_TOK_KW_ENUM; }
    if (mb_str_eq_cstr(s, "impl")) { return MB_TOK_KW_IMPL; }
    if (mb_str_eq_cstr(s, "trait")) { return MB_TOK_KW_TRAIT; }
    if (mb_str_eq_cstr(s, "mod")) { return MB_TOK_KW_MOD; }
    if (mb_str_eq_cstr(s, "use")) { return MB_TOK_KW_USE; }
    if (mb_str_eq_cstr(s, "type")) { return MB_TOK_KW_TYPE; }
    if (mb_str_eq_cstr(s, "static")) { return MB_TOK_KW_STATIC; }
    if (mb_str_eq_cstr(s, "let")) { return MB_TOK_KW_LET; }
    if (mb_str_eq_cstr(s, "mut")) { return MB_TOK_KW_MUT; }
    if (mb_str_eq_cstr(s, "const")) { return MB_TOK_KW_CONST; }
    if (mb_str_eq_cstr(s, "pub")) { return MB_TOK_KW_PUB; }
    if (mb_str_eq_cstr(s, "if")) { return MB_TOK_KW_IF; }
    if (mb_str_eq_cstr(s, "else")) { return MB_TOK_KW_ELSE; }
    if (mb_str_eq_cstr(s, "while")) { return MB_TOK_KW_WHILE; }
    if (mb_str_eq_cstr(s, "for")) { return MB_TOK_KW_FOR; }
    if (mb_str_eq_cstr(s, "in")) { return MB_TOK_KW_IN; }
    if (mb_str_eq_cstr(s, "loop")) { return MB_TOK_KW_LOOP; }
    if (mb_str_eq_cstr(s, "break")) { return MB_TOK_KW_BREAK; }
    if (mb_str_eq_cstr(s, "continue")) { return MB_TOK_KW_CONTINUE; }
    if (mb_str_eq_cstr(s, "return")) { return MB_TOK_KW_RETURN; }
    if (mb_str_eq_cstr(s, "match")) { return MB_TOK_KW_MATCH; }
    if (mb_str_eq_cstr(s, "using")) { return MB_TOK_KW_USING; }
    if (mb_str_eq_cstr(s, "as")) { return MB_TOK_KW_AS; }
    if (mb_str_eq_cstr(s, "true")) { return MB_TOK_KW_TRUE; }
    if (mb_str_eq_cstr(s, "false")) { return MB_TOK_KW_FALSE; }
    if (mb_str_eq_cstr(s, "self")) { return MB_TOK_KW_SELF_LOWER; }
    if (mb_str_eq_cstr(s, "Self")) { return MB_TOK_KW_SELF_UPPER; }
    if (mb_str_eq_cstr(s, "crate")) { return MB_TOK_KW_CRATE; }
    if (mb_str_eq_cstr(s, "super")) { return MB_TOK_KW_SUPER; }
    if (mb_str_eq_cstr(s, "unsafe")) { return MB_TOK_KW_UNSAFE; }
    if (mb_str_eq_cstr(s, "where")) { return MB_TOK_KW_WHERE; }
    if (mb_str_eq_cstr(s, "move")) { return MB_TOK_KW_MOVE; }
    if (mb_str_eq_cstr(s, "dyn")) { return MB_TOK_KW_DYN; }
    if (mb_str_eq_cstr(s, "ref")) { return MB_TOK_KW_REF; }
    if (mb_str_eq_cstr(s, "extern")) { return MB_TOK_KW_EXTERN; }
    return MB_TOK_IDENT;
}

static bool lex_valid_scalar(uint32_t cp) {
    return cp <= 0x10FFFFu && (cp < 0xD800u || cp > 0xDFFFu);
}

static void push_utf8_cp(MbStrBuf *sb, uint32_t cp) {
    if (cp <= 0x7Fu) {
        mb_strbuf_push_char(sb, (char)(uint8_t)cp);
    } else if (cp <= 0x7FFu) {
        mb_strbuf_push_char(sb, (char)(uint8_t)(0xC0u | (cp >> 6u)));
        mb_strbuf_push_char(sb, (char)(uint8_t)(0x80u | (cp & 0x3Fu)));
    } else if (cp <= 0xFFFFu) {
        mb_strbuf_push_char(sb, (char)(uint8_t)(0xE0u | (cp >> 12u)));
        mb_strbuf_push_char(sb, (char)(uint8_t)(0x80u | ((cp >> 6u) & 0x3Fu)));
        mb_strbuf_push_char(sb, (char)(uint8_t)(0x80u | (cp & 0x3Fu)));
    } else {
        mb_strbuf_push_char(sb, (char)(uint8_t)(0xF0u | (cp >> 18u)));
        mb_strbuf_push_char(sb, (char)(uint8_t)(0x80u | ((cp >> 12u) & 0x3Fu)));
        mb_strbuf_push_char(sb, (char)(uint8_t)(0x80u | ((cp >> 6u) & 0x3Fu)));
        mb_strbuf_push_char(sb, (char)(uint8_t)(0x80u | (cp & 0x3Fu)));
    }
}

static bool lex_escape_cp(MbLexer *lx, uint32_t line, uint32_t col, uint32_t *out_cp, bool *out_unicode) {
    unsigned char esc;
    *out_unicode = false;
    if (lex_eof(lx)) {
        lex_error(lx, line, col, "unterminated escape sequence");
        return false;
    }
    esc = lex_advance(lx);
    switch (esc) {
        case (unsigned char)'n': *out_cp = (uint32_t)(uint8_t)'\n'; return true;
        case (unsigned char)'r': *out_cp = (uint32_t)(uint8_t)'\r'; return true;
        case (unsigned char)'t': *out_cp = (uint32_t)(uint8_t)'\t'; return true;
        case (unsigned char)'\\': *out_cp = (uint32_t)(uint8_t)'\\'; return true;
        case (unsigned char)'\'': *out_cp = (uint32_t)(uint8_t)'\''; return true;
        case (unsigned char)'"': *out_cp = (uint32_t)(uint8_t)'"'; return true;
        case (unsigned char)'0': *out_cp = 0u; return true;
        case (unsigned char)'x': {
            int hi;
            int lo;
            if (lx->len - lx->pos < 2u) {
                lex_error(lx, line, col, "incomplete \\xHH hex escape");
                return false;
            }
            hi = mb_hex_digit(lex_advance(lx));
            lo = mb_hex_digit(lex_advance(lx));
            if (hi < 0 || lo < 0) {
                lex_error(lx, line, col, "invalid hex digit in \\xHH escape");
                return false;
            }
            *out_cp = (uint32_t)((hi << 4) | lo);
            return true;
        }
        case (unsigned char)'u': {
            uint32_t val = 0u;
            size_t digits = 0u;
            if (lex_eof(lx) || lex_peek(lx, 0u) != (unsigned char)'{') {
                lex_error(lx, line, col, "expected '{' in \\u{...} unicode escape");
                return false;
            }
            (void)lex_advance(lx);
            while (!lex_eof(lx) && lex_peek(lx, 0u) != (unsigned char)'}') {
                unsigned char ch_u = lex_advance(lx);
                int d;
                if (ch_u == (unsigned char)'_') {
                    continue;
                }
                d = mb_hex_digit(ch_u);
                if (d < 0) {
                    lex_error(lx, line, col, "invalid hex digit in \\u{...} unicode escape");
                    return false;
                }
                if (digits >= 6u) {
                    lex_error(lx, line, col, "unicode escape out of range");
                    return false;
                }
                val = (val << 4u) | (uint32_t)d;
                digits += 1u;
            }
            if (lex_eof(lx) || lex_peek(lx, 0u) != (unsigned char)'}' || digits == 0u || !lex_valid_scalar(val)) {
                lex_error(lx, line, col, "invalid or unterminated \\u{...} unicode escape");
                return false;
            }
            (void)lex_advance(lx); /* '}' */
            *out_cp = val;
            *out_unicode = true;
            return true;
        }
        default:
            lex_error(lx, line, col, "unknown escape sequence");
            return false;
    }
}

static MbToken lex_number(MbLexer *lx, uint32_t start_line, uint32_t start_col, size_t start_pos) {
    MbToken tok = {0};
    uint64_t base = 10u;
    uint64_t lo = 0u;
    uint64_t hi = 0u;
    size_t digits = 0u;
    bool overflow = false;

    tok.span.line = start_line;
    tok.span.col = start_col;
    tok.span.offset = start_pos;

    if (lex_peek(lx, 0u) == (unsigned char)'0') {
        unsigned char nxt = lex_peek(lx, 1u);
        if (nxt == (unsigned char)'x' || nxt == (unsigned char)'X') {
            base = 16u;
            (void)lex_advance(lx);
            (void)lex_advance(lx);
        } else if (nxt == (unsigned char)'b' || nxt == (unsigned char)'B') {
            base = 2u;
            (void)lex_advance(lx);
            (void)lex_advance(lx);
        } else if (nxt == (unsigned char)'o' || nxt == (unsigned char)'O') {
            base = 8u;
            (void)lex_advance(lx);
            (void)lex_advance(lx);
        }
    }

    while (!lex_eof(lx)) {
        unsigned char c = lex_peek(lx, 0u);
        int d;
        if (c == (unsigned char)'_') {
            (void)lex_advance(lx);
            continue;
        }
        if (base == 16u) {
            d = mb_hex_digit(c);
        } else if (mb_is_digit(c)) {
            d = (int)(c - (unsigned char)'0');
        } else {
            break;
        }
        if (d < 0 || (uint64_t)d >= base) {
            break;
        }
        (void)lex_advance(lx);
        digits += 1u;
        if (!overflow) {
            /* Exact 128-bit accumulate: (hi:lo) = (hi:lo) * base + d using 32-bit limbs */
            uint64_t w0 = (lo & UINT64_C(0xFFFFFFFF)) * base + (uint64_t)d;
            uint64_t w1 = (lo >> 32u) * base + (w0 >> 32u);
            uint64_t w2 = (hi & UINT64_C(0xFFFFFFFF)) * base + (w1 >> 32u);
            uint64_t w3 = (hi >> 32u) * base + (w2 >> 32u);
            if ((w3 >> 32u) != UINT64_C(0)) {
                overflow = true;
            } else {
                lo = (w0 & UINT64_C(0xFFFFFFFF)) | ((w1 & UINT64_C(0xFFFFFFFF)) << 32u);
                hi = (w2 & UINT64_C(0xFFFFFFFF)) | ((w3 & UINT64_C(0xFFFFFFFF)) << 32u);
            }
        }
    }

    if (digits == 0u) {
        lex_error(lx, start_line, start_col, "integer literal has no digits");
        tok.kind = MB_TOK_ERROR;
        return tok;
    }

    /* Check for floating-point literal: decimal `.digit` / trailing `.`, `[eE][+-]?digit`, or `f32`/`f64` suffix */
    if (base == 10u) {
        unsigned char c0 = lex_peek(lx, 0u);
        unsigned char c1 = lex_peek(lx, 1u);
        bool has_dot = (c0 == (unsigned char)'.' &&
                        c1 != (unsigned char)'.' &&
                        c1 != (unsigned char)'$' &&
                        !mb_is_ident_start(c1));
        /* A bare exponent marker must reach the missing-digit diagnostic
         * instead of being consumed as an integer suffix. */
        bool has_exp = c0 == (unsigned char)'e' || c0 == (unsigned char)'E';
        bool has_fsuf = (c0 == (unsigned char)'f' &&
                         ((c1 == (unsigned char)'3' && lex_peek(lx, 2u) == (unsigned char)'2') ||
                          (c1 == (unsigned char)'6' && lex_peek(lx, 2u) == (unsigned char)'4')));
        if (has_dot || has_exp || has_fsuf) {
            MbStrBuf fb;
            size_t j;
            mb_strbuf_init(&fb);
            /* Copy integer part without underscores */
            for (j = start_pos; j < lx->pos; j += 1u) {
                if (lx->src[j] != '_') {
                    mb_strbuf_push_char(&fb, lx->src[j]);
                }
            }
            if (has_dot) {
                size_t frac_digits = 0u;
                (void)lex_advance(lx); /* '.' */
                mb_strbuf_push_char(&fb, '.');
                while (!lex_eof(lx)) {
                    unsigned char dc = lex_peek(lx, 0u);
                    if (dc == (unsigned char)'_') {
                        (void)lex_advance(lx);
                        continue;
                    }
                    if (!mb_is_digit(dc)) {
                        break;
                    }
                    (void)lex_advance(lx);
                    mb_strbuf_push_char(&fb, (char)dc);
                    frac_digits += 1u;
                }
                if (frac_digits == 0u) {
                    mb_strbuf_push_char(&fb, '0');
                }
            }
            if (!lex_eof(lx) && (lex_peek(lx, 0u) == (unsigned char)'e' ||
                                 lex_peek(lx, 0u) == (unsigned char)'E')) {
                bool has_exp_digit = false;
                (void)lex_advance(lx);
                mb_strbuf_push_char(&fb, 'e');
                if (!lex_eof(lx) && (lex_peek(lx, 0u) == (unsigned char)'+' ||
                                     lex_peek(lx, 0u) == (unsigned char)'-')) {
                    char sign = (char)lex_advance(lx);
                    mb_strbuf_push_char(&fb, sign);
                }
                while (!lex_eof(lx)) {
                    unsigned char dc = lex_peek(lx, 0u);
                    if (dc == (unsigned char)'_') {
                        (void)lex_advance(lx);
                        continue;
                    }
                    if (!mb_is_digit(dc)) {
                        break;
                    }
                    (void)lex_advance(lx);
                    mb_strbuf_push_char(&fb, (char)dc);
                    has_exp_digit = true;
                }
                if (!has_exp_digit) {
                    mb_strbuf_free(&fb);
                    lex_error(lx, start_line, start_col, "float exponent has no digits");
                    tok.kind = MB_TOK_ERROR;
                    return tok;
                }
            }
            /* Optional float suffix: f32 / f64 */
            if (!lex_eof(lx) && mb_is_ident_start(lex_peek(lx, 0u))) {
                size_t suf_start = lx->pos;
                while (!lex_eof(lx) && mb_is_ident_cont(lex_peek(lx, 0u))) {
                    (void)lex_advance(lx);
                }
                tok.int_suffix.ptr = lx->src + suf_start;
                tok.int_suffix.len = lx->pos - suf_start;
            }
            tok.str_val = mb_arena_copy_str(lx->arena, mb_strbuf_as_str(&fb));
            mb_strbuf_free(&fb);
            tok.kind = MB_TOK_FLOAT;
            tok.span.len = lx->pos - start_pos;
            tok.text.ptr = lx->src + start_pos;
            tok.text.len = tok.span.len;
            return tok;
        }
    }

    if (overflow) {
        lex_error(lx, start_line, start_col, "integer literal overflows u128");
        tok.kind = MB_TOK_ERROR;
        return tok;
    }

    /* Optional type suffix (e.g. u8, u64, u128, usize, i64) */
    if (!lex_eof(lx) && mb_is_ident_start(lex_peek(lx, 0u))) {
        size_t suf_start = lx->pos;
        while (!lex_eof(lx) && mb_is_ident_cont(lex_peek(lx, 0u))) {
            (void)lex_advance(lx);
        }
        tok.int_suffix.ptr = lx->src + suf_start;
        tok.int_suffix.len = lx->pos - suf_start;
    }

    tok.kind = MB_TOK_INT;
    tok.span.len = lx->pos - start_pos;
    tok.text.ptr = lx->src + start_pos;
    tok.text.len = tok.span.len;
    tok.int_val = lo;
    tok.int_val_hi = hi;
    return tok;
}

static MbToken lex_string_kind(MbLexer *lx, uint32_t start_line, uint32_t start_col, size_t start_pos, MbTokKind kind) {
    MbToken tok = {0};
    MbStrBuf sb;

    tok.span.line = start_line;
    tok.span.col = start_col;
    tok.span.offset = start_pos;

    mb_strbuf_init(&sb);
    (void)lex_advance(lx); /* opening '"' */

    while (!lex_eof(lx)) {
        unsigned char c = lex_peek(lx, 0u);
        if (c == (unsigned char)'"') {
            (void)lex_advance(lx);
            tok.kind = kind;
            tok.span.len = lx->pos - start_pos;
            tok.text.ptr = lx->src + start_pos;
            tok.text.len = tok.span.len;
            tok.str_val = mb_arena_copy_str(lx->arena, mb_strbuf_as_str(&sb));
            mb_strbuf_free(&sb);
            return tok;
        }
        if (c == (unsigned char)'\\') {
            uint32_t eline = lx->line;
            uint32_t ecol = lx->col;
            (void)lex_advance(lx);
            if (!lex_eof(lx) && (lex_peek(lx, 0u) == (unsigned char)'\n' ||
                                 lex_peek(lx, 0u) == (unsigned char)'\r')) {
                while (!lex_eof(lx) && (lex_peek(lx, 0u) == (unsigned char)'\n' ||
                                        lex_peek(lx, 0u) == (unsigned char)'\r' ||
                                        lex_peek(lx, 0u) == (unsigned char)' ' ||
                                        lex_peek(lx, 0u) == (unsigned char)'\t')) {
                    (void)lex_advance(lx);
                }
                continue;
            }
            {
                uint32_t cp = 0u;
                bool is_uni = false;
                if (!lex_escape_cp(lx, eline, ecol, &cp, &is_uni)) {
                    mb_strbuf_free(&sb);
                    tok.kind = MB_TOK_ERROR;
                    return tok;
                }
                if (is_uni) {
                    push_utf8_cp(&sb, cp);
                } else {
                    mb_strbuf_push_char(&sb, (char)(uint8_t)cp);
                }
            }
        } else {
            mb_strbuf_push_char(&sb, (char)lex_advance(lx));
        }
    }

    mb_strbuf_free(&sb);
    lex_error(lx, start_line, start_col, "unterminated string literal at EOF");
    tok.kind = MB_TOK_ERROR;
    return tok;
}

static MbToken lex_raw_string(MbLexer *lx, uint32_t start_line, uint32_t start_col, size_t start_pos, MbTokKind kind) {
    MbToken tok = {0};
    MbStrBuf sb;
    size_t hashes = 0u;

    tok.span.line = start_line;
    tok.span.col = start_col;
    tok.span.offset = start_pos;

    while (!lex_eof(lx) && lex_peek(lx, 0u) == (unsigned char)'#') {
        (void)lex_advance(lx);
        hashes += 1u;
    }
    if (lex_eof(lx) || lex_peek(lx, 0u) != (unsigned char)'"') {
        lex_error(lx, start_line, start_col, "expected '\"' in raw string literal");
        tok.kind = MB_TOK_ERROR;
        return tok;
    }
    (void)lex_advance(lx); /* opening '"' */
    mb_strbuf_init(&sb);

    while (!lex_eof(lx)) {
        unsigned char c = lex_advance(lx);
        if (c == (unsigned char)'"') {
            size_t matched = 0u;
            while (matched < hashes && !lex_eof(lx) && lex_peek(lx, 0u) == (unsigned char)'#') {
                (void)lex_advance(lx);
                matched += 1u;
            }
            if (matched == hashes) {
                tok.kind = kind;
                tok.span.len = lx->pos - start_pos;
                tok.text.ptr = lx->src + start_pos;
                tok.text.len = tok.span.len;
                tok.str_val = mb_arena_copy_str(lx->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                return tok;
            }
            mb_strbuf_push_char(&sb, '"');
            while (matched > 0u) {
                mb_strbuf_push_char(&sb, '#');
                matched -= 1u;
            }
        } else {
            mb_strbuf_push_char(&sb, (char)c);
        }
    }

    mb_strbuf_free(&sb);
    lex_error(lx, start_line, start_col, "unterminated raw string literal");
    tok.kind = MB_TOK_ERROR;
    return tok;
}

static MbToken lex_char(MbLexer *lx, uint32_t start_line, uint32_t start_col, size_t start_pos, bool is_byte) {
    MbToken tok = {0};
    uint32_t ch = 0u;

    tok.span.line = start_line;
    tok.span.col = start_col;
    tok.span.offset = start_pos;

    /* Distinguish lifetimes ('a, 'static, '_) from char literals ('a', '\n') */
    if (!is_byte && mb_is_ident_start(lex_peek(lx, 1u)) && lex_peek(lx, 2u) != (unsigned char)'\'') {
        (void)lex_advance(lx); /* '\'' */
        while (!lex_eof(lx) && mb_is_ident_cont(lex_peek(lx, 0u))) {
            (void)lex_advance(lx);
        }
        tok.kind = MB_TOK_LIFETIME;
        tok.span.len = lx->pos - start_pos;
        tok.text.ptr = lx->src + start_pos;
        tok.text.len = tok.span.len;
        return tok;
    }

    (void)lex_advance(lx); /* opening '\'' */
    if (lex_eof(lx) || lex_peek(lx, 0u) == (unsigned char)'\'' ||
        lex_peek(lx, 0u) == (unsigned char)'\n') {
        lex_error(lx, start_line, start_col, "empty or unterminated char literal");
        tok.kind = MB_TOK_ERROR;
        return tok;
    }

    if (lex_peek(lx, 0u) == (unsigned char)'\\') {
        uint32_t eline = lx->line;
        uint32_t ecol = lx->col;
        bool is_uni = false;
        (void)lex_advance(lx);
        if (!lex_escape_cp(lx, eline, ecol, &ch, &is_uni)) {
            tok.kind = MB_TOK_ERROR;
            return tok;
        }
        if ((is_byte && is_uni) || (!is_byte && !is_uni && ch > 0x7Fu)) {
            lex_error(lx, eline, ecol, is_byte ? "unicode escape in byte literal"
                                              : "non-ASCII hex escape in char literal");
            tok.kind = MB_TOK_ERROR;
            return tok;
        }
    } else {
        unsigned char b0 = lex_advance(lx);
        if ((b0 & 0x80u) == 0u) {
            ch = (uint32_t)b0;
        } else if (is_byte) {
            lex_error(lx, start_line, start_col, "non-ASCII character in byte literal");
            tok.kind = MB_TOK_ERROR;
            return tok;
        } else {
            unsigned int remaining;
            uint32_t minimum;
            if (b0 < 0xC2u || b0 > 0xF4u) {
                lex_error(lx, start_line, start_col, "invalid UTF-8 lead byte in char literal");
                tok.kind = MB_TOK_ERROR;
                return tok;
            }
            remaining = b0 < 0xE0u ? 1u : b0 < 0xF0u ? 2u : 3u;
            minimum = remaining == 1u ? 0x80u : remaining == 2u ? 0x800u : 0x10000u;
            ch = (uint32_t)b0 & (0x3Fu >> remaining);
            while (remaining > 0u) {
                if ((lex_peek(lx, 0u) & 0xC0u) != 0x80u) {
                    lex_error(lx, start_line, start_col, "invalid UTF-8 continuation in char literal");
                    tok.kind = MB_TOK_ERROR;
                    return tok;
                }
                ch = (ch << 6u) | ((uint32_t)lex_advance(lx) & 0x3Fu);
                remaining -= 1u;
            }
            if (ch < minimum || !lex_valid_scalar(ch)) {
                lex_error(lx, start_line, start_col, "invalid UTF-8 scalar in char literal");
                tok.kind = MB_TOK_ERROR;
                return tok;
            }
        }
    }

    if (lex_eof(lx) || lex_peek(lx, 0u) != (unsigned char)'\'') {
        lex_error(lx, start_line, start_col, "unterminated char literal");
        tok.kind = MB_TOK_ERROR;
        return tok;
    }
    (void)lex_advance(lx); /* closing '\'' */

    if (is_byte) {
        tok.kind = MB_TOK_INT;
        tok.int_suffix = mb_str_from_cstr("u8");
    } else {
        MbStrBuf sb;
        mb_strbuf_init(&sb);
        push_utf8_cp(&sb, ch);
        tok.str_val = mb_arena_copy_str(lx->arena, mb_strbuf_as_str(&sb));
        mb_strbuf_free(&sb);
        tok.kind = MB_TOK_CHAR;
    }
    tok.span.len = lx->pos - start_pos;
    tok.text.ptr = lx->src + start_pos;
    tok.text.len = tok.span.len;
    tok.int_val = (uint64_t)ch;
    return tok;
}

static MbToken lex_next(MbLexer *lx) {
    MbToken tok = {0};
    uint32_t start_line;
    uint32_t start_col;
    size_t start_pos;
    unsigned char c;

    if (!lex_skip_ws_and_comments(lx)) {
        tok.kind = MB_TOK_ERROR;
        tok.span.line = lx->line;
        tok.span.col = lx->col;
        tok.span.offset = lx->pos;
        return tok;
    }

    start_line = lx->line;
    start_col = lx->col;
    start_pos = lx->pos;

    if (lex_eof(lx)) {
        tok.kind = MB_TOK_EOF;
        tok.span.line = start_line;
        tok.span.col = start_col;
        tok.span.offset = start_pos;
        return tok;
    }

    c = lex_peek(lx, 0u);

    /* Byte char literal b'x', byte string b"...", raw byte string br"...", raw string r"..." / r#"..."# */
    if (c == (unsigned char)'b' && lex_peek(lx, 1u) == (unsigned char)'\'') {
        (void)lex_advance(lx); /* 'b' */
        return lex_char(lx, start_line, start_col, start_pos, true);
    }
    if (c == (unsigned char)'b' && lex_peek(lx, 1u) == (unsigned char)'"') {
        (void)lex_advance(lx); /* 'b' */
        return lex_string_kind(lx, start_line, start_col, start_pos, MB_TOK_BYTE_STRING);
    }
    if (c == (unsigned char)'b' && lex_peek(lx, 1u) == (unsigned char)'r' &&
        (lex_peek(lx, 2u) == (unsigned char)'"' || lex_peek(lx, 2u) == (unsigned char)'#')) {
        (void)lex_advance(lx);
        (void)lex_advance(lx);
        return lex_raw_string(lx, start_line, start_col, start_pos, MB_TOK_BYTE_STRING);
    }
    if (c == (unsigned char)'c' && lex_peek(lx, 1u) == (unsigned char)'"') {
        (void)lex_advance(lx); /* 'c' */
        return lex_string_kind(lx, start_line, start_col, start_pos, MB_TOK_STRING);
    }
    if (c == (unsigned char)'c' && lex_peek(lx, 1u) == (unsigned char)'r' &&
        (lex_peek(lx, 2u) == (unsigned char)'"' || lex_peek(lx, 2u) == (unsigned char)'#')) {
        (void)lex_advance(lx);
        (void)lex_advance(lx);
        return lex_raw_string(lx, start_line, start_col, start_pos, MB_TOK_STRING);
    }
    if (c == (unsigned char)'r' &&
        (lex_peek(lx, 1u) == (unsigned char)'"' || lex_peek(lx, 1u) == (unsigned char)'#')) {
        size_t k = 1u;
        while (lex_peek(lx, k) == (unsigned char)'#') {
            k += 1u;
        }
        if (lex_peek(lx, k) == (unsigned char)'"') {
            (void)lex_advance(lx); /* 'r' */
            return lex_raw_string(lx, start_line, start_col, start_pos, MB_TOK_STRING);
        }
    }

    if (mb_is_ident_start(c)) {
        while (!lex_eof(lx) && mb_is_ident_cont(lex_peek(lx, 0u))) {
            (void)lex_advance(lx);
        }
        tok.span.line = start_line;
        tok.span.col = start_col;
        tok.span.offset = start_pos;
        tok.span.len = lx->pos - start_pos;
        tok.text.ptr = lx->src + start_pos;
        tok.text.len = tok.span.len;
        tok.kind = lex_keyword_or_ident(tok.text);
        return tok;
    }

    if (mb_is_digit(c)) {
        return lex_number(lx, start_line, start_col, start_pos);
    }

    if (c == (unsigned char)'"') {
        return lex_string_kind(lx, start_line, start_col, start_pos, MB_TOK_STRING);
    }

    if (c == (unsigned char)'\'') {
        return lex_char(lx, start_line, start_col, start_pos, false);
    }

    (void)lex_advance(lx);
    tok.span.line = start_line;
    tok.span.col = start_col;
    tok.span.offset = start_pos;

    switch (c) {
        case (unsigned char)'(': tok.kind = MB_TOK_LPAREN; break;
        case (unsigned char)')': tok.kind = MB_TOK_RPAREN; break;
        case (unsigned char)'{': tok.kind = MB_TOK_LBRACE; break;
        case (unsigned char)'}': tok.kind = MB_TOK_RBRACE; break;
        case (unsigned char)'[': tok.kind = MB_TOK_LBRACKET; break;
        case (unsigned char)']': tok.kind = MB_TOK_RBRACKET; break;
        case (unsigned char)',': tok.kind = MB_TOK_COMMA; break;
        case (unsigned char)';': tok.kind = MB_TOK_SEMI; break;
        case (unsigned char)'.':
            if (lex_peek(lx, 0u) == (unsigned char)'.') {
                (void)lex_advance(lx);
                if (lex_peek(lx, 0u) == (unsigned char)'=') {
                    (void)lex_advance(lx);
                    tok.kind = MB_TOK_DOTDOTEQ;
                } else if (lex_peek(lx, 0u) == (unsigned char)'.') {
                    (void)lex_advance(lx);
                    tok.kind = MB_TOK_DOTDOTDOT;
                } else {
                    tok.kind = MB_TOK_DOTDOT;
                }
            } else {
                tok.kind = MB_TOK_DOT;
            }
            break;
        case (unsigned char)'?': tok.kind = MB_TOK_QUESTION; break;
        case (unsigned char)'#': tok.kind = MB_TOK_HASH; break;
        case (unsigned char)'$': tok.kind = MB_TOK_DOLLAR; break;
        case (unsigned char)'@': tok.kind = MB_TOK_AT; break;
        case (unsigned char)'~': tok.kind = MB_TOK_TILDE; break;
        case (unsigned char)':':
            if (lex_peek(lx, 0u) == (unsigned char)':') {
                (void)lex_advance(lx);
                tok.kind = MB_TOK_COLONCOLON;
            } else {
                tok.kind = MB_TOK_COLON;
            }
            break;
        case (unsigned char)'!':
            if (lex_peek(lx, 0u) == (unsigned char)'=') {
                (void)lex_advance(lx);
                tok.kind = MB_TOK_NE;
            } else {
                tok.kind = MB_TOK_BANG;
            }
            break;
        case (unsigned char)'+':
            if (lex_peek(lx, 0u) == (unsigned char)'=') {
                (void)lex_advance(lx);
                tok.kind = MB_TOK_PLUS_EQ;
            } else {
                tok.kind = MB_TOK_PLUS;
            }
            break;
        case (unsigned char)'-':
            if (lex_peek(lx, 0u) == (unsigned char)'>') {
                (void)lex_advance(lx);
                tok.kind = MB_TOK_ARROW;
            } else if (lex_peek(lx, 0u) == (unsigned char)'=') {
                (void)lex_advance(lx);
                tok.kind = MB_TOK_MINUS_EQ;
            } else {
                tok.kind = MB_TOK_MINUS;
            }
            break;
        case (unsigned char)'*':
            if (lex_peek(lx, 0u) == (unsigned char)'=') {
                (void)lex_advance(lx);
                tok.kind = MB_TOK_STAR_EQ;
            } else {
                tok.kind = MB_TOK_STAR;
            }
            break;
        case (unsigned char)'/':
            if (lex_peek(lx, 0u) == (unsigned char)'=') {
                (void)lex_advance(lx);
                tok.kind = MB_TOK_SLASH_EQ;
            } else {
                tok.kind = MB_TOK_SLASH;
            }
            break;
        case (unsigned char)'%':
            if (lex_peek(lx, 0u) == (unsigned char)'=') {
                (void)lex_advance(lx);
                tok.kind = MB_TOK_PERCENT_EQ;
            } else {
                tok.kind = MB_TOK_PERCENT;
            }
            break;
        case (unsigned char)'=':
            if (lex_peek(lx, 0u) == (unsigned char)'=') {
                (void)lex_advance(lx);
                tok.kind = MB_TOK_EQEQ;
            } else if (lex_peek(lx, 0u) == (unsigned char)'>') {
                (void)lex_advance(lx);
                tok.kind = MB_TOK_FATARROW;
            } else {
                tok.kind = MB_TOK_EQ;
            }
            break;
        case (unsigned char)'<':
            if (lex_peek(lx, 0u) == (unsigned char)'=') {
                (void)lex_advance(lx);
                tok.kind = MB_TOK_LE;
            } else if (lex_peek(lx, 0u) == (unsigned char)'<') {
                (void)lex_advance(lx);
                if (lex_peek(lx, 0u) == (unsigned char)'=') {
                    (void)lex_advance(lx);
                    tok.kind = MB_TOK_SHL_EQ;
                } else {
                    tok.kind = MB_TOK_SHL;
                }
            } else {
                tok.kind = MB_TOK_LT;
            }
            break;
        case (unsigned char)'>':
            if (lex_peek(lx, 0u) == (unsigned char)'=') {
                (void)lex_advance(lx);
                tok.kind = MB_TOK_GE;
            } else if (lex_peek(lx, 0u) == (unsigned char)'>') {
                (void)lex_advance(lx);
                if (lex_peek(lx, 0u) == (unsigned char)'=') {
                    (void)lex_advance(lx);
                    tok.kind = MB_TOK_SHR_EQ;
                } else {
                    tok.kind = MB_TOK_SHR;
                }
            } else {
                tok.kind = MB_TOK_GT;
            }
            break;
        case (unsigned char)'&':
            if (lex_peek(lx, 0u) == (unsigned char)'&') {
                (void)lex_advance(lx);
                tok.kind = MB_TOK_ANDAND;
            } else if (lex_peek(lx, 0u) == (unsigned char)'=') {
                (void)lex_advance(lx);
                tok.kind = MB_TOK_AMP_EQ;
            } else {
                tok.kind = MB_TOK_AMP;
            }
            break;
        case (unsigned char)'|':
            if (lex_peek(lx, 0u) == (unsigned char)'|') {
                (void)lex_advance(lx);
                tok.kind = MB_TOK_OROR;
            } else if (lex_peek(lx, 0u) == (unsigned char)'=') {
                (void)lex_advance(lx);
                tok.kind = MB_TOK_PIPE_EQ;
            } else {
                tok.kind = MB_TOK_PIPE;
            }
            break;
        case (unsigned char)'^':
            if (lex_peek(lx, 0u) == (unsigned char)'=') {
                (void)lex_advance(lx);
                tok.kind = MB_TOK_CARET_EQ;
            } else {
                tok.kind = MB_TOK_CARET;
            }
            break;
        default:
            lex_error(lx, start_line, start_col, "unexpected character");
            tok.kind = MB_TOK_ERROR;
            break;
    }

    tok.span.len = lx->pos - start_pos;
    tok.text.ptr = lx->src + start_pos;
    tok.text.len = tok.span.len;
    return tok;
}

const char *mb_tok_kind_name(MbTokKind kind) {
    switch (kind) {
        case MB_TOK_EOF: return "end of file";
        case MB_TOK_ERROR: return "error";
        case MB_TOK_IDENT: return "identifier";
        case MB_TOK_INT: return "integer literal";
        case MB_TOK_FLOAT: return "float literal";
        case MB_TOK_CHAR: return "char literal";
        case MB_TOK_STRING: return "string literal";
        case MB_TOK_BYTE_STRING: return "byte string literal";
        case MB_TOK_LIFETIME: return "lifetime";
        case MB_TOK_KW_FN: return "'fn'";
        case MB_TOK_KW_STRUCT: return "'struct'";
        case MB_TOK_KW_ENUM: return "'enum'";
        case MB_TOK_KW_IMPL: return "'impl'";
        case MB_TOK_KW_TRAIT: return "'trait'";
        case MB_TOK_KW_MOD: return "'mod'";
        case MB_TOK_KW_USE: return "'use'";
        case MB_TOK_KW_TYPE: return "'type'";
        case MB_TOK_KW_STATIC: return "'static'";
        case MB_TOK_KW_LET: return "'let'";
        case MB_TOK_KW_MUT: return "'mut'";
        case MB_TOK_KW_CONST: return "'const'";
        case MB_TOK_KW_PUB: return "'pub'";
        case MB_TOK_KW_IF: return "'if'";
        case MB_TOK_KW_ELSE: return "'else'";
        case MB_TOK_KW_WHILE: return "'while'";
        case MB_TOK_KW_FOR: return "'for'";
        case MB_TOK_KW_IN: return "'in'";
        case MB_TOK_KW_LOOP: return "'loop'";
        case MB_TOK_KW_BREAK: return "'break'";
        case MB_TOK_KW_CONTINUE: return "'continue'";
        case MB_TOK_KW_RETURN: return "'return'";
        case MB_TOK_KW_MATCH: return "'match'";
        case MB_TOK_KW_USING: return "'using'";
        case MB_TOK_KW_AS: return "'as'";
        case MB_TOK_KW_TRUE: return "'true'";
        case MB_TOK_KW_FALSE: return "'false'";
        case MB_TOK_KW_SELF_LOWER: return "'self'";
        case MB_TOK_KW_SELF_UPPER: return "'Self'";
        case MB_TOK_KW_CRATE: return "'crate'";
        case MB_TOK_KW_SUPER: return "'super'";
        case MB_TOK_KW_UNSAFE: return "'unsafe'";
        case MB_TOK_KW_WHERE: return "'where'";
        case MB_TOK_KW_MOVE: return "'move'";
        case MB_TOK_KW_DYN: return "'dyn'";
        case MB_TOK_KW_REF: return "'ref'";
        case MB_TOK_KW_EXTERN: return "'extern'";
        case MB_TOK_LPAREN: return "'('";
        case MB_TOK_RPAREN: return "')'";
        case MB_TOK_LBRACE: return "'{'";
        case MB_TOK_RBRACE: return "'}'";
        case MB_TOK_LBRACKET: return "'['";
        case MB_TOK_RBRACKET: return "']'";
        case MB_TOK_COMMA: return "','";
        case MB_TOK_SEMI: return "';'";
        case MB_TOK_DOT: return "'.'";
        case MB_TOK_DOTDOT: return "'..'";
        case MB_TOK_DOTDOTEQ: return "'..='";
        case MB_TOK_COLON: return "':'";
        case MB_TOK_COLONCOLON: return "'::'";
        case MB_TOK_ARROW: return "'->'";
        case MB_TOK_FATARROW: return "'=>'";
        case MB_TOK_BANG: return "'!'";
        case MB_TOK_QUESTION: return "'?'";
        case MB_TOK_HASH: return "'#'";
        case MB_TOK_DOLLAR: return "'$'";
        case MB_TOK_AT: return "'@'";
        case MB_TOK_TILDE: return "'~'";
        case MB_TOK_DOTDOTDOT: return "'...'";
        case MB_TOK_PLUS: return "'+'";
        case MB_TOK_MINUS: return "'-'";
        case MB_TOK_STAR: return "'*'";
        case MB_TOK_SLASH: return "'/'";
        case MB_TOK_PERCENT: return "'%'";
        case MB_TOK_EQ: return "'='";
        case MB_TOK_EQEQ: return "'=='";
        case MB_TOK_NE: return "'!='";
        case MB_TOK_LT: return "'<'";
        case MB_TOK_LE: return "'<='";
        case MB_TOK_GT: return "'>'";
        case MB_TOK_GE: return "'>='";
        case MB_TOK_ANDAND: return "'&&'";
        case MB_TOK_OROR: return "'||'";
        case MB_TOK_AMP: return "'&'";
        case MB_TOK_PIPE: return "'|'";
        case MB_TOK_CARET: return "'^'";
        case MB_TOK_SHL: return "'<<'";
        case MB_TOK_SHR: return "'>>'";
        case MB_TOK_PLUS_EQ: return "'+='";
        case MB_TOK_MINUS_EQ: return "'-='";
        case MB_TOK_STAR_EQ: return "'*='";
        case MB_TOK_SLASH_EQ: return "'/='";
        case MB_TOK_PERCENT_EQ: return "'%='";
        case MB_TOK_AMP_EQ: return "'&='";
        case MB_TOK_PIPE_EQ: return "'|='";
        case MB_TOK_CARET_EQ: return "'^='";
        case MB_TOK_SHL_EQ: return "'<<='";
        case MB_TOK_SHR_EQ: return "'>>='";
    }
    return "unknown token";
}

bool mb_lex_all(
    MbArena *arena,
    const char *filename,
    const char *src,
    size_t src_len,
    MbTokenList *out,
    FILE *err_out
) {
    MbLexer lx;
    MbToken *buf = NULL;
    size_t len = 0u;
    size_t cap = 0u;

    if (out == NULL) {
        return false;
    }
    *out = (MbTokenList){0};
    if (arena == NULL || (src == NULL && src_len > 0u)) {
        return false;
    }

    lx.arena = arena;
    lx.filename = filename;
    lx.src = (src != NULL) ? src : "";
    lx.len = src_len;
    lx.pos = 0u;
    lx.line = 1u;
    lx.col = 1u;
    lx.err_out = err_out;
    lx.had_error = false;

    for (;;) {
        MbToken tok = lex_next(&lx);
        if (tok.kind == MB_TOK_ERROR || lx.had_error) {
            free(buf);
            return false;
        }
        if (len == cap) {
            size_t new_cap;
            MbToken *new_buf;
            if (cap > SIZE_MAX / 2u) {
                free(buf);
                lex_error(&lx, tok.span.line, tok.span.col, "token buffer overflow");
                return false;
            }
            new_cap = (cap == 0u) ? 256u : cap * 2u;
            if (new_cap > SIZE_MAX / sizeof(MbToken)) {
                free(buf);
                lex_error(&lx, tok.span.line, tok.span.col, "token buffer overflow");
                return false;
            }
            new_buf = (MbToken *)realloc(buf, new_cap * sizeof(MbToken));
            if (new_buf == NULL) {
                free(buf);
                lex_error(&lx, tok.span.line, tok.span.col, "out of memory while lexing");
                return false;
            }
            buf = new_buf;
            cap = new_cap;
        }
        buf[len] = tok;
        len += 1u;
        if (tok.kind == MB_TOK_EOF) {
            break;
        }
    }

    out->items = (MbToken *)mb_arena_alloc_array(arena, len, sizeof(MbToken), 8u);
    if (len > 0u) {
        memcpy(out->items, buf, len * sizeof(MbToken));
    }
    out->len = len;
    free(buf);
    return true;
}
