#ifndef MBLAZE_LEXER_H
#define MBLAZE_LEXER_H

#include "arena.h"

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

typedef struct MbSpan {
    uint32_t line;
    uint32_t col;
    size_t offset;
    size_t len;
} MbSpan;

typedef enum MbTokKind {
    MB_TOK_EOF = 0,
    MB_TOK_ERROR,

    MB_TOK_IDENT,
    MB_TOK_INT,
    MB_TOK_FLOAT,
    MB_TOK_CHAR,
    MB_TOK_STRING,
    MB_TOK_BYTE_STRING,
    MB_TOK_LIFETIME,

    /* Keywords */
    MB_TOK_KW_FN,
    MB_TOK_KW_STRUCT,
    MB_TOK_KW_ENUM,
    MB_TOK_KW_IMPL,
    MB_TOK_KW_TRAIT,
    MB_TOK_KW_MOD,
    MB_TOK_KW_USE,
    MB_TOK_KW_TYPE,
    MB_TOK_KW_STATIC,
    MB_TOK_KW_LET,
    MB_TOK_KW_MUT,
    MB_TOK_KW_CONST,
    MB_TOK_KW_PUB,
    MB_TOK_KW_IF,
    MB_TOK_KW_ELSE,
    MB_TOK_KW_WHILE,
    MB_TOK_KW_FOR,
    MB_TOK_KW_IN,
    MB_TOK_KW_LOOP,
    MB_TOK_KW_BREAK,
    MB_TOK_KW_CONTINUE,
    MB_TOK_KW_RETURN,
    MB_TOK_KW_MATCH,
    MB_TOK_KW_USING,
    MB_TOK_KW_AS,
    MB_TOK_KW_TRUE,
    MB_TOK_KW_FALSE,
    MB_TOK_KW_SELF_LOWER,
    MB_TOK_KW_SELF_UPPER,
    MB_TOK_KW_CRATE,
    MB_TOK_KW_SUPER,
    MB_TOK_KW_UNSAFE,
    MB_TOK_KW_WHERE,
    MB_TOK_KW_MOVE,
    MB_TOK_KW_DYN,
    MB_TOK_KW_REF,
    MB_TOK_KW_EXTERN,

    /* Delimiters & punctuation */
    MB_TOK_LPAREN,
    MB_TOK_RPAREN,
    MB_TOK_LBRACE,
    MB_TOK_RBRACE,
    MB_TOK_LBRACKET,
    MB_TOK_RBRACKET,
    MB_TOK_COMMA,
    MB_TOK_SEMI,
    MB_TOK_DOT,
    MB_TOK_DOTDOT,
    MB_TOK_DOTDOTEQ,
    MB_TOK_COLON,
    MB_TOK_COLONCOLON,
    MB_TOK_ARROW,
    MB_TOK_FATARROW,
    MB_TOK_BANG,
    MB_TOK_QUESTION,
    MB_TOK_HASH,
    MB_TOK_DOLLAR,
    MB_TOK_AT,
    MB_TOK_TILDE,
    MB_TOK_DOTDOTDOT,

    /* Arithmetic, bitwise, logical, comparison */
    MB_TOK_PLUS,
    MB_TOK_MINUS,
    MB_TOK_STAR,
    MB_TOK_SLASH,
    MB_TOK_PERCENT,
    MB_TOK_EQ,
    MB_TOK_EQEQ,
    MB_TOK_NE,
    MB_TOK_LT,
    MB_TOK_LE,
    MB_TOK_GT,
    MB_TOK_GE,
    MB_TOK_ANDAND,
    MB_TOK_OROR,
    MB_TOK_AMP,
    MB_TOK_PIPE,
    MB_TOK_CARET,
    MB_TOK_SHL,
    MB_TOK_SHR,

    /* Compound assignment */
    MB_TOK_PLUS_EQ,
    MB_TOK_MINUS_EQ,
    MB_TOK_STAR_EQ,
    MB_TOK_SLASH_EQ,
    MB_TOK_PERCENT_EQ,
    MB_TOK_AMP_EQ,
    MB_TOK_PIPE_EQ,
    MB_TOK_CARET_EQ,
    MB_TOK_SHL_EQ,
    MB_TOK_SHR_EQ
} MbTokKind;

typedef struct MbToken {
    MbTokKind kind;
    bool is_vec_list; /* Opening bracket synthesized by vec![a, b, ...]. */
    MbSpan span;
    MbStr text;
    uint64_t int_val;
    uint64_t int_val_hi;
    MbStr int_suffix;
    MbStr str_val;
} MbToken;

typedef struct MbTokenList {
    MbToken *items;
    size_t len;
} MbTokenList;

const char *mb_tok_kind_name(MbTokKind kind);

bool mb_lex_all(
    MbArena *arena,
    const char *filename,
    const char *src,
    size_t src_len,
    MbTokenList *out,
    FILE *err_out
);

#endif /* MBLAZE_LEXER_H */
