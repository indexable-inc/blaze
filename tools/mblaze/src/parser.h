#ifndef MBLAZE_PARSER_H
#define MBLAZE_PARSER_H

#include "arena.h"
#include "ast.h"
#include "lexer.h"

#include <stdbool.h>
#include <stdio.h>

bool mb_parse_module(
    MbArena *arena,
    const char *filename,
    const MbTokenList *tokens,
    MbModule *out_mod,
    FILE *err_out
);

#endif /* MBLAZE_PARSER_H */
