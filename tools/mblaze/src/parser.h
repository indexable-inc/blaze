#ifndef MBLAZE_PARSER_H
#define MBLAZE_PARSER_H

#include "arena.h"
#include "ast.h"
#include "lexer.h"
#include "macro.h"

#include <stdbool.h>
#include <stdio.h>

bool mb_parse_std_declarations(MbArena *arena, const char *source, MbModule *out);
bool mb_parse_module(
    MbArena *arena,
    const char *filename,
    const MbTokenList *tokens,
    MbMacroEnv *macro_env,
    MbModule *out_mod,
    FILE *err_out
);

#endif /* MBLAZE_PARSER_H */
