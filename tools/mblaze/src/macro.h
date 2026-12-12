#ifndef MBLAZE_MACRO_H
#define MBLAZE_MACRO_H

#include "arena.h"
#include "lexer.h"

#include <stdbool.h>
#include <stddef.h>
#include <stdio.h>

typedef struct MbMacroArm {
    const MbToken *pat;
    size_t pat_len;
    const MbToken *tmpl;
    size_t tmpl_len;
} MbMacroArm;

typedef struct MbMacroDef {
    MbStr name;
    MbStr def_crate;
    MbMacroArm *arms;
    size_t arm_count;
} MbMacroDef;

typedef struct MbMacroEnv {
    MbMacroDef *defs;
    size_t count;
    size_t cap;
    MbStr current_crate;
    const char *target_arch;
} MbMacroEnv;

void mb_macro_env_init(MbMacroEnv *env);
void mb_macro_env_free(MbMacroEnv *env);
void mb_macro_env_set_current_crate(MbMacroEnv *env, MbStr crate_name);
void mb_set_active_features(const char *const *features, size_t count);

bool mb_eval_cfg_tokens(const MbToken *toks, size_t len, size_t *pos_io);

void mb_prescan_macros(
    MbArena *arena,
    const char *filename,
    const MbTokenList *in,
    MbMacroEnv *env
);

void mb_prescan_mod_tree(
    MbArena *arena,
    const char *filename,
    const MbTokenList *in,
    MbMacroEnv *env,
    uint32_t depth
);

bool mb_expand_macros(
    MbArena *arena,
    const char *filename,
    const MbTokenList *in,
    MbTokenList *out,
    MbMacroEnv *env,
    FILE *err_out
);

#endif /* MBLAZE_MACRO_H */
