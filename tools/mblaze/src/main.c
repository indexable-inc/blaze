#include "arena.h"
#include "ast.h"
#include "emit_c99.h"
#include "lexer.h"
#include "macro.h"
#include "parser.h"
#include "resolve.h"

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static void print_usage(FILE *out) {
    (void)fprintf(out,
                  "mblaze - Stage-0 Core-Blaze to ISO C99 bootstrap compiler\n"
                  "Usage:\n"
                  "  mblaze <input.rs> -o <output.c>\n"
                  "  mblaze --check <input.rs>\n"
                  "Options:\n"
                  "  -o <path>            Write generated C99 output to <path> (default: stdout)\n"
                  "  --check              Lex, expand macros, parse, and resolve only\n"
                  "  --lib                Emit library C99 without requiring fn main()\n"
                  "  --extern <n>=<path>  Load external crate <n> from <path> (repeatable)\n"
                  "  --rt-header <path>   Runtime header include path (default: mblaze_rt.h)\n"
                  "  -h, --help           Show this help message\n");
}

static bool read_entire_file(const char *path, char **out_buf, size_t *out_len) {
    FILE *f;
    long sz;
    size_t len;
    char *buf;
    size_t nread;

    *out_buf = NULL;
    *out_len = 0u;

    f = fopen(path, "rb");
    if (f == NULL) {
        (void)fprintf(stderr, "mblaze error: cannot open input file '%s'\n", path);
        return false;
    }
    if (fseek(f, 0L, SEEK_END) != 0) {
        (void)fclose(f);
        (void)fprintf(stderr, "mblaze error: cannot seek input file '%s'\n", path);
        return false;
    }
    sz = ftell(f);
    if (sz < 0L) {
        (void)fclose(f);
        (void)fprintf(stderr, "mblaze error: cannot determine size of '%s'\n", path);
        return false;
    }
    if (fseek(f, 0L, SEEK_SET) != 0) {
        (void)fclose(f);
        (void)fprintf(stderr, "mblaze error: cannot rewind input file '%s'\n", path);
        return false;
    }

    len = (size_t)sz;
    if (len == SIZE_MAX) {
        (void)fclose(f);
        (void)fprintf(stderr, "mblaze error: input file too large '%s'\n", path);
        return false;
    }
    buf = (char *)malloc(len + 1u);
    if (buf == NULL) {
        (void)fclose(f);
        (void)fprintf(stderr, "mblaze error: out of memory reading '%s'\n", path);
        return false;
    }
    nread = (len > 0u) ? fread(buf, 1u, len, f) : 0u;
    (void)fclose(f);
    if (nread != len) {
        free(buf);
        (void)fprintf(stderr, "mblaze error: short read on '%s'\n", path);
        return false;
    }
    buf[len] = '\0';
    *out_buf = buf;
    *out_len = len;
    return true;
}

static bool write_entire_file(const char *path, const char *data, size_t len) {
    FILE *f = fopen(path, "wb");
    size_t nwritten;
    if (f == NULL) {
        (void)fprintf(stderr, "mblaze error: cannot open output file '%s'\n", path);
        return false;
    }
    nwritten = (len > 0u) ? fwrite(data, 1u, len, f) : 0u;
    if (fclose(f) != 0 || nwritten != len) {
        (void)fprintf(stderr, "mblaze error: failed writing output file '%s'\n", path);
        return false;
    }
    return true;
}

typedef struct MbExternSpec {
    const char *name;
    size_t name_len;
    const char *path;
} MbExternSpec;

int main(int argc, char **argv) {
    const char *input_path = NULL;
    const char *output_path = NULL;
    const char *rt_header = "mblaze_rt.h";
    bool check_only = false;
    bool is_lib = false;
    MbExternSpec externs[64];
    size_t extern_count = 0u;
    size_t ei;
    int i;

    char *src = NULL;
    size_t src_len = 0u;
    MbArena arena;
    MbTokenList raw_tokens;
    MbTokenList tokens;
    MbMacroEnv macro_env;
    MbModule mod;
    MbResolvedProgram prog;
    MbStrBuf out_c;
    int exit_code = 1;

    for (i = 1; i < argc; i += 1) {
        const char *arg = argv[i];
        if (strcmp(arg, "-h") == 0 || strcmp(arg, "--help") == 0) {
            print_usage(stdout);
            return 0;
        }
        if (strcmp(arg, "--check") == 0) {
            check_only = true;
            continue;
        }
        if (strcmp(arg, "--lib") == 0) {
            is_lib = true;
            continue;
        }
        if (strcmp(arg, "-o") == 0) {
            if (i + 1 >= argc) {
                (void)fprintf(stderr, "mblaze error: '-o' requires an output file path\n");
                return 1;
            }
            i += 1;
            output_path = argv[i];
            continue;
        }
        if (strcmp(arg, "--rt-header") == 0) {
            if (i + 1 >= argc) {
                (void)fprintf(stderr, "mblaze error: '--rt-header' requires a header path\n");
                return 1;
            }
            i += 1;
            rt_header = argv[i];
            continue;
        }
        if (strcmp(arg, "--extern") == 0) {
            const char *spec;
            const char *eq;
            if (i + 1 >= argc) {
                (void)fprintf(stderr, "mblaze error: '--extern' requires <name>=<path>\n");
                return 1;
            }
            if (extern_count >= 64u) {
                (void)fprintf(stderr, "mblaze error: too many '--extern' crates (max 64)\n");
                return 1;
            }
            i += 1;
            spec = argv[i];
            eq = strchr(spec, '=');
            if (eq == NULL || eq == spec || eq[1] == '\0') {
                (void)fprintf(stderr, "mblaze error: invalid '--extern' spec '%s' (expected <name>=<path>)\n", spec);
                return 1;
            }
            externs[extern_count].name = spec;
            externs[extern_count].name_len = (size_t)(eq - spec);
            externs[extern_count].path = eq + 1;
            extern_count += 1u;
            continue;
        }
        if (arg[0] == '-') {
            (void)fprintf(stderr, "mblaze error: unknown option '%s'\n", arg);
            print_usage(stderr);
            return 1;
        }
        if (input_path != NULL) {
            (void)fprintf(stderr, "mblaze error: multiple input files specified ('%s' and '%s')\n",
                          input_path, arg);
            return 1;
        }
        input_path = arg;
    }

    if (input_path == NULL) {
        print_usage(stderr);
        return 1;
    }

    if (!read_entire_file(input_path, &src, &src_len)) {
        return 1;
    }

    mb_arena_init(&arena, 65536u);
    mb_strbuf_init(&out_c);
    mb_macro_env_init(&macro_env);
    memset(&raw_tokens, 0, sizeof(raw_tokens));
    memset(&tokens, 0, sizeof(tokens));
    memset(&mod, 0, sizeof(mod));
    memset(&prog, 0, sizeof(prog));

    {
        MbItem **extern_mod_items = NULL;
        if (extern_count > 0u) {
            extern_mod_items = (MbItem **)mb_arena_alloc_array(&arena, extern_count, sizeof(MbItem *), 8u);
        }
        for (ei = 0u; ei < extern_count; ei += 1u) {
            char *esrc = NULL;
            size_t esrc_len = 0u;
            char *esrc_arena;
            MbTokenList eraw;
            MbTokenList etoks;
            MbModule emod;
            MbItem *em_item;
            memset(&eraw, 0, sizeof(eraw));
            memset(&etoks, 0, sizeof(etoks));
            memset(&emod, 0, sizeof(emod));
            if (!read_entire_file(externs[ei].path, &esrc, &esrc_len)) {
                goto cleanup;
            }
            esrc_arena = (char *)mb_arena_alloc(&arena, esrc_len + 1u, 1u);
            if (esrc_len > 0u) {
                memcpy(esrc_arena, esrc, esrc_len);
            }
            esrc_arena[esrc_len] = '\0';
            free(esrc);
            if (!mb_lex_all(&arena, externs[ei].path, esrc_arena, esrc_len, &eraw, stderr)) {
                goto cleanup;
            }
            mb_prescan_mod_tree(&arena, externs[ei].path, &eraw, &macro_env, 0u);
            if (!mb_expand_macros(&arena, externs[ei].path, &eraw, &etoks, &macro_env, stderr)) {
                goto cleanup;
            }
            if (!mb_parse_module(&arena, externs[ei].path, &etoks, &macro_env, &emod, stderr)) {
                goto cleanup;
            }
            em_item = (MbItem *)mb_arena_alloc(&arena, sizeof(MbItem), 8u);
            em_item->kind = MB_ITEM_MOD;
            em_item->is_pub = true;
            em_item->is_extern_crate = true;
            em_item->name.ptr = externs[ei].name;
            em_item->name.len = externs[ei].name_len;
            em_item->mod_items = emod.items;
            em_item->mod_item_count = emod.item_count;
            extern_mod_items[ei] = em_item;
        }

        if (!mb_lex_all(&arena, input_path, src, src_len, &raw_tokens, stderr)) {
            goto cleanup;
        }
        mb_prescan_mod_tree(&arena, input_path, &raw_tokens, &macro_env, 0u);
        if (!mb_expand_macros(&arena, input_path, &raw_tokens, &tokens, &macro_env, stderr)) {
            goto cleanup;
        }
        if (!mb_parse_module(&arena, input_path, &tokens, &macro_env, &mod, stderr)) {
            goto cleanup;
        }
        if (extern_count > 0u) {
            size_t total = extern_count + mod.item_count;
            MbItem **merged = (MbItem **)mb_arena_alloc_array(&arena, total, sizeof(MbItem *), 8u);
            memcpy(merged, extern_mod_items, extern_count * sizeof(MbItem *));
            if (mod.item_count > 0u) {
                memcpy(merged + extern_count, mod.items, mod.item_count * sizeof(MbItem *));
            }
            mod.items = merged;
            mod.item_count = total;
        }
    }
    if (!mb_resolve_module(&arena, &mod, &prog, stderr)) {
        goto cleanup;
    }
    if (check_only) {
        exit_code = 0;
        goto cleanup;
    }
    if (!mb_emit_c99(&arena, &prog, rt_header, is_lib, &out_c, stderr)) {
        goto cleanup;
    }

    if (output_path != NULL) {
        if (!write_entire_file(output_path, out_c.data != NULL ? out_c.data : "", out_c.len)) {
            goto cleanup;
        }
    } else {
        if (out_c.len > 0u && out_c.data != NULL) {
            (void)fwrite(out_c.data, 1u, out_c.len, stdout);
        }
    }

    exit_code = 0;

cleanup:
    mb_macro_env_free(&macro_env);
    mb_strbuf_free(&out_c);
    mb_arena_free_all(&arena);
    free(src);
    return exit_code;
}
