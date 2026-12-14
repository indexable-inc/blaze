#include "arena.h"
#include "ast.h"
#include "core_prelude.h"
#include "diag.h"
#include "emit_c99.h"
#include "lexer.h"
#include "macro.h"
#include "parser.h"
#include "resolve.h"
#include "workspace.h"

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
                  "  --msvc               Use the MSVC C aggregate ABI\n"
                  "  --extern <n>=<path>  Load external crate <n> from <path> (repeatable)\n"
                  "  --cfg feature=<name> Enable a feature for the input and loaded crates\n"
                  "  --workspace <dir>    Resolve Cargo.toml workspace deps in topological order\n"
                  "  --workspace-pkg <name>  Select a crate from the resolved workspace graph\n"
                  "  --print-graph        Print resolved --workspace topological crate order & exit\n"
                  "  --all-errors, --keep-going  Recover and collect errors across items (default)\n"
                  "  --group-errors, --error-summary  Print grouped diagnostics to stderr\n"
                  "  --jsonl-errors       Print diagnostics as JSONL to stderr\n"
                  "  --max-errors <N>     Cap diagnostics at N (1..1024, default 64)\n"
                  "  --emit-partial       Emit partial C after recoverable resolve errors and exit 1\n"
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
    const char *const *features;
    size_t feature_count;
} MbExternSpec;

static bool parse_source(MbArena *arena, const char *path, const char *src, size_t src_len,
                         MbMacroEnv *macro_env, MbModule *mod, bool *host) {
    MbTokenList raw_tokens = {0};
    MbTokenList tokens = {0};
    if (!mb_lex_all(arena, path, src, src_len, &raw_tokens, stderr)) {
        return false;
    }
    mb_prescan_mod_tree(arena, path, &raw_tokens, macro_env, 0u);
    if (!mb_expand_macros(arena, path, &raw_tokens, &tokens, macro_env, stderr)) {
        return false;
    }
    if (host != NULL) {
        for (size_t i = 2u; i < tokens.len; ++i) {
            if (tokens.items[i - 1u].kind != MB_TOK_COLONCOLON ||
                !mb_str_eq_cstr(tokens.items[i - 2u].text, "std")) { continue; }
            MbStr name = tokens.items[i].text;
            if (mb_str_eq_cstr(name, "process") || mb_str_eq_cstr(name, "path") ||
                mb_str_eq_cstr(name, "env") || mb_str_eq_cstr(name, "io") ||
                mb_str_eq_cstr(name, "fs") || mb_str_eq_cstr(name, "collections")) {
                *host = true;
                break;
            }
        }
    }
    return mb_parse_module(arena, path, &tokens, macro_env, mod, stderr);
}

static void activate_features(MbArena *arena, const char *const *features, size_t count,
                              const char *const *cli_features, size_t cli_count) {
    if (cli_count == 0u) {
        mb_set_active_features(features, count);
        return;
    }
    const char **combined = (const char **)mb_arena_alloc_array(
        arena, count + cli_count, sizeof(*combined), 8u);
    for (size_t i = 0u; i < count; i += 1u) { combined[i] = features[i]; }
    for (size_t i = 0u; i < cli_count; i += 1u) { combined[count + i] = cli_features[i]; }
    mb_set_active_features(combined, count + cli_count);
}

int main(int argc, char **argv) {
    const char *input_path = NULL;
    const char *root_crate_name = NULL;
    const char *explicit_crate_name = NULL;
    const char *output_path = NULL;
    const char *ws_dir = NULL;
    const char *ws_pkg = NULL;
    const char *rt_header = "mblaze_rt.h";
    bool check_only = false;
    bool is_lib = false;
    bool use_msvc_abi = false;
    bool print_graph = false;
    bool all_errors = true;
    bool group_errors = false;
    bool jsonl_errors = false;
    const bool use_diag = true;
    bool emit_partial = false;
    bool resolve_ok;
    bool any_parse_err = false;
    size_t max_errors = MB_DIAG_DEFAULT_CAP;
    MbDiagSink diag = {0};
    MbExternSpec externs[128];
    size_t extern_count = 0u;
    const char *const *root_features = NULL;
    size_t root_feature_count = 0u;
    const char *cli_features[128];
    size_t cli_feature_count = 0u;
    MbWorkspaceGraph ws_graph;
    bool has_ws_graph = false;
    size_t ei;
    int i;

    char *src = NULL;
    size_t src_len = 0u;
    MbArena arena;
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
        if (strcmp(arg, "--msvc") == 0) {
            use_msvc_abi = true;
            continue;
        }
        if (strcmp(arg, "--lib") == 0) {
            is_lib = true;
            continue;
        }
        if (strcmp(arg, "--crate-name") == 0) {
            if (i + 1 >= argc) {
                (void)fprintf(stderr, "mblaze error: '--crate-name' requires a crate name\n");
                return 1;
            }
            i += 1;
            explicit_crate_name = argv[i];
            continue;
        }
        if (strcmp(arg, "--all-errors") == 0 || strcmp(arg, "--keep-going") == 0) {
            all_errors = true;
            continue;
        }
        if (strcmp(arg, "--group-errors") == 0 || strcmp(arg, "--error-summary") == 0) {
            group_errors = true;
            continue;
        }
        if (strcmp(arg, "--jsonl-errors") == 0) {
            jsonl_errors = true;
            continue;
        }
        if (strcmp(arg, "--emit-partial") == 0) {
            emit_partial = true;
            continue;
        }
        if (strcmp(arg, "--max-errors") == 0) {
            unsigned long budget = 0u;
            if (i + 1 < argc) {
                const char *value = argv[++i];
                if (strspn(value, "0123456789") == strlen(value)) {
                    budget = strtoul(value, NULL, 10);
                }
            }
            if (budget < 1u || budget > MB_DIAG_MAX_RECORDS) {
                (void)fprintf(stderr, "mblaze error: '--max-errors' requires an integer from 1 to 1024\n");
                return 1;
            }
            max_errors = (size_t)budget;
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
        if (strcmp(arg, "--print-graph") == 0) {
            print_graph = true;
            continue;
        }
        if (strcmp(arg, "--workspace") == 0) {
            if (i + 1 >= argc) {
                (void)fprintf(stderr, "mblaze error: '--workspace' requires a crate directory or Cargo.toml path\n");
                return 1;
            }
            i += 1;
            ws_dir = argv[i];
            continue;
        }
        if (strcmp(arg, "--workspace-pkg") == 0) {
            if (i + 1 >= argc || argv[i + 1][0] == '\0' || argv[i + 1][0] == '-') {
                (void)fprintf(stderr, "mblaze error: '--workspace-pkg' requires a package or library name\n");
                return 1;
            }
            ws_pkg = argv[++i];
            continue;
        }
        if (strcmp(arg, "--cfg") == 0) {
            const char prefix[] = "feature=";
            if (i + 1 >= argc || strncmp(argv[i + 1], prefix, sizeof(prefix) - 1u) != 0 ||
                argv[i + 1][sizeof(prefix) - 1u] == '\0') {
                (void)fprintf(stderr, "mblaze error: '--cfg' requires feature=<name>\n");
                return 1;
            }
            if (cli_feature_count == sizeof(cli_features) / sizeof(cli_features[0])) {
                (void)fprintf(stderr, "mblaze error: too many '--cfg' features (max 128)\n");
                return 1;
            }
            cli_features[cli_feature_count++] = argv[++i] + sizeof(prefix) - 1u;
            continue;
        }
        if (strcmp(arg, "--extern") == 0) {
            const char *spec;
            const char *eq;
            if (i + 1 >= argc) {
                (void)fprintf(stderr, "mblaze error: '--extern' requires <name>=<path>\n");
                return 1;
            }
            if (extern_count >= 128u) {
                (void)fprintf(stderr, "mblaze error: too many '--extern' crates (max 128)\n");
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
            externs[extern_count].features = NULL;
            externs[extern_count].feature_count = 0u;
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

    if (ws_pkg != NULL && ws_dir == NULL) {
        (void)fprintf(stderr, "mblaze error: '--workspace-pkg' requires '--workspace'\n");
        return 1;
    }

    memset(&ws_graph, 0, sizeof(ws_graph));
    if (ws_dir != NULL) {
        MbTargetCfg tcfg = mb_target_cfg_host();
        MbResolveOpts ropts;
        MbWsError werr;
        size_t selected_root_idx = 0u;
        size_t *sub_order = NULL;
        const size_t *order_ptr;
        size_t order_count;
        size_t ti;
        memset(&ropts, 0, sizeof(ropts));
        ropts.target_cfg = &tcfg;
        ropts.allow_external_deps = true;
        mb_ws_error_clear(&werr);
        if (!mb_ws_resolve_graph(ws_dir, &ropts, &ws_graph, &werr)) {
            (void)fprintf(stderr, "mblaze workspace error: %s (%s)\n", werr.message, werr.path);
            return 1;
        }
        has_ws_graph = true;
        order_ptr = ws_graph.topo_order;
        order_count = ws_graph.topo_count;
        if (ws_pkg != NULL) {
            sub_order = calloc(order_count > 0u ? order_count : 1u, sizeof(*sub_order));
            if (sub_order == NULL) {
                (void)fprintf(stderr, "mblaze workspace error: out of memory selecting '%s' (%s)\n", ws_pkg, ws_dir);
                mb_ws_graph_free(&ws_graph);
                return 1;
            }
            if (!mb_ws_select_subgraph(&ws_graph, ws_pkg, &selected_root_idx, sub_order,
                                       ws_graph.topo_count, &order_count, &werr)) {
                (void)fprintf(stderr, "mblaze workspace error: %s (%s)\n", werr.message, werr.path);
                free(sub_order);
                mb_ws_graph_free(&ws_graph);
                return 1;
            }
            order_ptr = sub_order;
        }
        if (print_graph) {
            for (ti = 0u; ti < order_count; ti += 1u) {
                const MbGraphNode *gn = &ws_graph.nodes[order_ptr[ti]];
                (void)printf("%lu: %s (%s)\n", (unsigned long)ti,
                             gn->manifest.lib_name != NULL ? gn->manifest.lib_name : gn->manifest.name,
                             gn->manifest.lib_path != NULL ? gn->manifest.lib_path : "<bin-only>");
            }
            free(sub_order);
            mb_ws_graph_free(&ws_graph);
            return 0;
        }
        for (ti = 0u; ti < order_count; ti += 1u) {
            size_t nid = order_ptr[ti];
            const MbGraphNode *gn = &ws_graph.nodes[nid];
            if (nid == selected_root_idx) {
                bool compiling_bin_with_own_lib = false;
                root_crate_name = gn->manifest.lib_name != NULL ? gn->manifest.lib_name : gn->manifest.name;
                if (input_path == NULL && gn->manifest.lib_path != NULL) {
                    input_path = gn->manifest.lib_path;
                } else if (input_path != NULL && gn->manifest.has_lib && gn->manifest.lib_path != NULL &&
                           gn->manifest.lib_name != NULL) {
                    size_t ilen = strlen(input_path);
                    size_t llen = strlen(gn->manifest.lib_path);
                    bool same_lib = (strcmp(input_path, gn->manifest.lib_path) == 0) ||
                                    (llen > ilen && gn->manifest.lib_path[llen - ilen - 1u] == '/' &&
                                     strcmp(gn->manifest.lib_path + (llen - ilen), input_path) == 0);
                    if (!same_lib) {
                        compiling_bin_with_own_lib = true;
                    }
                }
                root_features = (const char *const *)gn->active_features;
                root_feature_count = gn->active_feature_count;
                if (!compiling_bin_with_own_lib) {
                    continue;
                }
            }
            if (gn->manifest.has_lib && gn->manifest.lib_path != NULL && gn->manifest.lib_name != NULL) {
                bool dup = false;
                size_t k;
                for (k = 0u; k < extern_count; k += 1u) {
                    if (strlen(gn->manifest.lib_name) == externs[k].name_len &&
                        memcmp(gn->manifest.lib_name, externs[k].name, externs[k].name_len) == 0) {
                        dup = true;
                        break;
                    }
                }
                if (!dup && extern_count < 128u) {
                    const char *epath = gn->manifest.lib_path;
                    /* For C99 Stage-0/Stage-1 bootstrap, back `blaze_sys` with the portable
                     * `mblaze_sys_pal.h` C99 PAL (`tools/mblaze/runtime/blaze_sys_c99.rs`) when present. */
                    if (strcmp(gn->manifest.lib_name, "blaze_sys") == 0 && epath != NULL) {
                        const char *marker = strstr(epath, "/crates/blaze-sys/");
                        if (marker != NULL) {
                            static char pal_path_buf[2048];
                            size_t prefix_len = (size_t)(marker - epath);
                            const char *suffix = "/tools/mblaze/runtime/blaze_sys_c99.rs";
                            size_t suffix_len = strlen(suffix);
                            if (prefix_len + suffix_len + 1u < sizeof(pal_path_buf)) {
                                FILE *pf;
                                memcpy(pal_path_buf, epath, prefix_len);
                                memcpy(pal_path_buf + prefix_len, suffix, suffix_len + 1u);
                                pf = fopen(pal_path_buf, "rb");
                                if (pf != NULL) {
                                    (void)fclose(pf);
                                    epath = pal_path_buf;
                                }
                            }
                        }
                    }
                    externs[extern_count].name = gn->manifest.lib_name;
                    externs[extern_count].name_len = strlen(gn->manifest.lib_name);
                    externs[extern_count].path = epath;
                    externs[extern_count].features = (const char *const *)gn->active_features;
                    externs[extern_count].feature_count = gn->active_feature_count;
                    extern_count += 1u;
                }
            }
        }
        free(sub_order);
    }

    if (input_path == NULL) {
        if (has_ws_graph) {
            mb_ws_graph_free(&ws_graph);
        }
        print_usage(stderr);
        return 1;
    }

    if (!read_entire_file(input_path, &src, &src_len)) {
        if (has_ws_graph) {
            mb_ws_graph_free(&ws_graph);
        }
        return 1;
    }

    mb_arena_init(&arena, 65536u);
    mb_strbuf_init(&out_c);
    mb_macro_env_init(&macro_env);
    memset(&mod, 0, sizeof(mod));
    memset(&prog, 0, sizeof(prog));
    if (root_crate_name == NULL) {
        const char *slash = strrchr(input_path, '/');
        root_crate_name = slash != NULL ? slash + 1 : input_path;
    }
    if (use_diag) {
        if (!mb_diag_init(&diag, max_errors, all_errors, group_errors || jsonl_errors)) {
            (void)fprintf(stderr, "mblaze error: cannot allocate diagnostic sink\n");
            goto cleanup;
        }
        diag.emit_partial = emit_partial;
        mb_diag_set_active(&diag);
    }

    {
        MbItem **extern_mod_items = NULL;
        bool include_host = check_only;
        if (extern_count > 0u || include_host || !is_lib) {
            extern_mod_items = (MbItem **)mb_arena_alloc_array(&arena, extern_count + 1u, sizeof(MbItem *), 8u);
        }
        for (ei = 0u; ei < extern_count; ei += 1u) {
            char *esrc = NULL;
            size_t esrc_len = 0u;
            char *esrc_arena;
            MbModule emod = {0};
            MbItem *em_item;
            if (!read_entire_file(externs[ei].path, &esrc, &esrc_len)) {
                goto cleanup;
            }
            esrc_arena = (char *)mb_arena_alloc(&arena, esrc_len + 1u, 1u);
            if (esrc_len > 0u) {
                memcpy(esrc_arena, esrc, esrc_len);
            }
            esrc_arena[esrc_len] = '\0';
            free(esrc);
            {
                MbStr ext_crate;
                ext_crate.ptr = externs[ei].name;
                ext_crate.len = externs[ei].name_len;
                mb_macro_env_set_current_crate(&macro_env, ext_crate);
            }
            activate_features(&arena, externs[ei].features, externs[ei].feature_count,
                              cli_features, cli_feature_count);
            if (!parse_source(&arena, externs[ei].path, esrc_arena, esrc_len, &macro_env, &emod, NULL)) {
                if (!all_errors) {
                    goto cleanup;
                }
                any_parse_err = true;
            }
            em_item = (MbItem *)mb_arena_alloc(&arena, sizeof(MbItem), 8u);
            em_item->kind = MB_ITEM_MOD;
            em_item->is_pub = true;
            em_item->is_extern_crate = true;
            em_item->name.ptr = externs[ei].name;
            em_item->name.len = externs[ei].name_len;
            em_item->mod_filename = externs[ei].path;
            em_item->mod_items = emod.items;
            em_item->mod_item_count = emod.item_count;
            extern_mod_items[ei] = em_item;
        }

        mb_macro_env_set_current_crate(&macro_env, mb_str_empty());
        activate_features(&arena, root_features, root_feature_count, cli_features, cli_feature_count);
        if (!parse_source(&arena, input_path, src, src_len, &macro_env, &mod, is_lib ? NULL : &include_host) || any_parse_err) {
            goto cleanup;
        }
        if (extern_count > 0u || include_host) {
            if (include_host) {
                MbModule host = {0};
                MbStrBuf buf;
                mb_strbuf_init(&buf);
                for (size_t part = 0; mb_std_host_source[part] != NULL; ++part) {
                    mb_strbuf_push_cstr(&buf, mb_std_host_source[part]);
                }
                const char *source = mb_arena_strdup(&arena, mb_strbuf_as_str(&buf));
                mb_strbuf_free(&buf);
                MbTokenList tokens = {0};
                if (!mb_lex_all(&arena, "<std>", source, strlen(source), &tokens, stderr) ||
                    !mb_parse_module(&arena, "<std>", &tokens, NULL, &host, stderr) || host.item_count != 1u) {
                    goto cleanup;
                }
                host.items[0]->mod_filename = host.filename;
                extern_mod_items[extern_count++] = host.items[0];
            }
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
    resolve_ok = mb_resolve_module(&arena, &mod, &prog, stderr);
    if (!resolve_ok && (!emit_partial || check_only || prog.mod == NULL)) {
        goto cleanup;
    }
    if (check_only) {
        exit_code = 0;
        goto cleanup;
    }
    if (explicit_crate_name != NULL) {
        root_crate_name = explicit_crate_name;
    }
    if (!mb_emit_c99(&arena, &prog, rt_header, is_lib, use_msvc_abi,
                     (is_lib && (explicit_crate_name != NULL || has_ws_graph)) ? root_crate_name : NULL,
                     &out_c, stderr)) {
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

    exit_code = resolve_ok ? 0 : 1;

cleanup:
    if (use_diag) {
        if (diag.count > 0u) {
            if (jsonl_errors) {
                mb_diag_print_jsonl(&diag, root_crate_name, stderr);
            } else if (group_errors) {
                mb_diag_print_grouped(&diag, stderr);
            }
        }
        mb_diag_set_active(NULL);
        mb_diag_free(&diag);
    }
    mb_macro_env_free(&macro_env);
    mb_strbuf_free(&out_c);
    mb_arena_free_all(&arena);
    if (has_ws_graph) {
        mb_ws_graph_free(&ws_graph);
    }
    free(src);
    return exit_code;
}
