#ifndef _WIN32
#if !defined(_POSIX_C_SOURCE) || _POSIX_C_SOURCE < 200809L
#undef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif
#endif

#include "arena.h"
#include "ast.h"
#include "core_prelude.h"
#include "diag.h"
#include "emit_c99.h"
#include "lexer.h"
#include "macro.h"
#include "parser.h"
#include "process_pool.h"
#include "resolve.h"
#include "workspace.h"

#include <errno.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifdef _WIN32
#include <direct.h>
#include <io.h>
#else
#include <sys/stat.h>
#include <unistd.h>
#endif

/* resolve_expr_inner is a single switch over every expression kind; under
 * ASan/UBSan at -O0 its frame is ~400 KiB with clang-14, and nested
 * expressions recurse through it, so even shallow fixtures need >4 MiB of
 * stack (tests/60_abi_layout_contract.rs needs >4.6 MiB there). Run the
 * compiler on a worker thread with an explicit stack so deep inputs
 * resolve instead of overflowing the default main-thread stack, whatever
 * RLIMIT_STACK the host/container imposes. Direct path is the fallback
 * when pthreads are unavailable (e.g. _WIN32, pre-2.34 glibc, which would
 * need a -pthread link this Makefile does not pass). */
#if !defined(_WIN32) && defined(__has_include)
#  if __has_include(<pthread.h>)
#    define MB_HAVE_PTHREAD 1
#  endif
#endif
#if defined(MB_HAVE_PTHREAD) && defined(__GLIBC__) && __GLIBC__ == 2 && __GLIBC_MINOR__ < 34
#  undef MB_HAVE_PTHREAD
#endif
#if defined(MB_HAVE_PTHREAD)
#include <pthread.h>
#endif

static void print_usage(FILE *out) {
    (void)fprintf(out,
                  "mblaze - Stage-0 Core-Blaze to ISO C99 bootstrap compiler\n"
                  "Usage:\n"
                  "  mblaze <input.rs> -o <output.c>\n"
                  "  mblaze <input.rs> --emit-shards <dir> [--shards <N>]\n"
                  "  mblaze --check <input.rs>\n"
                  "Options:\n"
                  "  -o <path>            Write generated C99 output to <path> (default: stdout)\n"
                  "  --emit-shards <dir>  Write shared.h, C files and shards.list instead of -o\n"
                  "  --shards <N>         Function shards (default 16, clamped to 1..256)\n"
                  "  --check              Lex, expand macros, parse, and resolve only\n"
                  "  --lib                Emit library C99 without requiring fn main()\n"
                  "  --extern <n>=<path>  Load a crate or override its workspace source in dependency order\n"
                  "  --cfg feature=<name> Enable a feature for the input and loaded crates\n"
                  "  --workspace <dir>    Resolve Cargo.toml workspace deps in topological order\n"
                  "  --workspace-pkg <name>  Select a crate from the resolved workspace graph\n"
                  "  --print-graph        Print resolved --workspace topological crate order & exit\n"
                  "  --print-graph-deps   Append TAB-separated direct indices (CSV), crate dir, features (CSV)\n"
                  "  --check-crates       With --check --workspace, check each crate in graph order\n"
                  "  -j, --jobs <N>       Workspace workers (1..1024, default 1)\n"
                  "  --all-errors, --keep-going  Recover and collect errors across items (default)\n"
                  "  --group-errors, --error-summary  Print grouped diagnostics to stderr\n"
                  "  --jsonl-errors       Print diagnostics as JSONL to stderr\n"
                  "  --max-errors <N>     Cap diagnostics at N (1..1024, default 64)\n"
                  "  --emit-partial       Emit partial C after recoverable resolve errors and exit 1\n"
                  "  --rt-header <path>   Runtime header include path (default: mblaze_rt.h)\n"
                  "  -h, --help           Show this help message\n");
}

static const char *read_entire_file(const char *path, char **out_buf, size_t *out_len) {
    FILE *f;
    long sz;
    size_t len;
    char *buf;
    size_t nread;

    *out_buf = NULL;
    *out_len = 0u;

    f = fopen(path, "rb");
    if (f == NULL) {
        return "cannot open input file";
    }
    if (fseek(f, 0L, SEEK_END) != 0) {
        (void)fclose(f);
        return "cannot seek input file";
    }
    sz = ftell(f);
    if (sz < 0L) {
        (void)fclose(f);
        return "cannot determine size of";
    }
    if (fseek(f, 0L, SEEK_SET) != 0) {
        (void)fclose(f);
        return "cannot rewind input file";
    }

    if ((uintmax_t)sz >= SIZE_MAX) {
        (void)fclose(f);
        return "input file too large";
    }
    len = (size_t)sz;
    buf = (char *)malloc(len + 1u);
    if (buf == NULL) {
        (void)fclose(f);
        return "out of memory reading";
    }
    nread = (len > 0u) ? fread(buf, 1u, len, f) : 0u;
    bool read_failed = ferror(f) != 0 || nread != len;
    if (fclose(f) != 0 || read_failed) {
        free(buf);
        return "failed reading";
    }
    buf[len] = '\0';
    *out_buf = buf;
    *out_len = len;
    return NULL;
}

static bool write_entire_file(const char *path, const char *data, size_t len) {
    FILE *f = fopen(path, "wb");
    size_t nwritten;
    if (f == NULL) {
        (void)fprintf(stderr, "mblaze error: cannot open output file '%s': %s\n", path, strerror(errno));
        return false;
    }
    nwritten = (len > 0u) ? fwrite(data, 1u, len, f) : 0u;
    bool write_failed = ferror(f) != 0 || nwritten != len;
    if (fclose(f) != 0 || write_failed) {
        (void)fprintf(stderr, "mblaze error: failed writing output file '%s'\n", path);
        return false;
    }
    return true;
}

typedef struct MbExternSpec {
    const char *name;
    size_t name_len;
    const char *path;
    char *const *features;
    size_t feature_count;
    const char *manifest_path;
} MbExternSpec;

/* Private, same-executable transport. Span offsets address the accompanying
 * source bytes. Decoded strings, normalized floats and synthetic suffixes
 * (e.g. u8 for byte literals) have their own payload, never worker pointers. */
typedef struct PackedToken {
    MbTokKind kind;
    MbSpan span;
    uint64_t lo, hi;
    size_t suffix_len, string_bytes;
} PackedToken;

typedef struct LexHeader {
    size_t source_len, token_count, diag_count, total_seen;
    char read_error[64];
    bool ok;
} LexHeader;

typedef struct LexResult {
    LexHeader header;
    MbTokenList tokens;
    MbDiagRecord *records;
} LexResult;

typedef struct LexBatch {
    const MbExternSpec *externs;
    LexResult *results;
    MbArena *arena;
} LexBatch;

static int lex_worker(void *ctx, size_t index, FILE *out) {
    const LexBatch *batch = ctx;
    const char *path = batch->externs[index].path;
    MbDiagSink *previous = mb_diag_active();
    MbDiagSink sink;
    MbArena scratch;
    MbTokenList tokens = {0};
    LexHeader h = {0};
    char *source = NULL;
    const char *error = read_entire_file(path, &source, &h.source_len);
    if (error != NULL) {
        int n = snprintf(h.read_error, sizeof(h.read_error), "%s", error);
        if (n < 0 || (size_t)n >= sizeof(h.read_error)) { return 1; }
        return fwrite(&h, sizeof(h), 1u, out) == 1u ? 0 : 1;
    }
    if (!mb_diag_init(&sink, MB_DIAG_MAX_RECORDS, true, true)) {
        free(source);
        return 1;
    }
    mb_arena_init(&scratch, 65536u);
    mb_diag_set_active(&sink);
    h.ok = mb_lex_all(&scratch, path, source, h.source_len, &tokens, NULL);
    mb_diag_set_active(previous);
    h.token_count = h.ok ? tokens.len : 0u;
    h.diag_count = sink.count;
    h.total_seen = sink.total_seen;
    bool written = fwrite(&h, sizeof(h), 1u, out) == 1u &&
                   (!sink.count || (sink.records &&
                    fwrite(sink.records, sizeof(*sink.records), sink.count, out) == sink.count));
    if (h.ok && written) {
        written = fwrite(source, 1u, h.source_len, out) == h.source_len;
        for (size_t i = 0u; written && i < tokens.len; ++i) {
            const MbToken *t = &tokens.items[i];
            if ((t->int_suffix.len && !t->int_suffix.ptr) || t->str_val.len == SIZE_MAX ||
                (t->str_val.len && !t->str_val.ptr)) {
                written = false;
                break;
            }
            PackedToken p = {t->kind, t->span, t->int_val, t->int_val_hi,
                             t->int_suffix.len, t->str_val.ptr ? t->str_val.len + 1u : 0u};
            written = fwrite(&p, sizeof(p), 1u, out) == 1u &&
                      (!p.suffix_len || fwrite(t->int_suffix.ptr, 1u, p.suffix_len, out) == p.suffix_len) &&
                      (!p.string_bytes || (fwrite(t->str_val.ptr, 1u, t->str_val.len, out) == t->str_val.len &&
                                           fputc(0, out) != EOF));
        }
    }
    mb_diag_free(&sink);
    mb_arena_free_all(&scratch);
    free(source);
    return written ? 0 : 1;
}

static int collect_lex(void *ctx, size_t index, int status, FILE *in) {
    LexBatch *batch = ctx;
    MbArena *arena = batch->arena;
    LexResult *r = &batch->results[index];
    LexHeader *h = &r->header;
    if (status != 0 || !in || fread(h, sizeof(*h), 1u, in) != 1u ||
        !memchr(h->read_error, '\0', sizeof(h->read_error)) ||
        (h->ok && !h->token_count) || h->token_count > SIZE_MAX / sizeof(MbToken) ||
        h->source_len == SIZE_MAX || h->token_count > h->source_len + 1u ||
        h->diag_count > MB_DIAG_MAX_RECORDS || h->total_seen < h->diag_count) {
        goto failed;
    }
    if (h->diag_count != 0u) {
        r->records = mb_arena_alloc_array(arena, h->diag_count, sizeof(*r->records), 8u);
        if (fread(r->records, sizeof(*r->records), h->diag_count, in) != h->diag_count) { goto failed; }
        for (size_t i = 0u; i < h->diag_count; ++i) {
            if (!memchr(r->records[i].raw_msg, '\0', sizeof(r->records[i].raw_msg))) { goto failed; }
        }
    }
    if (!h->ok) { return 0; }
    char *src = mb_arena_alloc(arena, h->source_len + 1u, 1u);
    if (fread(src, 1u, h->source_len, in) != h->source_len) { goto failed; }
    src[h->source_len] = '\0';
    r->tokens.len = h->token_count;
    r->tokens.items = mb_arena_alloc_array(arena, h->token_count, sizeof(MbToken), 8u);
    for (size_t i = 0u; i < h->token_count; ++i) {
        PackedToken p;
        if (fread(&p, sizeof(p), 1u, in) != 1u || p.span.offset > h->source_len ||
            p.span.len > h->source_len - p.span.offset || p.suffix_len > p.span.len) { goto failed; }
        MbToken *t = &r->tokens.items[i];
        t->kind = p.kind;
        t->span = p.span;
        t->int_val = p.lo;
        t->int_val_hi = p.hi;
        if (p.kind != MB_TOK_EOF) {
            t->text.ptr = src + p.span.offset;
            t->text.len = p.span.len;
        }
        if (p.suffix_len) {
            char *suffix = mb_arena_alloc(arena, p.suffix_len + 1u, 1u);
            if (fread(suffix, 1u, p.suffix_len, in) != p.suffix_len) { goto failed; }
            suffix[p.suffix_len] = '\0';
            t->int_suffix.ptr = suffix;
            t->int_suffix.len = p.suffix_len;
        }
        if (p.string_bytes) {
            char *value = mb_arena_alloc(arena, p.string_bytes, 1u);
            if (fread(value, 1u, p.string_bytes, in) != p.string_bytes ||
                value[p.string_bytes - 1u] != '\0') { goto failed; }
            t->str_val.ptr = value;
            t->str_val.len = p.string_bytes - 1u;
        }
    }
    return 0;
failed:
    (void)fprintf(stderr, "mblaze error: failed collecting lexer output for '%s'\n",
                  batch->externs[index].path);
    return 1;
}

/* Apply the parent's budget and duplicate suppression at the original
 * serial call site, after all preceding parse and macro diagnostics. */
static void replay_lex(MbDiagSink *sink, const char *path, const LexResult *r) {
    for (size_t i = 0u; i < r->header.diag_count; ++i) {
        const MbDiagRecord *d = &r->records[i];
        if (mb_diag_record(sink, MB_DIAG_LEX, path, d->line, d->col, d->raw_msg) &&
            !sink->suppress_stream) {
            (void)fprintf(stderr, "%s:%lu:%lu: lex error: %s\n", path,
                          (unsigned long)d->line, (unsigned long)d->col, d->raw_msg);
        }
    }
    size_t extra = r->header.total_seen - r->header.diag_count;
    sink->total_seen = extra > SIZE_MAX - sink->total_seen ? SIZE_MAX : sink->total_seen + extra;
}

static bool parse_source(MbArena *arena, const char *path, const MbTokenList *raw_tokens,
                         MbMacroEnv *macro_env, MbModule *mod, bool *host) {
    MbTokenList tokens = {0};
    mb_prescan_mod_tree(arena, path, raw_tokens, macro_env, 0u);
    if (!mb_expand_macros(arena, path, raw_tokens, &tokens, macro_env, stderr)) {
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

static void activate_features(MbArena *arena, char *const *features, size_t count,
                              const char *const *cli_features, size_t cli_count) {
    if (count == 0u) {
        mb_set_active_features(cli_features, cli_count);
        return;
    }
    /* Convert each workspace char * to const char * without aliasing the
     * char * array as an array of a different pointer type. */
    const char **combined = (const char **)mb_arena_alloc_array(
        arena, count + cli_count, sizeof(*combined), 8u);
    for (size_t i = 0u; i < count; i += 1u) { combined[i] = features[i]; }
    for (size_t i = 0u; i < cli_count; i += 1u) { combined[count + i] = cli_features[i]; }
    mb_set_active_features(combined, count + cli_count);
}

typedef struct CompileOptions {
    const char *input_path;
    const char *explicit_crate_name;
    const char *output_path;
    const char *shard_dir;
    unsigned shard_count;
    const char *rt_header;
    bool check_only;
    bool is_lib;
    bool all_errors;
    bool group_errors;
    bool jsonl_errors;
    bool emit_partial;
    size_t max_errors;
    /* Allow a full bootstrap driver graph (BOOTSTRAP_MAX_CRATES), including
     * the root library when compiling its binary. */
    MbExternSpec externs[256];
    size_t extern_count;
    const char *cli_features[128];
    size_t cli_feature_count;
    unsigned jobs;
} CompileOptions;

/* The Stage-0 module namespace is flat. Never silently substitute the first
 * library for a different one with the same extern name. */
static bool add_extern(CompileOptions *opts, MbExternSpec spec) {
    for (size_t i = 0u; i < opts->extern_count; ++i) {
        MbExternSpec *prev = &opts->externs[i];
        if (prev->name_len == spec.name_len && memcmp(prev->name, spec.name, spec.name_len) == 0) {
            /* An explicit path overrides only the source. Keep the graph's
             * features and dependency order: macro providers must be expanded
             * before an overridden crate using them. */
            if (!prev->manifest_path && spec.manifest_path) {
                spec.path = prev->path;
                memmove(prev, prev + 1, (opts->extern_count - i - 1u) * sizeof(*prev));
                opts->externs[opts->extern_count - 1u] = spec;
                return true;
            }
            if (!spec.manifest_path && strcmp(prev->path, spec.path) == 0) {
                return true;
            }
            (void)fprintf(stderr, "mblaze error: conflicting extern '%.*s' from '%s' and '%s'\n",
                          (int)spec.name_len, spec.name,
                          prev->manifest_path ? prev->manifest_path : prev->path,
                          spec.manifest_path ? spec.manifest_path : spec.path);
            return false;
        }
    }
    if (opts->extern_count >= sizeof(opts->externs) / sizeof(opts->externs[0])) {
        (void)fprintf(stderr, "mblaze error: too many extern crates adding '%.*s' (max %zu)\n",
                      (int)spec.name_len, spec.name, sizeof(opts->externs) / sizeof(opts->externs[0]));
        return false;
    }
    opts->externs[opts->extern_count++] = spec;
    return true;
}

static bool write_shard_file(const char *dir, const char *name, const MbStrBuf *contents) {
    MbStrBuf path = {0};
    mb_strbuf_push_cstr(&path, dir);
    mb_strbuf_push_char(&path, '/');
    mb_strbuf_push_cstr(&path, name);
    bool ok = write_entire_file(path.data, contents->data, contents->len);
    mb_strbuf_free(&path);
    return ok;
}

/* Unlike remove, unlink cannot delete a directory at the manifest path. */
static bool invalidate_shard_manifest(const char *path) {
#ifdef _WIN32
    int status = _unlink(path);
#else
    int status = unlink(path);
#endif
    if (status == 0 || errno == ENOENT) { return true; }
    (void)fprintf(stderr, "mblaze error: cannot invalidate '%s': %s\n", path, strerror(errno));
    return false;
}

static bool emit_shards(MbArena *arena, const MbResolvedProgram *prog,
                        const CompileOptions *opts, const char *crate_prefix) {
    const char *dir = opts->shard_dir;
    MbStrBuf shared = {0}, main_c = {0}, manifest = {0}, list_path = {0};
    MbStrBuf shards[MB_C99_MAX_SHARDS] = {0};
    bool ok = false;
#ifdef _WIN32
    int status = _mkdir(dir);
#else
    int status = mkdir(dir, 0777);
#endif
    if (status != 0 && errno != EEXIST) {
        (void)fprintf(stderr, "mblaze error: cannot create '%s': %s\n", dir, strerror(errno));
        return false;
    }
    if (!mb_emit_c99_shards(arena, prog, opts->rt_header, opts->is_lib, crate_prefix,
                            &shared, &main_c, shards, opts->shard_count, stderr)) {
        goto cleanup;
    }
    /* Invalidate the previous generation before overwriting any of its files. */
    mb_strbuf_push_cstr(&list_path, dir);
    mb_strbuf_push_cstr(&list_path, "/shards.list");
    if (!invalidate_shard_manifest(list_path.data) ||
        !write_shard_file(dir, "shared.h", &shared) ||
        !write_shard_file(dir, "shard_main.c", &main_c)) {
        goto cleanup;
    }
    mb_strbuf_push_cstr(&manifest, "shard_main.c\n");
    for (unsigned i = 0u; i < opts->shard_count; ++i) {
        char name[32];
        int n = snprintf(name, sizeof(name), "shard_%02u.c", i);
        if (n < 0 || (size_t)n >= sizeof(name)) {
            (void)fprintf(stderr, "mblaze error: cannot format shard filename\n");
            goto cleanup;
        }
        if (!write_shard_file(dir, name, &shards[i])) { goto cleanup; }
        mb_strbuf_push_cstr(&manifest, name);
        mb_strbuf_push_char(&manifest, '\n');
    }
    /* Only manifest entries belong to this build, even when the count shrinks. */
    ok = write_entire_file(list_path.data, manifest.data, manifest.len);
    if (!ok) { (void)invalidate_shard_manifest(list_path.data); }
cleanup:
    mb_strbuf_free(&list_path);
    mb_strbuf_free(&shared);
    mb_strbuf_free(&main_c);
    mb_strbuf_free(&manifest);
    for (unsigned i = 0u; i < opts->shard_count; ++i) { mb_strbuf_free(&shards[i]); }
    return ok;
}

static int compile_crate(const CompileOptions *options, const MbWorkspaceGraph *graph,
                         size_t selected_root_idx, const size_t *order_ptr, size_t order_count);

/* Keep --print-graph stable. The extended fields are TAB-delimited,
 * with dep indices referring to printed rows, including selected subgraphs. */
static int write_graph(const MbWorkspaceGraph *graph, const size_t *order,
                       size_t count, bool deps) {
    size_t *positions = NULL;
    if (deps) {
        positions = calloc(graph->node_count, sizeof(*positions));
        if (positions == NULL) {
            (void)fprintf(stderr, "mblaze workspace error: cannot allocate graph indices\n");
            return 1;
        }
        /* One-based so a missing dependency cannot alias the first row. */
        for (size_t i = 0u; i < count; ++i) { positions[order[i]] = i + 1u; }
    }
    for (size_t i = 0u; i < count; ++i) {
        const MbGraphNode *node = &graph->nodes[order[i]];
        const MbCrateManifest *m = &node->manifest;
        const char *name = m->lib_name ? m->lib_name : m->name;
        const char *path = m->lib_path ? m->lib_path : "<bin-only>";
        if (deps) {
            if (strpbrk(name, "\r\n\t") || strpbrk(path, "\r\n\t") ||
                strpbrk(m->crate_dir, "\r\n\t")) { goto invalid; }
            for (size_t j = 0u; j < node->active_feature_count; ++j) {
                if (strpbrk(node->active_features[j], ",\r\n\t")) { goto invalid; }
            }
        }
        (void)printf("%zu: %s (%s)", i, name, path);
        if (deps) {
            (void)putchar('\t');
            for (size_t j = 0u; j < node->dep_count; ++j) {
                size_t pos = positions[node->dep_indices[j]];
                if (!pos || pos > i) {
                    free(positions);
                    (void)fprintf(stderr, "mblaze workspace error: invalid dependency order for '%s'\n", name);
                    return 1;
                }
                (void)printf("%s%zu", j ? "," : "", pos - 1u);
            }
            (void)printf("\t%s\t", m->crate_dir);
            for (size_t j = 0u; j < node->active_feature_count; ++j) {
                (void)printf("%s%s", j ? "," : "", node->active_features[j]);
            }
        }
        (void)putchar('\n');
    }
    free(positions);
    return fflush(stdout) == 0 && !ferror(stdout) ? 0 : 1;
invalid:
    free(positions);
    (void)fprintf(stderr, "mblaze workspace error: delimiter in graph field\n");
    return 1;
}

typedef struct CrateChecks {
    const CompileOptions *options;
    const MbWorkspaceGraph *graph;
    const size_t *order;
    size_t root;
} CrateChecks;

static int check_crate(void *ctx, size_t index, FILE *unused) {
    CrateChecks *batch = ctx;
    const MbWorkspaceGraph *graph = batch->graph;
    size_t root = batch->order[index];
    const MbCrateManifest *m = &graph->nodes[root].manifest;
    size_t *order = calloc(index + 1u, sizeof(*order));
    bool *needed = calloc(graph->node_count, sizeof(*needed));
    size_t first = index + 1u;
    CompileOptions opts = *batch->options;
    (void)unused;
    if (order == NULL || needed == NULL) {
        (void)fprintf(stderr, "mblaze workspace error: cannot allocate graph for '%s'\n", m->name);
        free(needed);
        free(order);
        return 1;
    }
    if (root != batch->root) { opts.input_path = NULL; }
    opts.jobs = 1u;
    /* A package name may also name another node's library. Walk backward
     * from the exact node, marking dependencies before visiting them. */
    needed[root] = true;
    for (size_t i = index + 1u; i > 0u; --i) {
        size_t id = batch->order[i - 1u];
        if (!needed[id]) { continue; }
        order[--first] = id;
        const MbGraphNode *node = &graph->nodes[id];
        for (size_t j = 0u; j < node->dep_count; ++j) {
            needed[node->dep_indices[j]] = true;
        }
    }
    free(needed);
    int status = compile_crate(&opts, graph, root, order + first, index + 1u - first);
    free(order);
    return status;
}

static int mblaze_main(int argc, char **argv) {
    CompileOptions opts = {0};
    const char *ws_dir = NULL;
    const char *ws_pkg = NULL;
    bool print_graph = false;
    bool graph_deps = false;
    bool check_crates = false;
    MbWorkspaceGraph ws_graph;
    int i;

    opts.rt_header = "mblaze_rt.h";
    opts.max_errors = MB_DIAG_DEFAULT_CAP;
    opts.all_errors = true;
    opts.jobs = 1u;

    for (i = 1; i < argc; i += 1) {
        const char *arg = argv[i];
        if (strcmp(arg, "-h") == 0 || strcmp(arg, "--help") == 0) {
            print_usage(stdout);
            return 0;
        }
        if (strcmp(arg, "--check") == 0) {
            opts.check_only = true;
            continue;
        }
        if (strcmp(arg, "--lib") == 0) {
            opts.is_lib = true;
            continue;
        }
        if (strcmp(arg, "--crate-name") == 0) {
            if (i + 1 >= argc) {
                (void)fprintf(stderr, "mblaze error: '--crate-name' requires a crate name\n");
                return 1;
            }
            i += 1;
            opts.explicit_crate_name = argv[i];
            continue;
        }
        if (strcmp(arg, "--all-errors") == 0 || strcmp(arg, "--keep-going") == 0) {
            opts.all_errors = true;
            continue;
        }
        if (strcmp(arg, "--group-errors") == 0 || strcmp(arg, "--error-summary") == 0) {
            opts.group_errors = true;
            continue;
        }
        if (strcmp(arg, "--jsonl-errors") == 0) {
            opts.jsonl_errors = true;
            continue;
        }
        if (strcmp(arg, "--emit-partial") == 0) {
            opts.emit_partial = true;
            continue;
        }
        if (strncmp(arg, "-j", 2u) == 0 || strcmp(arg, "--jobs") == 0) {
            unsigned long n = 0u;
            const char *value = arg[1] == 'j' && arg[2] ? arg + 2 : NULL;
            if (!value && i + 1 < argc) { value = argv[++i]; }
            if (value && strspn(value, "0123456789") == strlen(value)) {
                n = strtoul(value, NULL, 10);
            }
            if (n < 1u || n > 1024u) {
                (void)fprintf(stderr, "mblaze error: '%s' requires an integer from 1 to 1024\n", arg);
                return 1;
            }
            opts.jobs = (unsigned)n;
            continue;
        }
        if (strcmp(arg, "--check-crates") == 0) {
            check_crates = true;
            continue;
        }
        if (strcmp(arg, "--print-graph-deps") == 0) {
            print_graph = true;
            graph_deps = true;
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
            opts.max_errors = (size_t)budget;
            continue;
        }
        if (strcmp(arg, "--emit-shards") == 0) {
            if (opts.shard_dir || i + 1 >= argc || !argv[i + 1][0] || argv[i + 1][0] == '-') {
                (void)fprintf(stderr, "mblaze error: '--emit-shards' requires a single output directory\n");
                return 1;
            }
            opts.shard_dir = argv[++i];
            continue;
        }
        if (strcmp(arg, "--shards") == 0) {
            const char *value = i + 1 < argc ? argv[++i] : NULL;
            if (opts.shard_count || !value || !*value || strspn(value, "0123456789") != strlen(value)) {
                (void)fprintf(stderr, "mblaze error: '--shards' requires a single unsigned integer\n");
                return 1;
            }
            unsigned long n = strtoul(value, NULL, 10);
            opts.shard_count = n > MB_C99_MAX_SHARDS ? MB_C99_MAX_SHARDS : n == 0u ? 1u : (unsigned)n;
            continue;
        }
        if (strcmp(arg, "-o") == 0) {
            if (i + 1 >= argc) {
                (void)fprintf(stderr, "mblaze error: '-o' requires an output file path\n");
                return 1;
            }
            i += 1;
            opts.output_path = argv[i];
            continue;
        }
        if (strcmp(arg, "--rt-header") == 0) {
            if (i + 1 >= argc) {
                (void)fprintf(stderr, "mblaze error: '--rt-header' requires a header path\n");
                return 1;
            }
            i += 1;
            opts.rt_header = argv[i];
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
            if (opts.cli_feature_count == sizeof(opts.cli_features) / sizeof(opts.cli_features[0])) {
                (void)fprintf(stderr, "mblaze error: too many '--cfg' features (max %zu)\n",
                              sizeof(opts.cli_features) / sizeof(opts.cli_features[0]));
                return 1;
            }
            opts.cli_features[opts.cli_feature_count++] = argv[++i] + sizeof(prefix) - 1u;
            continue;
        }
        if (strcmp(arg, "--extern") == 0) {
            const char *spec;
            const char *eq;
            if (i + 1 >= argc) {
                (void)fprintf(stderr, "mblaze error: '--extern' requires <name>=<path>\n");
                return 1;
            }
            i += 1;
            spec = argv[i];
            eq = strchr(spec, '=');
            if (eq == NULL || eq == spec || eq[1] == '\0') {
                (void)fprintf(stderr, "mblaze error: invalid '--extern' spec '%s' (expected <name>=<path>)\n", spec);
                return 1;
            }
            MbExternSpec ext = {spec, (size_t)(eq - spec), eq + 1, NULL, 0u, NULL};
            if (!add_extern(&opts, ext)) {
                return 1;
            }
            continue;
        }
        if (arg[0] == '-') {
            (void)fprintf(stderr, "mblaze error: unknown option '%s'\n", arg);
            print_usage(stderr);
            return 1;
        }
        if (opts.input_path != NULL) {
            (void)fprintf(stderr, "mblaze error: multiple input files specified ('%s' and '%s')\n",
                          opts.input_path, arg);
            return 1;
        }
        opts.input_path = arg;
    }

    if (opts.shard_count && !opts.shard_dir) {
        (void)fprintf(stderr, "mblaze error: '--shards' requires '--emit-shards'\n");
        return 1;
    }
    if (opts.shard_dir && (opts.output_path || opts.check_only || print_graph)) {
        (void)fprintf(stderr, "mblaze error: '--emit-shards' conflicts with -o, --check and graph printing\n");
        return 1;
    }
    if (!opts.shard_count) { opts.shard_count = 16u; }
    if (ws_pkg != NULL && ws_dir == NULL) {
        (void)fprintf(stderr, "mblaze error: '--workspace-pkg' requires '--workspace'\n");
        return 1;
    }

    if (check_crates && (!opts.check_only || !ws_dir || print_graph)) {
        (void)fprintf(stderr, "mblaze error: '--check-crates' requires --check --workspace without graph printing\n");
        return 1;
    }
    if (print_graph && !ws_dir) {
        (void)fprintf(stderr, "mblaze error: graph printing requires --workspace\n");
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
        memset(&ropts, 0, sizeof(ropts));
        ropts.target_cfg = &tcfg;
        ropts.allow_external_deps = true;
        mb_ws_error_clear(&werr);
        if (!mb_ws_resolve_graph(ws_dir, &ropts, &ws_graph, &werr)) {
            (void)fprintf(stderr, "mblaze workspace error: %s (%s)\n", werr.message, werr.path);
            return 1;
        }
        order_ptr = ws_graph.topo_order;
        order_count = ws_graph.topo_count;
        /* All three driver modes index the same resolved graph. */
        if (!order_ptr || !ws_graph.nodes || !order_count || order_count != ws_graph.node_count ||
            order_count > SIZE_MAX / sizeof(*order_ptr)) {
            (void)fprintf(stderr, "mblaze workspace error: invalid graph for '%s'\n", ws_dir);
            mb_ws_graph_free(&ws_graph);
            return 1;
        }
        for (size_t k = 0u; k < order_count; ++k) {
            const MbGraphNode *node = &ws_graph.nodes[k];
            const MbCrateManifest *m = &node->manifest;
            if (order_ptr[k] >= order_count || !m->name || !m->crate_dir ||
                (m->bin_count && !m->bins) || (node->dep_count && !node->dep_indices) ||
                (node->active_feature_count && !node->active_features) ||
                node->active_feature_count > SIZE_MAX / sizeof(char *) - opts.cli_feature_count) {
                goto invalid_node;
            }
            for (size_t j = 0u; j < node->dep_count; ++j) {
                if (node->dep_indices[j] >= order_count) { goto invalid_node; }
            }
            for (size_t j = 0u; j < node->active_feature_count; ++j) {
                if (!node->active_features[j]) { goto invalid_node; }
            }
            continue;
invalid_node:
            (void)fprintf(stderr, "mblaze workspace error: invalid node %zu in '%s'\n", k, ws_dir);
            mb_ws_graph_free(&ws_graph);
            return 1;
        }
        if (ws_pkg != NULL) {
            sub_order = calloc(order_count, sizeof(*sub_order));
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
        int status;
        if (print_graph) {
            status = write_graph(&ws_graph, order_ptr, order_count, graph_deps);
        } else if (check_crates) {
            CrateChecks batch = {&opts, &ws_graph, order_ptr, selected_root_idx};
            status = pool_run(order_count, opts.jobs, &batch, check_crate, NULL) == 0 ? 0 : 1;
        } else {
            status = compile_crate(&opts, &ws_graph, selected_root_idx, order_ptr, order_count);
        }
        free(sub_order);
        mb_ws_graph_free(&ws_graph);
        return status;
    }
    return compile_crate(&opts, NULL, 0u, NULL, 0u);
}

static int compile_crate(const CompileOptions *options, const MbWorkspaceGraph *graph,
                         size_t selected_root_idx, const size_t *order_ptr, size_t order_count) {
    CompileOptions opts = *options;
    char pal_path_buf[4096];
    const char *root_crate_name = NULL;
    char *const *root_features = NULL;
    size_t root_feature_count = 0u;
    const bool use_diag = true;
    bool resolve_ok;
    bool any_parse_err = false;
    MbDiagSink diag = {0};
    size_t ei;

    char *src = NULL;
    size_t src_len = 0u;
    MbArena arena;
    MbMacroEnv macro_env;
    MbModule mod;
    MbResolvedProgram prog;
    MbStrBuf out_c;
    int exit_code = 1;

    if (graph != NULL) {
        size_t ti;
        for (ti = 0u; ti < order_count; ti += 1u) {
            size_t nid = order_ptr[ti];
            const MbGraphNode *gn = &graph->nodes[nid];
            if (nid == selected_root_idx) {
                bool compiling_bin_with_own_lib = false;
                root_crate_name = gn->manifest.lib_name != NULL ? gn->manifest.lib_name : gn->manifest.name;
                if (opts.input_path == NULL && gn->manifest.lib_path != NULL) {
                    opts.input_path = gn->manifest.lib_path;
                } else if (opts.check_only && !opts.input_path && gn->manifest.bin_count) {
                    opts.input_path = gn->manifest.bins[0].path;
                } else if (opts.input_path != NULL && gn->manifest.has_lib && gn->manifest.lib_path != NULL &&
                           gn->manifest.lib_name != NULL) {
                    size_t ilen = strlen(opts.input_path);
                    size_t llen = strlen(gn->manifest.lib_path);
                    bool same_lib = (strcmp(opts.input_path, gn->manifest.lib_path) == 0) ||
                                    (llen > ilen && gn->manifest.lib_path[llen - ilen - 1u] == '/' &&
                                     strcmp(gn->manifest.lib_path + (llen - ilen), opts.input_path) == 0);
                    if (!same_lib) {
                        compiling_bin_with_own_lib = true;
                    }
                }
                root_features = gn->active_features;
                root_feature_count = gn->active_feature_count;
                if (!compiling_bin_with_own_lib) {
                    continue;
                }
            }
            if (gn->manifest.has_lib && gn->manifest.lib_path != NULL && gn->manifest.lib_name != NULL) {
                const char *epath = gn->manifest.lib_path;
                size_t slot = opts.extern_count;
                MbExternSpec ext = {gn->manifest.lib_name, strlen(gn->manifest.lib_name), epath,
                                    gn->active_features, gn->active_feature_count,
                                    gn->manifest.manifest_path};
                if (!add_extern(&opts, ext)) {
                    return 1;
                }
                if (slot == opts.extern_count) {
                    continue;
                }
                /* For C99 Stage-0/Stage-1 bootstrap, back `blaze_sys` with the portable
                 * `mblaze_sys_pal.h` C99 PAL (`tools/mblaze/runtime/blaze_sys_c99.rs`) when present. */
                if (strcmp(gn->manifest.lib_name, "blaze_sys") == 0) {
                    static const char relative[] = "crates/blaze-sys/";
                    const char *marker = strncmp(epath, relative, sizeof(relative) - 1u) == 0
                                       ? epath : strstr(epath, "/crates/blaze-sys/");
                    if (marker != NULL) {
                        size_t prefix_len = (size_t)(marker - epath) + (*marker == '/');
                        static const char suffix[] = "tools/mblaze/runtime/blaze_sys_c99.rs";
                        if (prefix_len > sizeof(pal_path_buf) - sizeof(suffix)) {
                            (void)fprintf(stderr, "mblaze error: PAL path too long for '%s'\n", epath);
                            return 1;
                        }
                        memcpy(pal_path_buf, epath, prefix_len);
                        memcpy(pal_path_buf + prefix_len, suffix, sizeof(suffix));
                        FILE *pf = fopen(pal_path_buf, "rb");
                        if (pf != NULL) {
                            (void)fclose(pf);
                            opts.externs[slot].path = pal_path_buf;
                        } else if (errno != ENOENT) {
                            (void)fprintf(stderr, "mblaze error: cannot open '%s': %s\n", pal_path_buf, strerror(errno));
                            return 1;
                        }
                    }
                }
            }
        }
    }

    if (opts.input_path == NULL) {
        print_usage(stderr);
        return 1;
    }

    const char *read_error = read_entire_file(opts.input_path, &src, &src_len);
    if (read_error != NULL) {
        (void)fprintf(stderr, "mblaze error: %s '%s'\n", read_error, opts.input_path);
        return 1;
    }

    mb_arena_init(&arena, 65536u);
    mb_strbuf_init(&out_c);
    mb_macro_env_init(&macro_env);
    memset(&mod, 0, sizeof(mod));
    memset(&prog, 0, sizeof(prog));
    if (root_crate_name == NULL) {
        const char *slash = strrchr(opts.input_path, '/');
        root_crate_name = slash != NULL ? slash + 1 : opts.input_path;
    }
    if (use_diag) {
        if (!mb_diag_init(&diag, opts.max_errors, opts.all_errors, opts.group_errors || opts.jsonl_errors)) {
            (void)fprintf(stderr, "mblaze error: cannot allocate diagnostic sink\n");
            goto cleanup;
        }
        diag.emit_partial = opts.emit_partial;
        mb_diag_set_active(&diag);
    }

    {
        MbItem **extern_mod_items = NULL;
        bool include_host = opts.check_only;
        if (opts.extern_count > 0u || include_host || !opts.is_lib) {
            extern_mod_items = (MbItem **)mb_arena_alloc_array(&arena, opts.extern_count + 1u, sizeof(MbItem *), 8u);
        }
        LexResult *results = NULL;
        if (graph != NULL && opts.jobs > 1u && opts.extern_count > 1u) {
            results = mb_arena_alloc_array(&arena, opts.extern_count, sizeof(*results), 8u);
            LexBatch batch = {opts.externs, results, &arena};
            if (pool_run(opts.extern_count, opts.jobs, &batch, lex_worker, collect_lex) != 0) {
                goto cleanup;
            }
        }
        for (ei = 0u; ei < opts.extern_count; ei += 1u) {
            const char *path = opts.externs[ei].path;
            MbTokenList raw = {0};
            bool lex_ok;
            MbModule emod = {0};
            MbItem *em_item;
            if (results != NULL) {
                const LexResult *result = &results[ei];
                if (result->header.read_error[0] != '\0') {
                    (void)fprintf(stderr, "mblaze error: %s '%s'\n", result->header.read_error, path);
                    goto cleanup;
                }
                replay_lex(&diag, path, result);
                lex_ok = result->header.ok;
                raw = result->tokens;
            } else {
                char *esrc;
                size_t len;
                read_error = read_entire_file(path, &esrc, &len);
                if (read_error != NULL) {
                    (void)fprintf(stderr, "mblaze error: %s '%s'\n", read_error, path);
                    goto cleanup;
                }
                const char *copy = mb_arena_strdup(&arena, (MbStr){esrc, len});
                free(esrc);
                lex_ok = mb_lex_all(&arena, path, copy, len, &raw, stderr);
            }
            {
                MbStr ext_crate;
                ext_crate.ptr = opts.externs[ei].name;
                ext_crate.len = opts.externs[ei].name_len;
                mb_macro_env_set_current_crate(&macro_env, ext_crate);
            }
            activate_features(&arena, opts.externs[ei].features, opts.externs[ei].feature_count,
                              opts.cli_features, opts.cli_feature_count);
            if (!lex_ok || !parse_source(&arena, path, &raw, &macro_env, &emod, NULL)) {
                if (!opts.all_errors) {
                    goto cleanup;
                }
                any_parse_err = true;
            }
            em_item = (MbItem *)mb_arena_alloc(&arena, sizeof(MbItem), 8u);
            em_item->kind = MB_ITEM_MOD;
            em_item->is_pub = true;
            em_item->is_extern_crate = true;
            em_item->name.ptr = opts.externs[ei].name;
            em_item->name.len = opts.externs[ei].name_len;
            em_item->mod_filename = opts.externs[ei].path;
            em_item->mod_items = emod.items;
            em_item->mod_item_count = emod.item_count;
            extern_mod_items[ei] = em_item;
        }

        mb_macro_env_set_current_crate(&macro_env, mb_str_empty());
        activate_features(&arena, root_features, root_feature_count, opts.cli_features, opts.cli_feature_count);
        MbTokenList root_tokens = {0};
        if (!mb_lex_all(&arena, opts.input_path, src, src_len, &root_tokens, stderr) ||
            !parse_source(&arena, opts.input_path, &root_tokens, &macro_env, &mod, opts.is_lib ? NULL : &include_host) || any_parse_err) {
            goto cleanup;
        }
        if (opts.extern_count > 0u || include_host) {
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
                    !mb_parse_module(&arena, "<std>", &tokens, NULL, &host, stderr) ||
                    host.item_count != 1u || !host.items || !host.items[0]) {
                    goto cleanup;
                }
                host.items[0]->mod_filename = host.filename;
                extern_mod_items[opts.extern_count++] = host.items[0];
            }
            if ((mod.item_count && !mod.items) || mod.item_count > SIZE_MAX / sizeof(MbItem *) - opts.extern_count) {
                (void)fprintf(stderr, "mblaze error: invalid module item list for '%s'\n", opts.input_path);
                goto cleanup;
            }
            size_t total = opts.extern_count + mod.item_count;
            MbItem **merged = (MbItem **)mb_arena_alloc_array(&arena, total, sizeof(MbItem *), 8u);
            memcpy(merged, extern_mod_items, opts.extern_count * sizeof(MbItem *));
            if (mod.item_count > 0u) {
                memcpy(merged + opts.extern_count, mod.items, mod.item_count * sizeof(MbItem *));
            }
            mod.items = merged;
            mod.item_count = total;
        }
    }
    resolve_ok = mb_resolve_module(&arena, &mod, &prog, stderr);
    if (!resolve_ok && (!opts.emit_partial || opts.check_only || prog.mod == NULL)) {
        goto cleanup;
    }
    if (opts.check_only) {
        exit_code = 0;
        goto cleanup;
    }
    if (opts.explicit_crate_name != NULL) {
        root_crate_name = opts.explicit_crate_name;
    }
    const char *crate_prefix = opts.is_lib && (opts.explicit_crate_name != NULL || graph != NULL)
                                 ? root_crate_name : NULL;
    if (opts.shard_dir) {
        if (emit_shards(&arena, &prog, &opts, crate_prefix) && resolve_ok) { exit_code = 0; }
        goto cleanup;
    }
    if (!mb_emit_c99(&arena, &prog, opts.rt_header, opts.is_lib, crate_prefix, &out_c, stderr)) {
        goto cleanup;
    }

    if (opts.output_path != NULL) {
        if (!write_entire_file(opts.output_path, out_c.data != NULL ? out_c.data : "", out_c.len)) {
            goto cleanup;
        }
    } else {
        if ((out_c.len > 0u && fwrite(out_c.data, 1u, out_c.len, stdout) != out_c.len) ||
            fflush(stdout) != 0 || ferror(stdout)) {
            (void)fprintf(stderr, "mblaze error: failed writing generated C to stdout\n");
            goto cleanup;
        }
    }

    exit_code = resolve_ok ? 0 : 1;

cleanup:
    if (use_diag) {
        if (diag.count > 0u) {
            if (opts.jsonl_errors) {
                mb_diag_print_jsonl(&diag, root_crate_name, stderr);
            } else if (opts.group_errors) {
                mb_diag_print_grouped(&diag, stderr);
            }
        }
        mb_diag_set_active(NULL);
        mb_diag_free(&diag);
    }
    mb_set_active_features(NULL, 0u);
    mb_macro_env_free(&macro_env);
    mb_strbuf_free(&out_c);
    mb_arena_free_all(&arena);
    free(src);
    return exit_code;
}

#if defined(MB_HAVE_PTHREAD)
typedef struct MbMainArgs {
    int argc;
    char **argv;
    int result;
} MbMainArgs;

static void *mblaze_main_thread(void *ctx) {
    MbMainArgs *args = (MbMainArgs *)ctx;
    args->result = mblaze_main(args->argc, args->argv);
    return NULL;
}
#endif

int main(int argc, char **argv) {
#if defined(MB_HAVE_PTHREAD)
    {
        MbMainArgs args;
        pthread_attr_t attr;
        pthread_t thread;
        args.argc = argc;
        args.argv = argv;
        args.result = 1;
        if (pthread_attr_init(&attr) == 0) {
            const int spawned =
                pthread_attr_setstacksize(&attr, (size_t)(256u * 1024u * 1024u)) == 0 &&
                pthread_create(&thread, &attr, mblaze_main_thread, &args) == 0;
            (void)pthread_attr_destroy(&attr);
            if (spawned && pthread_join(thread, NULL) == 0) {
                return args.result;
            }
        }
    }
#endif
    return mblaze_main(argc, argv);
}
