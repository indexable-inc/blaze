#if !defined(_POSIX_C_SOURCE) || _POSIX_C_SOURCE < 200809L
#undef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif

#include "workspace.h"

#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>

static int g_pass_count = 0;
static int g_fail_count = 0;

#define CHECK(cond, msg)                                                              \
    do {                                                                              \
        if (!(cond)) {                                                                \
            fprintf(stderr, "FAIL [%s:%d]: %s\n", __FILE__, __LINE__, (msg));         \
            ++g_fail_count;                                                           \
            return;                                                                   \
        }                                                                             \
    } while (0)

#define CHECK_OK(ok, err, msg)                                                        \
    do {                                                                              \
        if (!(ok)) {                                                                  \
            fprintf(                                                                  \
                stderr,                                                               \
                "FAIL [%s:%d]: %s (code=%d path='%s' line=%u msg='%s')\n",            \
                __FILE__,                                                             \
                __LINE__,                                                             \
                (msg),                                                                \
                (int)(err).code,                                                      \
                (err).path,                                                           \
                (unsigned)(err).line,                                                 \
                (err).message                                                         \
            );                                                                        \
            ++g_fail_count;                                                           \
            return;                                                                   \
        }                                                                             \
    } while (0)

static bool make_dir_p(const char *path) {
    char tmp[1024];
    size_t len;
    size_t i;
    if (strlen(path) >= sizeof(tmp)) {
        return false;
    }
    (void)snprintf(tmp, sizeof(tmp), "%s", path);
    len = strlen(tmp);
    for (i = 1u; i < len; ++i) {
        if (tmp[i] == '/') {
            tmp[i] = '\0';
            if (mkdir(tmp, 0755) != 0 && errno != EEXIST) {
                return false;
            }
            tmp[i] = '/';
        }
    }
    if (mkdir(tmp, 0755) != 0 && errno != EEXIST) {
        return false;
    }
    return true;
}

static bool write_text_file(const char *path, const char *content) {
    FILE *fp = fopen(path, "wb");
    size_t n;
    if (!fp) {
        return false;
    }
    n = strlen(content);
    if (n > 0u && fwrite(content, 1u, n, fp) != n) {
        fclose(fp);
        return false;
    }
    return fclose(fp) == 0;
}

static void make_temp_root(char *out, size_t cap, const char *tag) {
    static unsigned counter = 0u;
    ++counter;
    (void)snprintf(
        out,
        cap,
        "/tmp/mblaze_ws_test_%ld_%u_%s",
        (long)getpid(),
        counter,
        tag
    );
    (void)make_dir_p(out);
}

static void rm_file_quiet(const char *dir, const char *rel) {
    char p[1024];
    (void)snprintf(p, sizeof(p), "%s/%s", dir, rel);
    (void)unlink(p);
}

static void rm_dir_quiet(const char *dir, const char *rel) {
    char p[1024];
    if (rel && rel[0] != '\0') {
        (void)snprintf(p, sizeof(p), "%s/%s", dir, rel);
        (void)rmdir(p);
    } else {
        (void)rmdir(dir);
    }
}

/* =========================================================================
 * Test 1: Full #[cfg(...)] Boolean Evaluator
 * ========================================================================= */

static void test_cfg_eval(void) {
    static const char *const feats[] = { "std", "simd-neon" };
    static const char *const extras[] = { "custom_flag" };
    MbTargetCfg cfg;
    MbWsError err;
    bool res = false;

    memset(&cfg, 0, sizeof(cfg));
    cfg.target_os = "macos";
    cfg.target_arch = "aarch64";
    cfg.target_vendor = "apple";
    cfg.target_family = "unix";
    cfg.target_pointer_width = "64";
    cfg.target_endian = "little";
    cfg.target_env = "";
    cfg.features = feats;
    cfg.feature_count = sizeof(feats) / sizeof(feats[0]);
    cfg.cfg_test = false;
    cfg.debug_assertions = true;
    cfg.blaze_check = false;
    cfg.blaze = true;
    cfg.extra_flags = extras;
    cfg.extra_flag_count = sizeof(extras) / sizeof(extras[0]);

    CHECK_OK(mb_cfg_eval("target_os = \"macos\"", &cfg, &res, &err), err, "target_os macos");
    CHECK(res == true, "target_os macos should be true");

    CHECK_OK(mb_cfg_eval("target_os = \"linux\"", &cfg, &res, &err), err, "target_os linux");
    CHECK(res == false, "target_os linux should be false");

    CHECK_OK(mb_cfg_eval("target_arch = \"aarch64\"", &cfg, &res, &err), err, "target_arch");
    CHECK(res == true, "target_arch aarch64 should be true");
    CHECK_OK(mb_cfg_eval("all(target_arch = \"aarch64\", target_vendor = \"apple\")", &cfg, &res, &err), err, "Apple silicon");
    CHECK(res == true, "Apple silicon should select wide cache lines");
    CHECK_OK(mb_cfg_eval("target_vendor = \"pc\"", &cfg, &res, &err), err, "different vendor");
    CHECK(res == false, "PC vendor must not match Apple silicon");

    CHECK_OK(mb_cfg_eval("target_family = \"unix\"", &cfg, &res, &err), err, "target_family");
    CHECK(res == true, "target_family unix should be true");

    CHECK_OK(mb_cfg_eval("target_pointer_width = \"64\"", &cfg, &res, &err), err, "pointer_width");
    CHECK(res == true, "pointer width 64 should be true");

    CHECK_OK(mb_cfg_eval("target_endian = \"little\"", &cfg, &res, &err), err, "target_endian");
    CHECK(res == true, "target_endian little should be true");

    CHECK_OK(mb_cfg_eval("unix", &cfg, &res, &err), err, "bare unix");
    CHECK(res == true, "bare unix should be true");

    CHECK_OK(mb_cfg_eval("windows", &cfg, &res, &err), err, "bare windows");
    CHECK(res == false, "bare windows should be false");

    CHECK_OK(mb_cfg_eval("feature = \"simd-neon\"", &cfg, &res, &err), err, "feature present");
    CHECK(res == true, "feature simd-neon should be true");

    CHECK_OK(mb_cfg_eval("feature = \"avx512\"", &cfg, &res, &err), err, "feature absent");
    CHECK(res == false, "feature avx512 should be false");

    CHECK_OK(mb_cfg_eval("test", &cfg, &res, &err), err, "test false");
    CHECK(res == false, "test should be false");

    CHECK_OK(mb_cfg_eval("debug_assertions", &cfg, &res, &err), err, "debug_assertions");
    CHECK(res == true, "debug_assertions should be true");

    CHECK_OK(mb_cfg_eval("blaze_check", &cfg, &res, &err), err, "blaze_check false");
    CHECK(res == false, "blaze_check should be false");

    CHECK_OK(mb_cfg_eval("custom_flag", &cfg, &res, &err), err, "extra flag");
    CHECK(res == true, "custom_flag should be true");

    /* Complex nested combinators + cfg(...) + #[cfg(...)] wrappers */
    CHECK_OK(
        mb_cfg_eval(
            "cfg(all(any(target_os = \"linux\", target_os = \"macos\", windows), not(test), not(blaze_check), target_pointer_width = \"64\"))",
            &cfg,
            &res,
            &err
        ),
        err,
        "complex nested cfg(...)"
    );
    CHECK(res == true, "complex nested cfg(...) should evaluate true");

    CHECK_OK(
        mb_cfg_eval("#[cfg(all(unix, debug_assertions, feature = \"std\",))]", &cfg, &res, &err),
        err,
        "#[cfg(...)] with trailing comma"
    );
    CHECK(res == true, "#[cfg(...)] trailing comma should be true");

    CHECK_OK(mb_cfg_eval("all()", &cfg, &res, &err), err, "empty all()");
    CHECK(res == true, "empty all() is true in Rust");

    CHECK_OK(mb_cfg_eval("any()", &cfg, &res, &err), err, "empty any()");
    CHECK(res == false, "empty any() is false in Rust");

    /* Flip blaze_check = true and cfg_test = true */
    cfg.blaze_check = true;
    cfg.cfg_test = true;
    CHECK_OK(mb_cfg_eval("all(blaze_check, test)", &cfg, &res, &err), err, "blaze_check && test");
    CHECK(res == true, "blaze_check && test should be true");

    /* Malformed syntax must fail with MB_WS_ERR_CFG_SYNTAX */
    CHECK(!mb_cfg_eval("all(unix", &cfg, &res, &err), "unclosed all( must fail");
    CHECK(err.code == MB_WS_ERR_CFG_SYNTAX, "unclosed all( error code");

    CHECK(!mb_cfg_eval("not()", &cfg, &res, &err), "empty not() must fail");
    CHECK(err.code == MB_WS_ERR_CFG_SYNTAX, "empty not() error code");

    CHECK(!mb_cfg_eval("not(unix, windows)", &cfg, &res, &err), "2-arg not() must fail");
    CHECK(err.code == MB_WS_ERR_CFG_SYNTAX, "2-arg not() error code");

    CHECK(!mb_cfg_eval("target_os = 123", &cfg, &res, &err), "non-string rhs must fail");
    CHECK(err.code == MB_WS_ERR_CFG_SYNTAX, "non-string rhs error code");

    CHECK(!mb_cfg_eval("unix extra_garbage", &cfg, &res, &err), "trailing tokens must fail");
    CHECK(err.code == MB_WS_ERR_CFG_SYNTAX, "trailing tokens error code");

    ++g_pass_count;
}

/* =========================================================================
 * Test 2: .rs + .bl Module Tree Discovery & Ambiguity Detection
 * ========================================================================= */

static void test_mod_tree_discovery(void) {
    char root[512];
    char p[1024];
    char resolved[1024];
    char lib_file[1024];
    char sub_file[1024];
    MbWsError err;

    make_temp_root(root, sizeof(root), "modtree");
    (void)snprintf(p, sizeof(p), "%s/src/dir_bl", root);
    CHECK(make_dir_p(p), "mkdir src/dir_bl");
    (void)snprintf(p, sizeof(p), "%s/src/dir_rs", root);
    CHECK(make_dir_p(p), "mkdir src/dir_rs");
    (void)snprintf(p, sizeof(p), "%s/src/dir_ambig", root);
    CHECK(make_dir_p(p), "mkdir src/dir_ambig");
    (void)snprintf(p, sizeof(p), "%s/src/both_kind", root);
    CHECK(make_dir_p(p), "mkdir src/both_kind");
    (void)snprintf(p, sizeof(p), "%s/src/sub_parent", root);
    CHECK(make_dir_p(p), "mkdir src/sub_parent");
    (void)snprintf(p, sizeof(p), "%s/src/alt", root);
    CHECK(make_dir_p(p), "mkdir src/alt");

    (void)snprintf(lib_file, sizeof(lib_file), "%s/src/lib.bl", root);
    CHECK(write_text_file(lib_file, "mod only_bl;\n"), "write lib.bl");
    (void)snprintf(p, sizeof(p), "%s/src/only_bl.bl", root);
    CHECK(write_text_file(p, "pub fn a() {}\n"), "write only_bl.bl");
    (void)snprintf(p, sizeof(p), "%s/src/only_rs.rs", root);
    CHECK(write_text_file(p, "pub fn b() {}\n"), "write only_rs.rs");
    (void)snprintf(p, sizeof(p), "%s/src/dir_bl/mod.bl", root);
    CHECK(write_text_file(p, "pub fn c() {}\n"), "write dir_bl/mod.bl");
    (void)snprintf(p, sizeof(p), "%s/src/dir_rs/mod.rs", root);
    CHECK(write_text_file(p, "pub fn d() {}\n"), "write dir_rs/mod.rs");
    (void)snprintf(p, sizeof(p), "%s/src/flat_ambig.bl", root);
    CHECK(write_text_file(p, ""), "write flat_ambig.bl");
    (void)snprintf(p, sizeof(p), "%s/src/flat_ambig.rs", root);
    CHECK(write_text_file(p, ""), "write flat_ambig.rs");
    (void)snprintf(p, sizeof(p), "%s/src/dir_ambig/mod.bl", root);
    CHECK(write_text_file(p, ""), "write dir_ambig/mod.bl");
    (void)snprintf(p, sizeof(p), "%s/src/dir_ambig/mod.rs", root);
    CHECK(write_text_file(p, ""), "write dir_ambig/mod.rs");
    (void)snprintf(p, sizeof(p), "%s/src/both_kind.rs", root);
    CHECK(write_text_file(p, ""), "write both_kind.rs");
    (void)snprintf(p, sizeof(p), "%s/src/both_kind/mod.bl", root);
    CHECK(write_text_file(p, ""), "write both_kind/mod.bl");
    (void)snprintf(sub_file, sizeof(sub_file), "%s/src/sub_parent.rs", root);
    CHECK(write_text_file(sub_file, "mod leaf;\n"), "write sub_parent.rs");
    (void)snprintf(p, sizeof(p), "%s/src/sub_parent/leaf.bl", root);
    CHECK(write_text_file(p, "pub fn leaf() {}\n"), "write sub_parent/leaf.bl");
    (void)snprintf(p, sizeof(p), "%s/src/alt/custom.bl", root);
    CHECK(write_text_file(p, "pub fn custom() {}\n"), "write alt/custom.bl");

    /* Crate root discovery: src/lib.bl only -> succeeds */
    CHECK_OK(
        mb_ws_discover_crate_root(root, MB_ROOT_LIB, resolved, sizeof(resolved), &err),
        err,
        "discover src/lib.bl"
    );
    CHECK(strstr(resolved, "/src/lib.bl") != NULL, "resolved should end with /src/lib.bl");

    /* Resolve all 4 unambiguous module forms */
    CHECK_OK(mb_ws_resolve_mod_path(lib_file, "only_bl", NULL, resolved, sizeof(resolved), &err), err, "only_bl");
    CHECK(strstr(resolved, "/src/only_bl.bl") != NULL, "only_bl -> .bl");

    CHECK_OK(mb_ws_resolve_mod_path(lib_file, "only_rs", NULL, resolved, sizeof(resolved), &err), err, "only_rs");
    CHECK(strstr(resolved, "/src/only_rs.rs") != NULL, "only_rs -> .rs");

    CHECK_OK(mb_ws_resolve_mod_path(lib_file, "dir_bl", NULL, resolved, sizeof(resolved), &err), err, "dir_bl");
    CHECK(strstr(resolved, "/src/dir_bl/mod.bl") != NULL, "dir_bl -> mod.bl");

    CHECK_OK(mb_ws_resolve_mod_path(lib_file, "dir_rs", NULL, resolved, sizeof(resolved), &err), err, "dir_rs");
    CHECK(strstr(resolved, "/src/dir_rs/mod.rs") != NULL, "dir_rs -> mod.rs");

    /* Non-root submodule file sub_parent.rs -> sub_parent/leaf.bl */
    CHECK_OK(mb_ws_resolve_mod_path(sub_file, "leaf", NULL, resolved, sizeof(resolved), &err), err, "sub_parent/leaf");
    CHECK(strstr(resolved, "/src/sub_parent/leaf.bl") != NULL, "leaf resolved under sub_parent/");

    /* Explicit #[path = "alt/custom.bl"] */
    CHECK_OK(
        mb_ws_resolve_mod_path(lib_file, "whatever", "alt/custom.bl", resolved, sizeof(resolved), &err),
        err,
        "#[path] override"
    );
    CHECK(strstr(resolved, "/src/alt/custom.bl") != NULL, "#[path] resolved to alt/custom.bl");

    /* Ambiguity checks */
    CHECK(!mb_ws_resolve_mod_path(lib_file, "flat_ambig", NULL, resolved, sizeof(resolved), &err), "flat .bl+.rs ambig");
    CHECK(err.code == MB_WS_ERR_AMBIGUOUS_EXT, "flat_ambig error code MB_WS_ERR_AMBIGUOUS_EXT");

    CHECK(!mb_ws_resolve_mod_path(lib_file, "dir_ambig", NULL, resolved, sizeof(resolved), &err), "dir mod.bl+mod.rs ambig");
    CHECK(err.code == MB_WS_ERR_AMBIGUOUS_EXT, "dir_ambig error code MB_WS_ERR_AMBIGUOUS_EXT");

    CHECK(!mb_ws_resolve_mod_path(lib_file, "both_kind", NULL, resolved, sizeof(resolved), &err), "flat+dir ambig");
    CHECK(err.code == MB_WS_ERR_AMBIGUOUS_MOD, "both_kind error code MB_WS_ERR_AMBIGUOUS_MOD");

    /* Ambiguous crate root: create BOTH src/lib.bl and src/lib.rs */
    (void)snprintf(p, sizeof(p), "%s/src/lib.rs", root);
    CHECK(write_text_file(p, ""), "write conflicting src/lib.rs");
    CHECK(!mb_ws_discover_crate_root(root, MB_ROOT_LIB, resolved, sizeof(resolved), &err), "lib.bl+lib.rs ambig");
    CHECK(err.code == MB_WS_ERR_AMBIGUOUS_EXT, "crate root lib ambiguity code");

    /* Ambiguous bin root: create BOTH src/main.bl and src/main.rs */
    (void)snprintf(p, sizeof(p), "%s/src/main.bl", root);
    CHECK(write_text_file(p, "fn main() {}\n"), "write main.bl");
    (void)snprintf(p, sizeof(p), "%s/src/main.rs", root);
    CHECK(write_text_file(p, "fn main() {}\n"), "write main.rs");
    CHECK(!mb_ws_discover_crate_root(root, MB_ROOT_BIN, resolved, sizeof(resolved), &err), "main.bl+main.rs ambig");
    CHECK(err.code == MB_WS_ERR_AMBIGUOUS_EXT, "crate root main ambiguity code");

    /* Cleanup temp files */
    rm_file_quiet(root, "src/lib.bl");
    rm_file_quiet(root, "src/lib.rs");
    rm_file_quiet(root, "src/main.bl");
    rm_file_quiet(root, "src/main.rs");
    rm_file_quiet(root, "src/only_bl.bl");
    rm_file_quiet(root, "src/only_rs.rs");
    rm_file_quiet(root, "src/dir_bl/mod.bl");
    rm_file_quiet(root, "src/dir_rs/mod.rs");
    rm_file_quiet(root, "src/flat_ambig.bl");
    rm_file_quiet(root, "src/flat_ambig.rs");
    rm_file_quiet(root, "src/dir_ambig/mod.bl");
    rm_file_quiet(root, "src/dir_ambig/mod.rs");
    rm_file_quiet(root, "src/both_kind.rs");
    rm_file_quiet(root, "src/both_kind/mod.bl");
    rm_file_quiet(root, "src/sub_parent.rs");
    rm_file_quiet(root, "src/sub_parent/leaf.bl");
    rm_file_quiet(root, "src/alt/custom.bl");
    rm_dir_quiet(root, "src/dir_bl");
    rm_dir_quiet(root, "src/dir_rs");
    rm_dir_quiet(root, "src/dir_ambig");
    rm_dir_quiet(root, "src/both_kind");
    rm_dir_quiet(root, "src/sub_parent");
    rm_dir_quiet(root, "src/alt");
    rm_dir_quiet(root, "src");
    rm_dir_quiet(root, "");

    ++g_pass_count;
}

/* =========================================================================
 * Test 3: .mbi Cross-Crate Interface Serialization, Determinism & O(1) Lookup
 * ========================================================================= */

static void test_mbi_roundtrip(void) {
    MbCrateIface a;
    MbCrateIface b;
    MbCrateIface loaded;
    MbExportSym syms[9];
    char *buf_a = NULL;
    char *buf_b = NULL;
    size_t len_a = 0u;
    size_t len_b = 0u;
    MbWsError err;
    size_t i;
    char tmp_dir[512];
    char mbi_path[1024];

    memset(syms, 0, sizeof(syms));
    syms[0].kind = MB_SYM_STRUCT;
    syms[0].module_path = "";
    syms[0].name = "Arena";
    syms[0].c_symbol = "mb_blaze_mem_Arena";
    syms[0].signature = "pub struct Arena<'a>";
    syms[0].generics = "<'a>";
    syms[0].detail = "{ ptr: *mut u8, cap: usize }";

    syms[1].kind = MB_SYM_ENUM;
    syms[1].module_path = "error";
    syms[1].name = "AllocError";
    syms[1].c_symbol = "mb_blaze_mem_AllocError";
    syms[1].signature = "pub enum AllocError";
    syms[1].detail = "Oom | Overflow { need: usize }";

    syms[2].kind = MB_SYM_FN;
    syms[2].module_path = "align";
    syms[2].name = "align_up";
    syms[2].c_symbol = "mb_blaze_mem_align_up";
    syms[2].signature = "pub const fn align_up(addr: usize, align: usize) -> usize";
    syms[2].is_const = true;

    syms[3].kind = MB_SYM_CONST;
    syms[3].module_path = "align";
    syms[3].name = "PAGE_SIZE";
    syms[3].signature = "pub const PAGE_SIZE: usize = 4096";
    syms[3].is_const = true;

    syms[4].kind = MB_SYM_STATIC;
    syms[4].module_path = "global";
    syms[4].name = "SENTINEL";
    syms[4].signature = "pub static SENTINEL: u64 = 0";

    syms[5].kind = MB_SYM_TRAIT;
    syms[5].module_path = "";
    syms[5].name = "Alloc";
    syms[5].signature = "pub unsafe trait Alloc";
    syms[5].is_unsafe = true;
    syms[5].detail = "fn allocate(&self, layout: Layout) -> Result<NonNull<u8>, AllocError>";

    syms[6].kind = MB_SYM_TYPE_ALIAS;
    syms[6].module_path = "align";
    syms[6].name = "Word";
    syms[6].signature = "pub type Word = usize";

    syms[7].kind = MB_SYM_REEXPORT;
    syms[7].module_path = "";
    syms[7].name = "align_up";
    syms[7].reexport_target = "align::align_up";
    syms[7].signature = "pub use align::align_up";

    syms[8].kind = MB_SYM_MACRO;
    syms[8].module_path = "";
    syms[8].name = "record";
    syms[8].signature = "macro_rules! record { ($name:ident) => { \"quoted\\nline\" } }";

    /* Insert in forward order in `a`, reverse order in `b`: output MUST be byte-identical! */
    mb_mbi_init(&a, "blaze-mem", "2024", UINT64_C(0x0123456789abcdef));
    mb_mbi_init(&b, "blaze-mem", "2024", UINT64_C(0x0123456789abcdef));
    for (i = 0u; i < 9u; ++i) {
        CHECK_OK(mb_mbi_add_symbol(&a, &syms[i], &err), err, "add sym to a");
        CHECK_OK(mb_mbi_add_symbol(&b, &syms[8u - i], &err), err, "add sym to b");
    }

    CHECK_OK(mb_mbi_serialize(&a, &buf_a, &len_a, &err), err, "serialize a");
    CHECK_OK(mb_mbi_serialize(&b, &buf_b, &len_b, &err), err, "serialize b");
    CHECK(len_a == len_b && memcmp(buf_a, buf_b, len_a) == 0, ".mbi output must be 100% deterministic");

    /* File write + read round-trip */
    make_temp_root(tmp_dir, sizeof(tmp_dir), "mbi");
    (void)snprintf(mbi_path, sizeof(mbi_path), "%s/blaze_mem.mbi", tmp_dir);
    CHECK_OK(mb_mbi_write_file(&a, mbi_path, &err), err, "write .mbi file");
    CHECK_OK(mb_mbi_read_file(mbi_path, &loaded, &err), err, "read .mbi file");

    CHECK(strcmp(loaded.crate_name, "blaze-mem") == 0, "crate_name preserved");
    CHECK(strcmp(loaded.edition, "2024") == 0, "edition preserved");
    CHECK(loaded.source_digest == UINT64_C(0x0123456789abcdef), "source_digest preserved");
    CHECK(loaded.symbol_count == 9u, "all 9 symbols round-tripped");

    /* O(1) lookups */
    {
        const MbExportSym *s1 = mb_mbi_lookup(&loaded, "align", "align_up");
        const MbExportSym *s2 = mb_mbi_lookup(&loaded, "", "Alloc");
        const MbExportSym *s3 = mb_mbi_lookup(&loaded, "", "record");
        const MbExportSym *s4 = mb_mbi_lookup(&loaded, "", "align_up");
        const MbExportSym *missing = mb_mbi_lookup(&loaded, "align", "does_not_exist");

        CHECK(s1 != NULL && s1->kind == MB_SYM_FN && s1->is_const, "lookup align::align_up");
        CHECK(s2 != NULL && s2->kind == MB_SYM_TRAIT && s2->is_unsafe, "lookup Alloc trait");
        CHECK(s3 != NULL && s3->kind == MB_SYM_MACRO && strstr(s3->signature, "\"quoted\\nline\"") != NULL, "lookup macro with quotes/escapes");
        CHECK(s4 != NULL && s4->kind == MB_SYM_REEXPORT && strcmp(s4->reexport_target, "align::align_up") == 0, "lookup reexport");
        CHECK(missing == NULL, "missing symbol returns NULL");
    }

    /* Tamper 1 byte -> checksum MUST reject */
    {
        MbCrateIface bad;
        buf_a[10] ^= 0x01;
        CHECK(!mb_mbi_deserialize(buf_a, len_a, &bad, &err), "corrupted .mbi must fail");
        CHECK(err.code == MB_WS_ERR_MBI_FORMAT, "corrupted .mbi error code");
    }

    free(buf_a);
    free(buf_b);
    mb_mbi_free(&a);
    mb_mbi_free(&b);
    mb_mbi_free(&loaded);
    rm_file_quiet(tmp_dir, "blaze_mem.mbi");
    rm_dir_quiet(tmp_dir, "");

    ++g_pass_count;
}

/* =========================================================================
 * Test 4: Synthetic Multi-Crate Graph, Features, Target Cfg & Cycle Detection
 * ========================================================================= */

static bool graph_contains_crate(const MbWorkspaceGraph *g, const char *name) {
    size_t i;
    for (i = 0u; i < g->node_count; ++i) {
        if (strcmp(g->nodes[i].manifest.name, name) == 0) {
            return true;
        }
    }
    return false;
}

static size_t graph_topo_pos(const MbWorkspaceGraph *g, const char *name) {
    size_t i;
    for (i = 0u; i < g->topo_count; ++i) {
        if (strcmp(g->nodes[g->topo_order[i]].manifest.name, name) == 0) {
            return i;
        }
    }
    return SIZE_MAX;
}

static bool verify_topo_invariant(const MbWorkspaceGraph *g) {
    size_t i;
    size_t j;
    size_t *pos_of;
    if (g->topo_count != g->node_count) {
        return false;
    }
    pos_of = (size_t *)malloc(g->node_count * sizeof(size_t));
    if (!pos_of) {
        return false;
    }
    for (i = 0u; i < g->topo_count; ++i) {
        pos_of[g->topo_order[i]] = i;
    }
    for (i = 0u; i < g->node_count; ++i) {
        for (j = 0u; j < g->nodes[i].dep_count; ++j) {
            size_t dep = g->nodes[i].dep_indices[j];
            if (pos_of[dep] >= pos_of[i]) {
                free(pos_of);
                return false;
            }
        }
    }
    free(pos_of);
    return true;
}

static void test_synthetic_workspace_and_cycles(void) {
    char root[512];
    char p[1024];
    MbTargetCfg cfg = mb_target_cfg_host();
    MbResolveOpts opts;
    MbWorkspaceGraph g;
    MbWsError err;

    make_temp_root(root, sizeof(root), "synth");
    (void)snprintf(p, sizeof(p), "%s/app/src", root); CHECK(make_dir_p(p), "mkdir app/src");
    (void)snprintf(p, sizeof(p), "%s/lib_z/src", root); CHECK(make_dir_p(p), "mkdir lib_z/src");
    (void)snprintf(p, sizeof(p), "%s/lib_a/src", root); CHECK(make_dir_p(p), "mkdir lib_a/src");
    (void)snprintf(p, sizeof(p), "%s/opt_dep/src", root); CHECK(make_dir_p(p), "mkdir opt_dep/src");
    (void)snprintf(p, sizeof(p), "%s/unix_dep/src", root); CHECK(make_dir_p(p), "mkdir unix_dep/src");
    (void)snprintf(p, sizeof(p), "%s/win_dep/src", root); CHECK(make_dir_p(p), "mkdir win_dep/src");
    (void)snprintf(p, sizeof(p), "%s/dev_only/src", root); CHECK(make_dir_p(p), "mkdir dev_only/src");
    (void)snprintf(p, sizeof(p), "%s/build_only/src", root); CHECK(make_dir_p(p), "mkdir build_only/src");

    (void)snprintf(p, sizeof(p), "%s/app/src/main.bl", root); CHECK(write_text_file(p, "fn main() {}\n"), "w");
    (void)snprintf(p, sizeof(p), "%s/lib_z/src/lib.rs", root); CHECK(write_text_file(p, ""), "w");
    (void)snprintf(p, sizeof(p), "%s/lib_a/src/lib.bl", root); CHECK(write_text_file(p, ""), "w");
    (void)snprintf(p, sizeof(p), "%s/opt_dep/src/lib.rs", root); CHECK(write_text_file(p, ""), "w");
    (void)snprintf(p, sizeof(p), "%s/unix_dep/src/lib.rs", root); CHECK(write_text_file(p, ""), "w");
    (void)snprintf(p, sizeof(p), "%s/win_dep/src/lib.rs", root); CHECK(write_text_file(p, ""), "w");
    (void)snprintf(p, sizeof(p), "%s/dev_only/src/lib.rs", root); CHECK(write_text_file(p, ""), "w");
    (void)snprintf(p, sizeof(p), "%s/build_only/src/lib.rs", root); CHECK(write_text_file(p, ""), "w");

    (void)snprintf(p, sizeof(p), "%s/Cargo.toml", root);
    CHECK(write_text_file(p, "[workspace]\n[workspace.package]\nedition = \"blaze-2027\"\n"),
          "write workspace edition");
    (void)snprintf(p, sizeof(p), "%s/app/Cargo.toml", root);
    CHECK(write_text_file(
        p,
        "[package]\nname = \"app\"\nedition.workspace = true\n"
        "[features]\ndefault = []\nextra = [\"dep:opt_dep\"]\n"
        "[dependencies]\n"
        "lib_z = { path = \"../lib_z\" }\n"
        "aliased = { package = \"lib_a\", path = \"../lib_a\", default-features = false }\n"
        "opt_dep = { path = \"../opt_dep\", optional = true }\n"
        "[target.'cfg(unix)'.dependencies]\n"
        "unix_dep = { path = \"../unix_dep\" }\n"
        "[target.'cfg(windows)'.dependencies]\n"
        "win_dep = { path = \"../win_dep\" }\n"
        "[dev-dependencies]\n"
        "dev_only = { path = \"../dev_only\" }\n"
        "[build-dependencies]\n"
        "build_only = { path = \"../build_only\" }\n"
    ), "write app/Cargo.toml");

    (void)snprintf(p, sizeof(p), "%s/lib_z/Cargo.toml", root);
    CHECK(write_text_file(p, "[package]\nname = \"lib_z\"\nedition = \"blaze-2027\"\n"), "write lib_z");
    (void)snprintf(p, sizeof(p), "%s/lib_a/Cargo.toml", root);
    CHECK(write_text_file(p, "[package]\nname = \"lib_a\"\nedition = \"blaze-2026.11\"\n"), "write lib_a");
    (void)snprintf(p, sizeof(p), "%s/opt_dep/Cargo.toml", root);
    CHECK(write_text_file(p, "[package]\nname = \"opt_dep\"\nedition = \"2024\"\n"), "write opt_dep");
    (void)snprintf(p, sizeof(p), "%s/unix_dep/Cargo.toml", root);
    CHECK(write_text_file(p, "[package]\nname = \"unix_dep\"\nedition = \"2024\"\n"), "write unix_dep");
    (void)snprintf(p, sizeof(p), "%s/win_dep/Cargo.toml", root);
    CHECK(write_text_file(p, "[package]\nname = \"win_dep\"\nedition = \"2024\"\n"), "write win_dep");
    (void)snprintf(p, sizeof(p), "%s/dev_only/Cargo.toml", root);
    CHECK(write_text_file(p, "[package]\nname = \"dev_only\"\nedition = \"2024\"\n"), "write dev_only");
    (void)snprintf(p, sizeof(p), "%s/build_only/Cargo.toml", root);
    CHECK(write_text_file(p, "[package]\nname = \"build_only\"\nedition = \"2024\"\n"), "write build_only");

    /* Resolve on Unix without `extra`: lib_a < lib_z < unix_dep < app; NO opt_dep, win_dep, dev_only, build_only */
    cfg.target_os = "macos";
    cfg.target_vendor = "apple";
    cfg.target_family = "unix";
    memset(&opts, 0, sizeof(opts));
    opts.target_cfg = &cfg;
    (void)snprintf(p, sizeof(p), "%s/app", root);
    CHECK_OK(mb_ws_resolve_graph(p, &opts, &g, &err), err, "resolve synth unix");
    CHECK(g.node_count == 4u, "expected 4 crates on unix without extra");
    CHECK(verify_topo_invariant(&g), "topo invariant must hold");
    /* Lexicographic tie-break: lib_a before lib_z before unix_dep before app */
    CHECK(graph_topo_pos(&g, "lib_a") == 0u, "lex tie-break: lib_a first");
    CHECK(graph_topo_pos(&g, "lib_z") == 1u, "lex tie-break: lib_z second");
    CHECK(graph_topo_pos(&g, "unix_dep") == 2u, "lex tie-break: unix_dep third");
    CHECK(graph_topo_pos(&g, "app") == 3u, "app last");
    CHECK(strcmp(g.nodes[g.topo_order[0]].manifest.edition, "blaze-2026.11") == 0,
          "lib_a preserves its explicit dotted edition");
    CHECK(strcmp(g.nodes[g.topo_order[1]].manifest.edition, "blaze-2027") == 0,
          "lib_z preserves its explicit edition");
    CHECK(g.nodes[g.topo_order[3]].manifest.edition_workspace &&
          strcmp(g.nodes[g.topo_order[3]].manifest.edition, "blaze-2027") == 0,
          "app inherits the workspace edition");
    CHECK(!graph_contains_crate(&g, "opt_dep"), "optional dep not active");
    CHECK(!graph_contains_crate(&g, "win_dep"), "win_dep excluded on unix");
    CHECK(!graph_contains_crate(&g, "dev_only"), "dev-deps ignored");
    CHECK(!graph_contains_crate(&g, "build_only"), "build-deps ignored");
    mb_ws_graph_free(&g);

    /* Resolve on Windows WITH `extra` feature -> pulls win_dep + opt_dep, excludes unix_dep */
    {
        static const char *const root_feats[] = { "extra" };
        cfg.target_os = "windows";
        cfg.target_vendor = "pc";
        cfg.target_family = "windows";
        opts.root_features = root_feats;
        opts.root_feature_count = 1u;
        CHECK_OK(mb_ws_resolve_graph(p, &opts, &g, &err), err, "resolve synth windows + extra");
        CHECK(g.node_count == 5u, "expected 5 crates on windows with extra");
        CHECK(graph_contains_crate(&g, "opt_dep"), "opt_dep activated by feature");
        CHECK(graph_contains_crate(&g, "win_dep"), "win_dep active on windows");
        CHECK(!graph_contains_crate(&g, "unix_dep"), "unix_dep excluded on windows");
        CHECK(verify_topo_invariant(&g), "topo invariant holds");
        mb_ws_graph_free(&g);
    }

    /* Cycle detection: lib_a -> lib_z -> lib_a */
    (void)snprintf(p, sizeof(p), "%s/lib_a/Cargo.toml", root);
    CHECK(write_text_file(
        p,
        "[package]\nname = \"lib_a\"\nedition = \"2024\"\n"
        "[dependencies]\nlib_z = { path = \"../lib_z\" }\n"
    ), "write cyclic lib_a");
    (void)snprintf(p, sizeof(p), "%s/lib_z/Cargo.toml", root);
    CHECK(write_text_file(
        p,
        "[package]\nname = \"lib_z\"\nedition = \"2024\"\n"
        "[dependencies]\nlib_a = { path = \"../lib_a\" }\n"
    ), "write cyclic lib_z");

    opts.root_features = NULL;
    opts.root_feature_count = 0u;
    (void)snprintf(p, sizeof(p), "%s/app", root);
    CHECK(!mb_ws_resolve_graph(p, &opts, &g, &err), "cyclic graph must fail");
    CHECK(err.code == MB_WS_ERR_CYCLE, "cycle error code must be MB_WS_ERR_CYCLE");
    CHECK(strstr(err.message, "lib_a") != NULL && strstr(err.message, "lib_z") != NULL, "cycle msg names crates");

    /* Cleanup */
    rm_file_quiet(root, "Cargo.toml");
    rm_file_quiet(root, "app/Cargo.toml"); rm_file_quiet(root, "app/src/main.bl");
    rm_file_quiet(root, "lib_z/Cargo.toml"); rm_file_quiet(root, "lib_z/src/lib.rs");
    rm_file_quiet(root, "lib_a/Cargo.toml"); rm_file_quiet(root, "lib_a/src/lib.bl");
    rm_file_quiet(root, "opt_dep/Cargo.toml"); rm_file_quiet(root, "opt_dep/src/lib.rs");
    rm_file_quiet(root, "unix_dep/Cargo.toml"); rm_file_quiet(root, "unix_dep/src/lib.rs");
    rm_file_quiet(root, "win_dep/Cargo.toml"); rm_file_quiet(root, "win_dep/src/lib.rs");
    rm_file_quiet(root, "dev_only/Cargo.toml"); rm_file_quiet(root, "dev_only/src/lib.rs");
    rm_file_quiet(root, "build_only/Cargo.toml"); rm_file_quiet(root, "build_only/src/lib.rs");
    rm_dir_quiet(root, "app/src"); rm_dir_quiet(root, "app");
    rm_dir_quiet(root, "lib_z/src"); rm_dir_quiet(root, "lib_z");
    rm_dir_quiet(root, "lib_a/src"); rm_dir_quiet(root, "lib_a");
    rm_dir_quiet(root, "opt_dep/src"); rm_dir_quiet(root, "opt_dep");
    rm_dir_quiet(root, "unix_dep/src"); rm_dir_quiet(root, "unix_dep");
    rm_dir_quiet(root, "win_dep/src"); rm_dir_quiet(root, "win_dep");
    rm_dir_quiet(root, "dev_only/src"); rm_dir_quiet(root, "dev_only");
    rm_dir_quiet(root, "build_only/src"); rm_dir_quiet(root, "build_only");
    rm_dir_quiet(root, "");

    ++g_pass_count;
}

/* =========================================================================
 * Test 5: Live Real-Repo Resolution against crates/blaze-{typeck,emit,scope,core}
 * ========================================================================= */

static bool find_repo_root(char *out, size_t cap) {
    struct stat st;
    if (stat("crates/blaze-typeck/Cargo.toml", &st) == 0) {
        (void)snprintf(out, cap, ".");
        return true;
    }
    {
        /* Fallback relative to __FILE__ (tools/mblaze/tests/test_workspace.c -> ../../..) */
        const char *f = __FILE__;
        const char *marker = strstr(f, "/tools/mblaze/");
        if (marker != NULL) {
            size_t n = (size_t)(marker - f);
            if (n < cap) {
                memcpy(out, f, n);
                out[n] = '\0';
                return true;
            }
        }
    }
    return false;
}

static void test_live_real_repo_crates(bool stage1_only) {
    static const char *const emit_features[] = { "sfi" };
    static const char *const scope_features[] = { "parallel" };
    char repo[1024];
    char path[1536];
    MbTargetCfg cfg = mb_target_cfg_host();
    MbResolveOpts opts;
    MbWorkspaceGraph g1;
    MbWorkspaceGraph g2;
    MbWsError err;
    size_t i;

    CHECK(find_repo_root(repo, sizeof(repo)), "locate blaze repo root");

    cfg.blaze_check = false;
    cfg.cfg_test = false;
    memset(&opts, 0, sizeof(opts));
    opts.target_cfg = &cfg;
    opts.allow_external_deps = false; /* real compiler core crates have 0 crates.io deps! */

    /* 1. crates/blaze-typeck */
    (void)snprintf(path, sizeof(path), "%s/crates/blaze-typeck", repo);
    CHECK_OK(mb_ws_resolve_graph(path, &opts, &g1, &err), err, "resolve real crates/blaze-typeck");
    CHECK(g1.has_workspace, "workspace root discovered");
    CHECK(g1.node_count == 31u, "blaze-typeck closure has 31 crates");
    CHECK(graph_contains_crate(&g1, "blaze-portable-pgo"), "typeck includes portable PGO");
    CHECK(verify_topo_invariant(&g1), "blaze-typeck topo order valid");
    CHECK(g1.external_dep_count == 0u, "blaze-typeck has zero external crates.io deps");
    CHECK(graph_contains_crate(&g1, "blaze-typeck"), "contains blaze-typeck");
    CHECK(graph_contains_crate(&g1, "blaze-air"), "contains blaze-air");
    CHECK(!graph_contains_crate(&g1, "blaze-regex-dfa"), "typeck regex is opt-in");
    CHECK(graph_contains_crate(&g1, "blaze-flow"), "contains blaze-flow");
    CHECK(graph_contains_crate(&g1, "blaze-format"), "contains blaze-format");
    CHECK(graph_contains_crate(&g1, "blaze-lir"), "contains blaze-lir");
    CHECK(graph_contains_crate(&g1, "blaze-own"), "contains blaze-own");
    /* Typed records need neither target emission nor a runtime. */
    CHECK(!graph_contains_crate(&g1, "blaze-emit"), "blaze-typeck sheds blaze-emit");
    CHECK(!graph_contains_crate(&g1, "blaze-cfg-layout"), "typeck excludes block layout");
    CHECK(!graph_contains_crate(&g1, "blaze-ra"), "typeck excludes register allocation");
    CHECK(!graph_contains_crate(&g1, "blaze-tier"), "blaze-typeck sheds blaze-tier");
    CHECK(!graph_contains_crate(&g1, "blaze-launch-rt"), "blaze-typeck sheds blaze-launch-rt");
    CHECK(!graph_contains_crate(&g1, "blaze-c"), "blaze-typeck sheds blaze-c");
    /* Zero dev-dep leaks */
    CHECK(!graph_contains_crate(&g1, "blaze-sim"), "no blaze-sim dev-dep leak");
    CHECK(!graph_contains_crate(&g1, "blaze-std"), "no blaze-std dev-dep leak");
    CHECK(!graph_contains_crate(&g1, "blaze-check"), "no blaze-check leak when blaze_check=false");

    /* Determinism check: resolving twice produces byte-identical topo order */
    CHECK_OK(mb_ws_resolve_graph(path, &opts, &g2, &err), err, "resolve blaze-typeck second time");
    CHECK(g1.topo_count == g2.topo_count, "deterministic topo count");
    for (i = 0u; i < g1.topo_count; ++i) {
        CHECK(
            strcmp(
                g1.nodes[g1.topo_order[i]].manifest.name,
                g2.nodes[g2.topo_order[i]].manifest.name
            ) == 0,
            "deterministic topo order crate name match"
        );
    }
    printf("  [live] crates/blaze-typeck: %zu crates resolved (0 cycles, 0 dev-dep leaks, 0 ext deps)\n", g1.node_count);
    mb_ws_graph_free(&g1);
    mb_ws_graph_free(&g2);

    /* 2. The bootstrap uses the minimal emitter, unlike the workspace SFI build. */
    (void)snprintf(path, sizeof(path), "%s/crates/blaze-bootstrap", repo);
    CHECK_OK(mb_ws_resolve_graph(path, &opts, &g1, &err), err, "resolve real crates/blaze-bootstrap");
    CHECK(verify_topo_invariant(&g1), "bootstrap topo order valid");
    CHECK(g1.node_count == 63u, "bootstrap closure has 63 crates");
    CHECK(graph_contains_crate(&g1, "blaze-codesign"), "bootstrap includes code signing");
    CHECK(graph_contains_crate(&g1, "blaze-dwarf"), "bootstrap includes DWARF line programs");
    CHECK(graph_contains_crate(&g1, "blaze-icf"), "bootstrap includes identical code folding");
    CHECK(!graph_contains_crate(&g1, "blaze-ar"), "bootstrap excludes native archives");
    CHECK(!graph_contains_crate(&g1, "blaze-native-object"), "bootstrap excludes native object parsing");
    CHECK(graph_contains_crate(&g1, "blaze-cfg-layout"), "bootstrap includes block layout");
    CHECK(graph_contains_crate(&g1, "blaze-ra"), "bootstrap includes register allocation");
    CHECK(graph_contains_crate(&g1, "blaze-portable-pgo"), "bootstrap includes portable PGO");
    CHECK(graph_contains_crate(&g1, "blaze-abi"), "bootstrap includes ABI definitions");
    CHECK(graph_contains_crate(&g1, "blaze-enc-a64"), "bootstrap includes the AArch64 encoder");
    CHECK(graph_contains_crate(&g1, "blaze-enc-x64"), "bootstrap includes the x86-64 encoder");
    CHECK(graph_contains_crate(&g1, "blaze-air"), "bootstrap includes checked bodies");
    CHECK(graph_contains_crate(&g1, "blaze-lib-features"), "bootstrap includes scope feature scanning");
    CHECK(!graph_contains_crate(&g1, "blaze-regex-dfa"), "bootstrap excludes typeck regex");
    CHECK(!graph_contains_crate(&g1, "blaze-tbd"), "bootstrap excludes native TBD parsing");
    CHECK(graph_contains_crate(&g1, "blaze-emit"), "bootstrap includes blaze-emit");
    CHECK(!graph_contains_crate(&g1, "blaze-sfi-verify"), "bootstrap excludes SFI");
    CHECK(!graph_contains_crate(&g1, "blaze-launch-rt"), "bootstrap excludes launch runtime");
    CHECK(!graph_contains_crate(&g1, "blaze-sim"), "bootstrap excludes test dependencies");
    CHECK(!graph_contains_crate(&g1, "blaze-borrow"), "bootstrap excludes optional borrow checker");
    mb_ws_graph_free(&g1);
    if (stage1_only) {
        ++g_pass_count;
        return;
    }

    opts.root_features = emit_features;
    opts.root_feature_count = 1u;
    (void)snprintf(path, sizeof(path), "%s/crates/blaze-emit", repo);
    CHECK_OK(mb_ws_resolve_graph(path, &opts, &g1, &err), err, "resolve real crates/blaze-emit");
    CHECK(g1.node_count >= 6u, "blaze-emit closure has >= 6 crates");
    CHECK(verify_topo_invariant(&g1), "blaze-emit topo order valid");
    CHECK(graph_contains_crate(&g1, "blaze-emit"), "contains blaze-emit");
    CHECK(graph_contains_crate(&g1, "blaze-lir"), "contains blaze-lir");
    CHECK(graph_contains_crate(&g1, "blaze-sfi-verify"), "contains blaze-sfi-verify");
    CHECK(!graph_contains_crate(&g1, "blaze-sim"), "emit: no blaze-sim dev-dep leak");
    CHECK(!graph_contains_crate(&g1, "blaze-std"), "emit: no blaze-std dev-dep leak");
    CHECK(!graph_contains_crate(&g1, "blaze-check"), "emit: no blaze-check leak");
    CHECK(!graph_contains_crate(&g1, "blaze-launch-rt"), "emit: no blaze-launch-rt dev-dep leak");
    printf("  [live] crates/blaze-emit:   %zu crates resolved (0 cycles, 0 dev-dep leaks, 0 ext deps)\n", g1.node_count);
    mb_ws_graph_free(&g1);

    /* 3. crates/blaze-scope with its optional lock dependency. */
    opts.root_features = scope_features;
    opts.root_feature_count = 1u;
    (void)snprintf(path, sizeof(path), "%s/crates/blaze-scope", repo);
    CHECK_OK(mb_ws_resolve_graph(path, &opts, &g1, &err), err, "resolve real crates/blaze-scope");
    CHECK(g1.node_count >= 15u, "blaze-scope closure has >= 15 crates");
    CHECK(verify_topo_invariant(&g1), "blaze-scope topo order valid");
    CHECK(graph_contains_crate(&g1, "blaze-scope"), "contains blaze-scope");
    CHECK(graph_contains_crate(&g1, "blaze-lock"), "contains blaze-lock");
    CHECK(graph_contains_crate(&g1, "blaze-sys"), "contains blaze-sys via target.'cfg(...)'");
    CHECK(!graph_contains_crate(&g1, "blaze-sim"), "scope: no blaze-sim dev-dep leak");
    CHECK(!graph_contains_crate(&g1, "blaze-std"), "scope: no blaze-std dev-dep leak");
    CHECK(!graph_contains_crate(&g1, "blaze-check"), "scope: no blaze-check leak");
    printf("  [live] crates/blaze-scope:  %zu crates resolved (0 cycles, 0 dev-dep leaks, 0 ext deps)\n", g1.node_count);
    mb_ws_graph_free(&g1);

    /* 4. crates/blaze-core: verify [target.'cfg(blaze_check)'.dependencies] toggle! */
    opts.root_features = NULL;
    opts.root_feature_count = 0u;
    (void)snprintf(path, sizeof(path), "%s/crates/blaze-core", repo);
    cfg.blaze_check = false;
    CHECK_OK(mb_ws_resolve_graph(path, &opts, &g1, &err), err, "resolve blaze-core (blaze_check=false)");
    CHECK(verify_topo_invariant(&g1), "blaze-core topo valid");
    CHECK(graph_contains_crate(&g1, "blaze-sys"), "blaze-core includes blaze-sys on host OS");
    CHECK(!graph_contains_crate(&g1, "blaze-check"), "blaze-core excludes blaze-check when false");
    CHECK(!graph_contains_crate(&g1, "blaze-sim"), "blaze-core excludes blaze-sim dev-dep");
    printf("  [live] crates/blaze-core:   %zu crates resolved (blaze_check=false)\n", g1.node_count);
    mb_ws_graph_free(&g1);

    cfg.blaze_check = true;
    CHECK_OK(mb_ws_resolve_graph(path, &opts, &g1, &err), err, "resolve blaze-core (blaze_check=true)");
    CHECK(verify_topo_invariant(&g1), "blaze-core (blaze_check=true) topo valid");
    CHECK(graph_contains_crate(&g1, "blaze-check"), "blaze-core pulls blaze-check when cfg(blaze_check)=true");
    printf("  [live] crates/blaze-core:   %zu crates resolved (blaze_check=true)\n", g1.node_count);
    mb_ws_graph_free(&g1);

    /* 5. crates/blaze-cli (no_default_features=true, verifying full bootstrap closure) */
    (void)snprintf(path, sizeof(path), "%s/crates/blaze-cli", repo);
    cfg.blaze_check = false;
    opts.no_default_features = true;
    opts.allow_external_deps = true;
    CHECK_OK(mb_ws_resolve_graph(path, &opts, &g1, &err), err, "resolve real crates/blaze-cli");
    CHECK(g1.node_count >= 50u, "blaze-cli closure has >= 50 crates");
    CHECK(verify_topo_invariant(&g1), "blaze-cli topo order valid");
    CHECK(graph_contains_crate(&g1, "blaze-cli"), "contains blaze-cli");
    CHECK(graph_contains_crate(&g1, "blaze-std"), "cli has normal dep on blaze-std");
    CHECK(!graph_contains_crate(&g1, "blaze-sim"), "cli: no blaze-sim dev-dep leak");
    CHECK(!graph_contains_crate(&g1, "blaze-check"), "cli: no blaze-check leak");
    CHECK(!graph_contains_crate(&g1, "blaze-http"), "cli: no optional blaze-http when no_default_features");
    printf("  [live] crates/blaze-cli:    %zu crates resolved (no_default_features, %zu ext deps)\n",
           g1.node_count, g1.external_dep_count);
    mb_ws_graph_free(&g1);

    ++g_pass_count;
}

/* =========================================================================
 * Test 6: Real Parallel 4-File cc Compile & Deterministic Link Smoke Test
 * ========================================================================= */

static void test_parallel_cc_compile_and_link(void) {
    char tmp_dir[512];
    char c_paths[4][1024];
    char o_paths[4][1024];
    char exe_path[1024];
    MbCompileUnit units[4];
    MbCompileOpts opts;
    MbCompileResult res;
    MbWsError err;
    static const char *const extra_flags[] = { "-Wall", "-Wextra", "-Werror" };
    int i;

    make_temp_root(tmp_dir, sizeof(tmp_dir), "parcc");
    for (i = 0; i < 4; ++i) {
        (void)snprintf(c_paths[i], sizeof(c_paths[i]), "%s/unit%d.c", tmp_dir, i);
        (void)snprintf(o_paths[i], sizeof(o_paths[i]), "%s/unit%d.o", tmp_dir, i);
        units[i].c_path = c_paths[i];
        units[i].o_path = o_paths[i];
    }
    (void)snprintf(exe_path, sizeof(exe_path), "%s/smoke_bin", tmp_dir);

    CHECK(write_text_file(c_paths[0], "int fn0(void) { return 10; }\n"), "write unit0.c");
    CHECK(write_text_file(c_paths[1], "int fn1(void) { return 12; }\n"), "write unit1.c");
    CHECK(write_text_file(c_paths[2], "int fn2(void) { return 20; }\n"), "write unit2.c");
    CHECK(write_text_file(
        c_paths[3],
        "int fn0(void); int fn1(void); int fn2(void);\n"
        "int main(void) { return fn0() + fn1() + fn2(); }\n"
    ), "write unit3.c (main)");

    memset(&opts, 0, sizeof(opts));
    opts.cc_bin = "cc";
    opts.extra_cflags = extra_flags;
    opts.extra_cflag_count = sizeof(extra_flags) / sizeof(extra_flags[0]);
    opts.jobs = 4u;
    opts.suppress_output = true;

    CHECK_OK(
        mb_ws_compile_objects_parallel(units, 4u, exe_path, &opts, &res, &err),
        err,
        "parallel 4-file compile + link"
    );
    CHECK(res.ok && res.exit_status == 0 && res.compiled_count == 4u, "4/4 units compiled & linked");

    /* Execute linked binary and verify exit status == 10 + 12 + 20 == 42 */
    {
        pid_t pid = fork();
        int status = 0;
        CHECK(pid >= 0, "fork smoke_bin");
        if (pid == 0) {
            char *argv_run[2];
            argv_run[0] = exe_path;
            argv_run[1] = NULL;
            execv(exe_path, argv_run);
            _exit(127);
        }
        CHECK(waitpid(pid, &status, 0) == pid, "waitpid smoke_bin");
        CHECK(WIFEXITED(status) && WEXITSTATUS(status) == 42, "smoke_bin returned 42");
    }

    /* Negative test: inject syntax error in unit2.c and confirm clean failure & exact path */
    CHECK(write_text_file(c_paths[2], "int broken( { syntax error here;\n"), "write broken unit2.c");
    CHECK(
        !mb_ws_compile_objects_parallel(units, 4u, exe_path, &opts, &res, &err),
        "broken unit2.c must fail"
    );
    CHECK(!res.ok && res.exit_status != 0, "non-zero exit status reported");
    CHECK(!res.failed_in_link && res.failed_index == 2u, "exact failing index == 2");
    CHECK(strcmp(res.failed_path, c_paths[2]) == 0, "exact failing path == unit2.c");
    CHECK(err.code == MB_WS_ERR_COMPILE_FAILED, "error code MB_WS_ERR_COMPILE_FAILED");

    /* Negative test 2: valid C99 compilation, missing symbol at link time */
    CHECK(write_text_file(c_paths[2], "int fn2_wrong_name(void) { return 20; }\n"), "write link-err unit2.c");
    CHECK(
        !mb_ws_compile_objects_parallel(units, 4u, exe_path, &opts, &res, &err),
        "unresolved fn2 must fail in link phase"
    );
    CHECK(!res.ok && res.exit_status != 0, "link failure reports non-zero exit status");
    CHECK(res.failed_in_link && res.compiled_count == 4u, "4/4 compiled, failed in link");
    CHECK(err.code == MB_WS_ERR_LINK_FAILED, "error code MB_WS_ERR_LINK_FAILED");

    /* Cleanup */
    for (i = 0; i < 4; ++i) {
        (void)unlink(c_paths[i]);
        (void)unlink(o_paths[i]);
    }
    (void)unlink(exe_path);
    rm_dir_quiet(tmp_dir, "");

    ++g_pass_count;
}

int main(int argc, char **argv) {
    bool stage1_only = argc == 2 && strcmp(argv[1], "--stage1") == 0;
    if (argc != 1 && !stage1_only) {
        fprintf(stderr, "usage: %s [--stage1]\n", argc > 0 ? argv[0] : "test_workspace");
        return 2;
    }
    printf("Running mblaze workspace driver tests...\n");
    test_cfg_eval();
    test_live_real_repo_crates(stage1_only);
    if (!stage1_only) {
        test_mod_tree_discovery();
        test_mbi_roundtrip();
        test_synthetic_workspace_and_cycles();
        test_parallel_cc_compile_and_link();
    }

    printf("Results: %d passed, %d failed\n", g_pass_count, g_fail_count);
    return g_fail_count == 0 ? 0 : 1;
}
