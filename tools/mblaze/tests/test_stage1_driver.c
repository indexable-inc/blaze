/* Run from the repository root: test_stage1_driver <mblaze-bin> [cc].
 * This translation unit includes the production receipt, SHA-256 and spawn
 * helpers; no separate hop_chain.c link input is needed.
 */
#define main mblaze_bootstrap_driver_main
#include "../bootstrap.c"
#undef main

static char test_root[] = MB_TEST_TEMP_DIR "/mblaze-stage1-test-XXXXXX";
static bool test_root_owned = false;
static unsigned long test_checks = 0ul;
static char test_output[262144];

/* lstat prevents cleanup from following a link outside our mkdtemp tree. */
static bool test_remove_tree(const char *path) {
    struct stat st;
    DIR *dir;
    struct dirent *entry;
    bool ok = true;
    if (lstat(path, &st) != 0) {
        return errno == ENOENT;
    }
    if (!S_ISDIR(st.st_mode)) {
        return unlink(path) == 0;
    }
    dir = opendir(path);
    if (dir == NULL) {
        return false;
    }
    for (;;) {
        char child[BOOTSTRAP_PATH_CAP];
        errno = 0;
        entry = readdir(dir);
        if (entry == NULL) {
            if (errno != 0) { ok = false; }
            break;
        }
        if (strcmp(entry->d_name, ".") == 0 || strcmp(entry->d_name, "..") == 0) {
            continue;
        }
        if (!path_join2(child, sizeof(child), path, entry->d_name) ||
            !test_remove_tree(child)) {
            ok = false;
        }
    }
    if (closedir(dir) != 0) { ok = false; }
    if (rmdir(path) != 0) { ok = false; }
    return ok;
}

static void test_cleanup(void) {
    if (test_root_owned && !test_remove_tree(test_root)) {
        (void)fprintf(stderr, "FAIL [stage1-driver]: cleanup '%s': %s\n",
                      test_root, strerror(errno));
        _Exit(EXIT_FAILURE);
    }
    test_root_owned = false;
}

static void test_check(bool condition, const char *expression, int line) {
    test_checks += 1ul;
    if (!condition) {
        (void)fprintf(stderr, "FAIL [stage1-driver:%d]: %s\n%s\n",
                      line, expression, test_output);
        exit(EXIT_FAILURE);
    }
}

#define TEST_CHECK(expr) test_check((expr), #expr, __LINE__)

static void test_path(char out[BOOTSTRAP_PATH_CAP], const char *suffix) {
    TEST_CHECK(path_join2(out, BOOTSTRAP_PATH_CAP, test_root, suffix));
}

/* Exercise the production DDC table and argv construction without building
 * a second compiler. Every row must independently produce a fresh C file. */
static void test_ddc_targets(const char *mblaze) {
    char out[BOOTSTRAP_PATH_CAP];
    size_t i, libraries = 0u;
    test_path(out, "ddc.c");
    for (i = 0u; i < sizeof(DDC_TARGETS) / sizeof(DDC_TARGETS[0]); ++i) {
        const DdcTarget *target = &DDC_TARGETS[i];
        TEST_CHECK(target->path != NULL && target->path[0] != '\0');
        if (target->kind == DDC_LIBRARY) {
            char package[BOOTSTRAP_PATH_CAP];
            TEST_CHECK(path_join2(package, sizeof(package), "crates", target->label));
            TEST_CHECK(strcmp(target->path, package) == 0);
            ++libraries;
        }
        TEST_CHECK(transpile_ddc_target(mblaze, target, "tools/mblaze", out));
        TEST_CHECK(os_is_file(out));
        TEST_CHECK(unlink(out) == 0);
    }
    TEST_CHECK(libraries == 6u);
}

static int test_run(const char *const *args) {
    int rc = -1;
    size_t len = 0u;
    bool ok = os_spawn(args, true, test_output, sizeof(test_output), &len, &rc);
    TEST_CHECK(len < sizeof(test_output) - 1u);
    TEST_CHECK(rc >= 0);
    TEST_CHECK(ok == (rc == 0));
    TEST_CHECK(strstr(test_output, "AddressSanitizer") == NULL);
    TEST_CHECK(strstr(test_output, "UndefinedBehaviorSanitizer") == NULL);
    TEST_CHECK(strstr(test_output, "runtime error:") == NULL);
    return rc;
}

static void test_compile(const char *cc, const char *source, const char *out,
                         const char *define) {
    const char *args[] = {
        cc, "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror", "-Wpedantic",
        "-Wconversion", "-Wsign-conversion", "-fsanitize=address,undefined",
        "-fno-sanitize-recover=all", "-no-pie", define, source, "-o", out, NULL
    };
    TEST_CHECK(test_run(args) == 0);
}

static void test_read(const char *path, uint8_t *buf, size_t cap, size_t *len) {
    FILE *f = fopen(path, "rb");
    bool ok;
    TEST_CHECK(f != NULL);
    *len = fread(buf, 1u, cap, f);
    ok = ferror(f) == 0 && *len < cap;
    TEST_CHECK(fclose(f) == 0);
    TEST_CHECK(ok);
}

/* Both stages are compiled from the same deterministic C99 fixture. Every
 * accepted command has an exact argc and flag order. The hello branch really
 * transpiles hello_pkg/src/main.rs, rather than fabricating its stdout.
 */
static const char *const TEST_MOCK_LINES[] = {
    "#define _POSIX_C_SOURCE 200809L\n",
    "#include <errno.h>\n#include <stdio.h>\n#include <stdlib.h>\n",
    "#include <string.h>\n#include <sys/stat.h>\n#include <sys/wait.h>\n#include <unistd.h>\n",
    "static int same(const char *a, const char *b) { return strcmp(a,b)==0; }\n",
    "static int mark(const char *s) { const char *p=getenv(\"MB_STAGE1_TEST_TRACE\"); FILE *f; int ok;\n",
    " if(p==NULL) return 1; f=fopen(p,\"ab\"); if(f==NULL) return 1;\n",
    " ok=fputs(s,f)>=0; if(fclose(f)!=0) ok=0; return ok ? 0 : 1; }\n",
    "static int copy(const char *src, const char *dst) {\n",
    " FILE *in=fopen(src,\"rb\"), *out; unsigned char b[8192]; size_t n; int ok=1;\n",
    " if(in==NULL) return 1; out=fopen(dst,\"wb\");\n",
    " if(out==NULL) { (void)fclose(in); return 1; }\n",
    " while((n=fread(b,1u,sizeof(b),in))!=0u) if(fwrite(b,1u,n,out)!=n) { ok=0; break; }\n",
    " if(ferror(in)!=0) ok=0; if(fclose(in)!=0) ok=0; if(fclose(out)!=0) ok=0;\n",
    " return ok && chmod(dst,0700)==0 ? 0 : 1;\n}\n",
    "#ifdef TEST_STAGE1\n",
    "static int run(char *const a[]) { pid_t p=fork(); int s=0;\n",
    " if(p<0) return 1; if(p==0) { execvp(a[0],a); _exit(127); }\n",
    " while(waitpid(p,&s,0)<0) if(errno!=EINTR) return 1;\n",
    " return WIFEXITED(s) && WEXITSTATUS(s)==0 ? 0 : 1; }\n",
    "static int hello(char **v) {\n",
    " char src[1024], c[1024]; size_t n=strlen(v[3]); int k;\n",
    " char *mb=getenv(\"MB_STAGE1_TEST_MB\"), *cc=getenv(\"MB_STAGE1_TEST_CC\");\n",
    " char *rt=getenv(\"MB_STAGE1_TEST_RT\"), *manifest=getenv(\"MB_STAGE1_TEST_MANIFEST\");\n",
    " if(mb==NULL || cc==NULL || rt==NULL || manifest==NULL || !same(v[3],manifest)) return 1;\n",
    " if(n<10u || n>=sizeof(src) || !same(v[3]+n-10u,\"Cargo.toml\")) return 1;\n",
    " k=snprintf(src,sizeof(src),\"%.*ssrc/main.rs\",(int)(n-10u),v[3]);\n",
    " if(k<0 || (size_t)k>=sizeof(src)) return 1;\n",
    " k=snprintf(c,sizeof(c),\"%s.c\",v[9]); if(k<0 || (size_t)k>=sizeof(c)) return 1;\n",
    " { char *a[]={mb,src,\"-o\",c,NULL}; if(run(a)!=0) return 1; }\n",
    " { char *a[]={cc,\"-std=c99\",\"-O2\",\"-fsanitize=address,undefined\",\n",
    "   \"-fno-sanitize-recover=all\",\"-no-pie\",\"-I\",rt,c,\"-o\",v[9],NULL}; return run(a); }\n}\n",
    "#endif\n",
    "int main(int n, char **v) {\n",
    "#ifdef TEST_STAGE1\n",
    " if(n==2 && same(v[1],\"--help\")) { (void)puts(\"stage1 contract fixture\"); return mark(\"help\\n\"); }\n",
    " if(n==10 && same(v[1],\"build\") && same(v[2],\"--manifest-path\") &&\n",
    " same(v[4],\"-p\") && same(v[6],\"--bin\") && same(v[8],\"-o\")) {\n",
    "  if(same(v[5],\"stage1-hello\") && same(v[7],\"stage1-hello\")) return mark(\"hello\\n\")!=0 ? 1 : hello(v);\n",
    "  if(same(v[3],\"Cargo.toml\") && same(v[5],\"blaze-cli\") && same(v[7],\"blaze\")) {\n",
    "   const char *src=getenv(\"MB_STAGE1_TEST_STAGE2\"); return src==NULL || mark(\"stage2\\n\")!=0 ? 1 : copy(src,v[9]); }\n }\n",
    "#else\n",
    " if(n==11 && same(v[1],\"build\") && same(v[2],\"-p\") && same(v[3],\"blaze-cli\") &&\n",
    " same(v[4],\"--bin\") && same(v[5],\"blaze\") && same(v[6],\"--aot-experimental\") &&\n",
    " same(v[7],\"--workers\") && same(v[8],\"2\") && same(v[9],\"-o\")) return mark(\"stage3\\n\")!=0 ? 1 : copy(getenv(\"MB_STAGE1_TEST_MISMATCH\") ? \"Cargo.toml\" : v[0],v[10]);\n",
    "#endif\n",
    " (void)fprintf(stderr,\"mock: CLI contract mismatch (%d arguments)\\n\",n); return 64;\n}\n"
};

static void test_write_mock(const char *path) {
    FILE *f = fopen(path, "wb");
    size_t i;
    TEST_CHECK(f != NULL);
    for (i = 0u; i < sizeof(TEST_MOCK_LINES) / sizeof(TEST_MOCK_LINES[0]); i += 1u) {
        TEST_CHECK(fputs(TEST_MOCK_LINES[i], f) >= 0);
    }
    TEST_CHECK(fclose(f) == 0);
}

static void test_tag(const MbBootstrapHop *hop, const char *tag) {
    uint8_t expected[MB_HOP_VERSION_TAG_LEN];
    TEST_CHECK(mb_hop_version_tag_from_cstr(tag, expected));
    TEST_CHECK(memcmp(hop->version_tag, expected, sizeof(expected)) == 0);
}

static void test_receipt(const char *path, const uint8_t genesis[32], size_t count,
                         MbBootstrapHop hops[2]) {
    uint8_t wire[1024], bad[1024], sigs[2], tip[32], wrong[32];
    size_t len, parsed = 0u;
    uint32_t failed = UINT32_MAX;
    test_read(path, wire, sizeof(wire), &len);
    TEST_CHECK(len == MB_HOP_HEADER_LEN + count * (MB_HOP_BODY_LEN + MB_HOP_SIG_HEADER_LEN));
    TEST_CHECK(mb_parse_hop_chain(wire, len, hops, sigs, 2u, &parsed) == MB_HOP_OK);
    TEST_CHECK(parsed == count);
    TEST_CHECK(sigs[0] == 0u && (count == 1u || sigs[1] == 0u));
    TEST_CHECK(memcmp(hops[0].compiler_hash, genesis, 32u) == 0);
    TEST_CHECK(mb_verify_bootstrap_receipt(wire, len, genesis, tip, &failed) == MB_HOP_OK);
    memcpy(bad, wire, len);
    bad[MB_HOP_HEADER_LEN + 8u] ^= 1u;
    TEST_CHECK(mb_verify_bootstrap_receipt(bad, len, genesis, tip, &failed) ==
               MB_HOP_ERR_NONZERO_GENESIS_PREV_HASH);
    TEST_CHECK(failed == 0u);
    memcpy(wrong, genesis, sizeof(wrong));
    wrong[0] ^= 1u;
    TEST_CHECK(mb_verify_bootstrap_receipt(wire, len, wrong, tip, &failed) ==
               MB_HOP_ERR_GENESIS_COMPILER_MISMATCH);
    if (count == 2u) {
        /* An interior bit in hop 0 must invalidate hop 1's Merkle link. */
        memcpy(bad, wire, len);
        bad[MB_HOP_HEADER_LEN + 8u + 2u * MB_HOP_HASH_LEN] ^= 1u;
        TEST_CHECK(mb_verify_bootstrap_receipt(bad, len, genesis, tip, &failed) ==
                   MB_HOP_ERR_BROKEN_PREV_HOP_HASH);
        TEST_CHECK(failed == 1u);
        memcpy(bad, wire, len);
        bad[MB_HOP_HEADER_LEN + MB_HOP_BODY_LEN + MB_HOP_SIG_HEADER_LEN + 8u] ^= 1u;
        TEST_CHECK(mb_verify_bootstrap_receipt(bad, len, genesis, tip, &failed) ==
                   MB_HOP_ERR_BROKEN_PREV_HOP_HASH);
        TEST_CHECK(failed == 1u);
    }
}

int main(int argc, char **argv) {
    const char *cc = argc == 3 ? argv[2] : "clang";
    char driver[BOOTSTRAP_PATH_CAP], live[BOOTSTRAP_PATH_CAP], link[BOOTSTRAP_PATH_CAP];
    char smoke[BOOTSTRAP_PATH_CAP], receipt[BOOTSTRAP_PATH_CAP], mock[BOOTSTRAP_PATH_CAP];
    char stage1[BOOTSTRAP_PATH_CAP], stage2[BOOTSTRAP_PATH_CAP], path[BOOTSTRAP_PATH_CAP];
    char manifest[BOOTSTRAP_PATH_CAP], runtime[BOOTSTRAP_PATH_CAP], cwd[BOOTSTRAP_PATH_CAP];
    char trace[BOOTSTRAP_PATH_CAP];
    uint8_t genesis[32], stage1_hash[32], stage2_hash[32], stage3_hash[32];
    MbBootstrapHop hops[2];
    unsigned long compiled = 0ul, total = 0ul;
    const char *report;
    int rc, report_end = -1;
    if (argc < 2 || argc > 3 || argv[1][0] == '\0' || cc[0] == '\0') {
        (void)fprintf(stderr, "usage: %s <mblaze-bin> [cc]\n", argv[0]);
        return EXIT_FAILURE;
    }
    TEST_CHECK(atexit(test_cleanup) == 0);
    TEST_CHECK(mkdtemp(test_root) != NULL);
    test_root_owned = true;
    TEST_CHECK(getcwd(cwd, sizeof(cwd)) != NULL);
    TEST_CHECK(path_join2(runtime, sizeof(runtime), cwd, "tools/mblaze/runtime"));
    test_path(driver, "bootstrap"); test_path(live, "live"); test_path(link, "link");
    test_path(smoke, "smoke"); test_path(mock, "mock.c");
    test_path(stage1, "mock-stage1"); test_path(stage2, "mock-stage2");
    TEST_CHECK(sha256_self_test(false));
    TEST_CHECK(mb_blake3_self_test());
    TEST_CHECK(sha256_file(argv[1], genesis, NULL));
    test_ddc_targets(argv[1]);
    test_compile(cc, "tools/mblaze/bootstrap.c", driver, "-DTEST_STANDALONE");
    (void)puts("PASS [stage1-driver]: standalone strict C99 + ASan/UBSan compile");
    test_write_mock(mock);
    test_compile(cc, mock, stage1, "-DTEST_STAGE1");
    test_compile(cc, mock, stage2, "-DTEST_STAGE2");
    {
        const char *const args[] = { driver, "--stage1-live", "--sanitize", "--mblaze-bin",
            argv[1], "--cc", cc, "--jobs", "2", "--out-dir", live, NULL };
        TEST_CHECK(test_run(args) == 0);
    }
    TEST_CHECK(path_join2(receipt, sizeof(receipt), live, "stage1_live/bootstrap_chain.bzhc01"));
    test_receipt(receipt, genesis, 1u, hops);
    test_tag(&hops[0], "live_harness");
    TEST_CHECK(path_join2(path, sizeof(path), live, "stage1_live/stage1_live"));
    TEST_CHECK(sha256_file(path, stage1_hash, NULL));
    TEST_CHECK(memcmp(hops[0].output_seed_hash, stage1_hash, 32u) == 0);
    TEST_CHECK(mb_is_all_zero_hash(hops[0].stage2_eq_3_hash));

    (void)puts("PASS [stage1-driver]: sanitized live execution, receipt, genesis and prev-hop rejection");
    {
        const char *const args[] = { driver, "--stage1-link", "--sanitize", "--mblaze-bin",
            argv[1], "--cc", cc, "--jobs", "2", "--out-dir", link, NULL };
        rc = test_run(args);
    }
    report = strstr(test_output, "blaze-bootstrap: ");
    TEST_CHECK(report != NULL);
    TEST_CHECK(sscanf(report, "blaze-bootstrap: %lu / %lu crates compiled to .o%n",
                      &compiled, &total, &report_end) == 2);
    TEST_CHECK(report_end > 0);
    TEST_CHECK(report[report_end] == '\n' || report[report_end] == '\r' || report[report_end] == '\0');
    TEST_CHECK(total > 0ul && compiled <= total);
    if (compiled < total) {
        TEST_CHECK(rc != 0 && rc < 128);
        TEST_CHECK(path_join2(path, sizeof(path), link, "stage1/blaze-bootstrap"));
        TEST_CHECK(!os_is_file(path));
        (void)printf("PASS [stage1-driver]: partial stage1-link rejected (%lu / %lu crates compiled to .o)\n",
                     compiled, total);
    } else {
        TEST_CHECK(rc == 0);
        TEST_CHECK(path_join2(receipt, sizeof(receipt), link, "bootstrap_chain.bzhc01"));
        test_receipt(receipt, genesis, 1u, hops);
        test_tag(&hops[0], "stage1_only");
        TEST_CHECK(mb_is_all_zero_hash(hops[0].stage2_eq_3_hash));

        (void)printf("PASS [stage1-driver]: stage1-link complete (%lu / %lu crates compiled to .o)\n",
                     compiled, total);
    }
    TEST_CHECK(path_join2(manifest, sizeof(manifest), smoke, "stage2_smoke/hello_pkg/Cargo.toml"));
    TEST_CHECK(unsetenv("MB_STAGE1_TEST_MISMATCH") == 0);
    TEST_CHECK(setenv("MB_STAGE1_TEST_MB", argv[1], 1) == 0);
    TEST_CHECK(setenv("MB_STAGE1_TEST_CC", cc, 1) == 0);
    TEST_CHECK(setenv("MB_STAGE1_TEST_RT", runtime, 1) == 0);
    TEST_CHECK(setenv("MB_STAGE1_TEST_MANIFEST", manifest, 1) == 0);
    TEST_CHECK(setenv("MB_STAGE1_TEST_STAGE2", stage2, 1) == 0);
    test_path(trace, "mock-trace");
    TEST_CHECK(setenv("MB_STAGE1_TEST_TRACE", trace, 1) == 0);
    {
        const char *const args[] = { driver, "--stage2-smoke", "--stage1-bin", stage1,
            "--mblaze-bin", argv[1], "--cc", cc, "--jobs", "2", "--sanitize", "--out-dir", smoke, NULL };
        TEST_CHECK(test_run(args) == 0);
    }
    {
        uint8_t actual[128];
        const char expected[] = "help\nhello\nstage2\nstage3\n";
        size_t len;
        test_read(trace, actual, sizeof(actual), &len);
        TEST_CHECK(len == sizeof(expected) - 1u);
        TEST_CHECK(memcmp(actual, expected, len) == 0);
    }
    TEST_CHECK(path_join2(path, sizeof(path), smoke, "stage2_smoke/hello"));
    {
        const char *const args[] = { path, NULL };
        TEST_CHECK(test_run(args) == 0);
        TEST_CHECK(strcmp(test_output, EXPECTED_HELLO) == 0);
    }
    /* Also prove the driver gave the mock the real checked-in hello source. */
    TEST_CHECK(path_join2(path, sizeof(path), smoke, "stage2_smoke/hello_pkg/src/main.rs"));
    TEST_CHECK(sha256_file(path, stage2_hash, NULL));
    TEST_CHECK(sha256_file("tools/mblaze/tests/01_hello.rs", stage3_hash, NULL));
    TEST_CHECK(memcmp(stage2_hash, stage3_hash, 32u) == 0);
    TEST_CHECK(sha256_file(stage1, stage1_hash, NULL));
    TEST_CHECK(path_join2(path, sizeof(path), smoke, "stage2/blaze"));
    TEST_CHECK(sha256_file(path, stage2_hash, NULL));
    TEST_CHECK(path_join2(path, sizeof(path), smoke, "stage3/blaze"));
    TEST_CHECK(sha256_file(path, stage3_hash, NULL));
    TEST_CHECK(memcmp(stage2_hash, stage3_hash, 32u) == 0);
    TEST_CHECK(path_join2(receipt, sizeof(receipt), smoke, "bootstrap_chain.bzhc01"));
    test_receipt(receipt, genesis, 2u, hops);
    test_tag(&hops[0], "stage1_override");
    test_tag(&hops[1], "stage2_eq_3_fixpoint");
    TEST_CHECK(memcmp(hops[0].output_seed_hash, stage1_hash, 32u) == 0);
    TEST_CHECK(memcmp(hops[1].compiler_hash, stage1_hash, 32u) == 0);
    TEST_CHECK(mb_is_all_zero_hash(hops[0].stage2_eq_3_hash));
    TEST_CHECK(hash_blaze_cli_sources(argv[1], stage1_hash));
    TEST_CHECK(memcmp(hops[1].source_tree_hash, stage1_hash, 32u) == 0);
    TEST_CHECK(memcmp(hops[0].source_tree_hash, hops[1].source_tree_hash, 32u) != 0);

    TEST_CHECK(memcmp(hops[1].output_seed_hash, stage2_hash, 32u) == 0);
    TEST_CHECK(memcmp(hops[1].stage2_eq_3_hash, stage3_hash, 32u) == 0);
    /* A failed fixpoint must also invalidate the previous successful receipt. */
    TEST_CHECK(setenv("MB_STAGE1_TEST_MISMATCH", "1", 1) == 0);
    {
        const char *const args[] = { driver, "--stage2-smoke", "--stage1-bin", stage1,
            "--mblaze-bin", argv[1], "--cc", cc, "--jobs", "2", "--sanitize", "--out-dir", smoke, NULL };
        TEST_CHECK(test_run(args) == 1);
        TEST_CHECK(strstr(test_output, "FATAL[fixpoint]") != NULL);
        TEST_CHECK(!os_is_file(receipt));
    }
    (void)puts("PASS [stage1-driver]: exact CLI contracts, transpiled hello, two-hop receipt and fixpoint tamper checks");

    test_cleanup();
    (void)printf("PASS [test_stage1_driver]: %lu checks\n", test_checks);
    return EXIT_SUCCESS;
}
