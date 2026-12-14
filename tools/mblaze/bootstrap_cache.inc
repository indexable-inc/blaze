/* Included by the standalone bootstrap driver. Hash variable-width fields
 * including their NUL, and file contents as fixed-width SHA-256 digests. */
static void cache_string(Sha256Ctx *ctx, const char *s) {
    sha256_update(ctx, (const uint8_t *)s, strlen(s) + 1u);
}

static bool cache_hash_file(Sha256Ctx *ctx, const char *path) {
    uint8_t digest[32];
    if (!sha256_file(path, digest, NULL)) { return false; }
    sha256_update(ctx, digest, sizeof(digest));
    return true;
}

static bool cache_headers(Sha256Ctx *ctx, const char *dir) {
    SourcePaths paths = {0};
    size_t i;
    bool ok = collect_source_paths(&paths, dir);
    if (ok && paths.count > 1u) {
        qsort(paths.files, paths.count, sizeof(*paths.files), source_path_cmp);
    }
    for (i = 0u; i < paths.count; i += 1u) {
        const char *file = paths.files[i];
        const char *dot = strrchr(file, '.');
        if (ok && dot != NULL && strcmp(dot, ".h") == 0) {
            cache_string(ctx, file + strlen(dir) + 1u);
            ok = cache_hash_file(ctx, file);
        }
        free((void *)file);
    }
    free(paths.files);
    cache_string(ctx, ""); /* End of the variable-length header list. */
    if (!ok) { (void)fprintf(stderr, "error[cache]: hashing headers in '%s'\n", dir); }
    return ok;
}

/* Resolve the same executable that the driver passes to execvp/CreateProcess. */
static bool cache_compiler(Sha256Ctx *ctx, const char *bin) {
    char path[BOOTSTRAP_PATH_CAP];
#ifdef _WIN32
    DWORD n = SearchPathA(NULL, bin, ".exe", (DWORD)sizeof(path), path, NULL);
    if (n == 0u || n >= sizeof(path)) { return false; }
#else
    const char *p = getenv("PATH");
    if (strchr(bin, '/') != NULL) {
        cache_string(ctx, bin);
        return cache_hash_file(ctx, bin);
    }
    if (p == NULL) { return false; }
    for (;;) {
        const char *end = strchr(p, ':');
        size_t len = end == NULL ? strlen(p) : (size_t)(end - p);
        int n;
        if (len >= sizeof(path)) { return false; }
        n = len == 0u ? snprintf(path, sizeof(path), "./%s", bin)
                      : snprintf(path, sizeof(path), "%.*s/%s", (int)len, p, bin);
        if (n < 0 || (size_t)n >= sizeof(path)) { return false; }
        if (access(path, X_OK) == 0 && os_is_file(path)) { break; }
        if (end == NULL) { return false; }
        p = end + 1;
    }
#endif
    cache_string(ctx, path);
    return cache_hash_file(ctx, path);
}

static bool cache_obj_init(Sha256Ctx *base, const CompilerInfo *cc,
                           const char *rt_dir, bool sanitize) {
    static const char *const env[] = {
        "PATH", "CPATH", "C_INCLUDE_PATH", "INCLUDE", "CL", "_CL_",
        "COMPILER_PATH", "GCC_EXEC_PREFIX", "SOURCE_DATE_EPOCH",
        "SDKROOT", "DEVELOPER_DIR", "MACOSX_DEPLOYMENT_TARGET",
        "IPHONEOS_DEPLOYMENT_TARGET", "ARCHFLAGS", "CCC_OVERRIDE_OPTIONS",
        "CFLAGS", "CPPFLAGS", "ASAN_OPTIONS", "UBSAN_OPTIONS"
    };
    size_t i;
    sha256_init(base);
    cache_string(base, "mblaze-obj-v2");
    cache_string(base, cc->version_line);
    if (!cache_compiler(base, cc->bin)) {
        (void)fprintf(stderr, "error[cache]: cannot hash compiler '%s'\n", cc->bin);
        return false;
    }
    cache_string(base, sanitize ? "sanitize" : "plain");
    for (i = 0u; i < sizeof(env) / sizeof(env[0]); i += 1u) {
        const char *value = getenv(env[i]);
        cache_string(base, env[i]);
        cache_string(base, value != NULL ? "set" : "unset");
        if (value != NULL) { cache_string(base, value); }
    }
    return cache_headers(base, rt_dir);
}

static bool cache_obj_key(const Sha256Ctx *base, const char *const *argv,
                          const char *c_path, const char *out_path,
                          const char *log_path, int *rc, char key[65]) {
    Sha256Ctx ctx = *base;
    uint8_t digest[32];
    size_t i;
    if (!cache_hash_file(&ctx, c_path)) { return false; }
    /* Retain the source spelling: __FILE__, quote includes and sanitizer
     * locations can differ even for byte-identical sources. */
    for (i = 0u; argv[i] != NULL; i += 1u) {
        const char *arg = argv[i];
        if (strcmp(arg, "-o") == 0) {
            if (argv[++i] == NULL) { return false; }
            continue;
        }
        if (strncmp(arg, "/Fo:", 4u) == 0) {
            continue;
        }
        cache_string(&ctx, arg);
        /* Stage-1 live passes its generated manifest directory separately. */
        if (strcmp(arg, "-I") == 0 || strcmp(arg, "/I") == 0) {
            if (argv[++i] == NULL) { return false; }
            cache_string(&ctx, argv[i]);
            if (!cache_headers(&ctx, argv[i])) { return false; }
        }
    }
    /* Include the compiler's actual view of system, source-local and
     * CPATH headers, even if a header was replaced at the same path. */
    if (i >= 4u && strcmp(argv[i - 2u], "-o") == 0) {
        const char *cpp[BOOTSTRAP_MAX_ARGV];
        char path[BOOTSTRAP_PATH_CAP];
        bool ok;
        int n = snprintf(path, sizeof(path), "%s.i", out_path);
        if (n < 0 || (size_t)n >= sizeof(path) || strcmp(argv[i - 4u], "-c") != 0) {
            return false;
        }
        memcpy(cpp, argv, (i + 1u) * sizeof(*cpp));
        cpp[i - 4u] = "-E";
        cpp[i - 1u] = path;
        if (remove(path) != 0 && errno != ENOENT) { return false; }
        ok = os_spawn_capture(cpp, false, NULL, 0u, NULL, rc, false, log_path) &&
             cache_hash_file(&ctx, path);
        if (remove(path) != 0 && errno != ENOENT) { return false; }
        if (!ok) { return false; }
        if (log_path != NULL && remove(log_path) != 0) { return false; }
    }
    sha256_final(&ctx, digest);
    sha256_to_hex(digest, key);
    return true;
}

typedef struct CacheEntry {
    char artifact[BOOTSTRAP_PATH_CAP];
    char sidecar[BOOTSTRAP_PATH_CAP];
} CacheEntry;

static bool cache_entry(CacheEntry *entry, const char *out_dir, const char *ext,
                        const char *key) {
    char dir[BOOTSTRAP_PATH_CAP];
    int n;
    if (!path_join3(dir, sizeof(dir), out_dir, "cache",
                    strcmp(ext, "c") == 0 ? "c" : "obj") || !os_mkdir_p(dir)) {
        return false;
    }
    n = snprintf(entry->artifact, sizeof(entry->artifact), "%s/%s.%s", dir, key, ext);
    if (n >= 0 && (size_t)n < sizeof(entry->artifact)) {
        n = snprintf(entry->sidecar, sizeof(entry->sidecar), "%s.sha256", entry->artifact);
        if (n >= 0 && (size_t)n < sizeof(entry->sidecar)) { return true; }
    }
    (void)fprintf(stderr, "error[cache]: entry path too long in '%s'\n", dir);
    return false;
}

static FILE *cache_temp(char tmp[BOOTSTRAP_PATH_CAP], const char *dest) {
#ifdef _WIN32
    unsigned long pid = (unsigned long)GetCurrentProcessId();
    int n = snprintf(tmp, BOOTSTRAP_PATH_CAP, "%s.tmp.%lu", dest, pid);
    if (n >= 0 && (size_t)n < BOOTSTRAP_PATH_CAP) { return fopen(tmp, "wb"); }
#else
    int n = snprintf(tmp, BOOTSTRAP_PATH_CAP, "%s.XXXXXX", dest);
    if (n >= 0 && (size_t)n < BOOTSTRAP_PATH_CAP) {
        int fd = mkstemp(tmp);
        if (fd >= 0) {
            FILE *f = fdopen(fd, "wb");
            if (f != NULL) { return f; }
            (void)close(fd);
            os_remove_if_exists(tmp);
        }
    }
#endif
    (void)fprintf(stderr, "error[cache]: cannot create temporary file for '%s'\n", dest);
    return NULL;
}

static bool cache_commit(const char *tmp, const char *dest) {
#ifdef _WIN32
    if (MoveFileExA(tmp, dest, MOVEFILE_REPLACE_EXISTING) != 0) { return true; }
#else
    if (rename(tmp, dest) == 0) { return true; }
#endif
    (void)fprintf(stderr, "error[cache]: cannot rename '%s' to '%s'\n", tmp, dest);
    os_remove_if_exists(tmp);
    return false;
}

/* Hash the stream actually copied. A concurrent rename cannot switch the
 * bytes between verification and use. Never expose a partial task output. */
static bool cache_copy(const char *src, const char *dest, char hex[65],
                       const char *expected, bool *hit) {
    char tmp[BOOTSTRAP_PATH_CAP];
    uint8_t buf[16384], digest[32];
    Sha256Ctx ctx;
    FILE *in, *out;
    bool ok;
    in = fopen(src, "rb");
    if (in == NULL) {
        if (expected != NULL && errno == ENOENT) { return true; }
        (void)fprintf(stderr, "error[cache]: cannot read '%s': %s\n", src, strerror(errno));
        return false;
    }
    out = cache_temp(tmp, dest);
    if (out == NULL) { (void)fclose(in); return false; }
    sha256_init(&ctx);
    ok = true;
    while (ok) {
        size_t n = fread(buf, 1u, sizeof(buf), in);
        sha256_update(&ctx, buf, n);
        ok = fwrite(buf, 1u, n, out) == n;
        if (n < sizeof(buf)) { break; }
    }
    if (ferror(in) != 0) { ok = false; }
    if (fclose(in) != 0) { ok = false; }
    if (fclose(out) != 0) { ok = false; }
    if (!ok) {
        (void)fprintf(stderr, "error[cache]: copy '%s' to '%s' failed\n", src, tmp);
        os_remove_if_exists(tmp);
        return false;
    }
    sha256_final(&ctx, digest);
    sha256_to_hex(digest, hex);
    if (expected != NULL && memcmp(expected, hex, 64u) != 0) {
        (void)fprintf(stderr, "cache: digest mismatch for '%s', rebuilding\n", src);
        os_remove_if_exists(tmp);
        return true;
    }
    if (!cache_commit(tmp, dest)) { return false; }
    if (hit != NULL) { *hit = true; }
    return true;
}

static bool cache_restore(const char *out_dir, const char *ext, const char *key,
                          const char *dest, bool *hit) {
    CacheEntry entry;
    char expected[66], hex[65];
    FILE *f;
    size_t n;
    bool ok;
    *hit = false;
    if (!cache_entry(&entry, out_dir, ext, key)) { return false; }
    f = fopen(entry.sidecar, "rb");
    if (f == NULL) {
        if (errno == ENOENT) { return true; }
        (void)fprintf(stderr, "error[cache]: cannot read '%s'\n", entry.sidecar);
        return false;
    }
    n = fread(expected, 1u, sizeof(expected), f);
    ok = ferror(f) == 0;
    if (fclose(f) != 0 || !ok) {
        (void)fprintf(stderr, "error[cache]: read failed on '%s'\n", entry.sidecar);
        return false;
    }
    if (n != 65u || expected[64] != '\n') {
        (void)fprintf(stderr, "cache: invalid sidecar '%s', rebuilding\n", entry.sidecar);
        return true;
    }
    return cache_copy(entry.artifact, dest, hex, expected, hit);
}

static bool cache_publish(const char *out_dir, const char *ext, const char *key,
                          const char *src) {
    CacheEntry entry;
    char tmp[BOOTSTRAP_PATH_CAP], hex[65];
    FILE *f;
    bool ok;
    if (!cache_entry(&entry, out_dir, ext, key) ||
        !cache_copy(src, entry.artifact, hex, NULL, NULL)) { return false; }
    f = cache_temp(tmp, entry.sidecar);
    if (f == NULL) { return false; }
    ok = fprintf(f, "%s\n", hex) == 65;
    if (fclose(f) != 0 || !ok) {
        (void)fprintf(stderr, "error[cache]: cannot write '%s'\n", tmp);
        os_remove_if_exists(tmp);
        return false;
    }
    return cache_commit(tmp, entry.sidecar);
}
