/* Included by the standalone bootstrap driver. Hash variable-width fields
 * including their NUL, and file contents as fixed-width SHA-256 digests. */
static void cache_string(Sha256Ctx *ctx, const char *s) {
    sha256_update(ctx, (const uint8_t *)s, strlen(s) + 1u);
}

static bool hash_link_target(Sha256Ctx *ctx, const char *path) {
#ifdef _WIN32
    /* Read the reparse record itself, including its tag and counted UTF-16
     * names. No target resolution or casts to packed structures. */
    uint8_t data[MAXIMUM_REPARSE_DATA_BUFFER_SIZE] = {0};
    DWORD n = 0;
    HANDLE h = CreateFileA(path, 0, FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
                           NULL, OPEN_EXISTING, FILE_FLAG_OPEN_REPARSE_POINT |
                           FILE_FLAG_BACKUP_SEMANTICS, NULL);
    BOOL ok;
    if (h == INVALID_HANDLE_VALUE) { return false; }
    ok = DeviceIoControl(h, FSCTL_GET_REPARSE_POINT, NULL, 0, data, (DWORD)sizeof(data), &n, NULL);
    if (!CloseHandle(h) || !ok || n < 8u || n > sizeof(data)) { return false; }
    /* Bytes 6..7 are reserved, not part of the link identity. */
    sha256_update(ctx, data, 6u);
    sha256_update(ctx, data + 8u, (size_t)n - 8u);
    return true;
#else
    size_t cap = 256u;
    for (;;) {
        char *target = (char *)malloc(cap);
        ssize_t n;
        if (target == NULL) { return false; }
        n = readlink(path, target, cap);
        if (n >= 0 && (size_t)n < cap) {
            sha256_update(ctx, (const uint8_t *)target, (size_t)n);
            free(target);
            return true;
        }
        free(target);
        if (n < 0 || cap > (size_t)SSIZE_MAX / 2u) { return false; }
        cap *= 2u;
    }
#endif
}

/* Walk back through the containing directories, including "." for relative
 * paths. Directory identities are local cycle checks, never hash inputs. */
static bool link_to_ancestor(const char *path, const DirectoryInfo *target) {
    char parent[BOOTSTRAP_PATH_CAP];
    size_t len = strlen(path);
    if (len >= sizeof(parent)) { return false; }
    memcpy(parent, path, len + 1u);
    while (len != 0u) {
        DirectoryInfo info;
        size_t prev = len;
        while (len != 0u && !path_separator(parent[len - 1u])) { --len; }
        parent[len] = '\0';
        len = directory_name_length(parent);
        if (prev == len) { break; }
        parent[len] = '\0';
        if (!directory_info(len == 0u ? "." : parent, &info)) { return false; }
        if (same_directory(target, &info)) { return true; }
    }
    return false;
}

static bool hash_link_resolution(Sha256Ctx *hash, const char *path) {
    DirectoryInfo target;
    uint8_t content[32];
#ifdef _WIN32
    /* GetFileAttributesA (in path_kind) describes the link. Open without
     * OPEN_REPARSE_POINT to inspect its destination, including directories. */
    HANDLE h = CreateFileA(path, 0, FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
                           NULL, OPEN_EXISTING, FILE_FLAG_BACKUP_SEMANTICS, NULL);
    BOOL ok;
    if (h == INVALID_HANDLE_VALUE) {
        DWORD err = GetLastError();
        if (err == ERROR_CANT_RESOLVE_FILENAME) { cache_string(hash, "cycle"); }
        else if (err == ERROR_FILE_NOT_FOUND || err == ERROR_PATH_NOT_FOUND) {
            cache_string(hash, "dangling");
        } else { return false; }
        return true;
    }
    ok = GetFileInformationByHandle(h, &target);
    if (!CloseHandle(h) || !ok) { return false; }
    if ((target.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY) != 0u) {
#else
    if (stat(path, &target) != 0) {
        if (errno == ELOOP) { cache_string(hash, "cycle"); }
        else if (errno == ENOENT || errno == ENOTDIR) { cache_string(hash, "dangling"); }
        else { return false; }
        return true;
    }
    if (S_ISDIR(target.st_mode)) {
#endif
        if (!link_to_ancestor(path, &target)) {
            (void)fprintf(stderr, "error[sources]: unsupported directory symlink '%s'\n", path);
            return false;
        }
        cache_string(hash, "cycle");
        return true;
    }
    cache_string(hash, "resolved-reg");
    if (!sha256_stream(open_disk_file(path, true), path, content, NULL)) { return false; }
    sha256_update(hash, content, sizeof(content));
    return true;
}

/* Callers frame each path separately, using its checkout-relative spelling.
 * A link remains a leaf even when it points to a directory or to itself. */
static bool source_digest(const char *path, uint8_t out[32]) {
    Sha256Ctx hash;
    PathKind kind = path_kind(path);
    sha256_init(&hash);
    if (kind == PATH_REGULAR) {
        uint8_t content[32];
        if (!sha256_file(path, content, NULL)) { return false; }
        cache_string(&hash, "file");
        sha256_update(&hash, content, sizeof(content));
    } else if (kind == PATH_LINK) {
        Sha256Ctx target;
        uint8_t spelling[32];
        cache_string(&hash, "link");
        sha256_init(&target);
        if (!hash_link_target(&target, path)) {
            (void)fprintf(stderr, "error[sources]: cannot read link target '%s'\n", path);
            return false;
        }
        sha256_final(&target, spelling);
        sha256_update(&hash, spelling, sizeof(spelling));
        if (!hash_link_resolution(&hash, path)) {
            (void)fprintf(stderr, "error[sources]: cannot hash symlink '%s'\n", path);
            return false;
        }
    } else {
        (void)fprintf(stderr, "error[sources]: %s '%s'\n",
                      kind == PATH_SPECIAL ? "unsupported special file" : "invalid source", path);
        return false;
    }
    sha256_final(&hash, out);
    return true;
}

static bool cache_hash_file(Sha256Ctx *ctx, const char *path) {
    uint8_t digest[32];
    if (!source_digest(path, digest)) { return false; }
    sha256_update(ctx, digest, sizeof(digest));
    return true;
}

static bool require_runtime_directory(const char *dir) {
    char root[BOOTSTRAP_PATH_CAP];
    size_t len = directory_name_length(dir);
    if (len != 0u && len < sizeof(root)) {
        memcpy(root, dir, len);
        root[len] = '\0';
        if (path_kind(root) == PATH_DIRECTORY) { return true; }
    }
    (void)fprintf(stderr, "error[sources]: expected runtime directory '%s' (symlinks unsupported)\n", dir);
    return false;
}

static bool cache_headers(Sha256Ctx *ctx, const char *dir) {
    SourcePaths paths = {0};
    size_t root_len = directory_name_length(dir);
    size_t i;
    bool ok = require_runtime_directory(dir) && collect_source_paths(&paths, dir);
    if (ok && paths.count > 1u) {
        qsort(paths.files, paths.count, sizeof(*paths.files), source_path_cmp);
    }
    for (i = 0u; i < paths.count; i += 1u) {
        const char *file = paths.files[i];
        const char *dot = strrchr(file, '.');
        PathKind kind = path_kind(file);
        if (kind != PATH_REGULAR && kind != PATH_LINK) { ok = false; }
        if (ok && ((dot != NULL && strcmp(dot, ".h") == 0) || kind == PATH_LINK)) {
            cache_string(ctx, file[root_len] == '\0' ? "." : file + root_len + 1u);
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
    uint8_t digest[32];
#ifdef _WIN32
    DWORD n = SearchPathA(NULL, bin, ".exe", (DWORD)sizeof(path), path, NULL);
    if (n == 0u || n >= sizeof(path)) { return false; }
#else
    const char *p = getenv("PATH");
    if (strchr(bin, '/') != NULL) {
        if (!format_text(path, sizeof(path), "%s", bin)) { return false; }
    } else if (p == NULL) {
        return false;
    } else for (;;) {
        const char *end = strchr(p, ':');
        size_t len = end == NULL ? strlen(p) : (size_t)(end - p);
        int n;
        if (len >= sizeof(path)) { return false; }
        n = len == 0u ? snprintf(path, sizeof(path), "./%s", bin)
                      : snprintf(path, sizeof(path), "%.*s/%s", (int)len, p, bin);
        if (n < 0 || (size_t)n >= sizeof(path)) { return false; }
        struct stat st;
        if (access(path, X_OK) == 0 && stat(path, &st) == 0 && S_ISREG(st.st_mode)) { break; }
        if (end == NULL) { return false; }
        p = end + 1;
    }
#endif
    cache_string(ctx, path);
    if (!sha256_stream(open_disk_file(path, true), path, digest, NULL)) { return false; }
    sha256_update(ctx, digest, sizeof(digest));
    return true;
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
    cache_string(base, "mblaze-obj-v4");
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
    size_t msvc_out = 0u;
    if (!cache_hash_file(&ctx, c_path)) { return false; }
    /* Retain the source spelling: __FILE__, quote includes and sanitizer
     * locations can differ even for byte-identical sources. */
    for (i = 0u; argv[i] != NULL; i += 1u) {
        const char *arg = argv[i];
        if (strcmp(arg, "-o") == 0) {
            if (argv[++i] == NULL) { return false; }
            continue;
        }
        if (strncmp(arg, "/Fo", 3u) == 0 && strcmp(arg + 3, out_path) == 0) {
            msvc_out = i;
            continue;
        }
        cache_string(&ctx, arg);
        /* Stage-1 live passes its manifest directory separately. Hash the
         * generated input without walking the surrounding output tree. */
        if (strcmp(arg, "-I") == 0 || strcmp(arg, "/I") == 0) {
            char manifest[BOOTSTRAP_PATH_CAP];
            if (argv[++i] == NULL) { return false; }
            cache_string(&ctx, argv[i]);
            if (!path_join2(manifest, sizeof(manifest), argv[i], "stage1_live_manifest.h") ||
                !cache_hash_file(&ctx, manifest)) { return false; }
        }
    }
    /* Include the compiler's actual view of system, source-local and
     * CPATH headers, even if a header was replaced at the same path. */
    {
        const char *cpp[BOOTSTRAP_MAX_ARGV];
        char path[BOOTSTRAP_PATH_CAP], fi[BOOTSTRAP_PATH_CAP + 3u];
        bool ok;
        if (i >= BOOTSTRAP_MAX_ARGV || !format_text(path, sizeof(path), "%s.i", out_path)) { return false; }
        for (size_t j = 0u; j <= i; ++j) { cpp[j] = argv[j]; }
        if (msvc_out != 0u) {
            if (strcmp(argv[msvc_out - 1u], "/c") != 0 ||
                !format_text(fi, sizeof(fi), "/Fi%s", path)) { return false; }
            cpp[msvc_out - 1u] = "/P";
            cpp[msvc_out] = fi;
        } else {
            if (i < 4u || strcmp(argv[i - 2u], "-o") != 0 ||
                strcmp(argv[i - 4u], "-c") != 0) { return false; }
            cpp[i - 4u] = "-E";
            cpp[i - 1u] = path;
        }
        if (!clear_stage_output(path)) { return false; }
        ok = os_spawn_capture(cpp, false, NULL, 0u, NULL, rc, false, log_path) &&
             os_is_file(path) && cache_hash_file(&ctx, path);
        if (!clear_stage_output(path)) { return false; }
        if (!ok) { return false; }
        if (log_path != NULL && !clear_stage_output(log_path)) { return false; }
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
    if (n >= 0 && (size_t)n < BOOTSTRAP_PATH_CAP) {
        int fd = _open(tmp, _O_CREAT | _O_EXCL | _O_WRONLY | _O_BINARY | _O_NOINHERIT,
                       _S_IREAD | _S_IWRITE);
        if (fd >= 0) {
            FILE *f = _fdopen(fd, "wb");
            if (f != NULL) { return f; }
            (void)_close(fd);
            (void)clear_stage_output(tmp);
        }
    }
#else
    int n = snprintf(tmp, BOOTSTRAP_PATH_CAP, "%s.XXXXXX", dest);
    if (n >= 0 && (size_t)n < BOOTSTRAP_PATH_CAP) {
        int fd = mkstemp(tmp);
        if (fd >= 0) {
            FILE *f = fcntl(fd, F_SETFD, FD_CLOEXEC) == 0 ? fdopen(fd, "wb") : NULL;
            if (f != NULL) { return f; }
            (void)close(fd);
            (void)clear_stage_output(tmp);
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
    (void)clear_stage_output(tmp);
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
    in = open_regular(src);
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
        if (n > (UINT64_MAX - ctx.bit_len) / 8u) { ok = false; break; }
        sha256_update(&ctx, buf, n);
        ok = fwrite(buf, 1u, n, out) == n;
        if (n < sizeof(buf)) { break; }
    }
    if (ferror(in) != 0) { ok = false; }
    if (fclose(in) != 0) { ok = false; }
    if (fclose(out) != 0) { ok = false; }
    if (!ok) {
        (void)fprintf(stderr, "error[cache]: copy '%s' to '%s' failed\n", src, tmp);
        (void)clear_stage_output(tmp);
        return false;
    }
    sha256_final(&ctx, digest);
    sha256_to_hex(digest, hex);
    if (expected != NULL && memcmp(expected, hex, 64u) != 0) {
        (void)fprintf(stderr, "cache: digest mismatch for '%s', rebuilding\n", src);
        (void)clear_stage_output(tmp);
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
    f = open_regular(entry.sidecar);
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
        (void)clear_stage_output(tmp);
        return false;
    }
    return cache_commit(tmp, entry.sidecar);
}
