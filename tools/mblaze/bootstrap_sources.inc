/* Shared by all tasks in a dispatch. Read each package only once even when
 * many topological closures contain it. Never retain digests across runs. */
typedef struct SourcePackage {
    struct SourcePackage *next;
    char root[BOOTSTRAP_PATH_CAP];
    SourcePaths paths;
    uint8_t (*digests)[32];
    const ParallelCompileTask *selected;
} SourcePackage;

static bool select_sources(SourcePackage **packages, const ParallelCompileTask *task,
                           const char *root) {
    SourcePackage *p;
    size_t i;
    for (p = *packages; p != NULL; p = p->next) {
        if (strcmp(root, p->root) == 0) {
            p->selected = task;
            return true;
        }
    }
    if (strlen(root) >= BOOTSTRAP_PATH_CAP) { return false; }
    p = (SourcePackage *)calloc(1u, sizeof(*p));
    if (p == NULL) { return false; }
    p->next = *packages;
    *packages = p;
    p->selected = task;
    (void)strcpy(p->root, root);
    if (!collect_source_paths(&p->paths, root) || p->paths.count == 0u) {
        (void)fprintf(stderr, "error[cache]: cannot enumerate source '%s'\n", root);
        return false;
    }
    p->digests = calloc(p->paths.count, sizeof(*p->digests));
    if (p->digests == NULL) { return false; }
    for (i = 0u; i < p->paths.count; ++i) {
        if (!sha256_file(p->paths.files[i], p->digests[i], NULL)) { return false; }
    }
    return true;
}

typedef struct SourceDigest {
    const char *path;
    const uint8_t *digest;
} SourceDigest;

static int source_digest_cmp(const void *a, const void *b) {
    return strcmp(((const SourceDigest *)a)->path, ((const SourceDigest *)b)->path);
}

static bool hash_selected_sources(Sha256Ctx *hash, const SourcePackage *packages,
                                  const ParallelCompileTask *task) {
    const SourcePackage *p;
    SourceDigest *sorted;
    size_t count = 0u, n = 0u, i;
    for (p = packages; p != NULL; p = p->next) {
        if (p->selected == task) {
            if (p->paths.count > SIZE_MAX - count) { return false; }
            count += p->paths.count;
        }
    }
    if (count == 0u || count > SIZE_MAX / sizeof(*sorted)) { return false; }
    sorted = (SourceDigest *)malloc(count * sizeof(*sorted));
    if (sorted == NULL) { return false; }
    for (p = packages; p != NULL; p = p->next) {
        if (p->selected != task) { continue; }
        for (i = 0u; i < p->paths.count; ++i) {
            sorted[n].path = p->paths.files[i];
            sorted[n++].digest = p->digests[i];
        }
    }
    qsort(sorted, n, sizeof(*sorted), source_digest_cmp);
    for (i = 0u; i < n; ++i) {
        cache_string(hash, sorted[i].path);
        sha256_update(hash, sorted[i].digest, 32u);
    }
    free(sorted);
    return true;
}

/* The generated mono exercises pass explicit externs and a loose source.
 * Include entire packages for externs (including modules and data files). */
static bool select_explicit_source(SourcePackage **packages, const ParallelCompileTask *task,
                                   const char *path) {
    const char *src = strstr(path, "/src/");
    if (src != NULL && strncmp(path, "crates/", 7u) == 0) {
        char dir[BOOTSTRAP_PATH_CAP];
        size_t len = (size_t)(src - path);
        if (len >= sizeof(dir)) { return false; }
        memcpy(dir, path, len);
        dir[len] = '\0';
        return select_sources(packages, task, dir);
    }
    return select_sources(packages, task, path);
}

static bool cache_prepare_sources(ParallelCompileTask *tasks, size_t task_count,
                                  const Stage1Crate *crates, size_t graph_count,
                                  const char *rt_dir) {
    char cwd[BOOTSTRAP_PATH_CAP], pal[BOOTSTRAP_PATH_CAP];
    SourcePackage *packages = NULL;
    Stage1Crate *standalone = NULL;
    size_t i, j, prefix;
    Sha256Ctx common;
    bool ok = false;
    for (i = 0u; i < task_count && !tasks[i].run_mblaze; ++i) {}
    if (i == task_count) { return true; }
#ifdef _WIN32
    if (_getcwd(cwd, (int)sizeof(cwd)) == NULL) { return false; }
    for (j = 0u; cwd[j] != '\0'; ++j) {
        if (cwd[j] == '\\') { cwd[j] = '/'; }
    }
#else
    if (getcwd(cwd, sizeof(cwd)) == NULL) { return false; }
#endif
    prefix = strlen(cwd);
    if (prefix != 0u && cwd[prefix - 1u] == '/') { --prefix; }
    sha256_init(&common);
    cache_string(&common, "mblaze-c-v2");
    if (!cache_hash_file(&common, "Cargo.toml") ||
        !cache_hash_file(&common, tasks[i].mblaze_argv[0]) ||
        !path_join2(pal, sizeof(pal), rt_dir, "blaze_sys_c99.rs") ||
        !cache_hash_file(&common, pal)) { return false; }
    if (strcmp(pal, "tools/mblaze/runtime/blaze_sys_c99.rs") != 0 &&
        os_is_file("tools/mblaze/runtime/blaze_sys_c99.rs")) {
        cache_string(&common, "tools/mblaze/runtime/blaze_sys_c99.rs");
        if (!cache_hash_file(&common, "tools/mblaze/runtime/blaze_sys_c99.rs")) { return false; }
    }
    if (os_is_file("Cargo.lock")) {
        cache_string(&common, "Cargo.lock");
        if (!cache_hash_file(&common, "Cargo.lock")) { return false; }
    }
    cache_string(&common, "");
    for (; i < task_count; ++i) {
        ParallelCompileTask *task = &tasks[i];
        const char *const *argv = task->mblaze_argv;
        const char *workspace = NULL, *pkg = NULL, *input = NULL;
        Sha256Ctx hash = common;
        uint8_t digest[32];
        if (!task->run_mblaze) { continue; }
        for (j = 0u; argv[j] != NULL; ++j) {
            const char *arg = argv[j];
            cache_string(&hash, arg);
            if (strcmp(arg, "-o") == 0) { ++j; continue; }
            if (strcmp(arg, "--workspace") == 0 || strcmp(arg, "--workspace-pkg") == 0 ||
                strcmp(arg, "--extern") == 0 || strcmp(arg, "--crate-name") == 0 ||
                strcmp(arg, "--max-errors") == 0) {
                const char *value = argv[++j];
                cache_string(&hash, value);
                if (strcmp(arg, "--workspace") == 0) { workspace = value; }
                if (strcmp(arg, "--workspace-pkg") == 0) { pkg = value; }
                if (strcmp(arg, "--extern") == 0) {
                    const char *eq = strchr(value, '=');
                    if (eq == NULL || !select_explicit_source(&packages, task, eq + 1)) { goto done; }
                }
            } else if (j != 0u && arg[0] != '-') {
                input = arg;
            }
        }
        if (input != NULL && !select_explicit_source(&packages, task, input)) { goto done; }
        cache_string(&hash, "");
        if (workspace != NULL || strcmp(task->label, "blaze_sys") == 0) {
            const Stage1Crate *graph = crates;
            size_t count = graph_count, root;
            /* Workspace-pkg tasks and the bootstrap binary share one graph.
             * Standalone subset/live roots unify features independently. */
            if (workspace != NULL && pkg == NULL && strcmp(workspace, "crates/blaze-bootstrap") != 0) {
                if (standalone == NULL) {
                    standalone = (Stage1Crate *)calloc(BOOTSTRAP_MAX_CRATES, sizeof(*standalone));
                }
                if (standalone == NULL ||
                    !discover_workspace_crates(argv[0], workspace, standalone,
                                               BOOTSTRAP_MAX_CRATES, &count)) { goto done; }
                graph = standalone;
            }
            if (count == 0u) { goto done; }
            root = count - 1u;
            if (pkg != NULL || workspace == NULL) {
                const char *name = pkg != NULL ? pkg : task->label;
                for (root = 0u; root < count && strcmp(graph[root].name, name) != 0; ++root) {}
                if (root == count) { goto done; }
            }
            for (j = 0u; j <= root; ++j) {
                const char *dir;
                /* A bin-only root has no library row. Its input package is
                 * selected above, and all library rows are dependencies. */
                if ((pkg != NULL || workspace == NULL) && !graph[root].closure[j]) { continue; }
                dir = graph[j].crate_dir;
                if (strncmp(dir, cwd, prefix) != 0 || dir[prefix] != '/') {
                    (void)fprintf(stderr, "error[cache]: package outside workspace '%s'\n", dir);
                    goto done;
                }
                dir += prefix + 1u;
                cache_string(&hash, dir);
                sha256_update(&hash, graph[j].features, 32u);
                if (!select_sources(&packages, task, dir)) { goto done; }
            }
        }
        cache_string(&hash, "");
        if (!hash_selected_sources(&hash, packages, task)) { goto done; }
        sha256_final(&hash, digest);
        sha256_to_hex(digest, task->c_key);
    }
    ok = true;
done:
    if (!ok) { (void)fprintf(stderr, "error[cache]: incomplete inputs for '%s'\n", tasks[i].label); }
    while (packages != NULL) {
        SourcePackage *p = packages;
        packages = p->next;
        for (j = 0u; j < p->paths.count; ++j) { free((void *)p->paths.files[j]); }
        free(p->paths.files);
        free(p->digests);
        free(p);
    }
    free(standalone);
    return ok;
}
