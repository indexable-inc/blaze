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
    if (p->paths.count > SIZE_MAX / sizeof(*p->digests)) { return false; }
    p->digests = calloc(p->paths.count, sizeof(*p->digests));
    if (p->digests == NULL) { return false; }
    for (i = 0u; i < p->paths.count; ++i) {
        if (!source_digest(p->paths.files[i], p->digests[i])) { return false; }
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
                                  const ParallelCompileTask *task, const char *generated) {
    const SourcePackage *p;
    SourceDigest *sorted;
    size_t count = 0u, n = 0u, i;
    for (p = packages; p != NULL; p = p->next) {
        if (task == NULL || p->selected == task) {
            if (p->paths.count > SIZE_MAX - count) { return false; }
            count += p->paths.count;
        }
    }
    if (count == 0u || count > SIZE_MAX / sizeof(*sorted)) { return false; }
    sorted = (SourceDigest *)malloc(count * sizeof(*sorted));
    if (sorted == NULL) { return false; }
    for (p = packages; p != NULL; p = p->next) {
        if (task != NULL && p->selected != task) { continue; }
        for (i = 0u; i < p->paths.count; ++i) {
            const char *path = p->paths.files[i];
            /* Keep the generated queue exercise independent of --out-dir. */
            if (generated != NULL && strcmp(path, generated) == 0) {
                const char *slash = strrchr(path, '/');
                if (slash != NULL) { path = slash + 1; }
            }
            sorted[n].path = path;
            sorted[n++].digest = p->digests[i];
        }
    }
    qsort(sorted, n, sizeof(*sorted), source_digest_cmp);
    for (i = 0u; i < n; ++i) {
        if (i != 0u && strcmp(sorted[i - 1u].path, sorted[i].path) == 0) {
            if (memcmp(sorted[i - 1u].digest, sorted[i].digest, 32u) != 0) {
                free(sorted);
                return false;
            }
            continue;
        }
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

static bool prepare_sources(ParallelCompileTask *tasks, size_t task_count,
                            const Stage1Crate *crates, size_t graph_count,
                            const char *rt_dir, SourceReceipt *receipt, bool verify) {
    static const char default_pal[] = "tools/mblaze/runtime/blaze_sys_c99.rs";
    char pal[BOOTSTRAP_PATH_CAP];
    SourcePackage *packages = NULL;
    Stage1Crate *standalone = NULL;
    size_t i, j;
    Sha256Ctx common;
    bool ok = false;
    if (!require_runtime_directory(rt_dir)) { return false; }
    for (i = 0u; i < task_count && !tasks[i].run_mblaze; ++i) {}
    if (i == task_count) { return receipt == NULL; }
    sha256_init(&common);
    cache_string(&common, "mblaze-c-v4");
    if (!cache_hash_file(&common, "Cargo.toml") ||
        !cache_hash_file(&common, tasks[i].mblaze_argv[0]) ||
        !path_join2(pal, sizeof(pal), rt_dir, "blaze_sys_c99.rs") ||
        !cache_hash_file(&common, pal)) { return false; }
    if (strcmp(pal, default_pal) != 0 && path_kind(default_pal) != PATH_MISSING) {
        cache_string(&common, default_pal);
        if (!cache_hash_file(&common, default_pal)) { return false; }
    }
    if (path_kind("Cargo.lock") != PATH_MISSING) {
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
            if (strcmp(arg, "-o") == 0) {
                if (argv[++j] == NULL) { goto done; }
                continue;
            }
            if (strcmp(arg, "--workspace") == 0 || strcmp(arg, "--workspace-pkg") == 0 ||
                strcmp(arg, "--extern") == 0 || strcmp(arg, "--crate-name") == 0 ||
                strcmp(arg, "--max-errors") == 0) {
                const char *value = argv[++j];
                if (value == NULL) { goto done; }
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
            /* A binary-only workspace root has no library row. Its manifest
             * and source files still participate in workspace discovery. */
            if (workspace != NULL && (pkg == NULL || receipt != NULL) &&
                !select_sources(&packages, pkg == NULL ? task : NULL, workspace)) { goto done; }
            root = count - 1u;
            if (pkg != NULL || workspace == NULL) {
                const char *name = pkg != NULL ? pkg : task->label;
                for (root = 0u; root < count && strcmp(graph[root].name, name) != 0; ++root) {}
                if (root == count) { goto done; }
            }
            for (j = 0u; j <= root; ++j) {
                const char *dir;
                if ((pkg != NULL || workspace == NULL) && !graph[root].closure[j]) { continue; }
                dir = graph[j].crate_dir;
                cache_string(&hash, dir);
                sha256_update(&hash, graph[j].features, 32u);
                if (!select_sources(&packages, task, dir)) { goto done; }
            }
        }
        cache_string(&hash, "");
        if (!hash_selected_sources(&hash, packages, task, NULL)) { goto done; }
        sha256_final(&hash, digest);
        if (verify) {
            char key[65];
            sha256_to_hex(digest, key);
            if (strcmp(task->c_key, key) != 0) {
                (void)fprintf(stderr, "error[sources]: inputs changed for '%s'\n", task->label);
                goto done;
            }
        } else {
            sha256_to_hex(digest, task->c_key);
        }
    }
    /* The receipt covers the union of every task's discovered packages,
     * loose inputs and externs, plus the native side of the link. */
    if (receipt != NULL) {
        Sha256Ctx hash;
        sha256_init(&hash);
        if (!select_sources(&packages, NULL, "Cargo.toml") ||
            (path_kind("Cargo.lock") != PATH_MISSING && !select_sources(&packages, NULL, "Cargo.lock")) ||
            !select_sources(&packages, NULL, rt_dir) ||
            (strcmp(pal, default_pal) != 0 && path_kind(default_pal) != PATH_MISSING &&
             !select_sources(&packages, NULL, default_pal)) ||
            !select_sources(&packages, NULL, receipt->driver) ||
            !hash_selected_sources(&hash, packages, NULL, receipt->generated)) { goto done; }
        sha256_final(&hash, receipt->digest);
    }
    ok = true;
done:
    if (!ok) {
        (void)fprintf(stderr, "error[sources]: cannot verify inputs for '%s'\n",
                      i < task_count ? tasks[i].label : "receipt");
    }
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

/* Workers leave generated C in the locked staging directory. Only the
 * coordinator publishes, after checking the whole dispatch and receipt. */
static bool publish_generated_c(const char *dir, const ParallelCompileTask *tasks, size_t count) {
    size_t i;
    for (i = 0u; i < count; ++i) {
        if (tasks[i].publish_c &&
            !cache_publish(dir, "c", tasks[i].c_key, tasks[i].c_path)) { return false; }
    }
    return true;
}
