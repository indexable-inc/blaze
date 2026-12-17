#define _POSIX_C_SOURCE 200809L

#include "diag.h"

#include <errno.h>
#include <fcntl.h>
#include <inttypes.h>
#include <poll.h>
#include <signal.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

typedef struct CensusOptions {
    const char *mblaze;
    const char *workspace;
    const char *runtime_dir;
    size_t jobs;
    size_t max_errors;
    size_t top;
    size_t timeout_sec;
    bool check_only;
    bool emit_partial;
    bool dedup;
    bool locations;
    bool crate_status;
} CensusOptions;

typedef struct Crate {
    char *name;
    char *lib_path;
    char *pal_path;
    bool compiler_passed;
} Crate;

typedef struct Error {
    MbDiagRecord diag;
    char owner[MB_DIAG_FILE_CAP];
    size_t crate_index;
    size_t ordinal;
} Error;

typedef struct Bucket {
    const Error *example;
    size_t count;
    size_t crate_count;
} Bucket;

typedef struct Census {
    Crate *crates;
    size_t crate_count;
    size_t crate_cap;
    Error *errors;
    size_t error_count;
    size_t error_cap;
    size_t passing;
    size_t emitted;
    size_t clang_passing;
} Census;

typedef struct Worker {
    pid_t pid;
    size_t crate_index;
    size_t records;
    size_t phase_start_records;
    struct timespec start;
    bool clang;
    bool timed_out;
    char tmp_c[96];
    char *line;
    size_t line_len;
    size_t line_cap;
    char raw[MB_DIAG_MSG_CAP];
} Worker;

/* Use a distinct stage for process failures outside the compiler pipeline. */
#define CENSUS_DRIVER_STAGE ((MbDiagStage)(MB_DIAG_CLANG + 1))

static void usage(FILE *out)
{
    (void)fputs("Usage: mblaze_error_census [options]\n"
                "  --mblaze <path>     Compiler executable (default /tmp/mblaze)\n"
                "  --workspace <dir>   Root crate directory (default .)\n"
                "  --jobs <N>          Concurrent workers (default 8)\n"
                "  --max-errors <N>    Per-crate budget, 1..1024 (default 64)\n"
                "  --timeout <S>       Per-worker phase timeout in seconds (default 30, 0=none)\n"
                "  --top <N>           Limit displayed patterns\n"
                "  --locations        List individual diagnostic locations after the summary\n"
                "  --crate-status     Append compiler pass/fail status for every crate\n"
                "  --check-only       Skip C emission\n"
                "  --emit-partial     Check emitted C with clang, including after resolve errors\n"
                "  --runtime-dir <dir>  Runtime headers for clang (default detected from repo)\n"
                "  --no-dedup-loc     Count repeated diagnostics across invocations\n"
                "  -h, --help         Show this help\n", out);
}

/* Strict unsigned decimal, with no signs, whitespace or wrapping. */
static bool decimal(const char **cursor, size_t *value)
{
    const char *p = *cursor;
    size_t n = 0u;
    if (*p < '0' || *p > '9') return false;
    do {
        const size_t digit = (size_t)(*p - '0');
        if (n > (SIZE_MAX - digit) / 10u) return false;
        n = n * 10u + digit;
        ++p;
    } while (*p >= '0' && *p <= '9');
    *cursor = p;
    *value = n;
    return true;
}

static int options(int argc, char **argv, CensusOptions *opts)
{
    int i;
    for (i = 1; i < argc; ++i) {
        const char *arg = argv[i];
        if (strcmp(arg, "-h") == 0 || strcmp(arg, "--help") == 0) return 1;
        if (strcmp(arg, "--check-only") == 0) {
            opts->check_only = true;
        } else if (strcmp(arg, "--emit-partial") == 0) {
            opts->emit_partial = true;
        } else if (strcmp(arg, "--no-dedup-loc") == 0) {
            opts->dedup = false;
        } else if (strcmp(arg, "--locations") == 0) {
            opts->locations = true;
        } else if (strcmp(arg, "--crate-status") == 0) {
            opts->crate_status = true;
        } else if (i + 1 < argc) {
            const char *value = argv[++i];
            size_t n;
            if (strcmp(arg, "--mblaze") == 0 && *value != '\0') {
                opts->mblaze = value;
            } else if (strcmp(arg, "--workspace") == 0 && *value != '\0') {
                opts->workspace = value;
            } else if (strcmp(arg, "--runtime-dir") == 0 && *value != '\0') {
                opts->runtime_dir = value;
            } else if (decimal(&value, &n) && *value == '\0') {
                if (strcmp(arg, "--top") == 0) {
                    opts->top = n;
                } else if (strcmp(arg, "--jobs") == 0 && n > 0u) {
                    opts->jobs = n;
                } else if (strcmp(arg, "--max-errors") == 0 && n > 0u && n <= MB_DIAG_MAX_RECORDS) {
                    opts->max_errors = n;
                } else if (strcmp(arg, "--timeout") == 0) {
                    opts->timeout_sec = n;
                } else {
                    return -1;
                }
            } else {
                return -1;
            }
        } else {
            return -1;
        }
    }
    return 0;
}

static void *grow(void *items, size_t *cap, size_t need, size_t item_size)
{
    size_t new_cap = *cap == 0u ? 16u : *cap;
    void *next;
    while (new_cap < need) {
        if (new_cap > SIZE_MAX / 2u) return NULL;
        new_cap *= 2u;
    }
    if (new_cap > SIZE_MAX / item_size) return NULL;
    next = realloc(items, new_cap * item_size);
    if (next != NULL) *cap = new_cap;
    return next;
}

static char *join_path(const char *dir, const char *tail)
{
    const size_t a = strlen(dir);
    const size_t b = strlen(tail);
    char *path;
    if (b > SIZE_MAX - 2u || a > SIZE_MAX - 2u - b) return NULL;
    path = malloc(a + b + 2u);
    if (path == NULL) return NULL;
    memcpy(path, dir, a);
    path[a] = '/';
    memcpy(path + a + 1u, tail, b + 1u);
    return path;
}

/* Return true after removing one component; keep "/" as an ancestor. */
static bool parent_dir(char *path)
{
    char *slash = strrchr(path, '/');
    if (slash == path && slash[1] != '\0') {
        slash[1] = '\0';
    } else if (slash != NULL && slash != path) {
        *slash = '\0';
    } else if (slash == NULL && strcmp(path, ".") != 0 && *path != '\0') {
        (void)strcpy(path, ".");
    } else {
        return false;
    }
    return true;
}

static char *find_repo_file(const char *start, bool is_file, const char *rel)
{
    char *dir = strdup(start);
    if (dir == NULL) return NULL;
    if (is_file) (void)parent_dir(dir);
    do {
        char *path = join_path(dir, rel);
        if (path == NULL || access(path, R_OK) == 0) {
            free(dir);
            return path;
        }
        free(path);
    } while (parent_dir(dir));
    free(dir);
    return NULL;
}

static char *find_pal(const char *start, bool is_file)
{
    return find_repo_file(start, is_file, "tools/mblaze/runtime/blaze_sys_c99.rs");
}

static char *current_dir(void)
{
    size_t cap = 0u;
    char *dir = NULL;
    for (;;) {
        char *next = grow(dir, &cap, cap + 1u, 1u);
        if (next == NULL) break;
        dir = next;
        if (getcwd(dir, cap) != NULL) return dir;
        if (errno != ERANGE) break;
    }
    free(dir);
    return NULL;
}

static void free_crate(Crate *crate)
{
    free(crate->name);
    free(crate->lib_path);
    free(crate->pal_path);
}

static bool add_crate(Census *census, char *line)
{
    Crate crate = {0};
    const char *cursor = line;
    size_t ignored;
    char *path;
    char *end;
    if (!decimal(&cursor, &ignored) || strncmp(cursor, ": ", 2u) != 0) return false;
    cursor += 2;
    path = strstr(cursor, " (");
    if (path == NULL || path == cursor) return false;
    *path = '\0';
    path += 2;
    end = path + strlen(path);
    while (end > path && (end[-1] == '\n' || end[-1] == '\r')) --end;
    if (end <= path + 1 || end[-1] != ')') return false;
    end[-1] = '\0';

    crate.name = strdup(cursor);
    crate.lib_path = strdup(path);
    if (crate.name == NULL || crate.lib_path == NULL) {
        free_crate(&crate);
        return false;
    }
    if (strcmp(crate.name, "blaze_sys") == 0) {
        crate.pal_path = find_pal(path, true);
        if (crate.pal_path == NULL) {
            char *cwd = current_dir();
            if (cwd != NULL) crate.pal_path = find_pal(cwd, false);
            free(cwd);
        }
    }
    if (census->crate_count == census->crate_cap) {
        Crate *next = grow(census->crates, &census->crate_cap, census->crate_count + 1u, sizeof(crate));
        if (next == NULL) {
            free_crate(&crate);
            return false;
        }
        census->crates = next;
    }
    census->crates[census->crate_count++] = crate;
    return true;
}

static pid_t reap(pid_t pid, int *status)
{
    pid_t result;
    do {
        result = waitpid(pid, status, 0);
    } while (result < 0 && errno == EINTR);
    return result;
}

static bool discover(Census *census, const CensusOptions *opts)
{
    char *args[] = {(char *)opts->mblaze, "--workspace", (char *)opts->workspace, "--print-graph", NULL};
    int pipefd[2];
    pid_t pid;
    FILE *stream;
    bool ok = true;
    char *line = NULL;
    size_t cap = 0u;
    int status;
    if (pipe(pipefd) < 0) {
        perror("error census graph pipe");
        return false;
    }
    pid = fork();
    if (pid == 0) {
        (void)close(pipefd[0]);
        if (dup2(pipefd[1], STDOUT_FILENO) < 0) _exit(126);
        if (pipefd[1] != STDOUT_FILENO) (void)close(pipefd[1]);
        execv(opts->mblaze, args);
        perror(opts->mblaze);
        _exit(127);
    }
    (void)close(pipefd[1]);
    if (pid < 0) {
        perror("error census graph fork");
        (void)close(pipefd[0]);
        return false;
    }
    stream = fdopen(pipefd[0], "r");
    if (stream == NULL) {
        perror("error census graph fdopen");
        (void)close(pipefd[0]);
        ok = false;
    } else {
        while (getline(&line, &cap, stream) >= 0) {
            if (!add_crate(census, line)) {
                (void)fprintf(stderr, "error census: invalid graph row or allocation failure near %.120s\n", line);
                ok = false;
                break;
            }
        }
        if (ferror(stream) || (ok && !feof(stream))) {
            perror("error census graph read");
            ok = false;
        }
        (void)fclose(stream);
        free(line);
    }
    if (reap(pid, &status) < 0) {
        perror("error census graph waitpid");
        return false;
    }
    if (!WIFEXITED(status) || WEXITSTATUS(status) != 0) {
        if (WIFSIGNALED(status)) {
            (void)fprintf(stderr, "error census: graph discovery died by signal %d\n", WTERMSIG(status));
        } else {
            (void)fprintf(stderr, "error census: graph discovery exited with status %d\n", WEXITSTATUS(status));
        }
        return false;
    }
    if (census->crate_count == 0u) {
        (void)fputs("error census: graph discovery returned no crates\n", stderr);
        return false;
    }
    return ok;
}

static const char *stage_name(MbDiagStage stage)
{
    return stage == CENSUS_DRIVER_STAGE ? "driver" : mb_diag_stage_name(stage);
}

static unsigned int hex_digit(unsigned char c)
{
    if (c >= '0' && c <= '9') return (unsigned int)(c - '0');
    if (c >= 'a' && c <= 'f') return (unsigned int)(c - 'a') + 10u;
    if (c >= 'A' && c <= 'F') return (unsigned int)(c - 'A') + 10u;
    return 16u;
}

static void json_byte(char *out, size_t cap, size_t *n, unsigned int c)
{
    if (*n + 1u < cap) {
        out[*n] = (char)c;
        ++*n;
    }
}

/* Decode the strings emitted by mb_diag_print_jsonl, including control escapes. */
static bool json_string(const char **cursor, char *out, size_t cap)
{
    const char *p = *cursor;
    size_t n = 0u;
    if (*p++ != '"') return false;
    while (*p != '"') {
        unsigned int c = (unsigned char)*p++;
        if (c < 32u) return false;
        if (c == '\\') {
            c = (unsigned char)*p++;
            switch (c) {
                case '"': case '\\': case '/': break;
                case 'b': c = '\b'; break;
                case 'f': c = '\f'; break;
                case 'n': c = '\n'; break;
                case 'r': c = '\r'; break;
                case 't': c = '\t'; break;
                case 'u': {
                    size_t i;
                    c = 0u;
                    for (i = 0u; i < 4u; ++i) {
                        unsigned int digit = hex_digit((unsigned char)*p++);
                        if (digit >= 16u) return false;
                        c = (c << 4u) | digit;
                    }
                    /* Diagnostics are C strings and cannot contain embedded NUL. */
                    if (c == 0u || (c >= 0xd800u && c <= 0xdfffu)) return false;
                    if (c >= 0x800u) {
                        json_byte(out, cap, &n, 0xe0u | (c >> 12u));
                        json_byte(out, cap, &n, 0x80u | ((c >> 6u) & 0x3fu));
                        c = 0x80u | (c & 0x3fu);
                    } else if (c >= 0x80u) {
                        json_byte(out, cap, &n, 0xc0u | (c >> 6u));
                        c = 0x80u | (c & 0x3fu);
                    }
                    break;
                }
                default: return false;
            }
        }
        json_byte(out, cap, &n, c);
    }
    if (cap != 0u) out[n] = '\0';
    *cursor = p + 1;
    return true;
}

static const char *skip_space(const char *p)
{
    while (*p == ' ' || *p == '\t' || *p == '\r') ++p;
    return p;
}

static bool json_record(const char *line, MbDiagRecord *diag)
{
    enum {
        HAVE_STAGE = 1, HAVE_FILE = 2, HAVE_LINE = 4, HAVE_COL = 8, HAVE_MSG = 16,
        REQUIRED = HAVE_STAGE | HAVE_FILE | HAVE_LINE | HAVE_COL | HAVE_MSG
    };
    const char *p = skip_space(line);
    unsigned int fields = 0u;
    if (*p++ != '{') return false;
    for (;;) {
        char key[16];
        char *out = NULL;
        size_t cap = 0u;
        p = skip_space(p);
        if (!json_string(&p, key, sizeof(key))) return false;
        p = skip_space(p);
        if (*p++ != ':') return false;
        p = skip_space(p);
        if (strcmp(key, "stage") == 0) {
            char name[16];
            MbDiagStage stage;
            if (!json_string(&p, name, sizeof(name))) return false;
            for (stage = MB_DIAG_LEX; stage <= MB_DIAG_CLANG; ++stage) {
                if (strcmp(name, stage_name(stage)) == 0) break;
            }
            if (stage > MB_DIAG_CLANG) return false;
            diag->stage = stage;
            fields |= HAVE_STAGE;
        } else if (strcmp(key, "line") == 0 || strcmp(key, "col") == 0) {
            size_t n;
            if (!decimal(&p, &n) || n > UINT32_MAX) return false;
            if (strcmp(key, "line") == 0) {
                diag->line = (uint32_t)n;
                fields |= HAVE_LINE;
            } else {
                diag->col = (uint32_t)n;
                fields |= HAVE_COL;
            }
        } else {
            if (strcmp(key, "file") == 0) {
                out = diag->file;
                cap = sizeof(diag->file);
                fields |= HAVE_FILE;
            } else if (strcmp(key, "msg") == 0) {
                out = diag->raw_msg;
                cap = sizeof(diag->raw_msg);
                fields |= HAVE_MSG;
            } else if (strcmp(key, "key") == 0) {
                out = diag->normalized_key;
                cap = sizeof(diag->normalized_key);
            }
            if (!json_string(&p, out, cap)) return false;
        }
        p = skip_space(p);
        if (*p == '}') break;
        if (*p++ != ',') return false;
    }
    return fields == REQUIRED && *skip_space(p + 1) == '\0';
}

static void set_owner(Error *error, const char *fallback)
{
    const char *dir = strstr(error->diag.file, "/crates/");
    const char *end;
    size_t n;
    size_t i;
    if (dir != NULL) dir += sizeof("/crates/") - 1u;
    else if (strncmp(error->diag.file, "crates/", sizeof("crates/") - 1u) == 0) {
        dir = error->diag.file + sizeof("crates/") - 1u;
    }
    end = dir == NULL ? NULL : strchr(dir, '/');
    if (end == NULL || end == dir) {
        (void)snprintf(error->owner, sizeof(error->owner), "%.*s",
                       (int)sizeof(error->owner) - 1, fallback);
        return;
    }
    n = (size_t)(end - dir);
    if (n >= sizeof(error->owner)) n = sizeof(error->owner) - 1u;
    for (i = 0u; i < n; ++i) error->owner[i] = dir[i] == '-' ? '_' : dir[i];
    error->owner[n] = '\0';
}

static bool add_error(Census *census, Error *error, bool driver)
{
    if (census->error_count == census->error_cap) {
        Error *next = grow(census->errors, &census->error_cap, census->error_count + 1u, sizeof(*error));
        if (next == NULL) return false;
        census->errors = next;
    }
    if (error->diag.normalized_key[0] == '\0') {
        mb_diag_normalize(error->diag.raw_msg, error->diag.normalized_key, sizeof(error->diag.normalized_key));
    }
    if (driver) {
        (void)snprintf(error->owner, sizeof(error->owner), "%.*s",
                       (int)sizeof(error->owner) - 1, census->crates[error->crate_index].name);
    } else {
        set_owner(error, census->crates[error->crate_index].name);
    }
    census->errors[census->error_count++] = *error;
    return true;
}

static bool clang_record(const char *line, const char *lib_path, MbDiagRecord *diag)
{
    const char *p = line;
    while ((p = strchr(p, ':')) != NULL) {
        size_t row;
        size_t col;
        const char *location = ++p;
        if (!decimal(&location, &row) || row > UINT32_MAX || *location++ != ':' ||
            !decimal(&location, &col) || col > UINT32_MAX) continue;
        if (strncmp(location, ": error: ", sizeof(": error: ") - 1u) == 0) {
            location += sizeof(": error: ") - 1u;
        } else if (strncmp(location, ": fatal error: ", sizeof(": fatal error: ") - 1u) == 0) {
            location += sizeof(": fatal error: ") - 1u;
        } else {
            continue;
        }
        diag->stage = MB_DIAG_CLANG;
        diag->line = (uint32_t)row;
        diag->col = (uint32_t)col;
        (void)snprintf(diag->file, sizeof(diag->file), "%.*s",
                       (int)sizeof(diag->file) - 1, lib_path);
        (void)snprintf(diag->raw_msg, sizeof(diag->raw_msg), "%.*s",
                       (int)sizeof(diag->raw_msg) - 1, location);
        return true;
    }
    return false;
}

static bool process_line(Census *census, Worker *worker)
{
    Error error = {0};
    if (worker->line_len == 0u) return true;
    worker->line[worker->line_len] = '\0';
    if (worker->clang ? clang_record(worker->line, census->crates[worker->crate_index].lib_path,
                                    &error.diag)
                      : json_record(worker->line, &error.diag)) {
        error.crate_index = worker->crate_index;
        error.ordinal = worker->records++;
        if (!add_error(census, &error, false)) return false;
    } else if (worker->raw[0] == '\0' && *skip_space(worker->line) != '\0') {
        (void)snprintf(worker->raw, sizeof(worker->raw), "%.*s",
                       (int)sizeof(worker->raw) - 1, worker->line);
    }
    worker->line_len = 0u;
    return true;
}

static bool consume(Census *census, Worker *worker, const char *buf, size_t len)
{
    while (len > 0u) {
        const char *eol = memchr(buf, '\n', len);
        const size_t run = eol == NULL ? len : (size_t)(eol - buf);
        size_t need;
        if (worker->line_len > SIZE_MAX - run - 1u) return false;
        need = worker->line_len + run + 1u;
        if (need > worker->line_cap) {
            char *next = grow(worker->line, &worker->line_cap, need, 1u);
            if (next == NULL) return false;
            worker->line = next;
        }
        memcpy(worker->line + worker->line_len, buf, run);
        worker->line_len += run;
        if (eol == NULL) break;
        if (!process_line(census, worker)) return false;
        buf += run + 1u;
        len -= run + 1u;
    }
    return true;
}

static bool start_process(Worker *worker, struct pollfd *poll_fd, char *const *args,
                          size_t timeout_sec)
{
    int pipefd[2];
    pid_t pid;
    if (pipe(pipefd) < 0) {
        perror("error census worker pipe");
        return false;
    }
    /* Later workers must not inherit the parent's open pipe ends. */
    if (fcntl(pipefd[0], F_SETFD, FD_CLOEXEC) < 0) {
        perror("error census worker fcntl");
        (void)close(pipefd[0]);
        (void)close(pipefd[1]);
        return false;
    }
    if (timeout_sec != 0u && clock_gettime(CLOCK_MONOTONIC, &worker->start) != 0) {
        perror("error census worker start time");
        (void)close(pipefd[0]);
        (void)close(pipefd[1]);
        return false;
    }
    pid = fork();
    if (pid == 0) {
        int dev_null;
        (void)close(pipefd[0]);
        if (dup2(pipefd[1], STDERR_FILENO) < 0) _exit(126);
        if (pipefd[1] != STDERR_FILENO) (void)close(pipefd[1]);
        dev_null = open("/dev/null", O_WRONLY);
        if (dev_null < 0 || dup2(dev_null, STDOUT_FILENO) < 0) {
            perror("error census worker stdout");
            _exit(126);
        }
        if (dev_null != STDOUT_FILENO) (void)close(dev_null);
        if (worker->clang) {
            execvp(args[0], args);
        } else {
            execv(args[0], args);
        }
        perror(args[0]);
        _exit(127);
    }
    (void)close(pipefd[1]);
    if (pid < 0) {
        perror("error census worker fork");
        (void)close(pipefd[0]);
        return false;
    }
    worker->pid = pid;
    worker->phase_start_records = worker->records;
    worker->timed_out = false;
    worker->line_len = 0u;
    worker->raw[0] = '\0';
    poll_fd->fd = pipefd[0];
    return true;
}

static bool start_worker(Worker *worker, struct pollfd *poll_fd, const CensusOptions *opts,
                         const Census *census, size_t crate_index)
{
    const Crate *crate = &census->crates[crate_index];
    char max_errors[32];
    char *args[18];
    size_t argc = 0u;
    worker->crate_index = crate_index;
    worker->records = 0u;
    worker->clang = false;
    (void)snprintf(max_errors, sizeof(max_errors), "%zu", opts->max_errors);
    args[argc++] = (char *)opts->mblaze;
    args[argc++] = "--lib";
    if (crate->pal_path == NULL) {
        args[argc++] = "--workspace";
        args[argc++] = (char *)opts->workspace;
        args[argc++] = "--workspace-pkg";
        args[argc++] = crate->name;
    }
    args[argc++] = "--all-errors";
    args[argc++] = "--jsonl-errors";
    args[argc++] = "--max-errors";
    args[argc++] = max_errors;
    if (opts->check_only) {
        args[argc++] = "--check";
    } else {
        const char *output = "/dev/null";
        if (opts->emit_partial) {
            int fd;
            int n = snprintf(worker->tmp_c, sizeof(worker->tmp_c), "/tmp/mblaze_census_%jd_%zu.c",
                             (intmax_t)getpid(), crate_index);
            if (n < 0 || (size_t)n >= sizeof(worker->tmp_c)) {
                worker->tmp_c[0] = '\0';
                (void)fputs("error census: cannot format temporary path\n", stderr);
                return false;
            }
            fd = open(worker->tmp_c, O_WRONLY | O_CREAT | O_EXCL, 0600);
            if (fd < 0) {
                perror(worker->tmp_c);
                worker->tmp_c[0] = '\0';
                return false;
            }
            (void)close(fd);
            output = worker->tmp_c;
            args[argc++] = "--emit-partial";
        }
        args[argc++] = "-o";
        args[argc++] = (char *)output;
    }
    if (crate->pal_path != NULL) args[argc++] = crate->pal_path;
    args[argc] = NULL;
    return start_process(worker, poll_fd, args, opts->timeout_sec);
}

static bool start_clang(Worker *worker, struct pollfd *poll_fd, const CensusOptions *opts)
{
    char *args[] = {"clang", "-std=c99", "-fsyntax-only", "-ferror-limit=64", "-I",
                    (char *)opts->runtime_dir, worker->tmp_c, NULL};
    worker->clang = true;
    return start_process(worker, poll_fd, args, opts->timeout_sec);
}

static bool finish_worker(Census *census, Worker *worker, int status)
{
    Crate *crate = &census->crates[worker->crate_index];
    const char *program = worker->clang ? "clang" : "compiler";
    const bool passed = !worker->timed_out && WIFEXITED(status) && WEXITSTATUS(status) == 0;
    Error error = {0};
    worker->pid = 0;
    if (!worker->clang) {
        crate->compiler_passed = passed;
    }
    if (!process_line(census, worker)) return false;
    if (passed) {
        if (worker->clang) {
            ++census->clang_passing;
        } else {
            ++census->passing;
        }
        return true;
    }
    if (worker->timed_out) {
        (void)snprintf(error.diag.raw_msg, sizeof(error.diag.raw_msg), "%s timed out", program);
    } else if (WIFSIGNALED(status)) {
        (void)snprintf(error.diag.raw_msg, sizeof(error.diag.raw_msg), "%s died by signal %d",
                       program, WTERMSIG(status));
    } else if (worker->records != worker->phase_start_records) {
        return true;
    } else if (worker->raw[0] != '\0') {
        (void)snprintf(error.diag.raw_msg, sizeof(error.diag.raw_msg), "%s", worker->raw);
    } else {
        (void)snprintf(error.diag.raw_msg, sizeof(error.diag.raw_msg), "%s exited with status %d",
                       program, WEXITSTATUS(status));
    }
    error.crate_index = worker->crate_index;
    error.ordinal = worker->records;
    error.diag.stage = CENSUS_DRIVER_STAGE;
    (void)snprintf(error.diag.file, sizeof(error.diag.file), "%.*s",
                   (int)sizeof(error.diag.file) - 1, crate->lib_path);
    return add_error(census, &error, true);
}

static bool remove_output(Worker *worker)
{
    if (worker->tmp_c[0] == '\0') return true;
    if (unlink(worker->tmp_c) < 0 && errno != ENOENT) {
        perror(worker->tmp_c);
        return false;
    }
    worker->tmp_c[0] = '\0';
    return true;
}

static bool run_workers(Census *census, const CensusOptions *opts)
{
    const size_t jobs = opts->jobs < census->crate_count ? opts->jobs : census->crate_count;
    Worker *workers;
    struct pollfd *poll_fds;
    size_t i;
    size_t launched = 0u;
    size_t finished = 0u;
    bool ok = false;

    if ((size_t)(nfds_t)jobs != jobs || jobs > SIZE_MAX / sizeof(*workers) ||
        jobs > SIZE_MAX / sizeof(*poll_fds)) {
        (void)fputs("error census: too many worker slots\n", stderr);
        return false;
    }
    workers = calloc(jobs, sizeof(*workers));
    poll_fds = calloc(jobs, sizeof(*poll_fds));
    if (workers == NULL || poll_fds == NULL) {
        (void)fputs("error census: cannot allocate worker slots\n", stderr);
        free(workers);
        free(poll_fds);
        return false;
    }
    for (i = 0u; i < jobs; ++i) {
        workers[i].line = NULL;
        poll_fds[i].fd = -1;
        poll_fds[i].events = POLLIN;
    }

    while (finished < census->crate_count) {
        int ready;
        int poll_timeout = -1;
        for (i = 0u; i < jobs && launched < census->crate_count; ++i) {
            if (workers[i].pid != 0) continue;
            if (!start_worker(&workers[i], &poll_fds[i], opts, census, launched)) goto done;
            ++launched;
        }
        for (i = 0u; i < jobs; ++i) {
            if (workers[i].pid != 0 && poll_fds[i].fd < 0) {
                poll_timeout = 50;
                break;
            }
        }
        if (opts->timeout_sec > 0u && (poll_timeout < 0 || poll_timeout > 250)) {
            poll_timeout = 250;
        }
        do {
            ready = poll(poll_fds, (nfds_t)jobs, poll_timeout);
        } while (ready < 0 && errno == EINTR);
        if (ready < 0) {
            perror("error census poll");
            goto done;
        }
        if (opts->timeout_sec > 0u) {
            struct timespec now_ts;
            if (clock_gettime(CLOCK_MONOTONIC, &now_ts) != 0) {
                perror("error census worker elapsed time");
                goto done;
            }
            for (i = 0u; i < jobs; ++i) {
                const struct timespec *start = &workers[i].start;
                uintmax_t elapsed;
                if (workers[i].pid == 0 || workers[i].timed_out) continue;
                if (now_ts.tv_sec <= start->tv_sec) continue;
                /* Subtract in the unsigned domain before discounting a partial second. */
                elapsed = (uintmax_t)now_ts.tv_sec - (uintmax_t)start->tv_sec;
                if (now_ts.tv_nsec < start->tv_nsec) --elapsed;
                if (elapsed >= opts->timeout_sec) {
                    workers[i].timed_out = true;
                    (void)kill(workers[i].pid, SIGKILL);
                    if (poll_fds[i].fd >= 0) {
                        (void)close(poll_fds[i].fd);
                        poll_fds[i].fd = -1;
                    }
                }
            }
        }
        for (i = 0u; i < jobs; ++i) {
            char buf[8192];
            ssize_t n;
            /* The timeout pass can close a pipe reported ready by poll. */
            if (poll_fds[i].fd < 0 || poll_fds[i].revents == 0) continue;
            do {
                n = read(poll_fds[i].fd, buf, sizeof(buf));
            } while (n < 0 && errno == EINTR);
            if (n < 0) {
                perror("error census worker read");
                goto done;
            }
            if (n == 0) {
                (void)close(poll_fds[i].fd);
                poll_fds[i].fd = -1;
            } else if (!consume(census, &workers[i], buf, (size_t)n)) {
                (void)fputs("error census: could not allocate worker diagnostics\n", stderr);
                goto done;
            }
        }
        /* EOF can precede process exit. Keep draining the other workers. */
        for (i = 0u; i < jobs; ++i) {
            int status;
            pid_t result;
            if (workers[i].pid == 0 || poll_fds[i].fd >= 0) continue;
            do {
                result = waitpid(workers[i].pid, &status, WNOHANG);
            } while (result < 0 && errno == EINTR);
            if (result < 0) {
                perror("error census worker waitpid");
                goto done;
            }
            if (result == 0) continue;
            if (!finish_worker(census, &workers[i], status)) {
                (void)fputs("error census: could not finalize worker diagnostics\n", stderr);
                goto done;
            }
            if (!workers[i].clang && !workers[i].timed_out && workers[i].tmp_c[0] != '\0') {
                struct stat output;
                if (stat(workers[i].tmp_c, &output) == 0) {
                    if (output.st_size > 0) {
                        ++census->emitted;
                        if (!start_clang(&workers[i], &poll_fds[i], opts)) goto done;
                        continue;
                    }
                } else if (errno != ENOENT) {
                    perror(workers[i].tmp_c);
                    goto done;
                }
            }
            if (!remove_output(&workers[i])) goto done;
            ++finished;
        }
    }
    ok = true;

done:
    /* Close every reader before reaping after a census infrastructure error. */
    for (i = 0u; i < jobs; ++i) {
        if (poll_fds[i].fd >= 0) (void)close(poll_fds[i].fd);
    }
    for (i = 0u; i < jobs; ++i) {
        int status;
        if (workers[i].pid != 0) (void)reap(workers[i].pid, &status);
        if (!remove_output(&workers[i])) ok = false;
        free(workers[i].line);
    }
    free(poll_fds);
    free(workers);
    return ok;
}

static int size_order(size_t a, size_t b)
{
    return (a > b) - (a < b);
}

static int location_order(const Error *a, const Error *b)
{
    int order = size_order((size_t)a->diag.stage, (size_t)b->diag.stage);
    if (order == 0) order = strcmp(a->diag.file, b->diag.file);
    if (order == 0) order = size_order(a->diag.line, b->diag.line);
    if (order == 0) order = size_order(a->diag.col, b->diag.col);
    if (order == 0) order = strcmp(a->diag.raw_msg, b->diag.raw_msg);
    return order;
}

static int location_compare(const void *va, const void *vb)
{
    const Error *a = va;
    const Error *b = vb;
    const int order = location_order(a, b);
    return order == 0 ? size_order(a->crate_index, b->crate_index) : order;
}

static int discovery_order(const Error *a, const Error *b)
{
    const int order = size_order(a->crate_index, b->crate_index);
    return order == 0 ? size_order(a->ordinal, b->ordinal) : order;
}

static int pattern_order(const Error *a, const Error *b)
{
    const int order = size_order((size_t)a->diag.stage, (size_t)b->diag.stage);
    return order == 0 ? strcmp(a->diag.normalized_key, b->diag.normalized_key) : order;
}

static int pattern_compare(const void *va, const void *vb)
{
    const Error *a = va;
    const Error *b = vb;
    int order = pattern_order(a, b);
    if (order == 0) order = strcmp(a->owner, b->owner);
    return order == 0 ? location_compare(a, b) : order;
}

static int ranking_compare(const void *va, const void *vb)
{
    const Bucket *a = va;
    const Bucket *b = vb;
    int order = size_order(b->count, a->count);
    if (order == 0) order = size_order(b->crate_count, a->crate_count);
    return order == 0 ? pattern_order(a->example, b->example) : order;
}

static void dedup_locations(Census *census)
{
    size_t i;
    size_t unique = 1u;
    if (census->error_count < 2u) return;
    qsort(census->errors, census->error_count, sizeof(*census->errors), location_compare);
    for (i = 1u; i < census->error_count; ++i) {
        if (location_order(&census->errors[unique - 1u], &census->errors[i]) != 0) {
            census->errors[unique++] = census->errors[i];
        }
    }
    census->error_count = unique;
}

static void print_cell(const char *text)
{
    while (*text != '\0') {
        const unsigned char c = (unsigned char)*text++;
        (void)putchar(c < 32u || c == 127u ? ' ' : (int)c);
    }
}

static bool summarize(Census *census, const CensusOptions *opts)
{
    Bucket *buckets = NULL;
    size_t bucket_count = 0u;
    size_t i;
    if (opts->dedup) dedup_locations(census);
    if (census->error_count > 0u) {
        buckets = calloc(census->error_count, sizeof(*buckets));
        if (buckets == NULL) {
            (void)fputs("error census: could not allocate ranked buckets\n", stderr);
            return false;
        }
        qsort(census->errors, census->error_count, sizeof(*census->errors), pattern_compare);
        for (i = 0u; i < census->error_count; ++i) {
            const Error *error = &census->errors[i];
            Bucket *bucket;
            if (i == 0u || pattern_order(error, &census->errors[i - 1u]) != 0) {
                bucket = &buckets[bucket_count++];
                bucket->example = error;
            } else {
                bucket = &buckets[bucket_count - 1u];
            }
            if (bucket->count == 0u || strcmp(error->owner, census->errors[i - 1u].owner) != 0) {
                ++bucket->crate_count;
            }
            if (discovery_order(error, bucket->example) < 0) bucket->example = error;
            ++bucket->count;
        }
        qsort(buckets, bucket_count, sizeof(*buckets), ranking_compare);
    }

    (void)printf("Total crates: %zu | Passing crates: %zu | Failing crates: %zu | %s: %zu | Unique patterns: %zu",
                 census->crate_count, census->passing, census->crate_count - census->passing,
                 opts->dedup ? "Total unique errors" : "Total errors", census->error_count, bucket_count);
    if (opts->emit_partial && !opts->check_only) {
        (void)printf(" | Crates emitting C: %zu | Crates passing clang: %zu",
                     census->emitted, census->clang_passing);
    }
    (void)putchar('\n');
    (void)puts("COUNT | CRATES | STAGE   | NORMALIZED ERROR PATTERN | EXAMPLE (crate file:line)");
    for (i = 0u; i < bucket_count && i < opts->top; ++i) {
        const Bucket *bucket = &buckets[i];
        const Error *example = bucket->example;
        (void)printf("%5zu | %6zu | %-7s | ", bucket->count, bucket->crate_count, stage_name(example->diag.stage));
        print_cell(example->diag.normalized_key);
        (void)fputs(" | ", stdout);
        print_cell(example->owner);
        (void)putchar(' ');
        print_cell(example->diag.file);
        (void)printf(":%" PRIu32 " ", example->diag.line);
        print_cell(example->diag.raw_msg);
        (void)putchar('\n');
    }
    free(buckets);
    if (opts->locations) {
        for (i = 0u; i < census->error_count; ++i) {
            const MbDiagRecord *diag = &census->errors[i].diag;
            print_cell(diag->file);
            (void)printf(":%" PRIu32 ":%" PRIu32 ": %s error: ",
                         diag->line, diag->col, stage_name(diag->stage));
            print_cell(diag->raw_msg);
            (void)putchar('\n');
        }
    }
    if (opts->crate_status) {
        for (i = 0u; i < census->crate_count; ++i) {
            const Crate *crate = &census->crates[i];
            (void)fputs(crate->compiler_passed ? "CRATE PASS " : "CRATE FAIL ", stdout);
            print_cell(crate->name);
            (void)putchar('\n');
        }
    }
    return true;
}

static char *find_runtime(const Census *census, const CensusOptions *opts)
{
    static const char header[] = "tools/mblaze/runtime/mblaze_rt.h";
    char *path = find_repo_file(opts->workspace, false, header);
    if (path == NULL) {
        char *cwd = current_dir();
        if (cwd != NULL) path = find_repo_file(cwd, false, header);
        free(cwd);
    }
    if (path == NULL) path = find_repo_file(census->crates[0].lib_path, true, header);
    if (path != NULL) (void)parent_dir(path);
    return path;
}

int main(int argc, char **argv)
{
    CensusOptions opts = {
        .mblaze = "/tmp/mblaze", .workspace = ".", .jobs = 8u,
        .max_errors = MB_DIAG_DEFAULT_CAP, .top = SIZE_MAX, .timeout_sec = 30u, .dedup = true
    };
    Census census = {0};
    char *runtime_dir = NULL;
    size_t i;
    bool ok;
    const int parsed = options(argc, argv, &opts);
    if (parsed != 0) {
        if (parsed < 0) (void)fputs("error census: invalid command-line arguments\n", stderr);
        usage(parsed < 0 ? stderr : stdout);
        return parsed < 0 ? 1 : 0;
    }

    ok = discover(&census, &opts);
    if (ok && opts.emit_partial && !opts.check_only && opts.runtime_dir == NULL) {
        runtime_dir = find_runtime(&census, &opts);
        if (runtime_dir == NULL) {
            (void)fputs("error census: cannot find runtime headers, specify --runtime-dir\n", stderr);
            ok = false;
        }
        opts.runtime_dir = runtime_dir;
    }
    ok = ok && run_workers(&census, &opts) && summarize(&census, &opts);
    for (i = 0u; i < census.crate_count; ++i) free_crate(&census.crates[i]);
    free(census.crates);
    free(census.errors);
    free(runtime_dir);
    return ok ? 0 : 1;
}
