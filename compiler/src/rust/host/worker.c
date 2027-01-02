// Only the parent supplies paths. Keep script variables out of dyld's startup environment.
#include <dlfcn.h>
#include <libproc.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <unistd.h>

extern char **environ;
extern int sandbox_init_with_parameters(const char *, unsigned long long, const char **, char **);
extern int sandbox_check(pid_t, const char *, int, ...);
extern const int SANDBOX_CHECK_NO_REPORT;

// The system limits the processes of a user, not of a guest, and other work of this user starts some too. So the
// limit leaves room for that work, and the supervisor counts the guest's own. A guest whose probe could not start
// takes that for an answer. So a run that came near the limit does not count.
enum { ROOM = 256, TOOL_ROOM = 256, NEAR = 64, MAX_PROCESSES = 1024 };

enum { RUN_NAME = 64 };

// How a worker ends: `Status` in bounds.zig.
enum {
    DONE = 0, ARGUMENTS = 64, PREPARATION = 65, DIRECTORY = 66, CONFINEMENT = 67, VARIABLE = 68, IMAGE = 69,
    ENTRY = 70, SUPERVISOR = 71, FAILED = 72, CLOCK = 73, MEMORY = 74, BUSY = 75, PROCESSES = 76,
    TOOL_KILLED = 77, PROCESSOR = 78, FILE_SIZE = 79,
};

// The driver gives them, because this file is in the key of every answer and a run that ended well ends the same under
// any other limit. Their order is that of `Bounds` in bounds.zig. FILES is here, because a guest that cannot open one
// more file goes on without it.
struct bounds {
    unsigned long long cpu_s, file_bytes, wall_s, all_s, memory_bytes, processes, awaited_bytes, spare_bytes;
};
enum { FILES = 64, TOOL_FILES = 1024 };

// `protocol` in bounds.zig.
static const char protocol[] =
    "blaze-host-worker 1 reads cpu_s file_bytes wall_s all_s memory_bytes processes awaited_bytes spare_bytes"
    " +exec +exec-read +home +library +stdin +tool +tools and ends with done=0 arguments=64 preparation=65"
    " directory=66 confinement=67 variable=68 image=69 entry=70 supervisor=71 failed=72 clock=73 memory=74 busy=75"
    " processes=76 tool_killed=77 processor=78 file_size=79\n";

static int bounded(const char *text, struct bounds *b) {
    int end = 0;
    return sscanf(text, "%llu,%llu,%llu,%llu,%llu,%llu,%llu,%llu%n",
        &b->cpu_s, &b->file_bytes, &b->wall_s, &b->all_s, &b->memory_bytes, &b->processes,
        &b->awaited_bytes, &b->spare_bytes, &end) == 8 &&
        !text[end] && b->processes >= 1 && b->processes <= MAX_PROCESSES && b->awaited_bytes <= b->memory_bytes;
}

static pid_t pids[32768];
static int processes(void) { return proc_listpids(PROC_UID_ONLY, getuid(), pids, sizeof(pids)) / (int)sizeof(pid_t); }

static int limit(int kind, rlim_t value) {
    struct rlimit bounds = {value, value};
    return setrlimit(kind, &bounds);
}

// The pinned C toolchain runs for a script as a guest of its own.
static int is_tool(int argc, char **argv) { return argc > 6 && !strcmp(argv[4], "+tool"); }

static int inside_store(const char *store, const char *path) {
    const size_t n = strlen(store);
    if (n == 0 || strncmp(path, store, n) != 0 || path[n] != '/' || !path[n + 1]) return 0;
    for (const char *p = path + n + 1; *p;) {
        const char *slash = strchr(p, '/');
        const size_t len = slash ? (size_t)(slash - p) : strlen(p);
        if (len == 0 || (len == 1 && p[0] == '.') || (len == 2 && p[0] == '.' && p[1] == '.')) return 0;
        p = slash ? slash + 1 : p + len;
        if (slash && !*p) return 0;
    }
    return 1;
}

static int valid_home(const char *path) {
    if (!path || path[0] != '/' || !path[1]) return 0;
    for (const char *p = path + 1; *p;) {
        const char *slash = strchr(p, '/');
        const size_t len = slash ? (size_t)(slash - p) : strlen(p);
        if (len == 0 || (len == 1 && p[0] == '.') || (len == 2 && p[0] == '.' && p[1] == '.')) return 0;
        p = slash ? slash + 1 : p + len;
        if (slash && !*p) return 0;
    }
    return 1;
}

static int overlaps(const char *a, const char *b) {
    const size_t na = strlen(a), nb = strlen(b);
    if (na == nb) return !strcmp(a, b);
    if (na > nb) return !strncmp(a, b, nb) && a[nb] == '/';
    return !strncmp(b, a, na) && b[na] == '/';
}

static int guest(int argc, char **argv, const struct bounds *b) {
    const int tool = is_tool(argc, argv);
    if (limit(RLIMIT_CORE, 0) || limit(RLIMIT_CPU, b->cpu_s) ||
        limit(RLIMIT_FSIZE, b->file_bytes) || limit(RLIMIT_NOFILE, tool ? TOOL_FILES : FILES)) {
        perror("setrlimit");
        return PREPARATION;
    }
    const char *cwd = tool ? argv[6] : argv[2];
    if (chdir(cwd)) {
        perror(cwd);
        return DIRECTORY;
    }
    // Options come before the roots. "+exec" runs IMAGE as a program,
    // "+library" also lets it open one named library. "+tools SHIMS PRIVATE" also lets it start the programs
    // in SHIMS, which only write a request to PRIVATE/ask and wait for
    // PRIVATE/answer, and "+exec-read DIR" after it lets the script start programs in immutable dependency
    // directories. "+home DIR" grants a non-executable per-run home/cache scratch directory and sets HOME and
    // XDG_CACHE_HOME. "+tool CACHE CWD" runs IMAGE with the arguments after "--"; it may start itself again.
    int first = 4, program = 0;
    const char *library = argv[1], *shims = NULL, *private = NULL, *store = NULL, *home = NULL;
    if (tool) {
        program = 1;
        store = argv[5];
        first = 7;
        if (first < argc && !strcmp(argv[first], "+stdin")) {
            if (first + 1 >= argc || !inside_store(store, argv[first + 1])) return ARGUMENTS;
            first += 2;
        }
        if (first < argc && argv[first][0] == '+') return ARGUMENTS;
    } else if (first < argc && !strcmp(argv[first], "+exec")) {
        program = 1;
        first++;
        if (first + 1 < argc && !strcmp(argv[first], "+library")) {
            library = argv[first+1];
            first += 2;
            if (first < argc && !strcmp(argv[first], "+tools")) return ARGUMENTS;
        }
        if (first + 2 < argc && !strcmp(argv[first], "+tools")) {
            shims = argv[first+1];
            private = argv[first+2];
            first += 3;
        }
    }
    // Never NULL: the profile names every parameter's path only where it is granted.
    const char *none = argv[1];
    enum { FIXED = 18 };
    char ask[4096], run[RUN_NAME];
    if (!getenv("RUN") || snprintf(run, sizeof(run), "%s", getenv("RUN")) >= (int)sizeof(run) ||
        unsetenv("RUN")) return PREPARATION;
    if (snprintf(ask, sizeof(ask), "%s/ask", private ? private : none) >= (int)sizeof(ask)) return ARGUMENTS;
    // Every root is an argument, so no fixed number bounds them. The guest is replaced before it could free this.
    enum { ROOT = 256, RULES = 4096 };
    const size_t room = RULES + (size_t)argc * ROOT;
    const char **params = calloc(FIXED+1+2*(size_t)argc, sizeof(*params));
    char (*names)[16] = calloc(argc, sizeof(*names)), *profile = malloc(room);
    if (!params || !names || !profile) return PREPARATION;
    const char *fixed[FIXED] = {"IMAGE", argv[1], "SOURCE", argv[2], "OUT", argv[3], "LIBRARY", library,
        "SHIMS", shims ? shims : none, "PRIVATE", private ? private : none, "CACHE", store ? store : none, "ASK", ask, "RUN", run};
    memcpy(params, fixed, sizeof(fixed));
    strcpy(profile,
        "(version 1)(deny default)"
        "(allow file-read* (subpath (param \"SOURCE\")) (subpath (param \"OUT\")) (literal (param \"IMAGE\")))"
        "(allow file-map-executable (literal (param \"IMAGE\")))"
        "(allow file-write* (subpath (param \"OUT\")))"
        // Nothing has this name. It marks the processes of this run: see `ours`.
        "(allow mach-lookup (global-name (param \"RUN\")))");
    // Both programs start confined: exec keeps the profile, and a fork cannot
    // reach any other executable. The loader needs its own files and nothing else.
    if (program) strcat(profile,
        "(allow process-exec (literal (param \"IMAGE\")))"
        "(allow file-read* (literal \"/usr/lib/dyld\") (literal \"/\") (literal \"/dev/null\"))"
        "(allow file-write-data (literal \"/dev/null\"))"
        // std aligns its stack guard to the page size.
        "(allow sysctl-read (sysctl-name \"hw.pagesize_compat\") (sysctl-name \"hw.pagesize\"))");
    if (shims || tool) strcat(profile, "(allow process-fork)");
    if (shims) strcat(profile,
        "(allow process-exec file-read* file-map-executable (subpath (param \"SHIMS\")))"
        // What the script compiled there. The system resolves the path before it asks, and the program keeps this
        // profile. A program with the rights of another user is none of the script's.
        "(allow process-exec (subpath (param \"OUT\")))"
        "(deny process-exec (require-all (subpath (param \"OUT\")) (require-any (file-mode #o4000) (file-mode #o2000))))"
        // libsodium's own tests open them. getentropy, which no profile refuses, gives the same bytes without a file.
        "(allow file-read* (literal \"/dev/urandom\") (literal \"/dev/random\"))"
        "(allow file-read* (subpath (param \"PRIVATE\")))"
        "(allow file-write* (require-all (subpath (param \"ASK\")) (vnode-type REGULAR-FILE)))");
    // Zig looks its own path up, which reads the attributes of every parent.
    if (tool) strcat(profile,
        "(allow file-read* file-write* (subpath (param \"CACHE\")))"
        "(allow file-read-metadata (path-ancestors (param \"IMAGE\")) (path-ancestors (param \"SOURCE\")) (path-ancestors (param \"OUT\")) (path-ancestors (param \"CACHE\")))");
    if (library != argv[1]) strcat(profile, "(allow file-read* file-map-executable (literal (param \"LIBRARY\")))");
    size_t pos = strlen(profile);
    int dep = 0;
    if (shims) {
        while (first < argc && !strcmp(argv[first], "+exec-read")) {
            if (first + 1 >= argc || argv[first+1][0] != '/' || !argv[first+1][1]) return ARGUMENTS;
            snprintf(names[dep], sizeof(names[dep]), "EXEC%d", dep);
            params[FIXED+2*dep] = names[dep];
            params[FIXED+1+2*dep] = argv[first+1];
            int n = snprintf(profile+pos, room-pos,
                             "(allow file-read* process-exec file-map-executable (subpath (param \"%s\")))"
                             "(deny process-exec (require-all (subpath (param \"%s\")) (require-any (file-mode #o4000) (file-mode #o2000))))",
                             names[dep], names[dep]);
            if (n < 0 || (size_t)n >= room-pos) return ARGUMENTS;
            pos += n;
            dep++;
            first += 2;
        }
    } else if (first < argc && !strcmp(argv[first], "+exec-read")) {
        return ARGUMENTS;
    }
    if (!tool && first < argc && !strcmp(argv[first], "+home")) {
        if (first + 1 >= argc || !valid_home(argv[first+1])) return ARGUMENTS;
        home = argv[first+1];
        if (overlaps(home, argv[1]) || overlaps(home, argv[2]) || overlaps(home, argv[3])) return ARGUMENTS;
        if (library != argv[1] && overlaps(home, library)) return ARGUMENTS;
        if (shims && overlaps(home, shims)) return ARGUMENTS;
        if (private && overlaps(home, private)) return ARGUMENTS;
        for (int i = 0; i < dep; i++) if (overlaps(home, params[FIXED+1+2*i])) return ARGUMENTS;
        params[FIXED+2*dep] = "HOME";
        params[FIXED+1+2*dep] = home;
        int n = snprintf(profile+pos, room-pos, "(allow file-read* file-write* (subpath (param \"HOME\")))");
        if (n < 0 || (size_t)n >= room-pos) return ARGUMENTS;
        pos += n;
        dep++;
        first += 2;
    }
    if (!tool && first < argc && (!strcmp(argv[first], "+exec") || !strcmp(argv[first], "+tools") ||
        !strcmp(argv[first], "+library") || !strcmp(argv[first], "+exec-read") || !strcmp(argv[first], "+home"))) {
        return ARGUMENTS;
    }
    while (first < argc && argv[first][0] == '/') {
        if (home && overlaps(home, argv[first])) return ARGUMENTS;
        snprintf(names[dep], sizeof(names[dep]), "DEP%d", dep);
        params[FIXED+2*dep] = names[dep];
        params[FIXED+1+2*dep] = argv[first++];
        int n = snprintf(profile+pos, room-pos,
                         "(allow file-read* (subpath (param \"%s\")))", names[dep]);
        if (n < 0 || (size_t)n >= room-pos) return ARGUMENTS;
        pos += n;
        dep++;
    }
    if (first < argc && (!strcmp(argv[first], "+exec-read") || !strcmp(argv[first], "+home"))) return ARGUMENTS;
    // The last rule that fits decides, so this one stands after all that allow writing.
    int denied = snprintf(profile+pos, room-pos, "(deny file-write-setugid)");
    if (denied < 0 || (size_t)denied >= room-pos) return ARGUMENTS;
    // The guest shall not see this variable, with or without tools.
    const char *most = getenv("MOST");
    if (!most || ((shims || tool) && limit(RLIMIT_NPROC, atoi(most))) || unsetenv("MOST")) return PREPARATION;
    char *reason = NULL;
    if (sandbox_init_with_parameters(profile, 0, params, &reason)) {
        fprintf(stderr, "sandbox_init: %s\n", reason ? reason : "failed");
        return CONFINEMENT;
    }
    int last = first;
    for (; last < argc && !(tool && !strcmp(argv[last], "--")); last++) {
        if (putenv(argv[last])) return VARIABLE;
    }
    if (!tool && (setenv("CARGO_MANIFEST_DIR", argv[2], 1) || setenv("OUT_DIR", argv[3], 1))) return VARIABLE;
    if (!tool && home) {
        char cache[4096];
        if (snprintf(cache, sizeof(cache), "%s/cache", home) >= (int)sizeof(cache) ||
            setenv("HOME", home, 1) || setenv("XDG_CACHE_HOME", cache, 1)) return VARIABLE;
    }
    if (private && setenv("BLAZE_TOOLS", private, 1)) return VARIABLE;
    if (program) {
        // The loader reads this environment, so it must not carry loader variables.
        for (char **v = environ; *v; v++) if (!strncmp(*v, "DYLD_", 5)) return VARIABLE;
        if (shims) {
            char parents[4096];
            if (snprintf(parents, sizeof(parents), "%s/libblaze-host-parents.dylib", shims) >= (int)sizeof(parents) ||
                setenv("DYLD_INSERT_LIBRARIES", parents, 1)) return VARIABLE;
        }
        char *alone[] = {argv[1], NULL};
        if (tool && last == argc) return ARGUMENTS;
        char **args = tool ? argv + last : alone;
        args[0] = argv[1];
        execv(argv[1], args);
        perror(argv[1]);
        return IMAGE;
    }
    void *image = dlopen(argv[1], RTLD_NOW | RTLD_LOCAL);
    if (!image) {
        fprintf(stderr, "%s\n", dlerror());
        return IMAGE;
    }
    int (*entry)(void) = dlsym(image, "blaze_entry");
    if (!entry) return ENTRY;
    return entry();
}

#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <spawn.h>
#include <sys/event.h>
#include <sys/sysctl.h>
#include <sys/wait.h>
#include <time.h>
#include <mach/clock_types.h>
#include <mach/mach_time.h>

// A process can leave its group and its parent, but never its profile, and that has the name of the run. A process
// without a profile may look up every name, so the second question tells it apart. -1: it is ending.
static int ours(pid_t pid, const char *run) {
    enum { GLOBAL_NAME = 2 };
    int named = sandbox_check(pid, "mach-lookup", GLOBAL_NAME | SANDBOX_CHECK_NO_REPORT, run);
    if (named) return named < 0 ? -1 : 0;
    int all = sandbox_check(pid, "mach-lookup", GLOBAL_NAME | SANDBOX_CHECK_NO_REPORT, "blaze.run.none");
    return all < 0 ? -1 : all;
}

enum { PIDS = 100000 };
// By process id: the round that saw it last, whether it is ours, and the processor time it had.
static struct { uint32_t round; int ours; uint64_t cpu; } known[PIDS];
static uint32_t round_;
struct sum { int user, own; uint64_t memory, cpu; };

// `cpu` grows over the rounds, so it holds what has ended. A process keeps its answer while it lives.
static int count(pid_t root, const char *run, struct sum *sum) {
    sum->user = processes();
    sum->own = 0;
    sum->memory = 0;
    if (sum->user <= 0) return SUPERVISOR;
    round_++;
    for (int i = 0; i < sum->user; i++) {
        const pid_t pid = pids[i];
        if (pid <= 0 || pid >= PIDS) continue;
        if (known[pid].round != round_ - 1 || known[pid].ours < 0) {
            known[pid].ours = !run ? 0 : pid == root ? 1 : ours(pid, run);
            known[pid].cpu = 0;
        }
        known[pid].round = round_;
        if (known[pid].ours <= 0) continue;
        struct proc_taskinfo info;
        if (proc_pidinfo(pid, PROC_PIDTASKINFO, 0, &info, sizeof(info)) != sizeof(info)) {
            if (errno != ESRCH) return SUPERVISOR;
            continue;
        }
        sum->own++;
        sum->memory += info.pti_resident_size;
        const uint64_t cpu = info.pti_total_user + info.pti_total_system;
        if (cpu > known[pid].cpu) sum->cpu += cpu - known[pid].cpu;
        known[pid].cpu = cpu;
    }
    return 0;
}

// Asks again before each signal, so an id that the system gave to another process is safe. One that forks while
// we look is seen in the next round, so only two empty ones end this.
static int clear(const char *run) {
    for (int empty = 0, rounds = 0; empty < 2; rounds++) {
        if (rounds == 2000) return SUPERVISOR;
        int alive = 0;
        for (int i = 0, n = processes(); i < n; i++) if (pids[i] > 0 && ours(pids[i], run) == 1) {
            alive = 1;
            kill(pids[i], SIGKILL);
        }
        empty = alive ? 0 : empty + 1;
        if (alive) usleep(1000);
    }
    return 0;
}

// Of this Mac, as the system counts it before it stops programs. All of it if the system does not say.
static uint64_t available(void) {
    int level;
    uint64_t all;
    size_t n = sizeof(level), m = sizeof(all);
    if (sysctlbyname("kern.memorystatus_level", &level, &n, NULL, 0) || level < 0 || level > 100 ||
        sysctlbyname("hw.memsize", &all, &m, NULL, 0)) return UINT64_MAX;
    return (uint64_t)((__uint128_t)all * level / 100);
}

// Beyond what the person's own programs keep. As in linux_worker.zig: every guest counts with what it holds now.
static uint64_t ready_bytes(uint64_t spare_bytes) {
    const uint64_t free_bytes = available();
    return free_bytes > spare_bytes ? free_bytes - spare_bytes : 0;
}

// The driver takes a request away once its answer is there. A half-written one has no such name yet.
static int asking(const char *ask) {
    DIR *dir = opendir(ask);
    if (!dir) return 0;
    int found = 0;
    for (struct dirent *e; !found && (e = readdir(dir));) found = e->d_namlen > 5 && !strcmp(e->d_name + e->d_namlen - 5, ".json");
    closedir(dir);
    return found;
}

static volatile sig_atomic_t stopped;
static void stop(int signal) { (void)signal; stopped = 1; }

// Never rely on timers or descriptors controlled by the guest.
static int supervise(pid_t pid, int most, int tool, const struct bounds *b, const char *ask, const char *run, int *gone) {
    int queue = kqueue();
    if (queue < 0) return SUPERVISOR;
    struct kevent ev;
    EV_SET(&ev, pid, EVFILT_PROC, EV_ADD | EV_ONESHOT, NOTE_EXIT, 0, NULL);
    if (kevent(queue, &ev, 1, NULL, 0, NULL) < 0 && errno != ESRCH) return SUPERVISOR;
    const uint64_t start = clock_gettime_nsec_np(CLOCK_MONOTONIC);
    // A second in which the guest used less than a hundredth of a processor, and no tool ran, is one that it waited. The
    // clock alone would also end a script that a loaded Mac keeps from running.
    uint64_t second = start, used = 0, idle = 0;
    int tools = 0;
    int crowded = 0;
    struct sum sum = {0};
    mach_timebase_info_data_t base;
    if (mach_timebase_info(&base)) return SUPERVISOR;
    for (;;) {
        int status, failed = count(pid, run, &sum);
        if (failed) return failed;
        if ((tool || ask) && sum.user + NEAR >= most) crowded = 1;
        if (sum.own > (int)b->processes) return PROCESSES;
        if (sum.memory > b->memory_bytes) return MEMORY;
        // It has all that it waited for, so only a machine with more to give lets it go on.
        if (sum.memory > b->awaited_bytes && !ready_bytes(b->spare_bytes)) return BUSY;
        if (sum.cpu / base.denom * base.numer / NSEC_PER_SEC >= b->cpu_s) return PROCESSOR;
        int result = waitpid(pid, &status, WNOHANG);
        *gone = result == pid;
        if (result == pid && crowded) return BUSY;
        // A program that crashed said nothing of it.
        if (result == pid && WIFSIGNALED(status) && WTERMSIG(status) == SIGXCPU) return PROCESSOR;
        if (result == pid && WIFSIGNALED(status) && WTERMSIG(status) == SIGXFSZ) return FILE_SIZE;
        // A tool that a signal ended said nothing about its input.
        if (result == pid && tool && !WIFEXITED(status)) return TOOL_KILLED;
        // The system does this when memory runs out.
        if (result == pid && WIFSIGNALED(status) && WTERMSIG(status) == SIGKILL) return BUSY;
        if (result == pid && WIFSIGNALED(status)) fprintf(stderr, "\nended by signal %d (%s)\n", WTERMSIG(status), strsignal(WTERMSIG(status)));
        if (result == pid) return WIFEXITED(status) && WEXITSTATUS(status) == 0 ? DONE : FAILED;
        if (result < 0 || stopped || getppid() == 1) return SUPERVISOR;
        const uint64_t now = clock_gettime_nsec_np(CLOCK_MONOTONIC);
        if (ask && asking(ask)) tools = 1;
        if (now - second >= NSEC_PER_SEC) {
            const uint64_t cpu = sum.cpu / base.denom * base.numer;
            if (!tools && cpu - used < (now - second) / 100) idle += now - second;
            second = now;
            used = cpu;
            tools = 0;
        }
        if (idle / NSEC_PER_SEC >= b->wall_s || (now - start) / NSEC_PER_SEC >= b->all_s) return CLOCK;
        struct timespec tick = {0, 2000000};
        if (kevent(queue, NULL, 0, &ev, 1, &tick) < 0 && errno != EINTR) return SUPERVISOR;
    }
}

int main(int argc, char **argv) {
    struct bounds bounds;
    if (argc < 5 || !bounded(argv[1], &bounds)) {
        fputs(protocol, stderr);
        return ARGUMENTS;
    }
    const int confined = argv[0][0] == '@';
    char *path = argv[0], **all = argv;
    argv++;
    argc--;
    if (confined) return guest(argc, argv, &bounds);
    const int tool = is_tool(argc, argv);
    for (int waits = 0; ready_bytes(bounds.spare_bytes) < bounds.awaited_bytes; waits++) {
        if (waits == 600) return BUSY;
        usleep(100000);
    }
    const char *input = "/dev/null";
    int input_flags = O_RDONLY;
    if (tool) {
        int first = 7;
        if (first < argc && !strcmp(argv[first], "+stdin")) {
            if (first + 1 >= argc || !inside_store(argv[5], argv[first + 1])) return ARGUMENTS;
            input = argv[first + 1];
            input_flags = O_RDONLY | O_NOFOLLOW;
            first += 2;
        }
        if (first < argc && argv[first][0] == '+') return ARGUMENTS;
    }
    posix_spawnattr_t attr;
    if (posix_spawnattr_init(&attr) ||
        posix_spawnattr_setpgroup(&attr, 0) ||
        posix_spawnattr_setflags(&attr, POSIX_SPAWN_CLOEXEC_DEFAULT | POSIX_SPAWN_SETPGROUP)) return SUPERVISOR;
    posix_spawn_file_actions_t files;
    if (posix_spawn_file_actions_init(&files) ||
        // Zig cannot become clang with this descriptor closed, and the first file that a guest opens would take it.
        posix_spawn_file_actions_addopen(&files, STDIN_FILENO, input, input_flags, 0) ||
        posix_spawn_file_actions_addinherit_np(&files, STDOUT_FILENO) ||
        posix_spawn_file_actions_addinherit_np(&files, STDERR_FILENO)) return SUPERVISOR;
    all[0] = "@worker";
    char ask[4096];
    int asks = 0;
    for (int i = 4; !asks && !tool && i + 2 < argc && argv[i][0] != '/' && !strchr(argv[i], '='); i += argv[i][1] == 'e' ? 1 : 2)
        if (!strcmp(argv[i], "+tools")) asks = snprintf(ask, sizeof(ask), "%s/ask", argv[i+2]) < (int)sizeof(ask);
    // None of these is ours.
    struct sum before = {0};
    if (count(0, NULL, &before)) return SUPERVISOR;
    const int used = before.user;
    struct rlimit nproc;
    if (getrlimit(RLIMIT_NPROC, &nproc)) return SUPERVISOR;
    // A script with tools shares the user's process count with its concurrent broker tool.
    int limit_procs = used + (int)bounds.processes + ROOM + (asks ? TOOL_ROOM : 0);
    if (nproc.rlim_max != RLIM_INFINITY && nproc.rlim_max < (rlim_t)limit_procs) limit_procs = (int)nproc.rlim_max;
    char most[32], run[RUN_NAME + 4];
    snprintf(run, sizeof(run), "RUN=blaze.run.%d.%llu", getpid(), clock_gettime_nsec_np(CLOCK_REALTIME));
    snprintf(most, sizeof(most), "MOST=%d", limit_procs);
    char *clean[] = {most, run, NULL};
    // The guest has a group of its own, so whoever stops ours does not reach it.
    for (int i = 0; i < 3; i++) if (signal((int[]){SIGTERM, SIGINT, SIGHUP}[i], stop) == SIG_ERR) return SUPERVISOR;
    pid_t pid;
    if (posix_spawn(&pid, path, &files, &attr, all, clean)) return SUPERVISOR;
    int gone = 0;
    int code = supervise(pid, limit_procs, tool, &bounds, asks ? ask : NULL, run + 4, &gone);
    // Once waited for, its id may be another process's.
    if (code && !gone) {
        kill(pid, SIGKILL);
        waitpid(pid, NULL, 0);
    }
    // A child can outlive the script that started it.
    const int left = clear(run + 4);
    return left ? left : code;
}
