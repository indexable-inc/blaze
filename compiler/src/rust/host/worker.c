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

// The system limits the processes of a user, not of a guest, and other work of this user starts some too. So the
// limit leaves room for that work, and the supervisor counts the guest's own. A guest whose probe could not start
// takes that for an answer. So a run that came near the limit does not count.
enum { ROOM = 256, NEAR = 64, OWN = 16 };

// A script has seconds. The pinned C toolchain runs for it as a guest of its own ("+tool"), with room for one large
// source file. A script that may ask for tools ("+tools") does not lose time to them, up to `all`.
struct bounds { rlim_t cpu, file, files; uint64_t wall, all, memory; };
static const struct bounds SCRIPT = {5, 64 << 20, 64, 5000000000ull, 900000000000ull, 256ull << 20};
// The processor time bounds the work of a program and of each probe it starts. The clock only ends one that waits for
// ever: on a loaded machine probes that need one second of processor time took more than five. Generators such as those
// of cranelift need tens of seconds, and one that builds a compiler from C++ waits for its tools for half an hour.
static const struct bounds PROGRAM = {120, 64 << 20, 64, 180000000000ull, 3600000000000ull, 256ull << 20};
static const struct bounds TOOL = {600, 1ull << 30, 1024, 600000000000ull, 600000000000ull, 4ull << 30};

// Without a buffer the system only estimates the space needed.
static int processes(uint32_t kind, uint32_t id) {
    static pid_t pids[32768];
    return proc_listpids(kind, id, pids, sizeof(pids)) / (int)sizeof(pid_t);
}

static int limit(int kind, rlim_t value) {
    struct rlimit bounds = {value, value};
    return setrlimit(kind, &bounds);
}

// For the guest, which sets them, and for its supervisor.
static const struct bounds *bounds(int argc, char **argv) {
    if (argc > 6 && !strcmp(argv[4], "+tool")) return &TOOL;
    return argc > 4 && !strcmp(argv[4], "+exec") ? &PROGRAM : &SCRIPT;
}

static int guest(int argc, char **argv) {
    if (argc < 4) return 64;
    const struct bounds *b = bounds(argc, argv);
    const int tool = b == &TOOL;
    if (limit(RLIMIT_CORE, 0) || limit(RLIMIT_CPU, b->cpu) ||
        limit(RLIMIT_FSIZE, b->file) || limit(RLIMIT_NOFILE, b->files)) {
        perror("setrlimit");
        return 65;
    }
    const char *cwd = tool ? argv[6] : argv[2];
    if (chdir(cwd)) {
        perror(cwd);
        return 66;
    }
    // Options come before the roots. "+exec" runs IMAGE as a program,
    // "+library" also lets it open one named library. "+tools SHIMS PRIVATE" also lets it start the programs
    // in SHIMS, which only write a request to PRIVATE/ask and wait for
    // PRIVATE/answer. "+tool CACHE CWD" runs IMAGE with the arguments after
    // "--"; it may start itself again.
    int first = 4, program = 0;
    const char *library = argv[1], *shims = NULL, *private = NULL, *store = NULL;
    if (tool) {
        program = 1;
        store = argv[5];
        first = 7;
    }
    if (first < argc && !strcmp(argv[first], "+exec")) {
        program = 1;
        first++;
        if (first + 1 < argc && !strcmp(argv[first], "+library")) {
            library = argv[first+1];
            first += 2;
        }
        if (first + 2 < argc && !strcmp(argv[first], "+tools")) {
            shims = argv[first+1];
            private = argv[first+2];
            first += 3;
        }
    }
    // Never NULL: the profile names every parameter's path only where it is granted.
    const char *none = argv[1];
    enum { FIXED = 16 };
    char ask[4096];
    if (snprintf(ask, sizeof(ask), "%s/ask", private ? private : none) >= (int)sizeof(ask)) return 64;
    // Every root is an argument, so no fixed number bounds them. The guest is replaced before it could free this.
    enum { ROOT = 64, RULES = 4096 };
    const size_t room = RULES + (size_t)argc * ROOT;
    const char **params = calloc(FIXED+1+2*(size_t)argc, sizeof(*params));
    char (*names)[16] = calloc(argc, sizeof(*names)), *profile = malloc(room);
    if (!params || !names || !profile) return 65;
    const char *fixed[FIXED] = {"IMAGE", argv[1], "SOURCE", argv[2], "OUT", argv[3], "LIBRARY", library,
        "SHIMS", shims ? shims : none, "PRIVATE", private ? private : none, "CACHE", store ? store : none, "ASK", ask};
    memcpy(params, fixed, sizeof(fixed));
    strcpy(profile,
        "(version 1)(deny default)"
        "(allow file-read* (subpath (param \"SOURCE\")) (subpath (param \"OUT\")) (literal (param \"IMAGE\")))"
        "(allow file-map-executable (literal (param \"IMAGE\")))"
        "(allow file-write* (subpath (param \"OUT\")))");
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
        "(allow file-read* (subpath (param \"PRIVATE\")))"
        "(allow file-write* (require-all (subpath (param \"ASK\")) (vnode-type REGULAR-FILE)))");
    // Zig looks its own path up, which reads the attributes of every parent.
    if (tool) strcat(profile,
        "(allow file-read* file-write* (subpath (param \"CACHE\")))"
        "(allow file-read-metadata (path-ancestors (param \"IMAGE\")) (path-ancestors (param \"SOURCE\")) (path-ancestors (param \"OUT\")) (path-ancestors (param \"CACHE\")))");
    if (library != argv[1]) strcat(profile, "(allow file-read* file-map-executable (literal (param \"LIBRARY\")))");
    size_t pos = strlen(profile);
    const int roots = first;
    while (first < argc && argv[first][0] == '/') {
        int i = first - roots;
        snprintf(names[i], sizeof(names[i]), "DEP%d", i);
        params[FIXED+2*i] = names[i];
        params[FIXED+1+2*i] = argv[first++];
        int n = snprintf(profile+pos, room-pos,
                         "(allow file-read* (subpath (param \"%s\")))", names[i]);
        if (n < 0 || (size_t)n >= room-pos) return 64;
        pos += n;
    }
    // The guest shall not see this variable, with or without tools.
    const char *most = getenv("MOST");
    if (!most || ((shims || tool) && limit(RLIMIT_NPROC, atoi(most))) || unsetenv("MOST")) return 65;
    char *reason = NULL;
    if (sandbox_init_with_parameters(profile, 0, params, &reason)) {
        fprintf(stderr, "sandbox_init: %s\n", reason ? reason : "failed");
        return 67;
    }
    int last = first;
    for (; last < argc && !(tool && !strcmp(argv[last], "--")); last++) {
        if (putenv(argv[last])) return 68;
    }
    if (!tool && (setenv("CARGO_MANIFEST_DIR", argv[2], 1) || setenv("OUT_DIR", argv[3], 1))) return 68;
    if (private && setenv("BLAZE_TOOLS", private, 1)) return 68;
    if (program) {
        // The loader reads this environment, so it must not carry loader variables.
        for (char **v = environ; *v; v++) if (!strncmp(*v, "DYLD_", 5)) return 68;
        if (shims) {
            char parents[4096];
            if (snprintf(parents, sizeof(parents), "%s/libblaze-host-parents.dylib", shims) >= (int)sizeof(parents) ||
                setenv("DYLD_INSERT_LIBRARIES", parents, 1)) return 68;
        }
        char *alone[] = {argv[1], NULL};
        if (tool && last == argc) return 64;
        char **args = tool ? argv + last : alone;
        args[0] = argv[1];
        execv(argv[1], args);
        perror(argv[1]);
        return 69;
    }
    void *image = dlopen(argv[1], RTLD_NOW | RTLD_LOCAL);
    if (!image) {
        fprintf(stderr, "%s\n", dlerror());
        return 69;
    }
    int (*entry)(void) = dlsym(image, "blaze_entry");
    if (!entry) return 70;
    return entry();
}

#include <dirent.h>
#include <errno.h>
#include <signal.h>
#include <spawn.h>
#include <sys/event.h>
#include <sys/wait.h>
#include <time.h>

static uint64_t resident(pid_t group) {
    static pid_t pids[4096];
    int count = proc_listpids(PROC_PGRP_ONLY, group, pids, sizeof(pids)) / (int)sizeof(pid_t);
    uint64_t sum = 0;
    struct proc_taskinfo info;
    for (int i = 0; i < count; i++)
        if (proc_pidinfo(pids[i], PROC_PIDTASKINFO, 0, &info, sizeof(info)) == sizeof(info)) sum += info.pti_resident_size;
    return sum;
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
static int supervise(pid_t pid, int most, const struct bounds *b, const char *ask, int *gone) {
    int queue = kqueue();
    if (queue < 0) return 71;
    struct kevent ev;
    EV_SET(&ev, pid, EVFILT_PROC, EV_ADD | EV_ONESHOT, NOTE_EXIT, 0, NULL);
    if (kevent(queue, &ev, 1, NULL, 0, NULL) < 0 && errno != ESRCH) return 71;
    const uint64_t start = clock_gettime_nsec_np(CLOCK_MONOTONIC);
    uint64_t before = start, waited = 0;
    int crowded = 0;
    for (;;) {
        int status;
        if (processes(PROC_UID_ONLY, getuid()) + NEAR >= most) crowded = 1;
        if (processes(PROC_PGRP_ONLY, pid) > OWN) return 76;
        int result = waitpid(pid, &status, WNOHANG);
        *gone = result == pid;
        if (result == pid && crowded) return 75;
        // A tool that a signal ended said nothing about its input. Limits end it that way.
        if (result == pid && b == &TOOL && !WIFEXITED(status)) return 77;
        // A program that crashed said nothing of it.
        if (result == pid && WIFSIGNALED(status) && WTERMSIG(status) == SIGXCPU) return 73;
        if (result == pid && WIFSIGNALED(status)) fprintf(stderr, "\nended by signal %d (%s)\n", WTERMSIG(status), strsignal(WTERMSIG(status)));
        if (result == pid) return WIFEXITED(status) && WEXITSTATUS(status) == 0 ? 0 : 72;
        if (result < 0 || stopped || getppid() == 1) return 71;
        const uint64_t now = clock_gettime_nsec_np(CLOCK_MONOTONIC);
        if (ask && asking(ask)) waited += now - before;
        before = now;
        if (now - start - waited > b->wall || now - start > b->all) return 73;
        struct proc_taskinfo info;
        if (b == &TOOL) {
            if (resident(pid) > b->memory) return 74;
        } else if (proc_pidinfo(pid, PROC_PIDTASKINFO, 0, &info, sizeof(info)) == sizeof(info)) {
            if (info.pti_resident_size > b->memory) return 74;
        } else if (errno != ESRCH) return 71;
        struct timespec tick = {0, 2000000};
        if (kevent(queue, NULL, 0, &ev, 1, &tick) < 0 && errno != EINTR) return 71;
    }
}

int main(int argc, char **argv) {
    if (argc < 4) return 64;
    if (argv[0][0] == '@') return guest(argc, argv);
    posix_spawnattr_t attr;
    if (posix_spawnattr_init(&attr) ||
        posix_spawnattr_setpgroup(&attr, 0) ||
        posix_spawnattr_setflags(&attr, POSIX_SPAWN_CLOEXEC_DEFAULT | POSIX_SPAWN_SETPGROUP)) return 71;
    posix_spawn_file_actions_t files;
    if (posix_spawn_file_actions_init(&files) ||
        posix_spawn_file_actions_addinherit_np(&files, STDOUT_FILENO) ||
        posix_spawn_file_actions_addinherit_np(&files, STDERR_FILENO)) return 71;
    char *path = argv[0];
    argv[0] = "@worker";
    int used = processes(PROC_UID_ONLY, getuid());
    if (used <= 0) return 71;
    char most[32];
    snprintf(most, sizeof(most), "MOST=%d", used + ROOM);
    char *clean[] = {most, NULL};
    // The guest has a group of its own, so whoever stops ours does not reach it.
    for (int i = 0; i < 3; i++) if (signal((int[]){SIGTERM, SIGINT, SIGHUP}[i], stop) == SIG_ERR) return 71;
    pid_t pid;
    if (posix_spawn(&pid, path, &files, &attr, argv, clean)) return 71;
    const struct bounds *b = bounds(argc, argv);
    char ask[4096];
    int asks = 0;
    for (int i = 4; !asks && b == &PROGRAM && i + 2 < argc && argv[i][0] != '/' && !strchr(argv[i], '='); i += argv[i][1] == 'e' ? 1 : 2)
        if (!strcmp(argv[i], "+tools")) asks = snprintf(ask, sizeof(ask), "%s/ask", argv[i+2]) < (int)sizeof(ask);
    int gone = 0;
    int code = supervise(pid, used + ROOM, b, asks ? ask : NULL, &gone);
    // Once waited for, its id may be another process's.
    if (code && !gone) {
        kill(pid, SIGKILL);
        waitpid(pid, NULL, 0);
    }
    // A probe can outlive the script that started it.
    kill(-pid, SIGKILL);
    return code;
}
