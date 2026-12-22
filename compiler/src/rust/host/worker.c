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

// Without a buffer the system only estimates the space needed.
static int processes(uint32_t kind, uint32_t id) {
    static pid_t pids[32768];
    return proc_listpids(kind, id, pids, sizeof(pids)) / (int)sizeof(pid_t);
}

static int limit(int kind, rlim_t value) {
    struct rlimit bounds = {value, value};
    return setrlimit(kind, &bounds);
}

static int guest(int argc, char **argv) {
    if (argc < 4) return 64;
    if (limit(RLIMIT_CORE, 0) || limit(RLIMIT_CPU, 5) ||
        limit(RLIMIT_FSIZE, 64 << 20) || limit(RLIMIT_NOFILE, 64)) {
        perror("setrlimit");
        return 65;
    }
    if (chdir(argv[2])) {
        perror(argv[2]);
        return 66;
    }
    enum { MAX_ROOTS = 128 };
    // Options come before the roots. "+exec" runs IMAGE as a program,
    // "+rustc" also lets it start one named compiler probe, "+library" open one
    // named library.
    int first = 4, program = 0;
    const char *probe = argv[1], *library = argv[1];
    if (first < argc && !strcmp(argv[first], "+exec")) {
        program = 1;
        first++;
        if (first + 1 < argc && !strcmp(argv[first], "+rustc")) {
            probe = argv[first+1];
            first += 2;
        }
        if (first + 1 < argc && !strcmp(argv[first], "+library")) {
            library = argv[first+1];
            first += 2;
        }
    }
    const char *params[11+2*MAX_ROOTS] = {"IMAGE", argv[1], "SOURCE", argv[2], "OUT", argv[3], "PROBE", probe, "LIBRARY", library};
    char names[MAX_ROOTS][16], profile[16384] =
        "(version 1)(deny default)"
        "(allow file-read* (subpath (param \"SOURCE\")) (subpath (param \"OUT\")) (literal (param \"IMAGE\")))"
        "(allow file-map-executable (literal (param \"IMAGE\")))"
        "(allow file-write* (subpath (param \"OUT\")))";
    // Both programs start confined: exec keeps the profile, and a fork cannot
    // reach any other executable. The loader needs its own files and nothing else.
    if (program) strcat(profile,
        "(allow process-exec (literal (param \"IMAGE\")) (literal (param \"PROBE\")))"
        "(allow file-read* (literal (param \"PROBE\")) (literal \"/usr/lib/dyld\") (literal \"/\") (literal \"/dev/null\"))"
        "(allow file-write-data (literal \"/dev/null\"))"
        "(allow file-map-executable (literal (param \"PROBE\")))"
        // std aligns its stack guard to the page size.
        "(allow sysctl-read (sysctl-name \"hw.pagesize_compat\") (sysctl-name \"hw.pagesize\"))");
    if (probe != argv[1]) strcat(profile, "(allow process-fork)");
    if (library != argv[1]) strcat(profile, "(allow file-read* file-map-executable (literal (param \"LIBRARY\")))");
    size_t pos = strlen(profile);
    const int roots = first;
    while (first < argc && argv[first][0] == '/') {
        int i = first - roots;
        if (i >= MAX_ROOTS) return 64;
        snprintf(names[i], sizeof(names[i]), "DEP%d", i);
        params[10+2*i] = names[i];
        params[11+2*i] = argv[first++];
        int n = snprintf(profile+pos, sizeof(profile)-pos,
                         "(allow file-read* (subpath (param \"%s\")))", names[i]);
        if (n < 0 || (size_t)n >= sizeof(profile)-pos) return 64;
        pos += n;
    }
    // The guest shall not see this variable, with or without a probe.
    const char *most = getenv("MOST");
    if (!most || (probe != argv[1] && limit(RLIMIT_NPROC, atoi(most))) || unsetenv("MOST")) return 65;
    char *reason = NULL;
    if (sandbox_init_with_parameters(profile, 0, params, &reason)) {
        fprintf(stderr, "sandbox_init: %s\n", reason ? reason : "failed");
        return 67;
    }
    for (int i = first; i < argc; i++) {
        if (putenv(argv[i])) return 68;
    }
    if (setenv("CARGO_MANIFEST_DIR", argv[2], 1) || setenv("OUT_DIR", argv[3], 1)) return 68;
    if (program) {
        // The loader reads this environment, so it must not carry loader variables.
        for (char **v = environ; *v; v++) if (!strncmp(*v, "DYLD_", 5)) return 68;
        char *args[] = {argv[1], NULL};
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

#include <errno.h>
#include <signal.h>
#include <spawn.h>
#include <sys/event.h>
#include <sys/wait.h>
#include <time.h>

// Never rely on timers or descriptors controlled by the guest.
static int supervise(pid_t pid, int most) {
    int queue = kqueue();
    if (queue < 0) return 71;
    struct kevent ev;
    EV_SET(&ev, pid, EVFILT_PROC, EV_ADD | EV_ONESHOT, NOTE_EXIT, 0, NULL);
    if (kevent(queue, &ev, 1, NULL, 0, NULL) < 0 && errno != ESRCH) return 71;
    const uint64_t start = clock_gettime_nsec_np(CLOCK_MONOTONIC);
    int crowded = 0;
    for (;;) {
        int status;
        if (processes(PROC_UID_ONLY, getuid()) + NEAR >= most) crowded = 1;
        if (processes(PROC_PGRP_ONLY, pid) > OWN) return 76;
        int result = waitpid(pid, &status, WNOHANG);
        if (result == pid && crowded) return 75;
        if (result == pid) return WIFEXITED(status) && WEXITSTATUS(status) == 0 ? 0 : 72;
        if (result < 0 || getppid() == 1) return 71;
        if (clock_gettime_nsec_np(CLOCK_MONOTONIC) - start > 5000000000ull) return 73;
        struct proc_taskinfo info;
        if (proc_pidinfo(pid, PROC_PIDTASKINFO, 0, &info, sizeof(info)) == sizeof(info)) {
            if (info.pti_resident_size > (256ull << 20)) return 74;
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
    pid_t pid;
    if (posix_spawn(&pid, path, &files, &attr, argv, clean)) return 71;
    int code = supervise(pid, used + ROOM);
    if (code && code != 72 && code != 75) {
        kill(pid, SIGKILL);
        waitpid(pid, NULL, 0);
    }
    // A probe can outlive the script that started it.
    kill(-pid, SIGKILL);
    return code;
}
