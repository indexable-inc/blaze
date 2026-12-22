// Only the parent supplies paths. Keep script variables out of dyld's startup environment.
#include <dlfcn.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <unistd.h>

extern int sandbox_init_with_parameters(const char *, unsigned long long, const char **, char **);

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
    const char *params[7+2*MAX_ROOTS] = {"IMAGE", argv[1], "SOURCE", argv[2], "OUT", argv[3]};
    char names[MAX_ROOTS][16], profile[16384] =
        "(version 1)(deny default)"
        "(allow file-read* (subpath (param \"SOURCE\")) (subpath (param \"OUT\")) (literal (param \"IMAGE\")))"
        "(allow file-map-executable (literal (param \"IMAGE\")))"
        "(allow file-write* (subpath (param \"OUT\")))";
    int first = 4;
    size_t pos = strlen(profile);
    while (first < argc && argv[first][0] == '/') {
        int i = first - 4;
        if (i >= MAX_ROOTS) return 64;
        snprintf(names[i], sizeof(names[i]), "DEP%d", i);
        params[6+2*i] = names[i];
        params[7+2*i] = argv[first++];
        int n = snprintf(profile+pos, sizeof(profile)-pos,
                         "(allow file-read* (subpath (param \"%s\")))", names[i]);
        if (n < 0 || (size_t)n >= sizeof(profile)-pos) return 64;
        pos += n;
    }
    char *reason = NULL;
    if (sandbox_init_with_parameters(profile, 0, params, &reason)) {
        fprintf(stderr, "sandbox_init: %s\n", reason ? reason : "failed");
        return 67;
    }
    for (int i = first; i < argc; i++) {
        if (putenv(argv[i])) return 68;
    }
    if (setenv("CARGO_MANIFEST_DIR", argv[2], 1) || setenv("OUT_DIR", argv[3], 1)) return 68;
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
#include <libproc.h>
#include <signal.h>
#include <spawn.h>
#include <sys/event.h>
#include <sys/wait.h>
#include <time.h>

// Never rely on timers or descriptors controlled by the guest.
static int supervise(pid_t pid) {
    int queue = kqueue();
    if (queue < 0) return 71;
    struct kevent ev;
    EV_SET(&ev, pid, EVFILT_PROC, EV_ADD | EV_ONESHOT, NOTE_EXIT, 0, NULL);
    if (kevent(queue, &ev, 1, NULL, 0, NULL) < 0 && errno != ESRCH) return 71;
    const uint64_t start = clock_gettime_nsec_np(CLOCK_MONOTONIC);
    for (;;) {
        int status;
        int result = waitpid(pid, &status, WNOHANG);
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
        posix_spawnattr_setflags(&attr, POSIX_SPAWN_CLOEXEC_DEFAULT)) return 71;
    posix_spawn_file_actions_t files;
    if (posix_spawn_file_actions_init(&files) ||
        posix_spawn_file_actions_addinherit_np(&files, STDOUT_FILENO) ||
        posix_spawn_file_actions_addinherit_np(&files, STDERR_FILENO)) return 71;
    char *path = argv[0];
    argv[0] = "@worker";
    char *clean[] = {NULL};
    pid_t pid;
    if (posix_spawn(&pid, path, &files, &attr, argv, clean)) return 71;
    int code = supervise(pid);
    if (code && code != 72) {
        kill(pid, SIGKILL);
        waitpid(pid, NULL, 0);
    }
    return code;
}
