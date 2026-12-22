// zig cc -target x86_64-linux-gnu -O2 src/rust/host/linux.c -ldl -o /tmp/host-worker
// The supervisor receives only canonical paths to immutable inputs and an
// empty, private OUT_DIR. Its own environment is empty. No fork or shell.
#define _GNU_SOURCE
#include <dlfcn.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <linux/audit.h>
#include <linux/capability.h>
#include <linux/filter.h>
#include <linux/landlock.h>
#include <linux/seccomp.h>
#include <poll.h>
#include <sched.h>
#include <signal.h>
#include <spawn.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mount.h>
#include <sys/prctl.h>
#include <sys/resource.h>
#include <sys/stat.h>
#include <sys/statvfs.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <unistd.h>

static void fail(const char *what) {
    perror(what);
    _exit(67);
}

static void limit(int kind, rlim_t value) {
    struct rlimit bounds = {value, value};
    if (setrlimit(kind, &bounds)) fail("setrlimit");
}

static void mapping(const char *name, const char *text) {
    int fd = open(name, O_WRONLY | O_CLOEXEC);
    size_t length = strlen(text);
    if (fd < 0 || write(fd, text, length) != (ssize_t)length || close(fd))
        fail(name);
}

static void isolate(void) {
    uid_t user = getuid();
    gid_t group = getgid();
    if (unshare(CLONE_NEWUSER)) fail("unshare user");
    char line[64];
    snprintf(line, sizeof(line), "0 %u 1\n", user);
    mapping("/proc/self/uid_map", line);
    mapping("/proc/self/setgroups", "deny");
    snprintf(line, sizeof(line), "0 %u 1\n", group);
    mapping("/proc/self/gid_map", line);
    if (unshare(CLONE_NEWNS | CLONE_NEWNET | CLONE_NEWIPC | CLONE_NEWUTS))
        fail("unshare mount network ipc uts");
    if (mount(NULL, "/", NULL, MS_REC | MS_PRIVATE, NULL))
        fail("private mounts");
}

// Landlock does not mediate all metadata calls. Build a private root too,
// preserving absolute paths used by the compiler. Nonrecursive bind mounts
// omit all submounts. Make the source read-only before adding any other root.
static void grant(const char *root, const char *path, int file, int writable) {
    char target[PATH_MAX];
    if (path[0] != '/' || !path[1] || strstr(path, "/../") || strstr(path, "/./") ||
        snprintf(target, sizeof(target), "%s%s", root, path) >= (int)sizeof(target)) {
        errno = EINVAL;
        fail(path);
    }
    for (char *p = target + strlen(root) + 1; *p; p++) {
        if (*p != '/') continue;
        *p = 0;
        if (mkdir(target, 0700) && errno != EEXIST) fail(target);
        *p = '/';
    }
    if (file) {
        int fd = open(target, O_WRONLY | O_CREAT | O_EXCL, 0600);
        if (fd < 0 || close(fd)) fail(target);
    } else if (mkdir(target, 0700)) fail(target);
    if (mount(path, target, NULL, MS_BIND, NULL)) fail(path);
    // Inherited mounts can have locked atime flags in a new user namespace.
    struct statvfs fs;
    if (statvfs(target, &fs)) fail(target);
    unsigned long flags = MS_BIND | MS_REMOUNT | MS_NOSUID | MS_NODEV;
    if (fs.f_flag & ST_NOATIME) flags |= MS_NOATIME;
    if (fs.f_flag & ST_NODIRATIME) flags |= MS_NODIRATIME;
    if (fs.f_flag & ST_RELATIME) flags |= MS_RELATIME;
    if (!writable) flags |= MS_RDONLY;
    if (!file) flags |= MS_NOEXEC;
    if (mount(NULL, target, NULL, flags, NULL)) fail(path);
}

static void allow_path(int fd, const char *path, unsigned long long rights) {
    struct landlock_path_beneath_attr rule = {
        .allowed_access = rights,
        .parent_fd = open(path, O_PATH | O_CLOEXEC | O_NOFOLLOW),
    };
    if (rule.parent_fd < 0 ||
        syscall(SYS_landlock_add_rule, fd, LANDLOCK_RULE_PATH_BENEATH, &rule, 0) ||
        close(rule.parent_fd))
        fail(path);
}

static void restrict_files(char **argv, int first) {
    // ABI 3 is the first to mediate O_TRUNC. No device ioctls are allowed
    // by seccomp, and all input mounts have MS_NODEV.
    const unsigned long long read_tree = LANDLOCK_ACCESS_FS_READ_FILE |
                                         LANDLOCK_ACCESS_FS_READ_DIR;
    const struct landlock_ruleset_attr policy = {
        .handled_access_fs = (LANDLOCK_ACCESS_FS_TRUNCATE << 1) - 1,
    };
    int fd = syscall(SYS_landlock_create_ruleset, &policy, sizeof(policy), 0);
    if (fd < 0) fail("landlock_create_ruleset");
    allow_path(fd, argv[1], LANDLOCK_ACCESS_FS_READ_FILE);
    allow_path(fd, argv[2], read_tree);
    for (int i = 4; i < first; i++) allow_path(fd, argv[i], read_tree);
    allow_path(fd, argv[3], read_tree | LANDLOCK_ACCESS_FS_WRITE_FILE |
        LANDLOCK_ACCESS_FS_TRUNCATE | LANDLOCK_ACCESS_FS_REMOVE_DIR |
        LANDLOCK_ACCESS_FS_REMOVE_FILE | LANDLOCK_ACCESS_FS_MAKE_DIR |
        LANDLOCK_ACCESS_FS_MAKE_REG | LANDLOCK_ACCESS_FS_REFER);
    if (syscall(SYS_landlock_restrict_self, fd, 0) || close(fd))
        fail("landlock_restrict_self");
}

#if defined(__x86_64__)
#define HOST_ARCH AUDIT_ARCH_X86_64
#elif defined(__aarch64__)
#define HOST_ARCH AUDIT_ARCH_AARCH64
#else
#error Unsupported Linux worker architecture
#endif

#define ALLOW(call) \
    BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, SYS_##call, 0, 1), \
    BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ALLOW)

static void restrict_calls(void) {
    struct sock_filter filter[] = {
        BPF_STMT(BPF_LD | BPF_W | BPF_ABS, offsetof(struct seccomp_data, arch)),
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, HOST_ARCH, 1, 0),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_KILL_PROCESS),
        BPF_STMT(BPF_LD | BPF_W | BPF_ABS, offsetof(struct seccomp_data, nr)),
        ALLOW(read), ALLOW(readv), ALLOW(pread64), ALLOW(write), ALLOW(writev),
        ALLOW(pwrite64), ALLOW(lseek), ALLOW(close), ALLOW(openat),
        ALLOW(fstat), ALLOW(newfstatat), ALLOW(statx), ALLOW(getdents64),
        ALLOW(faccessat), ALLOW(readlinkat), ALLOW(getcwd), ALLOW(chdir),
        ALLOW(mkdirat), ALLOW(unlinkat), ALLOW(renameat), ALLOW(renameat2),
        ALLOW(fsync), ALLOW(fdatasync), ALLOW(ftruncate),
#ifdef __x86_64__
        ALLOW(open), ALLOW(stat), ALLOW(lstat), ALLOW(access), ALLOW(readlink),
        ALLOW(mkdir), ALLOW(rmdir), ALLOW(unlink), ALLOW(rename),
#endif
        ALLOW(mmap), ALLOW(mprotect), ALLOW(munmap), ALLOW(mremap), ALLOW(brk),
        ALLOW(madvise), ALLOW(futex), ALLOW(rt_sigaction), ALLOW(rt_sigprocmask),
        ALLOW(rt_sigreturn), ALLOW(sigaltstack), ALLOW(getpid), ALLOW(gettid),
        ALLOW(getuid), ALLOW(geteuid), ALLOW(getgid), ALLOW(getegid),
        ALLOW(clock_gettime), ALLOW(gettimeofday), ALLOW(nanosleep),
        ALLOW(clock_nanosleep), ALLOW(sched_yield), ALLOW(getrandom),
        ALLOW(exit), ALLOW(exit_group),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM),
    };
    struct sock_fprog prog = {sizeof(filter) / sizeof(filter[0]), filter};
    if (syscall(SYS_seccomp, SECCOMP_SET_MODE_FILTER, 0, &prog))
        fail("seccomp");
}

static int guest(int argc, char **argv) {
    const char *root = argv[0] + 1;
    if (prctl(PR_SET_PDEATHSIG, SIGKILL) || getppid() == 1) return 71;
    if (syscall(SYS_close_range, 3u, ~0u, 0)) fail("close_range");
    limit(RLIMIT_CORE, 0);
    limit(RLIMIT_CPU, 5);
    limit(RLIMIT_FSIZE, 64 << 20);
    limit(RLIMIT_NOFILE, 64);
    limit(RLIMIT_AS, 256 << 20);
    if (prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0)) fail("no_new_privs");
    isolate();
    if (mount("tmpfs", root, "tmpfs", MS_NODEV | MS_NOSUID | MS_NOEXEC,
              "size=1M,mode=0700"))
        fail("mount tmpfs");
    grant(root, argv[2], 0, 0);
    grant(root, argv[3], 0, 1);
    grant(root, argv[1], 1, 0);
    int first = 4;
    while (first < argc && argv[first][0] == '/') grant(root, argv[first++], 0, 0);
    if (chroot(root) || chdir(argv[2])) fail(argv[2]);
    struct __user_cap_header_struct header = {_LINUX_CAPABILITY_VERSION_3, 0};
    struct __user_cap_data_struct caps[_LINUX_CAPABILITY_U32S_3] = {0};
    if (syscall(SYS_capset, &header, caps)) fail("capset");
    if (prctl(PR_SET_DUMPABLE, 0)) fail("prctl dumpable");
    restrict_files(argv, first);
    for (int i = first; i < argc; ++i) {
        if (putenv(argv[i])) fail("putenv");
    }
    if (setenv("CARGO_MANIFEST_DIR", argv[2], 1)) fail("CARGO_MANIFEST_DIR");
    if (setenv("OUT_DIR", argv[3], 1)) fail("OUT_DIR");
    restrict_calls();
    void *image = dlopen(argv[1], RTLD_NOW | RTLD_LOCAL);
    if (!image) {
        fprintf(stderr, "dlopen %s: %s\n", argv[1], dlerror());
        return 69;
    }
    int (*entry)(void) = dlsym(image, "blaze_entry");
    if (!entry) {
        fprintf(stderr, "dlsym blaze_entry: %s\n", dlerror());
        return 70;
    }
    return entry();
}

// Keep the clock and kill authority outside the process that loads the image.
static int supervise(pid_t pid) {
    struct pollfd child = {.fd = syscall(SYS_pidfd_open, pid, 0), .events = POLLIN};
    int ready = child.fd < 0 ? -1 : poll(&child, 1, 5000);
    if (ready != 1 || !(child.revents & POLLIN)) {
        if (kill(pid, SIGKILL) && errno != ESRCH) fail("kill worker");
    }
    int status;
    while (waitpid(pid, &status, 0) < 0)
        if (errno != EINTR) fail("waitpid");
    if (child.fd >= 0 && close(child.fd)) fail("close pidfd");
    if (ready == 0) return 73;
    if (ready != 1 || !(child.revents & POLLIN)) return 71;
    return WIFEXITED(status) && WEXITSTATUS(status) == 0 ? 0 : 72;
}

int main(int argc, char **argv) {
    if (argc < 4) return 64;
    if (argv[0][0] == '@') return guest(argc, argv);
    char staging[] = "@/tmp/blaze-worker-XXXXXX";
    if (!mkdtemp(staging + 1)) fail("mkdtemp");
    char *path = argv[0];
    argv[0] = staging;
    char *clean[] = {NULL};
    pid_t pid;
    posix_spawn_file_actions_t actions;
    int err = posix_spawn_file_actions_init(&actions);
    if (!err)
        err = posix_spawn_file_actions_addopen(&actions, STDIN_FILENO, "/dev/null", O_RDONLY, 0);
    if (!err) err = posix_spawn(&pid, path, &actions, NULL, argv, clean);
    if (err) {
        errno = err;
        perror("posix_spawn");
    }
    int code = err ? 71 : supervise(pid);
    if (rmdir(staging + 1)) fail("rmdir staging");
    return code;
}
