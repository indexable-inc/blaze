// Both sides of the tool broker, trying what neither may do. As a script (no arguments) it does what CASE names. As the
// tool it does what its first argument names. Each prints "<case> <errno>" for what it tried.
#include <arpa/inet.h>
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <spawn.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>

static int say(const char *name, int failed) {
    printf("%s %d\n", name, failed ? errno : 0);
    return 0;
}
static int start(const char *program, char **argv) {
    pid_t pid;
    char *env[2] = {0};
    char tools[4200];
    snprintf(tools, sizeof(tools), "BLAZE_TOOLS=%s", getenv("BLAZE_TOOLS") ? getenv("BLAZE_TOOLS") : "");
    env[0] = tools;
    int err = posix_spawn(&pid, program, NULL, NULL, argv, env), status = 0;
    if (err) return errno = err, -1;
    waitpid(pid, &status, 0);
    return WIFEXITED(status) ? WEXITSTATUS(status) : 128 + WTERMSIG(status);
}
static int cc(char **argv) {
    char program[4200];
    snprintf(program, sizeof(program), "%s/%s", getenv("PATH"), argv[0]);
    int code = start(program, argv);
    printf("%s=%d\n", argv[0], code);
    return code;
}
static int dial(void) {
    struct sockaddr_in to = {.sin_family = AF_INET, .sin_port = htons(9), .sin_addr.s_addr = htonl(INADDR_LOOPBACK)};
    int s = socket(AF_INET, SOCK_STREAM, 0);
    return s < 0 ? -1 : connect(s, (struct sockaddr *)&to, sizeof(to));
}
static int common(const char *what, const char *path) {
    if (!strcmp(what, "connect")) return say(what, dial());
    if (!strcmp(what, "exec")) return say(what, start(path, (char *[]){(char *)path, NULL}) < 0);
    if (!strcmp(what, "write")) return say(what, open(path, O_WRONLY | O_CREAT, 0600) < 0);
    if (!strcmp(what, "read")) return say(what, open(path, O_RDONLY) < 0);
    if (!strcmp(what, "forks")) for (int i = 0; i < 40; i++) if (!fork()) return pause();
    if (!strcmp(what, "forks")) return pause();
    return 9;
}

int main(int argc, char **argv) {
    setvbuf(stdout, NULL, _IONBF, 0);
    if (argc > 1) return common(argv[1], argc > 2 ? argv[2] : "");
    const char *what = getenv("CASE"), *out = getenv("OUT_DIR"), *tools = getenv("BLAZE_TOOLS");
    char a[4200], b[4200];
    snprintf(a, sizeof(a), "%s/t.o", out);
    if (!strcmp(what, "build")) {
        snprintf(b, sizeof(b), "%s/libt.a", out);
        // A diagnostic is an answer, not a refusal.
        if (cc((char *[]){"cc", "-c", "bad.c", "-o", a, NULL}) == 0) return 1;
        if (cc((char *[]){"cc", "-O2", "-g", "-c", "t.c", "-o", a, NULL})) return 1;
        return cc((char *[]){"ar", "cq", b, a, NULL});
    }
    if (!strcmp(what, "sdk")) return cc((char *[]){"cc", "-c", "sdk.c", "-o", a, NULL});
    if (!strcmp(what, "flag")) return cc((char *[]){"cc", "-fplugin=x.so", "-c", "t.c", "-o", a, NULL});
    if (!strcmp(what, "outside")) return cc((char *[]){"cc", "-c", "t.c", "-o", "t.o", NULL});
    // Assembly with debug information goes through a temporary file.
    if (!strcmp(what, "flags")) return cc((char *[]){"cc", "-O0", "-g", "-gdwarf-2", "-gfull", "-c", "t.S", "-o", a, NULL});
    if (!strcmp(what, "cross")) return cc((char *[]){"x86_64-linux-gnu-gcc", "-O2", "-c", "libc.c", "-o", a, NULL});
    if (!strcmp(what, "temporary")) {
        const char *tmp = getenv("TMPDIR");
        snprintf(b, sizeof(b), "%s/x", tmp ? tmp : "");
        return common("write", b);
    }
    if (!strcmp(what, "wait")) {
        snprintf(b, sizeof(b), "%s/pid", out);
        FILE *f = fopen(b, "w");
        if (!f || fprintf(f, "%d\n", getpid()) < 0 || fclose(f)) return 1;
        return pause();
    }
    if (!strcmp(what, "version")) return cc((char *[]){"cc", "--version", NULL});
    if (!strcmp(what, "null")) return cc((char *[]){"cc", "-c", "t.c", "-o", "/dev/null", NULL});
    if (!strcmp(what, "secret")) return cc((char *[]){"cc", "-E", "-include", getenv("SECRET"), "t.c", NULL});
    if (!strcmp(what, "limit")) return cc((char *[]){"cc", "-c", "big.c", "-o", a, NULL});
    if (!strcmp(what, "fifo") || !strcmp(what, "link")) {
        snprintf(b, sizeof(b), "%s/ask/x.json", tools);
        return say(what, *what == 'f' ? mkfifo(b, 0600) : symlink(getenv("SECRET"), b));
    }
    // As cxx-build: a link in the output to a header, before anything compiles.
    if (!strcmp(what, "escape")) {
        snprintf(b, sizeof(b), "%s/x.h", out);
        if (symlink(getenv("SECRET"), b)) return 1;
        return cc((char *[]){"cc", "--version", NULL});
    }
    if (!strcmp(what, "answer")) {
        snprintf(b, sizeof(b), "%s/answer/x.status", tools);
        return common("write", b);
    }
    // As the scripts of bindings to a system library: the library decides a cfg, and docs.rs has no library.
    if (!strcmp(what, "library") || !strcmp(what, "library-cfg") || !strcmp(what, "library-fails")) {
        const char *docs = getenv("DOCS_RS");
        if (docs && !strcmp(what, "library-fails")) return 1;
        if (docs) return puts(what[7] ? "cargo:rustc-cfg=have_x" : "cargo:docs=1") < 0;
        if (cc((char *[]){"pkg-config", "--libs", "x >= 2.9", NULL})) return 1;
        return puts("cargo:rustc-link-lib=x\ncargo:rustc-cfg=have_x") < 0;
    }
    if (!strcmp(what, "junk")) {
        snprintf(b, sizeof(b), "%s/ask/x.json", tools);
        int f = open(b, O_WRONLY | O_CREAT, 0600);
        if (write(f, "{", 1) != 1) return 1;
        return sleep(1);
    }
    // Real programs, so that only the sandbox can be what refuses them.
    if (!strcmp(what, "exec")) return common(what, "/bin/ls");
    if (!strcmp(what, "zig")) return common("exec", getenv("ZIG"));
    return common(what, getenv("SECRET"));
}
