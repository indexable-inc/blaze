#ifndef _WIN32
#if !defined(_POSIX_C_SOURCE) || _POSIX_C_SOURCE < 200809L
#undef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif
#endif

#include "process_pool.h"
#include <stdlib.h>

#ifndef _WIN32
#include <errno.h>
#include <fcntl.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>
#endif

unsigned pool_jobs(unsigned jobs) {
    if (jobs != 0u) return jobs > 1024u ? 1024u : jobs;
#if !defined(_WIN32) && defined(_SC_NPROCESSORS_ONLN)
    {
        long n = sysconf(_SC_NPROCESSORS_ONLN);
        if (n > 0) return n > 8 ? 8u : (unsigned)n;
    }
#endif
    return 1u;
}

#ifdef _WIN32
int pool_run(size_t count, unsigned jobs, void *ctx, PoolWork work, PoolConsume consume) {
    size_t i;
    int failed = 0;
    (void)jobs;
    if (count && !work) return 1;
    for (i = 0; i < count; ++i) {
        FILE *payload = tmpfile();
        int status;
        if (!payload) {
            perror("process pool: tmpfile");
            return 1;
        }
        status = work(ctx, i, payload);
        if (fseek(payload, 0, SEEK_SET) != 0 || ferror(payload)) {
            perror("process pool: payload");
            status = 1;
        }
        if (consume && consume(ctx, i, status, payload)) failed = 1;
        if (fclose(payload) || status) failed = 1;
    }
    return failed;
}
#else

typedef struct PoolSlot {
    pid_t pid;
    FILE *out, *err, *payload;
    int status;
} PoolSlot;

static int pool_fd_flags(int fd, int cmd, int flags) {
    int result;
    do {
        result = fcntl(fd, cmd, flags);
    } while (result < 0 && errno == EINTR);
    return result;
}

static int pool_redirect(FILE *src, int dst) {
    int result;
    do {
        result = dup2(fileno(src), dst);
    } while (result < 0 && errno == EINTR);
    return result;
}

/* Anonymous files let workers complete out of order even for diagnostics
 * larger than a pipe buffer. Don't leak the files into invoked compilers. */
static FILE *pool_capture(void) {
    FILE *file;
    do {
        file = tmpfile();
    } while (!file && errno == EINTR);
    if (file && pool_fd_flags(fileno(file), F_SETFD, FD_CLOEXEC) < 0) {
        int error = errno;
        (void)fclose(file);
        errno = error;
        return NULL;
    }
    return file;
}

static int pool_close(PoolSlot *slot) {
    int failed = 0;
    if (slot->out && fclose(slot->out)) failed = 1;
    if (slot->err && fclose(slot->err)) failed = 1;
    if (slot->payload && fclose(slot->payload)) failed = 1;
    if (failed) (void)fprintf(stderr, "process pool: failed to close captures\n");
    return failed;
}

static int pool_start(PoolSlot *slot, void *ctx, size_t index, PoolWork work) {
    *slot = (PoolSlot){0};
    if (!(slot->out = pool_capture()) || !(slot->err = pool_capture()) ||
        !(slot->payload = pool_capture()) || fflush(stdout) || fflush(stderr)) {
        perror("process pool: preparing captures");
        pool_close(slot);
        return 1;
    }
    slot->pid = fork();
    if (slot->pid < 0) {
        perror("process pool: fork");
        pool_close(slot);
        return 1;
    }
    if (slot->pid == 0) {
        int status;
        if (pool_redirect(slot->err, STDERR_FILENO) < 0 ||
            pool_redirect(slot->out, STDOUT_FILENO) < 0) {
            perror("process pool: dup2");
            _exit(1);
        }
        status = work(ctx, index, slot->payload);
        if (fflush(stdout) || ferror(stdout)) {
            perror("process pool: writing stdout");
            status = 1;
        }
        if (fflush(slot->payload) || ferror(slot->payload)) {
            perror("process pool: writing capture");
            status = 1;
        }
        if (fflush(stderr) || ferror(stderr)) status = 1;
        _exit(status);
    }
    return 0;
}

static int pool_replay(FILE *src, FILE *dst) {
    unsigned char buffer[16384];
    size_t n;
    if (fseek(src, 0, SEEK_SET)) return 1;
    while ((n = fread(buffer, 1, sizeof(buffer), src)) != 0u) {
        if (fwrite(buffer, 1, n, dst) != n) return 1;
    }
    return ferror(src) || fflush(dst) || ferror(dst);
}

static int pool_finish(PoolSlot *slot, void *ctx, size_t index, PoolConsume consume) {
    int status = slot->status;
    int failed = pool_replay(slot->out, stdout);
    if (failed) perror("process pool: replaying stdout");
    if (pool_replay(slot->err, stderr)) {
        perror("process pool: replaying stderr");
        failed = 1;
    }
    if (fseek(slot->payload, 0, SEEK_SET)) {
        perror("process pool: reading payload");
        failed = 1;
    }
    if (status < 0) {
        (void)fprintf(stderr, "process pool: task %zu terminated by signal %d\n",
                      index, -status);
        status = 128 - status;
    }
    if (failed && !status) status = 1;
    if (consume && consume(ctx, index, status, slot->payload)) status = 1;
    if (pool_close(slot)) status = 1;
    return status != 0;
}

int pool_run(size_t count, unsigned jobs, void *ctx, PoolWork work, PoolConsume consume) {
    size_t limit = pool_jobs(jobs);
    /* Allow one extra window of completed results behind a slow task,
     * bounding open files independently of the total number of tasks. */
    size_t capacity = count < limit * 2u ? count : limit * 2u;
    size_t next = 0, first = 0, running = 0;
    PoolSlot *slots;
    int failed = 0;
    if (count == 0u) return 0;
    if (!work) return 1;
    /* A capture must never occupy a replay destination. Otherwise replay
     * could append to the very file it is reading, without reaching EOF. */
    if (pool_fd_flags(STDOUT_FILENO, F_GETFD, 0) < 0 ||
        pool_fd_flags(STDERR_FILENO, F_GETFD, 0) < 0) {
        perror("process pool: checking output descriptors");
        return 1;
    }
    slots = calloc(capacity, sizeof(*slots));
    if (!slots) {
        perror("process pool: allocating slots");
        return 1;
    }
    while (first < count) {
        pid_t pid;
        int status;
        size_t i;
        while (next < count && running < limit && next - first < capacity) {
            if (pool_start(&slots[next % capacity], ctx, next, work)) {
                failed = 1;
                count = next;
                break;
            }
            ++running;
            ++next;
        }
        if (!running) break;
        do {
            pid = waitpid(-1, &status, 0);
        } while (pid < 0 && errno == EINTR);
        if (pid < 0) {
            perror("process pool: waitpid");
            failed = 1;
            for (i = first; i < next; ++i) pool_close(&slots[i % capacity]);
            break;
        }
        if (!WIFEXITED(status) && !WIFSIGNALED(status)) continue;
        for (i = first; i < next; ++i) {
            PoolSlot *slot = &slots[i % capacity];
            if (slot->pid != pid) continue;
            slot->pid = 0;
            slot->status = WIFEXITED(status) ? WEXITSTATUS(status) : -WTERMSIG(status);
            --running;
            break;
        }
        while (first < next && !slots[first % capacity].pid) {
            if (pool_finish(&slots[first % capacity], ctx, first, consume)) failed = 1;
            ++first;
        }
    }
    free(slots);
    return failed;
}
#endif
