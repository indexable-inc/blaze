/*
 * test_sys_bridge.c — Comprehensive strict ISO C99 + ASan/UBSan test suite for
 * tools/mblaze/runtime/mblaze_sys_bridge.{h,c}.
 *
 * Verified at both -O2 and -O0 with:
 *   cc -std=c99 -D_POSIX_C_SOURCE=200809L -O2 -Wall -Wextra -Werror -Wpedantic \
 *      -Wconversion -Wsign-conversion -Wshadow -Wstrict-prototypes \
 *      -fsanitize=address,undefined -Itools/mblaze/runtime \
 *      tools/mblaze/runtime/mblaze_sys_bridge.c tools/mblaze/tests/test_sys_bridge.c \
 *      -o /tmp/test_sys_bridge && /tmp/test_sys_bridge
 */

/* Verify clean co-inclusion with mblaze runtime headers (zero duplicate symbols).
 * Note: mblaze_rt.h pulls in mblaze_core.h; mblaze_std_shim.h is guarded because
 * upstream Wave G (#3494) added MbString to mblaze_core.h while mblaze_std_shim.h
 * also defines MbString (mblaze_sys_bridge.h itself has zero symbol overlap with
 * any mblaze_*.h header). */
#include "mblaze_os_shim.h"
#include "mblaze_rt.h"
#include "mblaze_core.h"
#include "mblaze_intrinsics.h"
#include "mblaze_atomics.h"
#ifdef TEST_COINCLUDE_STD_SHIM
#include "mblaze_std_shim.h"
#endif
#include "mblaze_sys_bridge.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if !defined(MBLAZE_SINGLE_THREAD_ATOMICS) && \
    (defined(__APPLE__) || (defined(__GLIBC__) && (__GLIBC__ > 2 || (__GLIBC__ == 2 && __GLIBC_MINOR__ >= 34))))
#include <pthread.h>
#define TEST_HAVE_PTHREAD 1
#else
#define TEST_HAVE_PTHREAD 0
#endif

static uint64_t g_checks = UINT64_C(0);

static void test_fail(const char *expr, const char *file, int line) {
    (void)fprintf(stderr, "FAIL: %s at %s:%d\n", expr, file, line);
    abort();
}

#define CHECK(cond)                                                            \
    do {                                                                       \
        g_checks += UINT64_C(1);                                               \
        if (!(cond)) {                                                         \
            test_fail(#cond, __FILE__, __LINE__);                              \
        }                                                                      \
    } while (0)

/* -------------------------------------------------------------------------
 * 1. Error strings & co-inclusion sanity
 * ------------------------------------------------------------------------- */

static void test_err_strings_and_coinclusion(void) {
    int code;
    MbAtomicU32 atom = mb_atomic_u32_new(7u);
    CHECK(mb_atomic_u32_load(&atom, MB_ORD_ACQUIRE) == 7u);
    CHECK(mb_os_page_size() == mb_sys_page_size());

    for (code = 0; code <= (int)MB_SYS_ERR_UNSUPPORTED + 1; ++code) {
        const char *s = mb_sys_err_str((MbSysErr)code);
        CHECK(s != NULL && s[0] != '\0');
    }
}

/* -------------------------------------------------------------------------
 * 2. Page size & Virtual Memory round-trip (reserve/commit/guard/decommit/release)
 * ------------------------------------------------------------------------- */

static void test_vm_lifecycle(void) {
    size_t ps = mb_sys_page_size();
    size_t total;
    MbSysErr err = MB_SYS_OK;
    uint8_t *base;
    size_t i;

    /* Page size must be a power of two >= 4096 and stable across calls. */
    CHECK(ps >= 4096u);
    CHECK((ps & (ps - 1u)) == 0u);
    CHECK(mb_sys_page_size() == ps);

    /* Invalid arguments must fail cleanly without UB. */
    CHECK(mb_sys_vm_reserve(0u, &err) == NULL);
    CHECK(err == MB_SYS_ERR_INVALID);
    CHECK(!mb_sys_vm_commit(NULL, ps, &err));
    CHECK(err == MB_SYS_ERR_INVALID);
    CHECK(!mb_sys_vm_decommit(NULL, ps, &err));
    CHECK(err == MB_SYS_ERR_INVALID);
    CHECK(!mb_sys_vm_protect_none(NULL, ps, &err));
    CHECK(err == MB_SYS_ERR_INVALID);
    CHECK(!mb_sys_vm_protect_rw(NULL, ps, &err));
    CHECK(err == MB_SYS_ERR_INVALID);
    CHECK(!mb_sys_vm_release(NULL, ps, &err));
    CHECK(err == MB_SYS_ERR_INVALID);

    /* Reserve 4 pages (PROT_NONE / MEM_RESERVE). */
    total = ps * 4u;
    base = (uint8_t *)mb_sys_vm_reserve(total, &err);
    CHECK(base != NULL);
    CHECK(err == MB_SYS_OK);
    CHECK((((uintptr_t)base) & (uintptr_t)(ps - 1u)) == (uintptr_t)0u);

    /* Commit pages 0, 1, 2 (leave page 3 uncommitted). */
    CHECK(mb_sys_vm_commit(base, ps * 3u, &err));
    CHECK(err == MB_SYS_OK);

    /* Newly committed pages must be zero-filled. */
    for (i = 0u; i < ps * 3u; i += 257u) {
        CHECK(base[i] == 0u);
    }

    /* Write distinct patterns to pages 0, 1, 2. */
    memset(base, 0xA1, ps);
    memset(base + ps, 0xB2, ps);
    memset(base + ps * 2u, 0xC3, ps);
    CHECK(base[0] == 0xA1u && base[ps - 1u] == 0xA1u);
    CHECK(base[ps] == 0xB2u && base[ps * 2u - 1u] == 0xB2u);
    CHECK(base[ps * 2u] == 0xC3u && base[ps * 3u - 1u] == 0xC3u);

    /* Turn page 1 into a PROT_NONE guard page; pages 0 and 2 remain RW. */
    CHECK(mb_sys_vm_protect_none(base + ps, ps, &err));
    CHECK(err == MB_SYS_OK);
    CHECK(base[0] == 0xA1u && base[ps - 1u] == 0xA1u);
    CHECK(base[ps * 2u] == 0xC3u && base[ps * 3u - 1u] == 0xC3u);
    base[0] = 0xD4u;
    base[ps * 2u] = 0xE5u;
    CHECK(base[0] == 0xD4u && base[ps * 2u] == 0xE5u);

    /* Restore page 1 to RW and verify its contents survived guard transition. */
    CHECK(mb_sys_vm_protect_rw(base + ps, ps, &err));
    CHECK(err == MB_SYS_OK);
    CHECK(base[ps] == 0xB2u && base[ps * 2u - 1u] == 0xB2u);

    /* Decommit page 0, then re-commit and verify fresh zeroed pages. */
    CHECK(mb_sys_vm_decommit(base, ps, &err));
    CHECK(err == MB_SYS_OK);
    CHECK(mb_sys_vm_commit(base, ps, &err));
    CHECK(err == MB_SYS_OK);
    for (i = 0u; i < ps; i += 131u) {
        CHECK(base[i] == 0u);
    }
    CHECK(base[ps - 1u] == 0u);
    /* Adjacent pages 1 and 2 must remain untouched. */
    CHECK(base[ps] == 0xB2u);
    CHECK(base[ps * 2u] == 0xE5u);

    /* Release the entire 4-page reservation cleanly. */
    CHECK(mb_sys_vm_release(base, total, &err));
    CHECK(err == MB_SYS_OK);
}

/* -------------------------------------------------------------------------
 * 3. Synchronization & futex/ulock (wait_u32 / wake_one / wake_all / yield / pause)
 * ------------------------------------------------------------------------- */

#if TEST_HAVE_PTHREAD
typedef struct TestWakeCtx {
    uint32_t word;
    uint32_t started;
} TestWakeCtx;

static void *test_wake_one_worker(void *arg) {
    TestWakeCtx *ctx = (TestWakeCtx *)arg;
    MbSysErr err = MB_SYS_OK;
    __atomic_store_n(&ctx->started, 1u, __ATOMIC_RELEASE);
    (void)mb_sys_sleep_ns(UINT64_C(3000000), &err); /* 3 ms */
    __atomic_store_n(&ctx->word, 1u, __ATOMIC_RELEASE);
    mb_sys_wake_one_u32(&ctx->word);
    (void)err;
    return NULL;
}

typedef struct TestWakeAllCtx {
    uint32_t gate;
    uint32_t ready;
    uint32_t woken;
} TestWakeAllCtx;

static void *test_wake_all_waiter(void *arg) {
    TestWakeAllCtx *ctx = (TestWakeAllCtx *)arg;
    __atomic_fetch_add(&ctx->ready, 1u, __ATOMIC_ACQ_REL);
    while (__atomic_load_n(&ctx->gate, __ATOMIC_ACQUIRE) == 0u) {
        MbSysWaitResult r = mb_sys_wait_u32(&ctx->gate, 0u, UINT64_C(2000000000));
        if (r == MB_SYS_WAIT_TIMED_OUT) {
            break;
        }
    }
    if (__atomic_load_n(&ctx->gate, __ATOMIC_ACQUIRE) == 1u) {
        __atomic_fetch_add(&ctx->woken, 1u, __ATOMIC_ACQ_REL);
    }
    return NULL;
}
#endif

static void test_sync_primitives(void) {
    uint32_t word = 42u;
    uint8_t misaligned_buf[16];
    uint32_t *misaligned_ptr;
    MbSysWaitResult res;

    memset(misaligned_buf, 0, sizeof(misaligned_buf));
    misaligned_ptr = (uint32_t *)(void *)(misaligned_buf + 1);

    /* CPU pause & thread yield must be safe to call repeatedly. */
    mb_sys_cpu_pause();
    mb_sys_cpu_pause();
    mb_sys_thread_yield();

    /* Invalid / misaligned address checks. */
    CHECK(mb_sys_wait_u32(NULL, 0u, UINT64_C(0)) == MB_SYS_WAIT_INVALID);
    CHECK(mb_sys_wait_u32(misaligned_ptr, 0u, UINT64_C(0)) == MB_SYS_WAIT_INVALID);
    mb_sys_wake_one_u32(NULL);
    mb_sys_wake_one_u32(misaligned_ptr);
    mb_sys_wake_all_u32(NULL);
    mb_sys_wake_all_u32(misaligned_ptr);

    /* Immediate return on value mismatch (both finite and infinite timeouts). */
    res = mb_sys_wait_u32(&word, 41u, UINT64_C(5000000000));
    CHECK(res == MB_SYS_WAIT_MISMATCH);
    res = mb_sys_wait_u32(&word, 99u, MB_SYS_WAIT_INFINITE);
    CHECK(res == MB_SYS_WAIT_MISMATCH);

    /* Zero-timeout wait with matching value returns TIMED_OUT immediately. */
    res = mb_sys_wait_u32(&word, 42u, UINT64_C(0));
    CHECK(res == MB_SYS_WAIT_TIMED_OUT);

    /* Short finite timeout with matching value times out cleanly. */
    res = mb_sys_wait_u32(&word, 42u, UINT64_C(2000000)); /* 2 ms */
    CHECK(res == MB_SYS_WAIT_TIMED_OUT);

    /* Wake with zero waiters is a safe no-op. */
    mb_sys_wake_one_u32(&word);
    mb_sys_wake_all_u32(&word);

#if TEST_HAVE_PTHREAD
    /* Live cross-thread wake_one_u32 test. */
    {
        TestWakeCtx ctx;
        pthread_t th;
        ctx.word = 0u;
        ctx.started = 0u;
        CHECK(pthread_create(&th, NULL, test_wake_one_worker, &ctx) == 0);
        while (__atomic_load_n(&ctx.word, __ATOMIC_ACQUIRE) == 0u) {
            MbSysWaitResult r = mb_sys_wait_u32(&ctx.word, 0u, UINT64_C(2000000000));
            CHECK(r == MB_SYS_WAIT_WOKEN || r == MB_SYS_WAIT_MISMATCH);
        }
        CHECK(pthread_join(th, NULL) == 0);
        CHECK(__atomic_load_n(&ctx.word, __ATOMIC_ACQUIRE) == 1u);
    }

    /* Live cross-thread wake_all_u32 test with 2 waiters. */
    {
        TestWakeAllCtx ctx;
        pthread_t th1;
        pthread_t th2;
        ctx.gate = 0u;
        ctx.ready = 0u;
        ctx.woken = 0u;
        CHECK(pthread_create(&th1, NULL, test_wake_all_waiter, &ctx) == 0);
        CHECK(pthread_create(&th2, NULL, test_wake_all_waiter, &ctx) == 0);
        while (__atomic_load_n(&ctx.ready, __ATOMIC_ACQUIRE) < 2u) {
            mb_sys_thread_yield();
        }
        (void)mb_sys_sleep_ns(UINT64_C(2000000), NULL);
        __atomic_store_n(&ctx.gate, 1u, __ATOMIC_RELEASE);
        mb_sys_wake_all_u32(&ctx.gate);
        CHECK(pthread_join(th1, NULL) == 0);
        CHECK(pthread_join(th2, NULL) == 0);
        CHECK(__atomic_load_n(&ctx.woken, __ATOMIC_ACQUIRE) == 2u);
    }
#endif
}

/* -------------------------------------------------------------------------
 * 4. File & directory I/O in /tmp (cleaned up completely)
 * ------------------------------------------------------------------------- */

static void test_file_and_dir_io(void) {
    char root_dir[256];
    char file_a[320];
    char file_b[320];
    char f_zeta[320];
    char f_alpha[320];
    char f_mid[320];
    char sub_dir[320];
    char cwd_buf[4096];
    char tiny_buf[2];
    size_t cwd_len = 0u;
    MbSysErr err = MB_SYS_OK;
    MbSysStat st;
    MbSysDirList dir_list;
    int32_t fd;
    size_t n = 0u;
    uint8_t rbuf[64];
    const char *msg_head = "BLAZE_SYS_BRIDGE";
    const char *msg_tail = "OFFSET_PAYLOAD!";
    int sn;

    /* getcwd checks */
    CHECK(mb_sys_getcwd(cwd_buf, sizeof(cwd_buf), &cwd_len, &err));
    CHECK(err == MB_SYS_OK);
    CHECK(cwd_len > 0u && cwd_len == strlen(cwd_buf));
    CHECK(!mb_sys_getcwd(NULL, sizeof(cwd_buf), &cwd_len, &err));
    CHECK(err == MB_SYS_ERR_INVALID);
    CHECK(!mb_sys_getcwd(tiny_buf, sizeof(tiny_buf), &cwd_len, &err));
    CHECK(err == MB_SYS_ERR_RANGE || err == MB_SYS_ERR_INVALID);

    /* Create unique temp directory under /tmp */
    sn = snprintf(
        root_dir,
        sizeof(root_dir),
        "/tmp/mblaze_sys_bridge_test_%lu_%lu",
        (unsigned long)mb_sys_getpid(),
        (unsigned long)(mb_sys_mono_ns() & UINT64_C(0xFFFFFFFF))
    );
    CHECK(sn > 0 && (size_t)sn < sizeof(root_dir));

    CHECK(mb_sys_mkdir(root_dir, (uint32_t)0700u, &err));
    CHECK(err == MB_SYS_OK);
    CHECK(mb_sys_stat(root_dir, &st, &err));
    CHECK(err == MB_SYS_OK);
    CHECK(st.kind == MB_SYS_FILE_DIR);

    /* Build child paths */
    CHECK(snprintf(file_a, sizeof(file_a), "%s/io_a.bin", root_dir) > 0);
    CHECK(snprintf(file_b, sizeof(file_b), "%s/io_b.bin", root_dir) > 0);
    CHECK(snprintf(f_zeta, sizeof(f_zeta), "%s/zeta.txt", root_dir) > 0);
    CHECK(snprintf(f_alpha, sizeof(f_alpha), "%s/alpha.txt", root_dir) > 0);
    CHECK(snprintf(f_mid, sizeof(f_mid), "%s/mid.txt", root_dir) > 0);
    CHECK(snprintf(sub_dir, sizeof(sub_dir), "%s/beta_dir", root_dir) > 0);

    /* Invalid open flags / bad fd checks */
    CHECK(mb_sys_open(file_a, 0u, (uint32_t)0600u, &err) < 0);
    CHECK(err == MB_SYS_ERR_INVALID);
    CHECK(mb_sys_open(file_a, (uint32_t)0x8000u | MB_SYS_O_RDONLY, (uint32_t)0600u, &err) < 0);
    CHECK(err == MB_SYS_ERR_INVALID);
    CHECK(!mb_sys_close(-1, &err));
    CHECK(err == MB_SYS_ERR_BAD_FD);
    CHECK(!mb_sys_fsync(-1, &err));
    CHECK(err == MB_SYS_ERR_BAD_FD);

    /* Open, write, pwrite, pread, fstat, fsync, isatty, close */
    fd = mb_sys_open(
        file_a,
        MB_SYS_O_RDWR | MB_SYS_O_CREAT | MB_SYS_O_TRUNC | MB_SYS_O_CLOEXEC,
        (uint32_t)0600u,
        &err
    );
    CHECK(fd >= 0);
    CHECK(err == MB_SYS_OK);
    CHECK(!mb_sys_isatty(fd));

    /* O_EXCL on existing file must fail with ALREADY_EXISTS. */
    CHECK(mb_sys_open(
        file_a,
        MB_SYS_O_WRONLY | MB_SYS_O_CREAT | MB_SYS_O_EXCL,
        (uint32_t)0600u,
        &err
    ) < 0);
    CHECK(err == MB_SYS_ERR_ALREADY_EXISTS);

    /* Zero-length read/write/pread/pwrite are valid no-ops. */
    CHECK(mb_sys_write(fd, NULL, 0u, &n, &err) && n == 0u && err == MB_SYS_OK);
    CHECK(mb_sys_read(fd, NULL, 0u, &n, &err) && n == 0u && err == MB_SYS_OK);
    CHECK(mb_sys_pwrite(fd, NULL, 0u, UINT64_C(0), &n, &err) && n == 0u && err == MB_SYS_OK);
    CHECK(mb_sys_pread(fd, NULL, 0u, UINT64_C(0), &n, &err) && n == 0u && err == MB_SYS_OK);

    /* Sequential write + positional pwrite at offset 16 */
    CHECK(mb_sys_write(fd, msg_head, 16u, &n, &err));
    CHECK(err == MB_SYS_OK && n == 16u);
    CHECK(mb_sys_pwrite(fd, msg_tail, 15u, UINT64_C(16), &n, &err));
    CHECK(err == MB_SYS_OK && n == 15u);

    /* fsync & fstat */
    CHECK(mb_sys_fsync(fd, &err));
    CHECK(err == MB_SYS_OK);
    CHECK(mb_sys_fstat(fd, &st, &err));
    CHECK(err == MB_SYS_OK);
    CHECK(st.kind == MB_SYS_FILE_REGULAR);
    CHECK(st.size == UINT64_C(31));
    CHECK(st.mtime_ns > UINT64_C(0));

    /* pread at offset 16 and offset 0 */
    memset(rbuf, 0, sizeof(rbuf));
    CHECK(mb_sys_pread(fd, rbuf, 15u, UINT64_C(16), &n, &err));
    CHECK(err == MB_SYS_OK && n == 15u);
    CHECK(memcmp(rbuf, msg_tail, 15u) == 0);

    memset(rbuf, 0, sizeof(rbuf));
    CHECK(mb_sys_pread(fd, rbuf, 16u, UINT64_C(0), &n, &err));
    CHECK(err == MB_SYS_OK && n == 16u);
    CHECK(memcmp(rbuf, msg_head, 16u) == 0);

    CHECK(mb_sys_close(fd, &err));
    CHECK(err == MB_SYS_OK);

    /* Rename file_a -> file_b and verify read via sequential mb_sys_read */
    CHECK(mb_sys_rename(file_a, file_b, &err));
    CHECK(err == MB_SYS_OK);
    CHECK(!mb_sys_stat(file_a, &st, &err));
    CHECK(err == MB_SYS_ERR_NOT_FOUND);
    CHECK(mb_sys_stat(file_b, &st, &err));
    CHECK(err == MB_SYS_OK && st.size == UINT64_C(31) && st.kind == MB_SYS_FILE_REGULAR);

    fd = mb_sys_open(file_b, MB_SYS_O_RDONLY | MB_SYS_O_CLOEXEC, (uint32_t)0u, &err);
    CHECK(fd >= 0 && err == MB_SYS_OK);
    memset(rbuf, 0, sizeof(rbuf));
    CHECK(mb_sys_read(fd, rbuf, 31u, &n, &err));
    CHECK(err == MB_SYS_OK && n == 31u);
    CHECK(memcmp(rbuf, msg_head, 16u) == 0);
    CHECK(memcmp(rbuf + 16u, msg_tail, 15u) == 0);
    CHECK(mb_sys_close(fd, &err));

    /* Remove io_b.bin before readdir_sorted test */
    CHECK(mb_sys_unlink(file_b, &err));
    CHECK(err == MB_SYS_OK);
    CHECK(!mb_sys_stat(file_b, &st, &err));
    CHECK(err == MB_SYS_ERR_NOT_FOUND);

    /* Create unsorted entries + subdir and verify mb_sys_readdir_sorted */
    fd = mb_sys_open(f_zeta, MB_SYS_O_WRONLY | MB_SYS_O_CREAT | MB_SYS_O_TRUNC, (uint32_t)0600u, &err);
    CHECK(fd >= 0 && mb_sys_close(fd, &err));
    fd = mb_sys_open(f_alpha, MB_SYS_O_WRONLY | MB_SYS_O_CREAT | MB_SYS_O_TRUNC, (uint32_t)0600u, &err);
    CHECK(fd >= 0 && mb_sys_close(fd, &err));
    fd = mb_sys_open(f_mid, MB_SYS_O_WRONLY | MB_SYS_O_CREAT | MB_SYS_O_TRUNC, (uint32_t)0600u, &err);
    CHECK(fd >= 0 && mb_sys_close(fd, &err));
    CHECK(mb_sys_mkdir(sub_dir, (uint32_t)0700u, &err));

    CHECK(mb_sys_readdir_sorted(root_dir, &dir_list, &err));
    CHECK(err == MB_SYS_OK);
    CHECK(dir_list.len == 4u);
    CHECK(strcmp(dir_list.entries[0].name, "alpha.txt") == 0);
    CHECK(dir_list.entries[0].kind == MB_SYS_FILE_REGULAR);
    CHECK(strcmp(dir_list.entries[1].name, "beta_dir") == 0);
    CHECK(dir_list.entries[1].kind == MB_SYS_FILE_DIR);
    CHECK(strcmp(dir_list.entries[2].name, "mid.txt") == 0);
    CHECK(dir_list.entries[2].kind == MB_SYS_FILE_REGULAR);
    CHECK(strcmp(dir_list.entries[3].name, "zeta.txt") == 0);
    CHECK(dir_list.entries[3].kind == MB_SYS_FILE_REGULAR);

    /* Double-free must be a safe no-op with zero leaks. */
    mb_sys_dir_list_free(&dir_list);
    mb_sys_dir_list_free(&dir_list);

    /* Clean up all temp files and directories. */
    CHECK(mb_sys_unlink(f_zeta, &err));
    CHECK(mb_sys_unlink(f_alpha, &err));
    CHECK(mb_sys_unlink(f_mid, &err));
    CHECK(mb_sys_rmdir(sub_dir, &err));
    CHECK(mb_sys_rmdir(root_dir, &err));
    CHECK(!mb_sys_stat(root_dir, &st, &err));
    CHECK(err == MB_SYS_ERR_NOT_FOUND);
}

/* -------------------------------------------------------------------------
 * 5. Clocks, entropy (normal + deterministic), process & telemetry
 * ------------------------------------------------------------------------- */

static bool test_bytes_all_zero(const uint8_t *buf, size_t len) {
    size_t i;
    for (i = 0u; i < len; ++i) {
        if (buf[i] != 0u) {
            return false;
        }
    }
    return true;
}

static void test_clocks_entropy_and_telemetry(void) {
    uint64_t t_prev;
    uint64_t t_before;
    uint64_t t_after;
    uint64_t wall;
    MbSysErr err = MB_SYS_OK;
    uint8_t os_a[32];
    uint8_t os_b[32];
    uint8_t os_big[300];
    uint8_t det_a[64];
    uint8_t det_b[64];
    uint8_t det_c[64];
    uintptr_t frames[16];
    size_t i;

    /* Monotonicity across tight loop */
    t_prev = mb_sys_mono_ns();
    for (i = 0u; i < 1000u; ++i) {
        uint64_t t_cur = mb_sys_mono_ns();
        CHECK(t_cur >= t_prev);
        t_prev = t_cur;
    }

    /* sleep_ns(0) and short sleep advance monotonic clock */
    CHECK(mb_sys_sleep_ns(UINT64_C(0), &err) && err == MB_SYS_OK);
    t_before = mb_sys_mono_ns();
    CHECK(mb_sys_sleep_ns(UINT64_C(2000000), &err) && err == MB_SYS_OK); /* 2 ms */
    t_after = mb_sys_mono_ns();
    CHECK(t_after >= t_before);
    CHECK((t_after - t_before) >= UINT64_C(1000000)); /* >= 1 ms tolerance */

    /* Wall clock > 2020-01-01T00:00:00Z */
    wall = mb_sys_wall_ns();
    CHECK(wall > UINT64_C(1577836800000000000));

    /* Entropy: normal OS mode */
    CHECK(!mb_sys_entropy_is_deterministic());
    CHECK(mb_sys_getentropy(NULL, 0u, &err) && err == MB_SYS_OK);
    CHECK(!mb_sys_getentropy(NULL, 16u, &err) && err == MB_SYS_ERR_INVALID);

    memset(os_a, 0, sizeof(os_a));
    memset(os_b, 0, sizeof(os_b));
    memset(os_big, 0, sizeof(os_big));
    CHECK(mb_sys_getentropy(os_a, sizeof(os_a), &err) && err == MB_SYS_OK);
    CHECK(mb_sys_getentropy(os_b, sizeof(os_b), &err) && err == MB_SYS_OK);
    CHECK(mb_sys_getentropy(os_big, sizeof(os_big), &err) && err == MB_SYS_OK);
    CHECK(!test_bytes_all_zero(os_a, sizeof(os_a)));
    CHECK(!test_bytes_all_zero(os_b, sizeof(os_b)));
    CHECK(!test_bytes_all_zero(os_big + 256u, sizeof(os_big) - 256u));
    CHECK(memcmp(os_a, os_b, sizeof(os_a)) != 0);

    /* Entropy: deterministic override mode (reproducible across seed reset) */
    mb_sys_entropy_set_deterministic(true, UINT64_C(0x123456789ABCDEF0));
    CHECK(mb_sys_entropy_is_deterministic());
    CHECK(mb_sys_getentropy(det_a, sizeof(det_a), &err) && err == MB_SYS_OK);
    CHECK(!test_bytes_all_zero(det_a, sizeof(det_a)));

    mb_sys_entropy_set_deterministic(true, UINT64_C(0x123456789ABCDEF0));
    CHECK(mb_sys_getentropy(det_b, sizeof(det_b), &err) && err == MB_SYS_OK);
    CHECK(memcmp(det_a, det_b, sizeof(det_a)) == 0);

    /* Different seed produces a different byte stream */
    mb_sys_entropy_set_deterministic(true, UINT64_C(0xFEDCBA9876543210));
    CHECK(mb_sys_getentropy(det_c, sizeof(det_c), &err) && err == MB_SYS_OK);
    CHECK(memcmp(det_a, det_c, sizeof(det_a)) != 0);

    /* Restore normal OS entropy mode */
    mb_sys_entropy_set_deterministic(false, UINT64_C(0));
    CHECK(!mb_sys_entropy_is_deterministic());
    CHECK(mb_sys_getentropy(os_a, sizeof(os_a), &err) && err == MB_SYS_OK);
    CHECK(memcmp(os_a, det_a, sizeof(os_a)) != 0);

    /* Process & telemetry checks */
    CHECK(mb_sys_getpid() > (uint32_t)0u);
    CHECK(mb_sys_cpu_count() >= (uint32_t)1u);
    CHECK(mb_sys_rss_bytes() > UINT64_C(0));
    CHECK(!mb_sys_isatty(-1));

    /* Backtrace capture portable zero-asm stub returns 0 frames cleanly */
    memset(frames, 0, sizeof(frames));
    CHECK(mb_sys_backtrace_capture(frames, 16u) == 0u);
    CHECK(mb_sys_backtrace_capture(NULL, 0u) == 0u);
}

int main(void) {
    test_err_strings_and_coinclusion();
    test_vm_lifecycle();
    test_sync_primitives();
    test_file_and_dir_io();
    test_clocks_entropy_and_telemetry();

    (void)printf("test_sys_bridge: PASS (%lu checks)\n", (unsigned long)g_checks);
    return 0;
}
