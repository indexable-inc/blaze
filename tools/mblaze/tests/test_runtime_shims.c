/*
 * test_runtime_shims.c — Exhaustive ISO C99 verification suite for:
 *   - tools/mblaze/runtime/mblaze_intrinsics.h
 *   - tools/mblaze/runtime/mblaze_atomics.h
 *   - tools/mblaze/runtime/mblaze_os_shim.h
 *
 * Verified under:
 *   1. Default HW __atomic_* mode:
 *      cc -std=c99 -O2 -Wall -Wextra -Werror -Wpedantic -Wconversion \
 *         -fsanitize=address,undefined -Itools/mblaze/runtime \
 *         tools/mblaze/tests/test_runtime_shims.c -o /tmp/test_runtime_shims_hw
 *   2. Single-threaded pure ISO C99 atomic mode:
 *      cc -std=c99 -O2 -Wall -Wextra -Werror -Wpedantic -Wconversion \
 *         -fsanitize=address,undefined -DMBLAZE_SINGLE_THREAD_ATOMICS \
 *         -Itools/mblaze/runtime tools/mblaze/tests/test_runtime_shims.c \
 *         -o /tmp/test_runtime_shims_st
 *   3. Co-inclusion with mblaze_rt.h / mblaze_core.h:
 *      cc -std=c99 -O2 -Wall -Wextra -Werror -Wpedantic -Wconversion \
 *         -fsanitize=address,undefined -DTEST_COINCLUDE_RT \
 *         -Itools/mblaze/runtime tools/mblaze/tests/test_runtime_shims.c \
 *         -o /tmp/test_runtime_shims_rt
 */

#include "mblaze_os_shim.h"
#include "temp_dir.h"
#ifdef TEST_COINCLUDE_RT
#include "mblaze_rt.h"
#endif
#include "mblaze_intrinsics.h"
#include "mblaze_atomics.h"

#if MBLAZE_OS_POSIX
#include <signal.h>
#include <sys/wait.h>
#endif

static uint64_t g_checks = 0ULL;

static void check_fail(const char *expr, const char *file, int line) {
    (void)fprintf(stderr, "FAIL: %s at %s:%d\n", expr, file, line);
    abort();
}

#define CHECK(cond) \
    do { \
        g_checks += 1ULL; \
        if (!(cond)) { \
            check_fail(#cond, __FILE__, __LINE__); \
        } \
    } while (0)

/* -------------------------------------------------------------------------
 * 1. Bit & integer intrinsics tests
 * ------------------------------------------------------------------------- */

static void test_bit_intrinsics(void) {
    /* leading_zeros */
    CHECK(mb_leading_zeros_u8(0u) == 8u);
    CHECK(mb_leading_zeros_u8(1u) == 7u);
    CHECK(mb_leading_zeros_u8(0x80u) == 0u);
    CHECK(mb_leading_zeros_u8(0xFFu) == 0u);

    CHECK(mb_leading_zeros_u16(0u) == 16u);
    CHECK(mb_leading_zeros_u16(1u) == 15u);
    CHECK(mb_leading_zeros_u16(0x0100u) == 7u);
    CHECK(mb_leading_zeros_u16(0x8000u) == 0u);

    CHECK(mb_leading_zeros_u32(0u) == 32u);
    CHECK(mb_leading_zeros_u32(1u) == 31u);
    CHECK(mb_leading_zeros_u32(0x00100000u) == 11u);
    CHECK(mb_leading_zeros_u32(0x80000000u) == 0u);
    CHECK(mb_leading_zeros_u32(UINT32_MAX) == 0u);

    CHECK(mb_leading_zeros_u64(0ULL) == 64u);
    CHECK(mb_leading_zeros_u64(1ULL) == 63u);
    CHECK(mb_leading_zeros_u64(0x0000000100000000ULL) == 31u);
    CHECK(mb_leading_zeros_u64(0x8000000000000000ULL) == 0u);
    CHECK(mb_leading_zeros_u64(UINT64_MAX) == 0u);

    CHECK(mb_leading_zeros_usize(0u) == (uint32_t)(sizeof(size_t) * 8u));
    CHECK(mb_leading_zeros_usize(1u) == (uint32_t)(sizeof(size_t) * 8u - 1u));
    CHECK(mb_leading_zeros_usize(SIZE_MAX) == 0u);

    CHECK(mb_leading_zeros_i8(0) == 8u);
    CHECK(mb_leading_zeros_i8(INT8_MIN) == 0u);
    CHECK(mb_leading_zeros_i8(-1) == 0u);
    CHECK(mb_leading_zeros_i8(1) == 7u);

    CHECK(mb_leading_zeros_i16(0) == 16u);
    CHECK(mb_leading_zeros_i16(INT16_MIN) == 0u);

    CHECK(mb_leading_zeros_i32(0) == 32u);
    CHECK(mb_leading_zeros_i32(INT32_MIN) == 0u);
    CHECK(mb_leading_zeros_i32(INT32_MAX) == 1u);

    CHECK(mb_leading_zeros_i64(0) == 64u);
    CHECK(mb_leading_zeros_i64(INT64_MIN) == 0u);
    CHECK(mb_leading_zeros_i64(INT64_MAX) == 1u);

    CHECK(mb_leading_zeros_isize(0) == (uint32_t)(sizeof(ptrdiff_t) * 8u));
    CHECK(mb_leading_zeros_isize(PTRDIFF_MIN) == 0u);

    /* trailing_zeros */
    CHECK(mb_trailing_zeros_u8(0u) == 8u);
    CHECK(mb_trailing_zeros_u8(1u) == 0u);
    CHECK(mb_trailing_zeros_u8(0x80u) == 7u);

    CHECK(mb_trailing_zeros_u16(0u) == 16u);
    CHECK(mb_trailing_zeros_u16(0x8000u) == 15u);

    CHECK(mb_trailing_zeros_u32(0u) == 32u);
    CHECK(mb_trailing_zeros_u32(1u) == 0u);
    CHECK(mb_trailing_zeros_u32(0x80000000u) == 31u);
    CHECK(mb_trailing_zeros_u32(0x00010000u) == 16u);

    CHECK(mb_trailing_zeros_u64(0ULL) == 64u);
    CHECK(mb_trailing_zeros_u64(1ULL) == 0u);
    CHECK(mb_trailing_zeros_u64(0x8000000000000000ULL) == 63u);
    CHECK(mb_trailing_zeros_u64(0x0000000100000000ULL) == 32u);

    CHECK(mb_trailing_zeros_usize(0u) == (uint32_t)(sizeof(size_t) * 8u));
    CHECK(mb_trailing_zeros_usize(16u) == 4u);

    CHECK(mb_trailing_zeros_i8(INT8_MIN) == 7u);
    CHECK(mb_trailing_zeros_i16(INT16_MIN) == 15u);
    CHECK(mb_trailing_zeros_i32(INT32_MIN) == 31u);
    CHECK(mb_trailing_zeros_i64(INT64_MIN) == 63u);
    CHECK(mb_trailing_zeros_isize(PTRDIFF_MIN) == (uint32_t)(sizeof(ptrdiff_t) * 8u - 1u));

    /* count_ones (verify narrow signed -1 does NOT sign-extend!) */
    CHECK(mb_count_ones_u8(0u) == 0u);
    CHECK(mb_count_ones_u8(0xFFu) == 8u);
    CHECK(mb_count_ones_u16(0xA5A5u) == 8u);
    CHECK(mb_count_ones_u32(0x55555555u) == 16u);
    CHECK(mb_count_ones_u64(0ULL) == 0u);
    CHECK(mb_count_ones_u64(UINT64_MAX) == 64u);
    CHECK(mb_count_ones_u64(0xF0F0F0F00F0F0F0FULL) == 32u);
    CHECK(mb_count_ones_usize(SIZE_MAX) == (uint32_t)(sizeof(size_t) * 8u));

    CHECK(mb_count_ones_i8(-1) == 8u);
    CHECK(mb_count_ones_i8(INT8_MIN) == 1u);
    CHECK(mb_count_ones_i16(-1) == 16u);
    CHECK(mb_count_ones_i32(-1) == 32u);
    CHECK(mb_count_ones_i32(INT32_MIN) == 1u);
    CHECK(mb_count_ones_i64(-1) == 64u);
    CHECK(mb_count_ones_i64(INT64_MIN) == 1u);
    CHECK(mb_count_ones_isize(-1) == (uint32_t)(sizeof(ptrdiff_t) * 8u));

    /* rotate_left / rotate_right */
    CHECK(mb_rotate_left_u8(0x81u, 0u) == 0x81u);
    CHECK(mb_rotate_left_u8(0x81u, 1u) == 0x03u);
    CHECK(mb_rotate_left_u8(0x81u, 8u) == 0x81u);
    CHECK(mb_rotate_left_u8(0x81u, 9u) == 0x03u);
    CHECK(mb_rotate_right_u8(0x03u, 1u) == 0x81u);

    CHECK(mb_rotate_left_u16(0x8001u, 1u) == 0x0003u);
    CHECK(mb_rotate_right_u16(0x0003u, 1u) == 0x8001u);

    CHECK(mb_rotate_left_u32(0x12345678u, 0u) == 0x12345678u);
    CHECK(mb_rotate_left_u32(0x12345678u, 4u) == 0x23456781u);
    CHECK(mb_rotate_left_u32(0x12345678u, 32u) == 0x12345678u);
    CHECK(mb_rotate_right_u32(0x23456781u, 4u) == 0x12345678u);
    CHECK(mb_rotate_right_u32(0x23456781u, 36u) == 0x12345678u);

    CHECK(mb_rotate_left_u64(0x0123456789ABCDEFULL, 8u) == 0x23456789ABCDEF01ULL);
    CHECK(mb_rotate_right_u64(0x23456789ABCDEF01ULL, 8u) == 0x0123456789ABCDEFULL);
    CHECK(mb_rotate_left_u64(0x0123456789ABCDEFULL, 64u) == 0x0123456789ABCDEFULL);
    CHECK(mb_rotate_right_usize(mb_rotate_left_usize((size_t)0xCAFEBABEu, 13u), 13u) == (size_t)0xCAFEBABEu);

    CHECK(mb_rotate_left_i32(INT32_MIN, 1u) == 1);
    CHECK(mb_rotate_right_i32(1, 1u) == INT32_MIN);
    CHECK(mb_rotate_left_i64(INT64_MIN, 1u) == 1);
    CHECK(mb_rotate_right_i64(1, 1u) == INT64_MIN);
    CHECK(mb_rotate_right_i8(mb_rotate_left_i8(-42, 3u), 3u) == -42);
    CHECK(mb_rotate_right_i16(mb_rotate_left_i16(-1234, 5u), 5u) == -1234);
    CHECK(mb_rotate_right_isize(mb_rotate_left_isize(PTRDIFF_MIN, 7u), 7u) == PTRDIFF_MIN);

    /* swap_bytes */
    CHECK(mb_swap_bytes_u8(0xABu) == 0xABu);
    CHECK(mb_swap_bytes_u16(0x1234u) == 0x3412u);
    CHECK(mb_swap_bytes_u32(0x12345678u) == 0x78563412u);
    CHECK(mb_swap_bytes_u64(0x0123456789ABCDEFULL) == 0xEFCDAB8967452301ULL);
    CHECK(mb_swap_bytes_usize(mb_swap_bytes_usize((size_t)0x12345678u)) == (size_t)0x12345678u);
    CHECK(mb_swap_bytes_i8(-5) == -5);
    CHECK(mb_swap_bytes_i16(mb_swap_bytes_i16(INT16_MIN)) == INT16_MIN);
    CHECK(mb_swap_bytes_i32(INT32_MIN) == 0x00000080);
    CHECK(mb_swap_bytes_i64(INT64_MIN) == 0x0000000000000080LL);
    CHECK(mb_swap_bytes_isize(mb_swap_bytes_isize(PTRDIFF_MIN)) == PTRDIFF_MIN);
}

static void test_arithmetic_intrinsics(void) {
    /* wrapping */
    CHECK(mb_wrapping_add_u8(UINT8_MAX, 1u) == 0u);
    CHECK(mb_wrapping_sub_u8(0u, 1u) == UINT8_MAX);
    CHECK(mb_wrapping_mul_u8(16u, 16u) == 0u);
    CHECK(mb_wrapping_neg_u8(1u) == UINT8_MAX);

    CHECK(mb_wrapping_add_u16(UINT16_MAX, 1u) == 0u);
    CHECK(mb_wrapping_sub_u16(0u, 1u) == UINT16_MAX);
    CHECK(mb_wrapping_mul_u16(256u, 256u) == 0u);
    CHECK(mb_wrapping_neg_u16(1u) == UINT16_MAX);

    CHECK(mb_wrapping_add_u32(UINT32_MAX, 1u) == 0u);
    CHECK(mb_wrapping_sub_u32(0u, 1u) == UINT32_MAX);
    CHECK(mb_wrapping_mul_u32(UINT32_MAX, UINT32_MAX) == 1u);
    CHECK(mb_wrapping_neg_u32(1u) == UINT32_MAX);

    CHECK(mb_wrapping_add_u64(UINT64_MAX, 1ULL) == 0ULL);
    CHECK(mb_wrapping_sub_u64(0ULL, 1ULL) == UINT64_MAX);
    CHECK(mb_wrapping_mul_u64(UINT64_MAX, UINT64_MAX) == 1ULL);
    CHECK(mb_wrapping_neg_u64(0ULL) == 0ULL);
    CHECK(mb_wrapping_neg_u64(1ULL) == UINT64_MAX);

    CHECK(mb_wrapping_add_usize(SIZE_MAX, 1u) == 0u);
    CHECK(mb_wrapping_sub_usize(0u, 1u) == SIZE_MAX);

    CHECK(mb_wrapping_add_i8(INT8_MAX, 1) == INT8_MIN);
    CHECK(mb_wrapping_sub_i8(INT8_MIN, 1) == INT8_MAX);
    CHECK(mb_wrapping_mul_i8(INT8_MIN, -1) == INT8_MIN);
    CHECK(mb_wrapping_neg_i8(INT8_MIN) == INT8_MIN);

    CHECK(mb_wrapping_add_i16(INT16_MAX, 1) == INT16_MIN);
    CHECK(mb_wrapping_sub_i16(INT16_MIN, 1) == INT16_MAX);
    CHECK(mb_wrapping_mul_i16(INT16_MIN, -1) == INT16_MIN);
    CHECK(mb_wrapping_neg_i16(INT16_MIN) == INT16_MIN);

    CHECK(mb_wrapping_add_i32(INT32_MAX, 1) == INT32_MIN);
    CHECK(mb_wrapping_sub_i32(INT32_MIN, 1) == INT32_MAX);
    CHECK(mb_wrapping_mul_i32(INT32_MIN, -1) == INT32_MIN);
    CHECK(mb_wrapping_neg_i32(INT32_MIN) == INT32_MIN);

    CHECK(mb_wrapping_add_i64(INT64_MAX, 1) == INT64_MIN);
    CHECK(mb_wrapping_sub_i64(INT64_MIN, 1) == INT64_MAX);
    CHECK(mb_wrapping_mul_i64(INT64_MIN, -1) == INT64_MIN);
    CHECK(mb_wrapping_neg_i64(INT64_MIN) == INT64_MIN);

    CHECK(mb_wrapping_add_isize(PTRDIFF_MAX, 1) == PTRDIFF_MIN);
    CHECK(mb_wrapping_sub_isize(PTRDIFF_MIN, 1) == PTRDIFF_MAX);
    CHECK(mb_wrapping_mul_isize(PTRDIFF_MIN, -1) == PTRDIFF_MIN);
    CHECK(mb_wrapping_neg_isize(PTRDIFF_MIN) == PTRDIFF_MIN);

    /* saturating */
    CHECK(mb_saturating_add_u8(200u, 100u) == UINT8_MAX);
    CHECK(mb_saturating_sub_u8(5u, 10u) == 0u);
    CHECK(mb_saturating_mul_u8(20u, 20u) == UINT8_MAX);

    CHECK(mb_saturating_add_u16(UINT16_MAX, 5u) == UINT16_MAX);
    CHECK(mb_saturating_sub_u16(0u, 1u) == 0u);
    CHECK(mb_saturating_mul_u16(1000u, 1000u) == UINT16_MAX);

    CHECK(mb_saturating_add_u32(UINT32_MAX, 1u) == UINT32_MAX);
    CHECK(mb_saturating_sub_u32(3u, 9u) == 0u);
    CHECK(mb_saturating_mul_u32(UINT32_MAX, 2u) == UINT32_MAX);

    CHECK(mb_saturating_add_u64(UINT64_MAX, 1ULL) == UINT64_MAX);
    CHECK(mb_saturating_sub_u64(0ULL, 1ULL) == 0ULL);
    CHECK(mb_saturating_mul_u64(UINT64_MAX, 2ULL) == UINT64_MAX);

    CHECK(mb_saturating_add_usize(SIZE_MAX, 1u) == SIZE_MAX);
    CHECK(mb_saturating_sub_usize(0u, 1u) == 0u);

    CHECK(mb_saturating_add_i8(INT8_MAX, 1) == INT8_MAX);
    CHECK(mb_saturating_add_i8(INT8_MIN, -1) == INT8_MIN);
    CHECK(mb_saturating_sub_i8(INT8_MIN, 1) == INT8_MIN);
    CHECK(mb_saturating_sub_i8(INT8_MAX, -1) == INT8_MAX);
    CHECK(mb_saturating_mul_i8(INT8_MIN, -1) == INT8_MAX);

    CHECK(mb_saturating_add_i16(INT16_MAX, 1) == INT16_MAX);
    CHECK(mb_saturating_sub_i16(INT16_MIN, 1) == INT16_MIN);
    CHECK(mb_saturating_mul_i16(INT16_MIN, -1) == INT16_MAX);

    CHECK(mb_saturating_add_i32(INT32_MAX, 1) == INT32_MAX);
    CHECK(mb_saturating_add_i32(INT32_MIN, -1) == INT32_MIN);
    CHECK(mb_saturating_sub_i32(INT32_MIN, 1) == INT32_MIN);
    CHECK(mb_saturating_sub_i32(INT32_MAX, -1) == INT32_MAX);
    CHECK(mb_saturating_mul_i32(INT32_MIN, -1) == INT32_MAX);
    CHECK(mb_saturating_mul_i32(INT32_MAX, -2) == INT32_MIN);

    CHECK(mb_saturating_add_i64(INT64_MAX, 1) == INT64_MAX);
    CHECK(mb_saturating_add_i64(INT64_MIN, -1) == INT64_MIN);
    CHECK(mb_saturating_sub_i64(INT64_MIN, 1) == INT64_MIN);
    CHECK(mb_saturating_sub_i64(INT64_MAX, -1) == INT64_MAX);
    CHECK(mb_saturating_mul_i64(INT64_MIN, -1) == INT64_MAX);
    CHECK(mb_saturating_mul_i64(-1, INT64_MIN) == INT64_MAX);
    CHECK(mb_saturating_mul_i64(INT64_MIN, 2) == INT64_MIN);
    CHECK(mb_saturating_mul_i64(INT64_MAX, -2) == INT64_MIN);
    CHECK(mb_saturating_mul_i64(INT64_MIN, 1) == INT64_MIN);
    CHECK(mb_saturating_mul_i64(INT64_MAX, -1) == -INT64_MAX);

    CHECK(mb_saturating_add_isize(PTRDIFF_MAX, 1) == PTRDIFF_MAX);
    CHECK(mb_saturating_sub_isize(PTRDIFF_MIN, 1) == PTRDIFF_MIN);
    CHECK(mb_saturating_mul_isize(PTRDIFF_MIN, -1) == PTRDIFF_MAX);

    /* overflowing */
    {
        MbOverflowU64 ou = mb_overflowing_add_u64(UINT64_MAX, 1ULL);
        CHECK(ou.val == 0ULL && ou.overflowed);
        ou = mb_overflowing_sub_u64(0ULL, 1ULL);
        CHECK(ou.val == UINT64_MAX && ou.overflowed);
        ou = mb_overflowing_mul_u64(UINT64_MAX, 2ULL);
        CHECK(ou.val == UINT64_MAX - 1ULL && ou.overflowed);
        ou = mb_overflowing_mul_u64(UINT64_MAX, 0ULL);
        CHECK(ou.val == 0ULL && !ou.overflowed);
    }
    {
        MbOverflowI64 oi = mb_overflowing_add_i64(INT64_MAX, 1);
        CHECK(oi.val == INT64_MIN && oi.overflowed);
        oi = mb_overflowing_sub_i64(INT64_MIN, 1);
        CHECK(oi.val == INT64_MAX && oi.overflowed);
        oi = mb_overflowing_mul_i64(INT64_MIN, -1);
        CHECK(oi.val == INT64_MIN && oi.overflowed);
        oi = mb_overflowing_mul_i64(-1, INT64_MIN);
        CHECK(oi.val == INT64_MIN && oi.overflowed);
        oi = mb_overflowing_mul_i64(-1, INT64_MAX);
        CHECK(oi.val == -INT64_MAX && !oi.overflowed);
        oi = mb_overflowing_mul_i64(1, INT64_MIN);
        CHECK(oi.val == INT64_MIN && !oi.overflowed);
        oi = mb_overflowing_mul_i64(INT64_MIN, 0);
        CHECK(oi.val == 0 && !oi.overflowed);
    }
    {
        MbOverflowI32 o32 = mb_overflowing_mul_i32(INT32_MIN, -1);
        CHECK(o32.val == INT32_MIN && o32.overflowed);
        o32 = mb_overflowing_add_i32(100, -40);
        CHECK(o32.val == 60 && !o32.overflowed);
    }

    /* checked add/sub/mul/div */
    CHECK(!mb_checked_add_u8(UINT8_MAX, 1u).is_some);
    CHECK(!mb_checked_sub_u8(0u, 1u).is_some);
    CHECK(!mb_checked_mul_u8(16u, 16u).is_some);
    CHECK(!mb_checked_div_u8(10u, 0u).is_some);
    CHECK(mb_checked_div_u8(10u, 3u).is_some && mb_checked_div_u8(10u, 3u).val == 3u);

    CHECK(!mb_checked_add_u64(UINT64_MAX, 1ULL).is_some);
    CHECK(!mb_checked_sub_u64(5ULL, 6ULL).is_some);
    CHECK(!mb_checked_mul_u64(UINT64_MAX, 2ULL).is_some);
    CHECK(!mb_checked_div_u64(42ULL, 0ULL).is_some);
    CHECK(mb_checked_div_u64(UINT64_MAX, 1ULL).is_some &&
          mb_checked_div_u64(UINT64_MAX, 1ULL).val == UINT64_MAX);

    CHECK(!mb_checked_div_i8(INT8_MIN, -1).is_some);
    CHECK(!mb_checked_div_i16(INT16_MIN, -1).is_some);
    CHECK(!mb_checked_div_i32(INT32_MIN, -1).is_some);
    CHECK(!mb_checked_div_i32(1, 0).is_some);
    CHECK(mb_checked_div_i32(INT32_MIN, 1).is_some &&
          mb_checked_div_i32(INT32_MIN, 1).val == INT32_MIN);

    CHECK(!mb_checked_div_i64(INT64_MIN, -1).is_some);
    CHECK(!mb_checked_div_i64(1, 0).is_some);
    CHECK(mb_checked_div_i64(INT64_MIN, 2).is_some &&
          mb_checked_div_i64(INT64_MIN, 2).val == (INT64_MIN / 2));
    CHECK(!mb_checked_div_isize(PTRDIFF_MIN, -1).is_some);

    /* power-of-two & div_ceil */
    CHECK(!mb_is_power_of_two_u8(0u));
    CHECK(mb_is_power_of_two_u8(1u));
    CHECK(mb_is_power_of_two_u8(0x80u));
    CHECK(!mb_is_power_of_two_u8(0x81u));
    CHECK(!mb_is_power_of_two_u64(0ULL));
    CHECK(mb_is_power_of_two_u64(0x8000000000000000ULL));
    CHECK(!mb_is_power_of_two_u64(UINT64_MAX));

    CHECK(mb_next_power_of_two_u8(0u) == 1u);
    CHECK(mb_next_power_of_two_u8(1u) == 1u);
    CHECK(mb_next_power_of_two_u8(2u) == 2u);
    CHECK(mb_next_power_of_two_u8(3u) == 4u);
    CHECK(mb_next_power_of_two_u8(0x80u) == 0x80u);
    CHECK(!mb_checked_next_power_of_two_u8(0x81u).is_some);

    CHECK(mb_next_power_of_two_u32(0u) == 1u);
    CHECK(mb_next_power_of_two_u32(5u) == 8u);
    CHECK(mb_next_power_of_two_u32(0x80000000u) == 0x80000000u);
    CHECK(!mb_checked_next_power_of_two_u32(0x80000001u).is_some);

    CHECK(mb_next_power_of_two_u64(0ULL) == 1ULL);
    CHECK(mb_next_power_of_two_u64(1ULL) == 1ULL);
    CHECK(mb_next_power_of_two_u64(17ULL) == 32ULL);
    CHECK(mb_next_power_of_two_u64(0x8000000000000000ULL) == 0x8000000000000000ULL);
    CHECK(!mb_checked_next_power_of_two_u64(0x8000000000000001ULL).is_some);
    CHECK(!mb_checked_next_power_of_two_u64(UINT64_MAX).is_some);
    CHECK(mb_next_power_of_two_usize(65u) == 128u);

    CHECK(mb_div_ceil_u32(0u, 5u) == 0u);
    CHECK(mb_div_ceil_u32(1u, 5u) == 1u);
    CHECK(mb_div_ceil_u32(5u, 5u) == 1u);
    CHECK(mb_div_ceil_u32(6u, 5u) == 2u);
    CHECK(mb_div_ceil_u64(UINT64_MAX, 1ULL) == UINT64_MAX);
    CHECK(mb_div_ceil_u64(UINT64_MAX, 2ULL) == 0x8000000000000000ULL);
    CHECK(mb_div_ceil_u64(UINT64_MAX, UINT64_MAX) == 1ULL);
    CHECK(!mb_checked_div_ceil_u64(1ULL, 0ULL).is_some);
    CHECK(mb_div_ceil_usize(4097u, 4096u) == 2u);

    /* black_box, likely/unlikely, assume */
    CHECK(mb_black_box_u64(0x123456789ABCDEF0ULL) == 0x123456789ABCDEF0ULL);
    CHECK(mb_black_box_i64(INT64_MIN) == INT64_MIN);
    CHECK(mb_black_box_bool(true));
    CHECK(MB_LIKELY(1 == 1));
    CHECK(!MB_UNLIKELY(1 == 2));
    mb_assume(true);
}

#if MBLAZE_OS_POSIX
static void verify_traps_in_child(void (*fn)(void)) {
    pid_t pid = fork();
    CHECK(pid >= 0);
    if (pid == 0) {
        int devnull = open("/dev/null", O_WRONLY);
        if (devnull >= 0) {
            (void)dup2(devnull, STDERR_FILENO);
            (void)close(devnull);
        }
        fn();
        _exit(0);
    }
    {
        int status = 0;
        pid_t got = waitpid(pid, &status, 0);
        CHECK(got == pid);
        CHECK(WIFSIGNALED(status) && WTERMSIG(status) == SIGABRT);
    }
}

static void trigger_next_pow2_overflow(void) {
    volatile uint64_t x = mb_next_power_of_two_u64(0x8000000000000001ULL);
    (void)x;
}

static void trigger_div_ceil_zero(void) {
    volatile uint64_t x = mb_div_ceil_u64(10ULL, 0ULL);
    (void)x;
}

#ifdef MBLAZE_CHECK_ASSUME
static void trigger_assume_fail(void) {
    mb_assume(false);
}
#endif
#endif

static void test_memory_primitives(void) {
    uint8_t buf[32];
    uint8_t src[16];
    size_t off;

    /* Zero-length NULL safety (no UBSan trap!) */
    mb_memcpy_nonoverlapping(NULL, NULL, 0u);
    mb_memmove(NULL, NULL, 0u);
    mb_memset(NULL, 0xAAu, 0u);
    CHECK(mb_memcmp(NULL, NULL, 0u) == 0);
    mb_zeroize_volatile(NULL, 0u);

    mb_memset(buf, 0x5Au, sizeof(buf));
    for (off = 0u; off < sizeof(buf); ++off) {
        CHECK(buf[off] == 0x5Au);
    }

    for (off = 0u; off < sizeof(src); ++off) {
        src[off] = (uint8_t)(off + 1u);
    }
    mb_memcpy_nonoverlapping(buf, src, sizeof(src));
    CHECK(mb_memcmp(buf, src, sizeof(src)) == 0);

    /* Overlapping memmove forward & backward */
    mb_memmove(buf + 4u, buf, 12u);
    CHECK(mb_memcmp(buf + 4u, src, 12u) == 0);
    mb_memmove(buf, buf + 4u, 12u);
    CHECK(mb_memcmp(buf, src, 12u) == 0);

    /* Unaligned reads/writes at every offset 0..7 */
    for (off = 0u; off < 8u; ++off) {
        uint8_t raw[24];
        mb_memset(raw, 0u, sizeof(raw));

        mb_write_unaligned_u16(raw + off, 0xBEEFu);
        CHECK(mb_read_unaligned_u16(raw + off) == 0xBEEFu);

        mb_write_unaligned_u32(raw + off, 0xCAFEBABEu);
        CHECK(mb_read_unaligned_u32(raw + off) == 0xCAFEBABEu);

        mb_write_unaligned_u64(raw + off, 0x0123456789ABCDEFULL);
        CHECK(mb_read_unaligned_u64(raw + off) == 0x0123456789ABCDEFULL);

        mb_write_unaligned_i32(raw + off, INT32_MIN);
        CHECK(mb_read_unaligned_i32(raw + off) == INT32_MIN);

        mb_write_unaligned_i64(raw + off, INT64_MIN);
        CHECK(mb_read_unaligned_i64(raw + off) == INT64_MIN);

        mb_write_unaligned_usize(raw + off, (size_t)0x12345678u);
        CHECK(mb_read_unaligned_usize(raw + off) == (size_t)0x12345678u);
    }

    /* Volatile read/write & zeroize */
    {
        volatile uint64_t slot = 0ULL;
        uint8_t secret[16];
        uint8_t copy[16];
        mb_volatile_write_u64(&slot, 0xFEEDFACECAFEBEEFULL);
        CHECK(mb_volatile_read_u64(&slot) == 0xFEEDFACECAFEBEEFULL);

        mb_memset(secret, 0xA5u, sizeof(secret));
        mb_volatile_read(copy, secret, sizeof(secret));
        CHECK(mb_memcmp(copy, secret, sizeof(secret)) == 0);

        mb_zeroize_volatile(secret, sizeof(secret));
        for (off = 0u; off < sizeof(secret); ++off) {
            CHECK(mb_volatile_read_u8(&secret[off]) == 0u);
        }

        mb_volatile_write(secret, copy, sizeof(secret));
        CHECK(mb_memcmp(secret, copy, sizeof(secret)) == 0);
        mb_black_box_bytes(secret, sizeof(secret));
    }
}

/* -------------------------------------------------------------------------
 * 2. Atomics tests (all 9 types + CAS + fetch_min/max + wraparound + fences)
 * ------------------------------------------------------------------------- */

static void test_atomics(void) {
    /* Fences */
    mb_atomic_fence(MB_ORD_ACQUIRE);
    mb_atomic_fence(MB_ORD_RELEASE);
    mb_atomic_fence(MB_ORD_ACQREL);
    mb_atomic_fence(MB_ORD_SEQCST);
    mb_atomic_compiler_fence(MB_ORD_ACQUIRE);
    mb_atomic_compiler_fence(MB_ORD_SEQCST);
    MbAtomic__fence(MB_ORD_SEQCST);
    MbAtomic__compiler_fence(MB_ORD_ACQREL);

    /* MbAtomicBool */
    {
        MbAtomicBool b = mb_atomic_bool_new(false);
        MbAtomicCasBool c;
        CHECK(!mb_atomic_bool_load(&b, MB_ORD_SEQCST));
        mb_atomic_bool_store(&b, true, MB_ORD_RELEASE);
        CHECK(mb_atomic_bool_load(&b, MB_ORD_ACQUIRE));
        CHECK(mb_atomic_bool_swap(&b, false, MB_ORD_ACQREL) == true);
        CHECK(!mb_atomic_bool_load(&b, MB_ORD_RELAXED));

        /* CAS fail then succeed */
        c = MbAtomicBool__compare_exchange(&b, true, false, MB_ORD_SEQCST, MB_ORD_ACQUIRE);
        CHECK(!c.ok && c.value == false);
        c = MbAtomicBool__compare_exchange(&b, false, true, MB_ORD_ACQREL, MB_ORD_RELAXED);
        CHECK(c.ok && c.value == false);
        CHECK(mb_atomic_bool_load(&b, MB_ORD_SEQCST) == true);

        /* CAS weak loop */
        do {
            c = MbAtomicBool__compare_exchange_weak(&b, true, false, MB_ORD_SEQCST, MB_ORD_RELAXED);
        } while (!c.ok && c.value == true);
        CHECK(c.ok && !mb_atomic_bool_load(&b, MB_ORD_SEQCST));

        CHECK(MbAtomicBool__fetch_or(&b, true, MB_ORD_SEQCST) == false);
        CHECK(MbAtomicBool__fetch_and(&b, false, MB_ORD_SEQCST) == true);
        CHECK(MbAtomicBool__fetch_xor(&b, true, MB_ORD_SEQCST) == false);
        CHECK(MbAtomicBool__fetch_nand(&b, true, MB_ORD_SEQCST) == true);
        CHECK(MbAtomicBool__into_inner(b) == false);
    }

    /* MbAtomicU8 wraparound, CAS, bitops, min/max */
    {
        MbAtomicU8 a = mb_atomic_u8_new(UINT8_MAX);
        MbAtomicCasU8 c;
        CHECK(mb_atomic_u8_fetch_add(&a, 1u, MB_ORD_SEQCST) == UINT8_MAX);
        CHECK(mb_atomic_u8_load(&a, MB_ORD_SEQCST) == 0u);
        CHECK(mb_atomic_u8_fetch_sub(&a, 1u, MB_ORD_SEQCST) == 0u);
        CHECK(mb_atomic_u8_load(&a, MB_ORD_SEQCST) == UINT8_MAX);

        CHECK(MbAtomicU8__fetch_and(&a, 0x0Fu, MB_ORD_ACQREL) == UINT8_MAX);
        CHECK(MbAtomicU8__fetch_or(&a, 0xA0u, MB_ORD_ACQREL) == 0x0Fu);
        CHECK(MbAtomicU8__fetch_xor(&a, 0xFFu, MB_ORD_ACQREL) == 0xAFu);
        CHECK(mb_atomic_u8_load(&a, MB_ORD_SEQCST) == 0x50u);

        CHECK(MbAtomicU8__fetch_min(&a, 0x60u, MB_ORD_SEQCST) == 0x50u);
        CHECK(mb_atomic_u8_load(&a, MB_ORD_SEQCST) == 0x50u);
        CHECK(MbAtomicU8__fetch_min(&a, 0x10u, MB_ORD_SEQCST) == 0x50u);
        CHECK(mb_atomic_u8_load(&a, MB_ORD_SEQCST) == 0x10u);
        CHECK(MbAtomicU8__fetch_max(&a, 0x05u, MB_ORD_SEQCST) == 0x10u);
        CHECK(MbAtomicU8__fetch_max(&a, 0xF0u, MB_ORD_SEQCST) == 0x10u);
        CHECK(mb_atomic_u8_load(&a, MB_ORD_SEQCST) == 0xF0u);

        c = MbAtomicU8__compare_exchange(&a, 0x11u, 0x22u, MB_ORD_SEQCST, MB_ORD_RELAXED);
        CHECK(!c.ok && c.value == 0xF0u);
        c = MbAtomicU8__compare_exchange(&a, 0xF0u, 0x33u, MB_ORD_SEQCST, MB_ORD_RELAXED);
        CHECK(c.ok && c.value == 0xF0u);
        CHECK(MbAtomicU8__into_inner(a) == 0x33u);
    }

    /* MbAtomicU16 */
    {
        MbAtomicU16 a = MbAtomicU16__new(UINT16_MAX);
        MbAtomicCasU16 c;
        CHECK(MbAtomicU16__fetch_add(&a, 1u, MB_ORD_SEQCST) == UINT16_MAX);
        CHECK(MbAtomicU16__load(&a, MB_ORD_SEQCST) == 0u);
        CHECK(MbAtomicU16__fetch_sub(&a, 2u, MB_ORD_SEQCST) == 0u);
        CHECK(MbAtomicU16__load(&a, MB_ORD_SEQCST) == 0xFFFEu);
        CHECK(MbAtomicU16__fetch_min(&a, 100u, MB_ORD_SEQCST) == 0xFFFEu);
        CHECK(MbAtomicU16__fetch_max(&a, 500u, MB_ORD_SEQCST) == 100u);
        c = MbAtomicU16__compare_exchange(&a, 500u, 777u, MB_ORD_ACQREL, MB_ORD_ACQUIRE);
        CHECK(c.ok && c.value == 500u);
        CHECK(MbAtomicU16__swap(&a, 999u, MB_ORD_SEQCST) == 777u);
        CHECK(MbAtomicU16__load(&a, MB_ORD_RELAXED) == 999u);
    }

    /* MbAtomicU32 */
    {
        MbAtomicU32 a = mb_atomic_u32_new(UINT32_MAX);
        MbAtomicCasU32 c;
        CHECK(mb_atomic_u32_fetch_add(&a, 1u, MB_ORD_SEQCST) == UINT32_MAX);
        CHECK(mb_atomic_u32_load(&a, MB_ORD_SEQCST) == 0u);
        CHECK(mb_atomic_u32_fetch_sub(&a, 1u, MB_ORD_SEQCST) == 0u);
        CHECK(mb_atomic_u32_load(&a, MB_ORD_SEQCST) == UINT32_MAX);
        CHECK(MbAtomicU32__fetch_and(&a, 0xFFFF0000u, MB_ORD_SEQCST) == UINT32_MAX);
        CHECK(MbAtomicU32__fetch_or(&a, 0x0000BEEFu, MB_ORD_SEQCST) == 0xFFFF0000u);
        CHECK(MbAtomicU32__fetch_xor(&a, 0xFFFF0000u, MB_ORD_SEQCST) == 0xFFFFBEEFu);
        CHECK(mb_atomic_u32_load(&a, MB_ORD_SEQCST) == 0x0000BEEFu);
        CHECK(MbAtomicU32__fetch_min(&a, 10u, MB_ORD_SEQCST) == 0x0000BEEFu);
        CHECK(MbAtomicU32__fetch_max(&a, 1000u, MB_ORD_SEQCST) == 10u);
        c = MbAtomicU32__compare_exchange(&a, 999u, 1u, MB_ORD_SEQCST, MB_ORD_SEQCST);
        CHECK(!c.ok && c.value == 1000u);
        do {
            c = MbAtomicU32__compare_exchange_weak(&a, 1000u, 2000u, MB_ORD_RELEASE, MB_ORD_RELAXED);
        } while (!c.ok && c.value == 1000u);
        CHECK(c.ok && mb_atomic_u32_load(&a, MB_ORD_ACQUIRE) == 2000u);
    }

    /* MbAtomicU64 */
    {
        MbAtomicU64 a = mb_atomic_u64_new(UINT64_MAX);
        MbAtomicCasU64 c;
        CHECK(mb_atomic_u64_fetch_add(&a, 1ULL, MB_ORD_SEQCST) == UINT64_MAX);
        CHECK(mb_atomic_u64_load(&a, MB_ORD_SEQCST) == 0ULL);
        CHECK(mb_atomic_u64_fetch_sub(&a, 1ULL, MB_ORD_SEQCST) == 0ULL);
        CHECK(mb_atomic_u64_load(&a, MB_ORD_SEQCST) == UINT64_MAX);
        CHECK(MbAtomicU64__fetch_min(&a, 42ULL, MB_ORD_SEQCST) == UINT64_MAX);
        CHECK(MbAtomicU64__fetch_max(&a, 0x100000000ULL, MB_ORD_SEQCST) == 42ULL);
        CHECK(MbAtomicU64__fetch_and(&a, 0x100000000ULL, MB_ORD_SEQCST) == 0x100000000ULL);
        CHECK(MbAtomicU64__fetch_or(&a, 0x55ULL, MB_ORD_SEQCST) == 0x100000000ULL);
        CHECK(MbAtomicU64__fetch_xor(&a, 0x55ULL, MB_ORD_SEQCST) == 0x100000055ULL);
        c = MbAtomicU64__compare_exchange(&a, 0x100000000ULL, 0x200000000ULL, MB_ORD_SEQCST, MB_ORD_RELAXED);
        CHECK(c.ok && mb_atomic_u64_load(&a, MB_ORD_SEQCST) == 0x200000000ULL);
    }

    /* MbAtomicUsize */
    {
        MbAtomicUsize a = mb_atomic_usize_new(SIZE_MAX);
        CHECK(mb_atomic_usize_fetch_add(&a, 1u, MB_ORD_SEQCST) == SIZE_MAX);
        CHECK(mb_atomic_usize_load(&a, MB_ORD_SEQCST) == 0u);
        CHECK(MbAtomicUsize__fetch_max(&a, 4096u, MB_ORD_SEQCST) == 0u);
        CHECK(MbAtomicUsize__fetch_min(&a, 256u, MB_ORD_SEQCST) == 4096u);
        CHECK(*MbAtomicUsize__get_mut(&a) == 256u);
    }

    /* MbAtomicI32 — signed wraparound & signed min/max */
    {
        MbAtomicI32 a = MbAtomicI32__new(INT32_MAX);
        MbAtomicCasI32 c;
        CHECK(MbAtomicI32__fetch_add(&a, 1, MB_ORD_SEQCST) == INT32_MAX);
        CHECK(MbAtomicI32__load(&a, MB_ORD_SEQCST) == INT32_MIN);
        CHECK(MbAtomicI32__fetch_sub(&a, 1, MB_ORD_SEQCST) == INT32_MIN);
        CHECK(MbAtomicI32__load(&a, MB_ORD_SEQCST) == INT32_MAX);

        CHECK(MbAtomicI32__fetch_min(&a, -50, MB_ORD_SEQCST) == INT32_MAX);
        CHECK(MbAtomicI32__load(&a, MB_ORD_SEQCST) == -50);
        CHECK(MbAtomicI32__fetch_min(&a, 10, MB_ORD_SEQCST) == -50);
        CHECK(MbAtomicI32__load(&a, MB_ORD_SEQCST) == -50);
        CHECK(MbAtomicI32__fetch_max(&a, -100, MB_ORD_SEQCST) == -50);
        CHECK(MbAtomicI32__load(&a, MB_ORD_SEQCST) == -50);
        CHECK(MbAtomicI32__fetch_max(&a, 5, MB_ORD_SEQCST) == -50);
        CHECK(MbAtomicI32__load(&a, MB_ORD_SEQCST) == 5);

        c = MbAtomicI32__compare_exchange(&a, 5, -7, MB_ORD_ACQREL, MB_ORD_ACQUIRE);
        CHECK(c.ok && MbAtomicI32__load(&a, MB_ORD_SEQCST) == -7);
    }

    /* MbAtomicI64 — signed wraparound & signed min/max */
    {
        MbAtomicI64 a = MbAtomicI64__new(INT64_MAX);
        MbAtomicCasI64 c;
        CHECK(MbAtomicI64__fetch_add(&a, 1, MB_ORD_SEQCST) == INT64_MAX);
        CHECK(MbAtomicI64__load(&a, MB_ORD_SEQCST) == INT64_MIN);
        CHECK(MbAtomicI64__fetch_sub(&a, 1, MB_ORD_SEQCST) == INT64_MIN);
        CHECK(MbAtomicI64__load(&a, MB_ORD_SEQCST) == INT64_MAX);

        CHECK(MbAtomicI64__fetch_min(&a, INT64_MIN, MB_ORD_SEQCST) == INT64_MAX);
        CHECK(MbAtomicI64__load(&a, MB_ORD_SEQCST) == INT64_MIN);
        CHECK(MbAtomicI64__fetch_max(&a, -1, MB_ORD_SEQCST) == INT64_MIN);
        CHECK(MbAtomicI64__load(&a, MB_ORD_SEQCST) == -1);
        CHECK(MbAtomicI64__fetch_and(&a, 0xFF, MB_ORD_SEQCST) == -1);
        CHECK(MbAtomicI64__fetch_or(&a, 0x100, MB_ORD_SEQCST) == 0xFF);
        CHECK(MbAtomicI64__fetch_xor(&a, 0xFF, MB_ORD_SEQCST) == 0x1FF);
        CHECK(MbAtomicI64__load(&a, MB_ORD_SEQCST) == 0x100);

        c = MbAtomicI64__compare_exchange(&a, 0x100, -42, MB_ORD_SEQCST, MB_ORD_RELAXED);
        CHECK(c.ok && MbAtomicI64__into_inner(a) == -42);
    }

    /* MbAtomicPtr */
    {
        int x = 1;
        int y = 2;
        MbAtomicPtr p = MbAtomicPtr__new(NULL);
        MbAtomicCasPtr c;
        CHECK(MbAtomicPtr__load(&p, MB_ORD_SEQCST) == NULL);
        MbAtomicPtr__store(&p, &x, MB_ORD_RELEASE);
        CHECK(MbAtomicPtr__load(&p, MB_ORD_ACQUIRE) == &x);
        c = MbAtomicPtr__compare_exchange(&p, &y, &x, MB_ORD_SEQCST, MB_ORD_ACQUIRE);
        CHECK(!c.ok && c.value == &x);
        c = MbAtomicPtr__compare_exchange(&p, &x, &y, MB_ORD_SEQCST, MB_ORD_ACQUIRE);
        CHECK(c.ok && c.value == &x);
        do {
            c = MbAtomicPtr__compare_exchange_weak(&p, &y, &x, MB_ORD_ACQREL, MB_ORD_RELAXED);
        } while (!c.ok && c.value == &y);
        CHECK(c.ok && MbAtomicPtr__load(&p, MB_ORD_SEQCST) == &x);
        CHECK(MbAtomicPtr__swap(&p, NULL, MB_ORD_SEQCST) == &x);
        CHECK(MbAtomicPtr__into_inner(p) == NULL);
    }

#ifndef TEST_COINCLUDE_RT
    /* Standalone MbAtomic<Ty>__* ordering-aware API for Bool/U8/U32/U64/Usize */
    {
        MbAtomicBool ab = MbAtomicBool__new(true);
        MbAtomicU8 a8 = MbAtomicU8__new(10u);
        MbAtomicU32 a32 = MbAtomicU32__new(100u);
        MbAtomicU64 a64 = MbAtomicU64__new(1000ULL);
        MbAtomicUsize az = MbAtomicUsize__new(64u);

        CHECK(MbAtomicBool__load(&ab, MB_ORD_ACQUIRE) == true);
        MbAtomicBool__store(&ab, false, MB_ORD_RELEASE);
        CHECK(MbAtomicBool__swap(&ab, true, MB_ORD_SEQCST) == false);

        CHECK(MbAtomicU8__fetch_add(&a8, 5u, MB_ORD_SEQCST) == 10u);
        CHECK(MbAtomicU8__fetch_sub(&a8, 3u, MB_ORD_SEQCST) == 15u);
        CHECK(MbAtomicU8__swap(&a8, 99u, MB_ORD_ACQREL) == 12u);
        MbAtomicU8__store(&a8, 7u, MB_ORD_RELEASE);
        CHECK(MbAtomicU8__load(&a8, MB_ORD_ACQUIRE) == 7u);

        CHECK(MbAtomicU32__fetch_add(&a32, 50u, MB_ORD_SEQCST) == 100u);
        CHECK(MbAtomicU32__fetch_sub(&a32, 25u, MB_ORD_SEQCST) == 150u);
        CHECK(MbAtomicU32__swap(&a32, 5u, MB_ORD_SEQCST) == 125u);
        MbAtomicU32__store(&a32, 8u, MB_ORD_RELEASE);
        CHECK(MbAtomicU32__load(&a32, MB_ORD_ACQUIRE) == 8u);

        CHECK(MbAtomicU64__fetch_add(&a64, 500ULL, MB_ORD_SEQCST) == 1000ULL);
        CHECK(MbAtomicU64__fetch_sub(&a64, 250ULL, MB_ORD_SEQCST) == 1500ULL);
        CHECK(MbAtomicU64__swap(&a64, 9ULL, MB_ORD_SEQCST) == 1250ULL);
        MbAtomicU64__store(&a64, 11ULL, MB_ORD_RELEASE);
        CHECK(MbAtomicU64__load(&a64, MB_ORD_ACQUIRE) == 11ULL);

        CHECK(MbAtomicUsize__fetch_add(&az, 36u, MB_ORD_SEQCST) == 64u);
        CHECK(MbAtomicUsize__fetch_sub(&az, 20u, MB_ORD_SEQCST) == 100u);
        CHECK(MbAtomicUsize__swap(&az, 1u, MB_ORD_SEQCST) == 80u);
        MbAtomicUsize__store(&az, 2u, MB_ORD_RELEASE);
        CHECK(MbAtomicUsize__load(&az, MB_ORD_ACQUIRE) == 2u);
    }
#endif
}

/* -------------------------------------------------------------------------
 * 3. OS shim tests (files, stat, mkdir, mmap, env, args, clock, exit)
 * ------------------------------------------------------------------------- */

static void test_os_shims(int argc, const char *const *argv) {
    char root[256];
    char nested[320];
    char rs_path[384];
    char moved_path[384];
    char empty_path[384];
    char exe_path[384];
    char fd_path[384];
    char cwd[1024];
    size_t cwd_len = 0u;
    MbOsErr err = MB_OS_OK;
    MbOsStat st;
    MbOsBuf buf = mb_os_buf_empty();
    MbOsMmap mm = mb_os_mmap_empty();
    const char *sample_rs = "fn main() { println!(\"hello from mblaze\"); }\n";
    const char *append_rs = "// appended line\n";
    size_t page_sz;
    uint64_t t0, t1, rt;

    /* Args */
    mb_os_args_init(argc, argv);
    CHECK(mb_os_process_argc() == (size_t)argc);
    CHECK(mb_os_process_argv(0u) != NULL);
    CHECK(mb_os_process_argv((size_t)argc) == NULL);

    /* Env */
    CHECK(mb_os_setenv("MBLAZE_TEST_SHIM_ENV", "v1", true, &err) && err == MB_OS_OK);
    CHECK(mb_os_getenv("MBLAZE_TEST_SHIM_ENV") != NULL);
    CHECK(strcmp(mb_os_getenv("MBLAZE_TEST_SHIM_ENV"), "v1") == 0);
    CHECK(mb_os_setenv("MBLAZE_TEST_SHIM_ENV", "v2", false, &err) && err == MB_OS_OK);
    CHECK(strcmp(mb_os_getenv("MBLAZE_TEST_SHIM_ENV"), "v1") == 0);
    CHECK(mb_os_setenv("MBLAZE_TEST_SHIM_ENV", "v2", true, &err) && err == MB_OS_OK);
    CHECK(strcmp(mb_os_getenv("MBLAZE_TEST_SHIM_ENV"), "v2") == 0);
    CHECK(mb_os_unsetenv("MBLAZE_TEST_SHIM_ENV", &err) && err == MB_OS_OK);
    CHECK(mb_os_getenv("MBLAZE_TEST_SHIM_ENV") == NULL);

    /* Clock */
    t0 = mb_os_monotonic_ns();
    {
        volatile uint64_t spin = 0ULL;
        uint32_t i;
        for (i = 0u; i < 10000u; ++i) {
            spin += i;
        }
        (void)spin;
    }
    t1 = mb_os_monotonic_ns();
    CHECK(t1 >= t0);
    CHECK(mb_os_monotonic_elapsed_ns(t0) >= (t1 - t0));
    rt = mb_os_realtime_ns();
    CHECK(rt > 1000000000000000000ULL);

    /* getcwd & page_size */
    CHECK(mb_os_getcwd(cwd, sizeof(cwd), &cwd_len, &err) && err == MB_OS_OK && cwd_len > 0u);
    page_sz = mb_os_page_size();
    CHECK(page_sz >= 4096u && mb_is_power_of_two_usize(page_sz));

    /* Directory tree creation & stat */
#if MBLAZE_OS_POSIX
    (void)snprintf(root, sizeof(root), MB_TEST_TEMP_DIR "/mblaze_os_shim_test_%lu", (unsigned long)getpid());
#else
    (void)snprintf(root, sizeof(root), MB_TEST_TEMP_DIR "/mblaze_os_shim_test");
#endif
    (void)snprintf(nested, sizeof(nested), "%s/src/nested", root);
    (void)snprintf(rs_path, sizeof(rs_path), "%s/main.rs", nested);
    (void)snprintf(moved_path, sizeof(moved_path), "%s/main_renamed.rs", nested);
    (void)snprintf(empty_path, sizeof(empty_path), "%s/empty.rs", nested);
    (void)snprintf(exe_path, sizeof(exe_path), "%s/out_bin", nested);
    (void)snprintf(fd_path, sizeof(fd_path), "%s/pread_pwrite.bin", nested);

    CHECK(mb_os_mkdir_all(nested, 0755u, &err) && err == MB_OS_OK);
    CHECK(mb_os_exists(nested) && mb_os_is_dir(nested) && !mb_os_is_file(nested));
    /* Idempotent mkdir_all */
    CHECK(mb_os_mkdir_all(nested, 0755u, &err) && err == MB_OS_OK);

    /* Write, stat, read, append */
    CHECK(mb_os_write_file(rs_path, sample_rs, strlen(sample_rs), &err) && err == MB_OS_OK);
    CHECK(mb_os_stat(rs_path, &st, &err) && err == MB_OS_OK);
    CHECK(st.exists && st.kind == MB_OS_FILE_REGULAR && st.size == (uint64_t)strlen(sample_rs));
    CHECK(st.mtime_ns > 0ULL);
    CHECK(mb_os_is_file(rs_path) && !mb_os_is_dir(rs_path));

    CHECK(mb_os_read_file(rs_path, &buf, &err) && err == MB_OS_OK);
    CHECK(buf.len == strlen(sample_rs));
    CHECK(buf.data[buf.len] == (uint8_t)'\0');
    CHECK(memcmp(buf.data, sample_rs, buf.len) == 0);
    mb_os_buf_free(&buf);

    CHECK(mb_os_append_file(rs_path, append_rs, strlen(append_rs), &err) && err == MB_OS_OK);
    CHECK(mb_os_read_file(rs_path, &buf, &err) && err == MB_OS_OK);
    CHECK(buf.len == strlen(sample_rs) + strlen(append_rs));
    CHECK(memcmp(buf.data, sample_rs, strlen(sample_rs)) == 0);
    CHECK(memcmp(buf.data + strlen(sample_rs), append_rs, strlen(append_rs)) == 0);
    mb_os_buf_free(&buf);

    /* Non-existent file error path */
    CHECK(!mb_os_read_file("/tmp/mblaze_definitely_does_not_exist_999999.rs", &buf, &err));
    CHECK(err == MB_OS_ERR_NOT_FOUND && buf.data == NULL);

    /* Empty file read + mmap_ro (zero-length safe!) */
    CHECK(mb_os_write_file(empty_path, NULL, 0u, &err) && err == MB_OS_OK);
    CHECK(mb_os_read_file(empty_path, &buf, &err) && err == MB_OS_OK);
    CHECK(buf.len == 0u && buf.data != NULL && buf.data[0] == 0u);
    mb_os_buf_free(&buf);

    CHECK(mb_os_mmap_file_ro(empty_path, &mm, &err) && err == MB_OS_OK);
    CHECK(mm.len == 0u && !mm.is_mapped && mm.ptr == NULL);
    CHECK(mb_os_munmap(&mm, &err) && err == MB_OS_OK);

    /* Non-empty file mmap_ro */
    CHECK(mb_os_mmap_file_ro(rs_path, &mm, &err) && err == MB_OS_OK);
    CHECK(mm.is_mapped && mm.ptr != NULL && mm.len == strlen(sample_rs) + strlen(append_rs));
    CHECK(memcmp(mm.ptr, sample_rs, strlen(sample_rs)) == 0);
    CHECK(mb_os_munmap(&mm, &err) && err == MB_OS_OK);
    CHECK(!mm.is_mapped && mm.ptr == NULL);

    /* Anonymous RW mmap */
    CHECK(mb_os_mmap_anon_rw(page_sz, &mm, &err) && err == MB_OS_OK);
    CHECK(mm.is_mapped && mm.ptr != NULL && mm.len == page_sz);
    mb_memset(mm.ptr, 0x3Cu, page_sz);
    CHECK(((const uint8_t *)mm.ptr)[0] == 0x3Cu && ((const uint8_t *)mm.ptr)[page_sz - 1u] == 0x3Cu);
    CHECK(mb_os_munmap(&mm, &err) && err == MB_OS_OK);

    /* Executable output binary write */
    {
        const char *stub = "#!/bin/sh\nexit 0\n";
        CHECK(mb_os_write_file_executable(exe_path, stub, strlen(stub), &err) && err == MB_OS_OK);
        CHECK(mb_os_stat(exe_path, &st, &err) && err == MB_OS_OK);
        CHECK((st.mode & 0111u) != 0u);
    }

    /* Low-level fd pread/pwrite/fsync */
    {
        int fd = -1;
        size_t nw = 0u, nr = 0u;
        uint8_t out_bytes[8] = { 1u, 2u, 3u, 4u, 5u, 6u, 7u, 8u };
        uint8_t in_bytes[4] = { 0u, 0u, 0u, 0u };
        CHECK(mb_os_open_write_create(fd_path, 0644u, &fd, &err) && err == MB_OS_OK && fd >= 0);
        CHECK(mb_os_pwrite(fd, out_bytes, sizeof(out_bytes), 0ULL, &nw, &err) && nw == sizeof(out_bytes));
        CHECK(mb_os_fsync(fd, &err) && err == MB_OS_OK);
        CHECK(mb_os_close(fd, &err) && err == MB_OS_OK);

        fd = -1;
        CHECK(mb_os_open_read(fd_path, &fd, &err) && err == MB_OS_OK && fd >= 0);
        CHECK(mb_os_pread(fd, in_bytes, sizeof(in_bytes), 4ULL, &nr, &err) && nr == 4u);
        CHECK(in_bytes[0] == 5u && in_bytes[1] == 6u && in_bytes[2] == 7u && in_bytes[3] == 8u);
        CHECK(mb_os_close(fd, &err) && err == MB_OS_OK);
    }

    /* Rename & cleanup */
    CHECK(mb_os_rename(rs_path, moved_path, &err) && err == MB_OS_OK);
    CHECK(!mb_os_exists(rs_path) && mb_os_exists(moved_path));

    CHECK(mb_os_remove_file(moved_path, &err) && err == MB_OS_OK);
    CHECK(mb_os_remove_file(empty_path, &err) && err == MB_OS_OK);
    CHECK(mb_os_remove_file(exe_path, &err) && err == MB_OS_OK);
    CHECK(mb_os_remove_file(fd_path, &err) && err == MB_OS_OK);
    CHECK(mb_os_rmdir(nested, &err) && err == MB_OS_OK);
    {
        char src_dir[320];
        (void)snprintf(src_dir, sizeof(src_dir), "%s/src", root);
        CHECK(mb_os_rmdir(src_dir, &err) && err == MB_OS_OK);
    }
    CHECK(mb_os_rmdir(root, &err) && err == MB_OS_OK);
    CHECK(!mb_os_exists(root));

#if MBLAZE_OS_POSIX
    /* Verify mb_os_exit in a forked child */
    {
        pid_t pid = fork();
        CHECK(pid >= 0);
        if (pid == 0) {
            mb_os_exit(42);
        }
        {
            int status = 0;
            CHECK(waitpid(pid, &status, 0) == pid);
            CHECK(WIFEXITED(status) && WEXITSTATUS(status) == 42);
        }
    }
#endif
}

int main(int argc, char **argv) {
    test_bit_intrinsics();
    test_arithmetic_intrinsics();
    test_memory_primitives();
#if MBLAZE_OS_POSIX
    verify_traps_in_child(trigger_next_pow2_overflow);
    verify_traps_in_child(trigger_div_ceil_zero);
#ifdef MBLAZE_CHECK_ASSUME
    verify_traps_in_child(trigger_assume_fail);
#endif
#endif
    test_atomics();
    test_os_shims(argc, (const char *const *)argv);

    (void)printf("PASS test_runtime_shims (mode=%s%s, %llu checks, 0 warnings/UB/leaks)\n",
                 MBLAZE_ATOMICS_HW ? "hw-atomic" : "single-thread-c99",
#ifdef TEST_COINCLUDE_RT
                 "+mblaze_rt",
#else
                 "",
#endif
                 (unsigned long long)g_checks);
    return 0;
}
