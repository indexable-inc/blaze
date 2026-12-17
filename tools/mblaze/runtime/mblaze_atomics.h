#ifndef MBLAZE_ATOMICS_H
#define MBLAZE_ATOMICS_H

/*
 * mblaze_atomics.h — Scalar atomics with the Stage-0 public C layout.
 *
 * Prefer native GCC/Clang operations. MSVC serializes through a shared
 * lock. Portable C11 uses atomic fields directly and requires compatible
 * scalar representations for the raw pointer API.
 * MBLAZE_SINGLE_THREAD_ATOMICS selects deterministic plain C99 operations.
 *
 * Covers all 12 core::sync::atomic types:
 *   MbAtomicBool, MbAtomicU8, MbAtomicU16, MbAtomicU32, MbAtomicU64,
 *   MbAtomicUsize, MbAtomicI8, MbAtomicI16, MbAtomicI32, MbAtomicI64,
 *   MbAtomicIsize, MbAtomicPtr
 * plus mb_atomic_fence / mb_atomic_compiler_fence.
 *
 * Co-includable standalone OR after mblaze_rt.h / mblaze_core.h with zero duplicate symbols.
 */

#include "mblaze_sys_state.h"
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#if defined(_MSC_VER)
#include <intrin.h>
#endif

#if !defined(MBLAZE_SINGLE_THREAD_ATOMICS) && defined(__ATOMIC_SEQ_CST) && \
    (defined(__GNUC__) || defined(__clang__))
#define MBLAZE_ATOMICS_GNU 1
#define MBLAZE_ATOMICS_HW 1
#elif !defined(MBLAZE_SINGLE_THREAD_ATOMICS) && defined(_MSC_VER)
#define MBLAZE_ATOMICS_HW 1
/* Coalesced across all translation units of the executable. */
__declspec(selectany) volatile long mb_atomic_msvc_lock = 0;
static inline void mb_atom_lock(void) {
    while (_InterlockedExchange(&mb_atomic_msvc_lock, 1L) != 0L) { }
}
static inline void mb_atom_unlock(void) {
    (void)_InterlockedExchange(&mb_atomic_msvc_lock, 0L);
}
#elif !defined(MBLAZE_SINGLE_THREAD_ATOMICS) && !defined(__STDC_NO_ATOMICS__) && \
      defined(__STDC_VERSION__) && __STDC_VERSION__ >= 201112L
#include <stdatomic.h>
#define MBLAZE_ATOMICS_C11 1
#define MBLAZE_ATOMICS_HW 1
#else
#define MBLAZE_ATOMICS_HW 0
static inline void mb_atom_lock(void) { }
static inline void mb_atom_unlock(void) { }
#endif

#ifndef MB_DEF_ORDERING
#define MB_DEF_ORDERING
typedef enum MbOrdering {
    MB_ORD_LESS = -1,
    MB_ORD_EQUAL = 0,
    MB_ORD_GREATER = 1,
    MB_ORD_RELAXED = 10,
    MB_ORD_ACQUIRE = 11,
    MB_ORD_RELEASE = 12,
    MB_ORD_ACQREL = 13,
    MB_ORD_SEQCST = 14
} MbOrdering;
#endif /* MB_DEF_ORDERING */

/* -------------------------------------------------------------------------
 * Internal signed-bit & memory-order helpers
 * ------------------------------------------------------------------------- */

static inline int8_t mb_atom_u8_to_i8(uint8_t bits) {
    int8_t value;
    memcpy(&value, &bits, sizeof(value));
    return value;
}

static inline uint8_t mb_atom_i8_to_u8(int8_t value) {
    uint8_t bits;
    memcpy(&bits, &value, sizeof(bits));
    return bits;
}

static inline int16_t mb_atom_u16_to_i16(uint16_t bits) {
    int16_t value;
    memcpy(&value, &bits, sizeof(value));
    return value;
}

static inline uint16_t mb_atom_i16_to_u16(int16_t value) {
    uint16_t bits;
    memcpy(&bits, &value, sizeof(bits));
    return bits;
}

typedef char MbAtomicWordSizeCheck[sizeof(ptrdiff_t) == sizeof(size_t) ? 1 : -1];

static inline ptrdiff_t mb_atom_usize_to_isize(size_t bits) {
    ptrdiff_t value;
    memcpy(&value, &bits, sizeof(value));
    return value;
}

static inline size_t mb_atom_isize_to_usize(ptrdiff_t value) {
    size_t bits;
    memcpy(&bits, &value, sizeof(bits));
    return bits;
}

static inline int32_t mb_atom_u32_to_i32(uint32_t u) {
    int32_t s = 0;
    memcpy(&s, &u, sizeof(s));
    return s;
}

static inline uint32_t mb_atom_i32_to_u32(int32_t s) {
    uint32_t u = 0u;
    memcpy(&u, &s, sizeof(u));
    return u;
}

static inline int64_t mb_atom_u64_to_i64(uint64_t u) {
    int64_t s = 0;
    memcpy(&s, &u, sizeof(s));
    return s;
}

static inline uint64_t mb_atom_i64_to_u64(int64_t s) {
    uint64_t u = 0u;
    memcpy(&u, &s, sizeof(u));
    return u;
}

static inline void mb_atom_invalid_order(const char *message) {
#ifdef mblaze_panic
    mblaze_panic(message);
#else
    (void)message;
    abort();
#endif
}

static inline void mb_atom_check_rmw(MbOrdering ord) {
    if (ord < MB_ORD_RELAXED || ord > MB_ORD_SEQCST) {
        mb_atom_invalid_order("invalid atomic ordering");
    }
}

static inline void mb_atom_check_load(MbOrdering ord) {
    if (ord != MB_ORD_RELAXED && ord != MB_ORD_ACQUIRE && ord != MB_ORD_SEQCST) {
        mb_atom_invalid_order("invalid atomic load or compare_exchange failure ordering");
    }
}

static inline void mb_atom_check_store(MbOrdering ord) {
    if (ord != MB_ORD_RELAXED && ord != MB_ORD_RELEASE && ord != MB_ORD_SEQCST) {
        mb_atom_invalid_order("invalid atomic store ordering");
    }
}

#if defined(MBLAZE_ATOMICS_GNU)
static inline int mb_atom_mo_rmw(MbOrdering ord) {
    static const int orders[] = {
        __ATOMIC_RELAXED, __ATOMIC_ACQUIRE, __ATOMIC_RELEASE, __ATOMIC_ACQ_REL, __ATOMIC_SEQ_CST
    };
    mb_atom_check_rmw(ord);
    return orders[ord - MB_ORD_RELAXED];
}

static inline int mb_atom_mo_load(MbOrdering ord) {
    mb_atom_check_load(ord);
    return mb_atom_mo_rmw(ord);
}

static inline int mb_atom_mo_store(MbOrdering ord) {
    mb_atom_check_store(ord);
    return mb_atom_mo_rmw(ord);
}

/* The C builtins require failure ordering no stronger than success.
 * Rust permits stronger failure loads, so strengthen success as needed. */
static inline int mb_atom_mo_cas_success(MbOrdering success, MbOrdering failure) {
    int s = mb_atom_mo_rmw(success);
    int f = mb_atom_mo_load(failure);
    if (f == __ATOMIC_SEQ_CST) { return __ATOMIC_SEQ_CST; }
    if (f == __ATOMIC_ACQUIRE) {
        if (s == __ATOMIC_RELAXED) { return __ATOMIC_ACQUIRE; }
        if (s == __ATOMIC_RELEASE) { return __ATOMIC_ACQ_REL; }
    }
    return s;
}
#endif /* MBLAZE_ATOMICS_GNU */

/* -------------------------------------------------------------------------
 * Atomic struct types & CAS Result<T, T> types
 * ------------------------------------------------------------------------- */

#if defined(MBLAZE_ATOMICS_C11)
#define MB_ATOM_STORAGE(T) _Atomic(T)
#define MB_ATOM_INIT(p, v) atomic_init(p, v)
#define MB_ATOM_CHECK_SIZE(T) \
    _Static_assert(sizeof(_Atomic(T)) == sizeof(T), "atomic storage must fit its scalar");
#else
#define MB_ATOM_STORAGE(T) T
#define MB_ATOM_INIT(p, v) (*(p) = (v))
#define MB_ATOM_CHECK_SIZE(T)
#endif

#ifndef MB_DEF_ATOMIC_CORE_TYPES
#define MB_DEF_ATOMIC_CORE_TYPES
typedef struct MbAtomicBool { MB_ATOM_STORAGE(bool) val; } MbAtomicBool;
typedef struct MbAtomicU8 { MB_ATOM_STORAGE(uint8_t) val; } MbAtomicU8;
typedef struct MbAtomicU32 { MB_ATOM_STORAGE(uint32_t) val; } MbAtomicU32;
typedef struct MbAtomicU64 { MB_ATOM_STORAGE(uint64_t) val; } MbAtomicU64;
typedef struct MbAtomicUsize { MB_ATOM_STORAGE(size_t) val; } MbAtomicUsize;
typedef struct MbAtomicIsize { MB_ATOM_STORAGE(ptrdiff_t) val; } MbAtomicIsize;
#endif /* MB_DEF_ATOMIC_CORE_TYPES */

typedef struct MbAtomicU16 { MB_ATOM_STORAGE(uint16_t) val; } MbAtomicU16;
typedef struct MbAtomicI8 { MB_ATOM_STORAGE(int8_t) val; } MbAtomicI8;
typedef struct MbAtomicI16 { MB_ATOM_STORAGE(int16_t) val; } MbAtomicI16;
typedef struct MbAtomicI32 { MB_ATOM_STORAGE(int32_t) val; } MbAtomicI32;
typedef struct MbAtomicI64 { MB_ATOM_STORAGE(int64_t) val; } MbAtomicI64;
typedef struct MbAtomicPtr { MB_ATOM_STORAGE(void *) val; } MbAtomicPtr;

typedef struct MbAtomicCasBool { bool ok; bool value; } MbAtomicCasBool;
typedef struct MbAtomicCasU8 { bool ok; uint8_t value; } MbAtomicCasU8;
typedef struct MbAtomicCasU16 { bool ok; uint16_t value; } MbAtomicCasU16;
typedef struct MbAtomicCasU32 { bool ok; uint32_t value; } MbAtomicCasU32;
typedef struct MbAtomicCasU64 { bool ok; uint64_t value; } MbAtomicCasU64;
typedef struct MbAtomicCasUsize { bool ok; size_t value; } MbAtomicCasUsize;
typedef struct MbAtomicCasI8 { bool ok; int8_t value; } MbAtomicCasI8;
typedef struct MbAtomicCasI16 { bool ok; int16_t value; } MbAtomicCasI16;
typedef struct MbAtomicCasI32 { bool ok; int32_t value; } MbAtomicCasI32;
typedef struct MbAtomicCasI64 { bool ok; int64_t value; } MbAtomicCasI64;
typedef struct MbAtomicCasIsize { bool ok; ptrdiff_t value; } MbAtomicCasIsize;
typedef struct MbAtomicCasPtr { bool ok; void *value; } MbAtomicCasPtr;

/* -------------------------------------------------------------------------
 * Fences: fence & compiler_fence
 * ------------------------------------------------------------------------- */

static inline void mb_atomic_fence(MbOrdering ord) {
    mb_atom_check_rmw(ord);
    if (ord == MB_ORD_RELAXED) { mb_atom_invalid_order("atomic fence cannot be relaxed"); }
#if defined(MBLAZE_ATOMICS_GNU)
    __atomic_thread_fence(mb_atom_mo_rmw(ord));
#elif defined(MBLAZE_ATOMICS_C11)
    atomic_thread_fence(memory_order_seq_cst);
#else
    mb_atom_lock();
    mb_atom_unlock();
#endif
}

static inline void mb_atomic_compiler_fence(MbOrdering ord) {
    mb_atom_check_rmw(ord);
    if (ord == MB_ORD_RELAXED) { mb_atom_invalid_order("compiler fence cannot be relaxed"); }
#if defined(MBLAZE_ATOMICS_GNU)
    __atomic_signal_fence(mb_atom_mo_rmw(ord));
#elif defined(MBLAZE_ATOMICS_C11)
    atomic_signal_fence(memory_order_seq_cst);
#elif defined(_MSC_VER)
    _ReadWriteBarrier();
#elif defined(__ATOMIC_SEQ_CST) && (defined(__GNUC__) || defined(__clang__))
    __atomic_signal_fence(__ATOMIC_SEQ_CST);
#endif
}

static inline void MbAtomic__fence(MbOrdering ord) { mb_atomic_fence(ord); }
static inline void MbAtomic__compiler_fence(MbOrdering ord) { mb_atomic_compiler_fence(ord); }

/* The scalar is always the first member. Convert to its type before access:
 * from_ptr may supply a scalar object with no containing wrapper. */
#if defined(MBLAZE_ATOMICS_GNU)
#define MB_ATOM_LOAD(T, p, ord) return __atomic_load_n(p, mb_atom_mo_load(ord))
#define MB_ATOM_STORE(p, v, ord) __atomic_store_n(p, v, mb_atom_mo_store(ord))
#define MB_ATOM_SWAP(T, p, v, ord) return __atomic_exchange_n(p, v, mb_atom_mo_rmw(ord))
#define MB_ATOM_CAS(p, r, desired, weak, success, failure) \
    (r).ok = __atomic_compare_exchange_n(p, &(r).value, desired, weak, \
        mb_atom_mo_cas_success(success, failure), mb_atom_mo_load(failure))
#elif defined(MBLAZE_ATOMICS_C11)
/* As with the old lock, strengthen all valid orders to sequential consistency.
 * A strong CAS also satisfies the weak contract. */
#define MB_ATOM_LOAD(T, p, ord) \
    mb_atom_check_load(ord); return atomic_load_explicit(p, memory_order_seq_cst)
#define MB_ATOM_STORE(p, v, ord) \
    mb_atom_check_store(ord); atomic_store_explicit(p, v, memory_order_seq_cst)
#define MB_ATOM_SWAP(T, p, v, ord) \
    mb_atom_check_rmw(ord); return atomic_exchange_explicit(p, v, memory_order_seq_cst)
#define MB_ATOM_CAS(p, r, desired, weak, success, failure) \
    mb_atom_check_rmw(success); mb_atom_check_load(failure); \
    (r).ok = atomic_compare_exchange_strong_explicit(p, &(r).value, desired, \
        memory_order_seq_cst, memory_order_seq_cst)
#else
/* Validate before taking the lock, including when a panic can longjmp.
 * A strong CAS is also a valid implementation of the weak operation. */
#define MB_ATOM_LOAD(T, p, ord) \
    mb_atom_check_load(ord); mb_atom_lock(); T old = *(p); mb_atom_unlock(); return old
#define MB_ATOM_STORE(p, v, ord) \
    mb_atom_check_store(ord); mb_atom_lock(); *(p) = (v); mb_atom_unlock()
#define MB_ATOM_SWAP(T, p, v, ord) \
    mb_atom_check_rmw(ord); mb_atom_lock(); T old = *(p); *(p) = (v); mb_atom_unlock(); return old
#define MB_ATOM_CAS(p, r, desired, weak, success, failure) \
    mb_atom_check_rmw(success); mb_atom_check_load(failure); mb_atom_lock(); \
    (r).ok = *(p) == (r).value; \
    if ((r).ok) { *(p) = (desired); } else { (r).value = *(p); } \
    mb_atom_unlock()
#endif

#define MB_DEF_ATOM_BASE(Name, T, Cas, fn) \
    MB_ATOM_CHECK_SIZE(T) \
    static inline Name fn##_new(T v) { Name a; MB_ATOM_INIT(&a.val, v); return a; } \
    static inline T fn##_into_inner(Name a) { return a.val; } \
    static inline T *fn##_get_mut(Name *a) { return (T *)(void *)a; } \
    static inline T fn##_load(const Name *a, MbOrdering ord) { \
        MB_ATOM_LOAD(T, (MB_ATOM_STORAGE(T) const *)(const void *)a, ord); \
    } \
    static inline void fn##_store(Name *a, T v, MbOrdering ord) { \
        MB_ATOM_STORE((MB_ATOM_STORAGE(T) *)(void *)a, v, ord); \
    } \
    static inline T fn##_swap(Name *a, T v, MbOrdering ord) { \
        MB_ATOM_SWAP(T, (MB_ATOM_STORAGE(T) *)(void *)a, v, ord); \
    } \
    static inline Cas fn##_compare_exchange( \
        Name *a, T current, T desired, MbOrdering success, MbOrdering failure) { \
        Cas r; r.value = current; \
        MB_ATOM_CAS((MB_ATOM_STORAGE(T) *)(void *)a, r, desired, false, success, failure); \
        return r; \
    } \
    static inline Cas fn##_compare_exchange_weak( \
        Name *a, T current, T desired, MbOrdering success, MbOrdering failure) { \
        Cas r; r.value = current; \
        MB_ATOM_CAS((MB_ATOM_STORAGE(T) *)(void *)a, r, desired, true, success, failure); \
        return r; \
    }

/* Only the successful RMW needs ordering. Even an unchanged min/max
 * must perform an RMW to participate in a release sequence. */
#define MB_DEF_ATOM_FETCH(Name, T, Cas, fn, op, expr) \
    static inline T fn##_fetch_##op(Name *a, T v, MbOrdering ord) { \
        T old; \
        mb_atom_check_rmw(ord); \
        old = fn##_load(a, MB_ORD_RELAXED); \
        for (;;) { \
            T next = (expr); \
            Cas r = fn##_compare_exchange_weak(a, old, next, ord, MB_ORD_RELAXED); \
            if (r.ok) { return old; } \
            old = r.value; \
        } \
    }

MB_DEF_ATOM_BASE(MbAtomicBool, bool, MbAtomicCasBool, mb_atomic_bool)
MB_DEF_ATOM_FETCH(MbAtomicBool, bool, MbAtomicCasBool, mb_atomic_bool, and, old && v)
MB_DEF_ATOM_FETCH(MbAtomicBool, bool, MbAtomicCasBool, mb_atomic_bool, or, old || v)
MB_DEF_ATOM_FETCH(MbAtomicBool, bool, MbAtomicCasBool, mb_atomic_bool, xor, old != v)
MB_DEF_ATOM_FETCH(MbAtomicBool, bool, MbAtomicCasBool, mb_atomic_bool, nand, !(old && v))

MB_DEF_ATOM_BASE(MbAtomicPtr, void *, MbAtomicCasPtr, mb_atomic_ptr)

/* Integer address arithmetic wraps independently of C object bounds. */
static inline void *mb_atomic_ptr_fetch_byte_add(MbAtomicPtr *a, size_t bytes, MbOrdering ord) {
    mb_atom_check_rmw(ord);
    void *old = mb_atomic_ptr_load(a, MB_ORD_RELAXED);
    for (;;) {
        void *next = (void *)((uintptr_t)old + (uintptr_t)bytes);
        MbAtomicCasPtr cas = mb_atomic_ptr_compare_exchange_weak(a, old, next, ord, MB_ORD_RELAXED);
        if (cas.ok) {
            return old;
        }
        old = cas.value;
    }
}

static inline void *mb_atomic_ptr_fetch_byte_sub(MbAtomicPtr *a, size_t bytes, MbOrdering ord) {
    return mb_atomic_ptr_fetch_byte_add(a, (size_t)0 - bytes, ord);
}

/* Native integer fetches on the fast path. Signed arithmetic always
 * performs the calculation in the unsigned domain, including small types
 * subject to integer promotions. */
#if defined(MBLAZE_ATOMICS_GNU)
#define MB_DEF_ATOM_NATIVE(Name, T, fn, op) \
    static inline T fn##_##op(Name *a, T v, MbOrdering ord) { \
        return __atomic_##op((T *)(void *)a, v, mb_atom_mo_rmw(ord)); \
    }
#define MB_DEF_ATOM_BITS(Name, T, Cas, fn) \
    MB_DEF_ATOM_NATIVE(Name, T, fn, fetch_and) \
    MB_DEF_ATOM_NATIVE(Name, T, fn, fetch_or) \
    MB_DEF_ATOM_NATIVE(Name, T, fn, fetch_xor) \
    MB_DEF_ATOM_NATIVE(Name, T, fn, fetch_nand)
#define MB_DEF_ATOM_UNSIGNED_MATH(Name, T, Cas, fn) \
    MB_DEF_ATOM_NATIVE(Name, T, fn, fetch_add) \
    MB_DEF_ATOM_NATIVE(Name, T, fn, fetch_sub)
#else
#define MB_DEF_ATOM_BITS(Name, T, Cas, fn) \
    MB_DEF_ATOM_FETCH(Name, T, Cas, fn, and, (T)(old & v)) \
    MB_DEF_ATOM_FETCH(Name, T, Cas, fn, or, (T)(old | v)) \
    MB_DEF_ATOM_FETCH(Name, T, Cas, fn, xor, (T)(old ^ v)) \
    MB_DEF_ATOM_FETCH(Name, T, Cas, fn, nand, (T)~(old & v))
#define MB_DEF_ATOM_UNSIGNED_MATH(Name, T, Cas, fn) \
    MB_DEF_ATOM_FETCH(Name, T, Cas, fn, add, (T)((uintmax_t)old + (uintmax_t)v)) \
    MB_DEF_ATOM_FETCH(Name, T, Cas, fn, sub, (T)((uintmax_t)old - (uintmax_t)v))
#endif

#define MB_DEF_ATOM_INT(Name, T, Cas, fn) \
    MB_DEF_ATOM_BASE(Name, T, Cas, fn) \
    MB_DEF_ATOM_BITS(Name, T, Cas, fn) \
    MB_DEF_ATOM_FETCH(Name, T, Cas, fn, min, (T)(v < old ? v : old)) \
    MB_DEF_ATOM_FETCH(Name, T, Cas, fn, max, (T)(v > old ? v : old))

#define MB_DEF_ATOM_UINT(Name, T, Cas, fn) \
    MB_DEF_ATOM_INT(Name, T, Cas, fn) \
    MB_DEF_ATOM_UNSIGNED_MATH(Name, T, Cas, fn)
#define MB_DEF_ATOM_SINT(Name, T, U, Cas, fn, to_u, to_s) \
    MB_DEF_ATOM_INT(Name, T, Cas, fn) \
    MB_DEF_ATOM_FETCH(Name, T, Cas, fn, add, to_s((U)((uintmax_t)to_u(old) + (uintmax_t)to_u(v)))) \
    MB_DEF_ATOM_FETCH(Name, T, Cas, fn, sub, to_s((U)((uintmax_t)to_u(old) - (uintmax_t)to_u(v))))

MB_DEF_ATOM_UINT(MbAtomicU8, uint8_t, MbAtomicCasU8, mb_atomic_u8)
MB_DEF_ATOM_UINT(MbAtomicU16, uint16_t, MbAtomicCasU16, mb_atomic_u16)
MB_DEF_ATOM_UINT(MbAtomicU32, uint32_t, MbAtomicCasU32, mb_atomic_u32)
MB_DEF_ATOM_UINT(MbAtomicU64, uint64_t, MbAtomicCasU64, mb_atomic_u64)
MB_DEF_ATOM_UINT(MbAtomicUsize, size_t, MbAtomicCasUsize, mb_atomic_usize)
MB_DEF_ATOM_SINT(MbAtomicI8, int8_t, uint8_t, MbAtomicCasI8, mb_atomic_i8, mb_atom_i8_to_u8, mb_atom_u8_to_i8)
MB_DEF_ATOM_SINT(MbAtomicI16, int16_t, uint16_t, MbAtomicCasI16, mb_atomic_i16, mb_atom_i16_to_u16, mb_atom_u16_to_i16)
MB_DEF_ATOM_SINT(MbAtomicI32, int32_t, uint32_t, MbAtomicCasI32, mb_atomic_i32, mb_atom_i32_to_u32, mb_atom_u32_to_i32)
MB_DEF_ATOM_SINT(MbAtomicI64, int64_t, uint64_t, MbAtomicCasI64, mb_atomic_i64, mb_atom_i64_to_u64, mb_atom_u64_to_i64)
MB_DEF_ATOM_SINT(MbAtomicIsize, ptrdiff_t, size_t, MbAtomicCasIsize, mb_atomic_isize, mb_atom_isize_to_usize, mb_atom_usize_to_isize)

#undef MB_DEF_ATOM_SINT
#undef MB_DEF_ATOM_UINT
#undef MB_DEF_ATOM_INT
#undef MB_DEF_ATOM_UNSIGNED_MATH
#undef MB_DEF_ATOM_BITS
#undef MB_DEF_ATOM_NATIVE
#undef MB_DEF_ATOM_FETCH
#undef MB_DEF_ATOM_BASE
#undef MB_ATOM_CAS
#undef MB_ATOM_SWAP
#undef MB_ATOM_STORE
#undef MB_ATOM_LOAD
#undef MB_ATOM_INIT
#undef MB_ATOM_CHECK_SIZE
#undef MB_ATOM_STORAGE

/* -------------------------------------------------------------------------
 * Rust-style MbAtomic<Ty>__<method> API wrappers
 *
 * The shared base methods have ordered and orderless call forms. The
 * first defining header retains its original function signatures.
 * ------------------------------------------------------------------------- */

/* The caller must supply a live, suitably aligned value and synchronize
 * access through the raw pointer with any atomic access. */
#define MB_DEF_ATOMIC_PTR_METHODS(TName, CType, pfx) \
    static inline CType *mb_atomic_##pfx##_as_ptr(const TName *a) { \
        return (CType *)(uintptr_t)a; \
    } \
    static inline TName *mb_atomic_##pfx##_from_ptr(CType *p) { \
        struct Alignment { char prefix; TName value; }; \
        if ((uintptr_t)p % offsetof(struct Alignment, value) != 0u) { \
            mb_atom_invalid_order("misaligned atomic pointer"); \
        } \
        return (TName *)(void *)p; \
    } \
    static inline CType *TName##__as_ptr(const TName *a) { \
        return mb_atomic_##pfx##_as_ptr(a); \
    } \
    static inline TName *TName##__from_ptr(CType *p) { \
        return mb_atomic_##pfx##_from_ptr(p); \
    }

MB_DEF_ATOMIC_PTR_METHODS(MbAtomicBool, bool, bool)
MB_DEF_ATOMIC_PTR_METHODS(MbAtomicU8, uint8_t, u8)
MB_DEF_ATOMIC_PTR_METHODS(MbAtomicU32, uint32_t, u32)
MB_DEF_ATOMIC_PTR_METHODS(MbAtomicU64, uint64_t, u64)
MB_DEF_ATOMIC_PTR_METHODS(MbAtomicUsize, size_t, usize)
MB_DEF_ATOMIC_PTR_METHODS(MbAtomicIsize, ptrdiff_t, isize)
MB_DEF_ATOMIC_PTR_METHODS(MbAtomicU16, uint16_t, u16)
MB_DEF_ATOMIC_PTR_METHODS(MbAtomicI8, int8_t, i8)
MB_DEF_ATOMIC_PTR_METHODS(MbAtomicI16, int16_t, i16)
MB_DEF_ATOMIC_PTR_METHODS(MbAtomicI32, int32_t, i32)
MB_DEF_ATOMIC_PTR_METHODS(MbAtomicI64, int64_t, i64)
MB_DEF_ATOMIC_PTR_METHODS(MbAtomicPtr, void *, ptr)

#undef MB_DEF_ATOMIC_PTR_METHODS

#define MB_DEF_ATOMIC_INT_METHODS_EXT(TName, CType, CasType, pfx) \
    static inline CType TName##__into_inner(TName a) { return mb_atomic_##pfx##_into_inner(a); } \
    static inline CType *TName##__get_mut(TName *a) { return mb_atomic_##pfx##_get_mut(a); } \
    static inline CasType TName##__compare_exchange( \
        TName *a, CType current, CType desired, MbOrdering success, MbOrdering failure) { \
        return mb_atomic_##pfx##_compare_exchange(a, current, desired, success, failure); \
    } \
    static inline CasType TName##__compare_exchange_weak( \
        TName *a, CType current, CType desired, MbOrdering success, MbOrdering failure) { \
        return mb_atomic_##pfx##_compare_exchange_weak(a, current, desired, success, failure); \
    } \
    static inline CType TName##__fetch_and(TName *a, CType v, MbOrdering ord) { \
        return mb_atomic_##pfx##_fetch_and(a, v, ord); \
    } \
    static inline CType TName##__fetch_or(TName *a, CType v, MbOrdering ord) { \
        return mb_atomic_##pfx##_fetch_or(a, v, ord); \
    } \
    static inline CType TName##__fetch_xor(TName *a, CType v, MbOrdering ord) { \
        return mb_atomic_##pfx##_fetch_xor(a, v, ord); \
    } \
    static inline CType TName##__fetch_nand(TName *a, CType v, MbOrdering ord) { \
        return mb_atomic_##pfx##_fetch_nand(a, v, ord); \
    } \
    static inline CType TName##__fetch_min(TName *a, CType v, MbOrdering ord) { \
        return mb_atomic_##pfx##_fetch_min(a, v, ord); \
    } \
    static inline CType TName##__fetch_max(TName *a, CType v, MbOrdering ord) { \
        return mb_atomic_##pfx##_fetch_max(a, v, ord); \
    }

#define MB_DEF_ATOMIC_INT_METHODS_BASE(TName, CType, pfx) \
    static inline TName TName##__new(CType v) { return mb_atomic_##pfx##_new(v); } \
    static inline CType TName##__load(const TName *a, MbOrdering ord) { return mb_atomic_##pfx##_load(a, ord); } \
    static inline void TName##__store(TName *a, CType v, MbOrdering ord) { mb_atomic_##pfx##_store(a, v, ord); } \
    static inline CType TName##__swap(TName *a, CType v, MbOrdering ord) { return mb_atomic_##pfx##_swap(a, v, ord); } \
    static inline CType TName##__fetch_add(TName *a, CType v, MbOrdering ord) { return mb_atomic_##pfx##_fetch_add(a, v, ord); } \
    static inline CType TName##__fetch_sub(TName *a, CType v, MbOrdering ord) { return mb_atomic_##pfx##_fetch_sub(a, v, ord); }

/* Always define extended methods for all integer atomics */
MB_DEF_ATOMIC_INT_METHODS_EXT(MbAtomicU8, uint8_t, MbAtomicCasU8, u8)
MB_DEF_ATOMIC_INT_METHODS_EXT(MbAtomicU16, uint16_t, MbAtomicCasU16, u16)
MB_DEF_ATOMIC_INT_METHODS_EXT(MbAtomicU32, uint32_t, MbAtomicCasU32, u32)
MB_DEF_ATOMIC_INT_METHODS_EXT(MbAtomicU64, uint64_t, MbAtomicCasU64, u64)
MB_DEF_ATOMIC_INT_METHODS_EXT(MbAtomicUsize, size_t, MbAtomicCasUsize, usize)
MB_DEF_ATOMIC_INT_METHODS_EXT(MbAtomicI8, int8_t, MbAtomicCasI8, i8)
MB_DEF_ATOMIC_INT_METHODS_EXT(MbAtomicI16, int16_t, MbAtomicCasI16, i16)
MB_DEF_ATOMIC_INT_METHODS_EXT(MbAtomicIsize, ptrdiff_t, MbAtomicCasIsize, isize)
MB_DEF_ATOMIC_INT_METHODS_EXT(MbAtomicI32, int32_t, MbAtomicCasI32, i32)
MB_DEF_ATOMIC_INT_METHODS_EXT(MbAtomicI64, int64_t, MbAtomicCasI64, i64)

/* Always define base methods for types not in mblaze_core.h */
MB_DEF_ATOMIC_INT_METHODS_BASE(MbAtomicU16, uint16_t, u16)
MB_DEF_ATOMIC_INT_METHODS_BASE(MbAtomicI8, int8_t, i8)
MB_DEF_ATOMIC_INT_METHODS_BASE(MbAtomicI16, int16_t, i16)
MB_DEF_ATOMIC_INT_METHODS_BASE(MbAtomicI32, int32_t, i32)
MB_DEF_ATOMIC_INT_METHODS_BASE(MbAtomicI64, int64_t, i64)

/* Extended MbAtomicBool methods (always defined) */
static inline bool MbAtomicBool__into_inner(MbAtomicBool a) { return mb_atomic_bool_into_inner(a); }
static inline bool *MbAtomicBool__get_mut(MbAtomicBool *a) { return mb_atomic_bool_get_mut(a); }
static inline MbAtomicCasBool MbAtomicBool__compare_exchange(
    MbAtomicBool *a, bool current, bool desired, MbOrdering success, MbOrdering failure) {
    return mb_atomic_bool_compare_exchange(a, current, desired, success, failure);
}
static inline MbAtomicCasBool MbAtomicBool__compare_exchange_weak(
    MbAtomicBool *a, bool current, bool desired, MbOrdering success, MbOrdering failure) {
    return mb_atomic_bool_compare_exchange_weak(a, current, desired, success, failure);
}
static inline bool MbAtomicBool__fetch_and(MbAtomicBool *a, bool v, MbOrdering ord) {
    return mb_atomic_bool_fetch_and(a, v, ord);
}
static inline bool MbAtomicBool__fetch_or(MbAtomicBool *a, bool v, MbOrdering ord) {
    return mb_atomic_bool_fetch_or(a, v, ord);
}
static inline bool MbAtomicBool__fetch_xor(MbAtomicBool *a, bool v, MbOrdering ord) {
    return mb_atomic_bool_fetch_xor(a, v, ord);
}
static inline bool MbAtomicBool__fetch_nand(MbAtomicBool *a, bool v, MbOrdering ord) {
    return mb_atomic_bool_fetch_nand(a, v, ord);
}

/* MbAtomicPtr methods (always defined) */
static inline MbAtomicPtr MbAtomicPtr__new(void *p) { return mb_atomic_ptr_new(p); }
static inline void *MbAtomicPtr__into_inner(MbAtomicPtr a) { return mb_atomic_ptr_into_inner(a); }
static inline void **MbAtomicPtr__get_mut(MbAtomicPtr *a) { return mb_atomic_ptr_get_mut(a); }
static inline void *MbAtomicPtr__load(const MbAtomicPtr *a, MbOrdering ord) { return mb_atomic_ptr_load(a, ord); }
static inline void MbAtomicPtr__store(MbAtomicPtr *a, void *p, MbOrdering ord) { mb_atomic_ptr_store(a, p, ord); }
static inline void *MbAtomicPtr__swap(MbAtomicPtr *a, void *p, MbOrdering ord) { return mb_atomic_ptr_swap(a, p, ord); }
static inline MbAtomicCasPtr MbAtomicPtr__compare_exchange(
    MbAtomicPtr *a, void *current, void *desired, MbOrdering success, MbOrdering failure) {
    return mb_atomic_ptr_compare_exchange(a, current, desired, success, failure);
}
static inline MbAtomicCasPtr MbAtomicPtr__compare_exchange_weak(
    MbAtomicPtr *a, void *current, void *desired, MbOrdering success, MbOrdering failure) {
    return mb_atomic_ptr_compare_exchange_weak(a, current, desired, success, failure);
}

static inline void *MbAtomicPtr__fetch_byte_add(MbAtomicPtr *a, size_t bytes, MbOrdering ord) {
    return mb_atomic_ptr_fetch_byte_add(a, bytes, ord);
}
static inline void *MbAtomicPtr__fetch_byte_sub(MbAtomicPtr *a, size_t bytes, MbOrdering ord) {
    return mb_atomic_ptr_fetch_byte_sub(a, bytes, ord);
}

#ifndef MB_DEF_ATOMIC_CORE_METHODS
#define MB_DEF_ATOMIC_CORE_METHODS
#ifdef MB_ATOMIC_CORE_LEGACY_METHODS
#define MB_DEF_LEGACY_COMMON(Name, T, fn) \
    static inline Name Name##__new(T v) { return fn##_new(v); } \
    static inline T Name##__load(const Name *a) { return fn##_load(a, MB_ORD_RELAXED); } \
    static inline void Name##__store(const Name *a, T v) { fn##_store((Name *)(uintptr_t)a, v, MB_ORD_RELAXED); } \
    static inline T Name##__swap(const Name *a, T v) { return fn##_swap((Name *)(uintptr_t)a, v, MB_ORD_RELAXED); }
#define MB_DEF_LEGACY_INT(Name, T, fn) \
    MB_DEF_LEGACY_COMMON(Name, T, fn) \
    static inline T Name##__fetch_add(const Name *a, T v) { return fn##_fetch_add((Name *)(uintptr_t)a, v, MB_ORD_RELAXED); } \
    static inline T Name##__fetch_sub(const Name *a, T v) { return fn##_fetch_sub((Name *)(uintptr_t)a, v, MB_ORD_RELAXED); }
MB_DEF_LEGACY_COMMON(MbAtomicBool, bool, mb_atomic_bool)
MB_DEF_LEGACY_INT(MbAtomicU8, uint8_t, mb_atomic_u8)
MB_DEF_LEGACY_INT(MbAtomicU32, uint32_t, mb_atomic_u32)
MB_DEF_LEGACY_INT(MbAtomicU64, uint64_t, mb_atomic_u64)
MB_DEF_LEGACY_INT(MbAtomicUsize, size_t, mb_atomic_usize)
MB_DEF_LEGACY_INT(MbAtomicIsize, ptrdiff_t, mb_atomic_isize)
#undef MB_DEF_LEGACY_COMMON
#undef MB_DEF_LEGACY_INT
#else
static inline MbAtomicBool MbAtomicBool__new(bool v) { return mb_atomic_bool_new(v); }
static inline bool MbAtomicBool__load(const MbAtomicBool *a, MbOrdering ord) { return mb_atomic_bool_load(a, ord); }
static inline void MbAtomicBool__store(MbAtomicBool *a, bool v, MbOrdering ord) { mb_atomic_bool_store(a, v, ord); }
static inline bool MbAtomicBool__swap(MbAtomicBool *a, bool v, MbOrdering ord) { return mb_atomic_bool_swap(a, v, ord); }

MB_DEF_ATOMIC_INT_METHODS_BASE(MbAtomicU8, uint8_t, u8)
MB_DEF_ATOMIC_INT_METHODS_BASE(MbAtomicU32, uint32_t, u32)
MB_DEF_ATOMIC_INT_METHODS_BASE(MbAtomicU64, uint64_t, u64)
MB_DEF_ATOMIC_INT_METHODS_BASE(MbAtomicUsize, size_t, usize)
MB_DEF_ATOMIC_INT_METHODS_BASE(MbAtomicIsize, ptrdiff_t, isize)
#endif /* MB_ATOMIC_CORE_LEGACY_METHODS */
#endif /* MB_DEF_ATOMIC_CORE_METHODS */

#undef MB_DEF_ATOMIC_INT_METHODS_EXT
#undef MB_DEF_ATOMIC_INT_METHODS_BASE

#ifdef MB_ATOMIC_CORE_LEGACY_METHODS
#define MB_ATOMIC_ORDERLESS(TName, method) (TName##__##method)
#else
#define MB_ATOMIC_ORDERLESS(TName, method) mb_##TName##_##method##_relaxed

#define MB_DEF_ATOMIC_RELAXED_COMMON(TName, CType, pfx) \
    static inline CType mb_##TName##_load_relaxed(const TName *a) { \
        return mb_atomic_##pfx##_load(a, MB_ORD_RELAXED); \
    } \
    static inline void mb_##TName##_store_relaxed(const TName *a, CType value) { \
        mb_atomic_##pfx##_store((TName *)(uintptr_t)a, value, MB_ORD_RELAXED); \
    } \
    static inline CType mb_##TName##_swap_relaxed(const TName *a, CType value) { \
        return mb_atomic_##pfx##_swap((TName *)(uintptr_t)a, value, MB_ORD_RELAXED); \
    }

#define MB_DEF_ATOMIC_RELAXED_INT(TName, CType, pfx) \
    MB_DEF_ATOMIC_RELAXED_COMMON(TName, CType, pfx) \
    static inline CType mb_##TName##_fetch_add_relaxed(const TName *a, CType value) { \
        return mb_atomic_##pfx##_fetch_add((TName *)(uintptr_t)a, value, MB_ORD_RELAXED); \
    } \
    static inline CType mb_##TName##_fetch_sub_relaxed(const TName *a, CType value) { \
        return mb_atomic_##pfx##_fetch_sub((TName *)(uintptr_t)a, value, MB_ORD_RELAXED); \
    }

MB_DEF_ATOMIC_RELAXED_COMMON(MbAtomicBool, bool, bool)
MB_DEF_ATOMIC_RELAXED_INT(MbAtomicU8, uint8_t, u8)
MB_DEF_ATOMIC_RELAXED_INT(MbAtomicU32, uint32_t, u32)
MB_DEF_ATOMIC_RELAXED_INT(MbAtomicU64, uint64_t, u64)
MB_DEF_ATOMIC_RELAXED_INT(MbAtomicUsize, size_t, usize)
MB_DEF_ATOMIC_RELAXED_INT(MbAtomicIsize, ptrdiff_t, isize)

#undef MB_DEF_ATOMIC_RELAXED_COMMON
#undef MB_DEF_ATOMIC_RELAXED_INT
#endif

/* Keep a nonempty variadic tail for C99. Rescan the tuple so traditional
 * MSVC splits forwarded __VA_ARGS__ into the individual operands. */
#define MB_ATOMIC_SELECT_LOAD(a, b, fn, ...) fn
#define MB_ATOMIC_SELECT_UPDATE(a, b, c, fn, ...) fn
#define MB_ATOMIC_SELECT(selector, tuple) selector tuple
#define MB_ATOMIC_LOAD_CALL(TName, pfx, ...) \
    MB_ATOMIC_SELECT(MB_ATOMIC_SELECT_LOAD, (__VA_ARGS__, mb_atomic_##pfx##_load, MB_ATOMIC_ORDERLESS(TName, load), 0))(__VA_ARGS__)
#define MB_ATOMIC_UPDATE_CALL(TName, pfx, method, ...) \
    MB_ATOMIC_SELECT(MB_ATOMIC_SELECT_UPDATE, (__VA_ARGS__, mb_atomic_##pfx##_##method, MB_ATOMIC_ORDERLESS(TName, method), 0))(__VA_ARGS__)

#define MbAtomicBool__load(...) MB_ATOMIC_LOAD_CALL(MbAtomicBool, bool, __VA_ARGS__)
#define MbAtomicBool__store(...) MB_ATOMIC_UPDATE_CALL(MbAtomicBool, bool, store, __VA_ARGS__)
#define MbAtomicBool__swap(...) MB_ATOMIC_UPDATE_CALL(MbAtomicBool, bool, swap, __VA_ARGS__)

#define MbAtomicU8__load(...) MB_ATOMIC_LOAD_CALL(MbAtomicU8, u8, __VA_ARGS__)
#define MbAtomicU8__store(...) MB_ATOMIC_UPDATE_CALL(MbAtomicU8, u8, store, __VA_ARGS__)
#define MbAtomicU8__swap(...) MB_ATOMIC_UPDATE_CALL(MbAtomicU8, u8, swap, __VA_ARGS__)
#define MbAtomicU8__fetch_add(...) MB_ATOMIC_UPDATE_CALL(MbAtomicU8, u8, fetch_add, __VA_ARGS__)
#define MbAtomicU8__fetch_sub(...) MB_ATOMIC_UPDATE_CALL(MbAtomicU8, u8, fetch_sub, __VA_ARGS__)

#define MbAtomicU32__load(...) MB_ATOMIC_LOAD_CALL(MbAtomicU32, u32, __VA_ARGS__)
#define MbAtomicU32__store(...) MB_ATOMIC_UPDATE_CALL(MbAtomicU32, u32, store, __VA_ARGS__)
#define MbAtomicU32__swap(...) MB_ATOMIC_UPDATE_CALL(MbAtomicU32, u32, swap, __VA_ARGS__)
#define MbAtomicU32__fetch_add(...) MB_ATOMIC_UPDATE_CALL(MbAtomicU32, u32, fetch_add, __VA_ARGS__)
#define MbAtomicU32__fetch_sub(...) MB_ATOMIC_UPDATE_CALL(MbAtomicU32, u32, fetch_sub, __VA_ARGS__)

#define MbAtomicU64__load(...) MB_ATOMIC_LOAD_CALL(MbAtomicU64, u64, __VA_ARGS__)
#define MbAtomicU64__store(...) MB_ATOMIC_UPDATE_CALL(MbAtomicU64, u64, store, __VA_ARGS__)
#define MbAtomicU64__swap(...) MB_ATOMIC_UPDATE_CALL(MbAtomicU64, u64, swap, __VA_ARGS__)
#define MbAtomicU64__fetch_add(...) MB_ATOMIC_UPDATE_CALL(MbAtomicU64, u64, fetch_add, __VA_ARGS__)
#define MbAtomicU64__fetch_sub(...) MB_ATOMIC_UPDATE_CALL(MbAtomicU64, u64, fetch_sub, __VA_ARGS__)

#define MbAtomicUsize__load(...) MB_ATOMIC_LOAD_CALL(MbAtomicUsize, usize, __VA_ARGS__)
#define MbAtomicUsize__store(...) MB_ATOMIC_UPDATE_CALL(MbAtomicUsize, usize, store, __VA_ARGS__)
#define MbAtomicUsize__swap(...) MB_ATOMIC_UPDATE_CALL(MbAtomicUsize, usize, swap, __VA_ARGS__)
#define MbAtomicUsize__fetch_add(...) MB_ATOMIC_UPDATE_CALL(MbAtomicUsize, usize, fetch_add, __VA_ARGS__)
#define MbAtomicUsize__fetch_sub(...) MB_ATOMIC_UPDATE_CALL(MbAtomicUsize, usize, fetch_sub, __VA_ARGS__)

#define MbAtomicIsize__load(...) MB_ATOMIC_LOAD_CALL(MbAtomicIsize, isize, __VA_ARGS__)
#define MbAtomicIsize__store(...) MB_ATOMIC_UPDATE_CALL(MbAtomicIsize, isize, store, __VA_ARGS__)
#define MbAtomicIsize__swap(...) MB_ATOMIC_UPDATE_CALL(MbAtomicIsize, isize, swap, __VA_ARGS__)
#define MbAtomicIsize__fetch_add(...) MB_ATOMIC_UPDATE_CALL(MbAtomicIsize, isize, fetch_add, __VA_ARGS__)
#define MbAtomicIsize__fetch_sub(...) MB_ATOMIC_UPDATE_CALL(MbAtomicIsize, isize, fetch_sub, __VA_ARGS__)

#endif /* MBLAZE_ATOMICS_H */
