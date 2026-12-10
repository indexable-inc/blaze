#ifndef MBLAZE_ATOMICS_H
#define MBLAZE_ATOMICS_H

/*
 * mblaze_atomics.h — Pure ISO C99 atomic types & operations for mblaze Stage-0/Stage-1.
 *
 * Dual-mode C99 implementation (zero C11 <stdatomic.h> dependency):
 *   - Hardware mode (MBLAZE_ATOMICS_HW == 1): uses GCC/Clang __atomic_* builtins when
 *     MBLAZE_SINGLE_THREAD_ATOMICS is NOT defined and __STDC_NO_ATOMICS__ is NOT defined.
 *   - Single-threaded deterministic ISO C99 mode (MBLAZE_ATOMICS_HW == 0): active when
 *     MBLAZE_SINGLE_THREAD_ATOMICS or __STDC_NO_ATOMICS__ is defined, or on non-GNU/Clang
 *     ISO C99 compilers (TinyCC, CompCert, MSVC).
 *
 * Covers all 9 core::sync::atomic types:
 *   MbAtomicBool, MbAtomicU8, MbAtomicU16, MbAtomicU32, MbAtomicU64,
 *   MbAtomicUsize, MbAtomicI32, MbAtomicI64, MbAtomicPtr
 * plus mb_atomic_fence / mb_atomic_compiler_fence.
 *
 * Co-includable standalone OR after mblaze_rt.h / mblaze_core.h with zero duplicate symbols.
 */

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#if !defined(MBLAZE_SINGLE_THREAD_ATOMICS) && \
    !defined(__STDC_NO_ATOMICS__) && \
    (defined(__GNUC__) || defined(__clang__)) && \
    defined(__ATOMIC_SEQ_CST)
#define MBLAZE_ATOMICS_HW 1
#else
#define MBLAZE_ATOMICS_HW 0
#endif

#ifndef MBLAZE_CORE_H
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
#endif /* MBLAZE_CORE_H */

/* -------------------------------------------------------------------------
 * Internal signed-bit & memory-order helpers
 * ------------------------------------------------------------------------- */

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

#if MBLAZE_ATOMICS_HW
static inline int mb_atom_mo_rmw(MbOrdering ord) {
    switch (ord) {
        case MB_ORD_RELAXED: return __ATOMIC_RELAXED;
        case MB_ORD_ACQUIRE: return __ATOMIC_ACQUIRE;
        case MB_ORD_RELEASE: return __ATOMIC_RELEASE;
        case MB_ORD_ACQREL:  return __ATOMIC_ACQ_REL;
        case MB_ORD_SEQCST:
        default:             return __ATOMIC_SEQ_CST;
    }
}

static inline int mb_atom_mo_load(MbOrdering ord) {
    switch (ord) {
        case MB_ORD_RELAXED:
        case MB_ORD_RELEASE: return __ATOMIC_RELAXED;
        case MB_ORD_ACQUIRE:
        case MB_ORD_ACQREL:  return __ATOMIC_ACQUIRE;
        case MB_ORD_SEQCST:
        default:             return __ATOMIC_SEQ_CST;
    }
}

static inline int mb_atom_mo_store(MbOrdering ord) {
    switch (ord) {
        case MB_ORD_RELAXED:
        case MB_ORD_ACQUIRE: return __ATOMIC_RELAXED;
        case MB_ORD_RELEASE:
        case MB_ORD_ACQREL:  return __ATOMIC_RELEASE;
        case MB_ORD_SEQCST:
        default:             return __ATOMIC_SEQ_CST;
    }
}

static inline int mb_atom_mo_cas_fail(MbOrdering success, MbOrdering failure) {
    int s = mb_atom_mo_rmw(success);
    int f = mb_atom_mo_load(failure);
    if (s == __ATOMIC_RELAXED || s == __ATOMIC_RELEASE) {
        return __ATOMIC_RELAXED;
    }
    if ((s == __ATOMIC_ACQUIRE || s == __ATOMIC_ACQ_REL) && f == __ATOMIC_SEQ_CST) {
        return __ATOMIC_ACQUIRE;
    }
    return f;
}
#endif /* MBLAZE_ATOMICS_HW */

/* -------------------------------------------------------------------------
 * Atomic struct types & CAS Result<T, T> types
 * ------------------------------------------------------------------------- */

#ifndef MBLAZE_CORE_H
typedef struct MbAtomicBool { bool val; } MbAtomicBool;
typedef struct MbAtomicU8 { uint8_t val; } MbAtomicU8;
typedef struct MbAtomicU32 { uint32_t val; } MbAtomicU32;
typedef struct MbAtomicU64 { uint64_t val; } MbAtomicU64;
typedef struct MbAtomicUsize { size_t val; } MbAtomicUsize;
#endif /* MBLAZE_CORE_H */

typedef struct MbAtomicU16 { uint16_t val; } MbAtomicU16;
typedef struct MbAtomicI32 { int32_t val; } MbAtomicI32;
typedef struct MbAtomicI64 { int64_t val; } MbAtomicI64;
typedef struct MbAtomicPtr { void *val; } MbAtomicPtr;

typedef struct MbAtomicCasBool { bool ok; bool value; } MbAtomicCasBool;
typedef struct MbAtomicCasU8 { bool ok; uint8_t value; } MbAtomicCasU8;
typedef struct MbAtomicCasU16 { bool ok; uint16_t value; } MbAtomicCasU16;
typedef struct MbAtomicCasU32 { bool ok; uint32_t value; } MbAtomicCasU32;
typedef struct MbAtomicCasU64 { bool ok; uint64_t value; } MbAtomicCasU64;
typedef struct MbAtomicCasUsize { bool ok; size_t value; } MbAtomicCasUsize;
typedef struct MbAtomicCasI32 { bool ok; int32_t value; } MbAtomicCasI32;
typedef struct MbAtomicCasI64 { bool ok; int64_t value; } MbAtomicCasI64;
typedef struct MbAtomicCasPtr { bool ok; void *value; } MbAtomicCasPtr;

/* -------------------------------------------------------------------------
 * Fences: fence & compiler_fence
 * ------------------------------------------------------------------------- */

static inline void mb_atomic_fence(MbOrdering ord) {
#if MBLAZE_ATOMICS_HW
    __atomic_thread_fence(mb_atom_mo_rmw(ord));
#else
    volatile uint32_t barrier = 0u;
    (void)ord;
    (void)barrier;
#endif
}

static inline void mb_atomic_compiler_fence(MbOrdering ord) {
#if MBLAZE_ATOMICS_HW
    __atomic_signal_fence(mb_atom_mo_rmw(ord));
#else
    volatile uint32_t barrier = 0u;
    (void)ord;
    (void)barrier;
#endif
}

static inline void MbAtomic__fence(MbOrdering ord) { mb_atomic_fence(ord); }
static inline void MbAtomic__compiler_fence(MbOrdering ord) { mb_atomic_compiler_fence(ord); }

/* -------------------------------------------------------------------------
 * MbAtomicBool
 * ------------------------------------------------------------------------- */

static inline MbAtomicBool mb_atomic_bool_new(bool v) {
    MbAtomicBool a;
    a.val = v;
    return a;
}

static inline bool mb_atomic_bool_into_inner(MbAtomicBool a) { return a.val; }
static inline bool *mb_atomic_bool_get_mut(MbAtomicBool *a) { return &a->val; }

static inline bool mb_atomic_bool_load(const MbAtomicBool *a, MbOrdering ord) {
#if MBLAZE_ATOMICS_HW
    return __atomic_load_n(&a->val, mb_atom_mo_load(ord));
#else
    (void)ord;
    return a->val;
#endif
}

static inline void mb_atomic_bool_store(MbAtomicBool *a, bool v, MbOrdering ord) {
#if MBLAZE_ATOMICS_HW
    __atomic_store_n(&a->val, v, mb_atom_mo_store(ord));
#else
    (void)ord;
    a->val = v;
#endif
}

static inline bool mb_atomic_bool_swap(MbAtomicBool *a, bool v, MbOrdering ord) {
#if MBLAZE_ATOMICS_HW
    return __atomic_exchange_n(&a->val, v, mb_atom_mo_rmw(ord));
#else
    bool old = a->val;
    (void)ord;
    a->val = v;
    return old;
#endif
}

static inline MbAtomicCasBool mb_atomic_bool_compare_exchange(
    MbAtomicBool *a, bool current, bool desired, MbOrdering success, MbOrdering failure) {
    MbAtomicCasBool r;
#if MBLAZE_ATOMICS_HW
    bool expected = current;
    r.ok = __atomic_compare_exchange_n(
        &a->val, &expected, desired, false,
        mb_atom_mo_rmw(success), mb_atom_mo_cas_fail(success, failure));
    r.value = expected;
#else
    (void)success;
    (void)failure;
    if (a->val == current) {
        a->val = desired;
        r.ok = true;
        r.value = current;
    } else {
        r.ok = false;
        r.value = a->val;
    }
#endif
    return r;
}

static inline MbAtomicCasBool mb_atomic_bool_compare_exchange_weak(
    MbAtomicBool *a, bool current, bool desired, MbOrdering success, MbOrdering failure) {
    MbAtomicCasBool r;
#if MBLAZE_ATOMICS_HW
    bool expected = current;
    r.ok = __atomic_compare_exchange_n(
        &a->val, &expected, desired, true,
        mb_atom_mo_rmw(success), mb_atom_mo_cas_fail(success, failure));
    r.value = expected;
#else
    r = mb_atomic_bool_compare_exchange(a, current, desired, success, failure);
#endif
    return r;
}

static inline bool mb_atomic_bool_fetch_and(MbAtomicBool *a, bool v, MbOrdering ord) {
#if MBLAZE_ATOMICS_HW
    int mo = mb_atom_mo_rmw(ord);
    int fmo = mb_atom_mo_cas_fail(ord, ord);
    bool cur = __atomic_load_n(&a->val, __ATOMIC_RELAXED);
    for (;;) {
        bool next = cur && v;
        if (__atomic_compare_exchange_n(&a->val, &cur, next, true, mo, fmo)) {
            return cur;
        }
    }
#else
    bool old = a->val;
    (void)ord;
    a->val = old && v;
    return old;
#endif
}

static inline bool mb_atomic_bool_fetch_or(MbAtomicBool *a, bool v, MbOrdering ord) {
#if MBLAZE_ATOMICS_HW
    int mo = mb_atom_mo_rmw(ord);
    int fmo = mb_atom_mo_cas_fail(ord, ord);
    bool cur = __atomic_load_n(&a->val, __ATOMIC_RELAXED);
    for (;;) {
        bool next = cur || v;
        if (__atomic_compare_exchange_n(&a->val, &cur, next, true, mo, fmo)) {
            return cur;
        }
    }
#else
    bool old = a->val;
    (void)ord;
    a->val = old || v;
    return old;
#endif
}

static inline bool mb_atomic_bool_fetch_xor(MbAtomicBool *a, bool v, MbOrdering ord) {
#if MBLAZE_ATOMICS_HW
    int mo = mb_atom_mo_rmw(ord);
    int fmo = mb_atom_mo_cas_fail(ord, ord);
    bool cur = __atomic_load_n(&a->val, __ATOMIC_RELAXED);
    for (;;) {
        bool next = (cur != v);
        if (__atomic_compare_exchange_n(&a->val, &cur, next, true, mo, fmo)) {
            return cur;
        }
    }
#else
    bool old = a->val;
    (void)ord;
    a->val = (old != v);
    return old;
#endif
}

static inline bool mb_atomic_bool_fetch_nand(MbAtomicBool *a, bool v, MbOrdering ord) {
#if MBLAZE_ATOMICS_HW
    int mo = mb_atom_mo_rmw(ord);
    int fmo = mb_atom_mo_cas_fail(ord, ord);
    bool cur = __atomic_load_n(&a->val, __ATOMIC_RELAXED);
    for (;;) {
        bool next = !(cur && v);
        if (__atomic_compare_exchange_n(&a->val, &cur, next, true, mo, fmo)) {
            return cur;
        }
    }
#else
    bool old = a->val;
    (void)ord;
    a->val = !(old && v);
    return old;
#endif
}

/* -------------------------------------------------------------------------
 * MbAtomicPtr
 * ------------------------------------------------------------------------- */

static inline MbAtomicPtr mb_atomic_ptr_new(void *p) {
    MbAtomicPtr a;
    a.val = p;
    return a;
}

static inline void *mb_atomic_ptr_into_inner(MbAtomicPtr a) { return a.val; }
static inline void **mb_atomic_ptr_get_mut(MbAtomicPtr *a) { return &a->val; }

static inline void *mb_atomic_ptr_load(const MbAtomicPtr *a, MbOrdering ord) {
#if MBLAZE_ATOMICS_HW
    return __atomic_load_n(&a->val, mb_atom_mo_load(ord));
#else
    (void)ord;
    return a->val;
#endif
}

static inline void mb_atomic_ptr_store(MbAtomicPtr *a, void *p, MbOrdering ord) {
#if MBLAZE_ATOMICS_HW
    __atomic_store_n(&a->val, p, mb_atom_mo_store(ord));
#else
    (void)ord;
    a->val = p;
#endif
}

static inline void *mb_atomic_ptr_swap(MbAtomicPtr *a, void *p, MbOrdering ord) {
#if MBLAZE_ATOMICS_HW
    return __atomic_exchange_n(&a->val, p, mb_atom_mo_rmw(ord));
#else
    void *old = a->val;
    (void)ord;
    a->val = p;
    return old;
#endif
}

static inline MbAtomicCasPtr mb_atomic_ptr_compare_exchange(
    MbAtomicPtr *a, void *current, void *desired, MbOrdering success, MbOrdering failure) {
    MbAtomicCasPtr r;
#if MBLAZE_ATOMICS_HW
    void *expected = current;
    r.ok = __atomic_compare_exchange_n(
        &a->val, &expected, desired, false,
        mb_atom_mo_rmw(success), mb_atom_mo_cas_fail(success, failure));
    r.value = expected;
#else
    (void)success;
    (void)failure;
    if (a->val == current) {
        a->val = desired;
        r.ok = true;
        r.value = current;
    } else {
        r.ok = false;
        r.value = a->val;
    }
#endif
    return r;
}

static inline MbAtomicCasPtr mb_atomic_ptr_compare_exchange_weak(
    MbAtomicPtr *a, void *current, void *desired, MbOrdering success, MbOrdering failure) {
    MbAtomicCasPtr r;
#if MBLAZE_ATOMICS_HW
    void *expected = current;
    r.ok = __atomic_compare_exchange_n(
        &a->val, &expected, desired, true,
        mb_atom_mo_rmw(success), mb_atom_mo_cas_fail(success, failure));
    r.value = expected;
#else
    r = mb_atomic_ptr_compare_exchange(a, current, desired, success, failure);
#endif
    return r;
}

/* -------------------------------------------------------------------------
 * Macro generator for unsigned integer atomics (U8, U16, U32, U64, Usize)
 * ------------------------------------------------------------------------- */

#if MBLAZE_ATOMICS_HW
#define MB_DEF_ATOMIC_UINT_OPS(TName, CType, CasType, pfx) \
    static inline TName mb_atomic_##pfx##_new(CType v) { TName a; a.val = v; return a; } \
    static inline CType mb_atomic_##pfx##_into_inner(TName a) { return a.val; } \
    static inline CType *mb_atomic_##pfx##_get_mut(TName *a) { return &a->val; } \
    static inline CType mb_atomic_##pfx##_load(const TName *a, MbOrdering ord) { \
        return __atomic_load_n(&a->val, mb_atom_mo_load(ord)); \
    } \
    static inline void mb_atomic_##pfx##_store(TName *a, CType v, MbOrdering ord) { \
        __atomic_store_n(&a->val, v, mb_atom_mo_store(ord)); \
    } \
    static inline CType mb_atomic_##pfx##_swap(TName *a, CType v, MbOrdering ord) { \
        return __atomic_exchange_n(&a->val, v, mb_atom_mo_rmw(ord)); \
    } \
    static inline CasType mb_atomic_##pfx##_compare_exchange( \
        TName *a, CType current, CType desired, MbOrdering success, MbOrdering failure) { \
        CasType r; \
        CType expected = current; \
        r.ok = __atomic_compare_exchange_n( \
            &a->val, &expected, desired, false, \
            mb_atom_mo_rmw(success), mb_atom_mo_cas_fail(success, failure)); \
        r.value = expected; \
        return r; \
    } \
    static inline CasType mb_atomic_##pfx##_compare_exchange_weak( \
        TName *a, CType current, CType desired, MbOrdering success, MbOrdering failure) { \
        CasType r; \
        CType expected = current; \
        r.ok = __atomic_compare_exchange_n( \
            &a->val, &expected, desired, true, \
            mb_atom_mo_rmw(success), mb_atom_mo_cas_fail(success, failure)); \
        r.value = expected; \
        return r; \
    } \
    static inline CType mb_atomic_##pfx##_fetch_add(TName *a, CType v, MbOrdering ord) { \
        return __atomic_fetch_add(&a->val, v, mb_atom_mo_rmw(ord)); \
    } \
    static inline CType mb_atomic_##pfx##_fetch_sub(TName *a, CType v, MbOrdering ord) { \
        return __atomic_fetch_sub(&a->val, v, mb_atom_mo_rmw(ord)); \
    } \
    static inline CType mb_atomic_##pfx##_fetch_and(TName *a, CType v, MbOrdering ord) { \
        return __atomic_fetch_and(&a->val, v, mb_atom_mo_rmw(ord)); \
    } \
    static inline CType mb_atomic_##pfx##_fetch_or(TName *a, CType v, MbOrdering ord) { \
        return __atomic_fetch_or(&a->val, v, mb_atom_mo_rmw(ord)); \
    } \
    static inline CType mb_atomic_##pfx##_fetch_xor(TName *a, CType v, MbOrdering ord) { \
        return __atomic_fetch_xor(&a->val, v, mb_atom_mo_rmw(ord)); \
    } \
    static inline CType mb_atomic_##pfx##_fetch_min(TName *a, CType v, MbOrdering ord) { \
        int mo = mb_atom_mo_rmw(ord); \
        int fmo = mb_atom_mo_cas_fail(ord, ord); \
        CType cur = __atomic_load_n(&a->val, __ATOMIC_RELAXED); \
        for (;;) { \
            CType next = (v < cur) ? v : cur; \
            if (__atomic_compare_exchange_n(&a->val, &cur, next, true, mo, fmo)) { \
                return cur; \
            } \
        } \
    } \
    static inline CType mb_atomic_##pfx##_fetch_max(TName *a, CType v, MbOrdering ord) { \
        int mo = mb_atom_mo_rmw(ord); \
        int fmo = mb_atom_mo_cas_fail(ord, ord); \
        CType cur = __atomic_load_n(&a->val, __ATOMIC_RELAXED); \
        for (;;) { \
            CType next = (v > cur) ? v : cur; \
            if (__atomic_compare_exchange_n(&a->val, &cur, next, true, mo, fmo)) { \
                return cur; \
            } \
        } \
    }
#else
#define MB_DEF_ATOMIC_UINT_OPS(TName, CType, CasType, pfx) \
    static inline TName mb_atomic_##pfx##_new(CType v) { TName a; a.val = v; return a; } \
    static inline CType mb_atomic_##pfx##_into_inner(TName a) { return a.val; } \
    static inline CType *mb_atomic_##pfx##_get_mut(TName *a) { return &a->val; } \
    static inline CType mb_atomic_##pfx##_load(const TName *a, MbOrdering ord) { \
        (void)ord; return a->val; \
    } \
    static inline void mb_atomic_##pfx##_store(TName *a, CType v, MbOrdering ord) { \
        (void)ord; a->val = v; \
    } \
    static inline CType mb_atomic_##pfx##_swap(TName *a, CType v, MbOrdering ord) { \
        CType old = a->val; (void)ord; a->val = v; return old; \
    } \
    static inline CasType mb_atomic_##pfx##_compare_exchange( \
        TName *a, CType current, CType desired, MbOrdering success, MbOrdering failure) { \
        CasType r; \
        (void)success; (void)failure; \
        if (a->val == current) { \
            a->val = desired; r.ok = true; r.value = current; \
        } else { \
            r.ok = false; r.value = a->val; \
        } \
        return r; \
    } \
    static inline CasType mb_atomic_##pfx##_compare_exchange_weak( \
        TName *a, CType current, CType desired, MbOrdering success, MbOrdering failure) { \
        return mb_atomic_##pfx##_compare_exchange(a, current, desired, success, failure); \
    } \
    static inline CType mb_atomic_##pfx##_fetch_add(TName *a, CType v, MbOrdering ord) { \
        CType old = a->val; (void)ord; a->val = (CType)(old + v); return old; \
    } \
    static inline CType mb_atomic_##pfx##_fetch_sub(TName *a, CType v, MbOrdering ord) { \
        CType old = a->val; (void)ord; a->val = (CType)(old - v); return old; \
    } \
    static inline CType mb_atomic_##pfx##_fetch_and(TName *a, CType v, MbOrdering ord) { \
        CType old = a->val; (void)ord; a->val = (CType)(old & v); return old; \
    } \
    static inline CType mb_atomic_##pfx##_fetch_or(TName *a, CType v, MbOrdering ord) { \
        CType old = a->val; (void)ord; a->val = (CType)(old | v); return old; \
    } \
    static inline CType mb_atomic_##pfx##_fetch_xor(TName *a, CType v, MbOrdering ord) { \
        CType old = a->val; (void)ord; a->val = (CType)(old ^ v); return old; \
    } \
    static inline CType mb_atomic_##pfx##_fetch_min(TName *a, CType v, MbOrdering ord) { \
        CType old = a->val; (void)ord; if (v < old) { a->val = v; } return old; \
    } \
    static inline CType mb_atomic_##pfx##_fetch_max(TName *a, CType v, MbOrdering ord) { \
        CType old = a->val; (void)ord; if (v > old) { a->val = v; } return old; \
    }
#endif /* MBLAZE_ATOMICS_HW */

MB_DEF_ATOMIC_UINT_OPS(MbAtomicU8, uint8_t, MbAtomicCasU8, u8)
MB_DEF_ATOMIC_UINT_OPS(MbAtomicU16, uint16_t, MbAtomicCasU16, u16)
MB_DEF_ATOMIC_UINT_OPS(MbAtomicU32, uint32_t, MbAtomicCasU32, u32)
MB_DEF_ATOMIC_UINT_OPS(MbAtomicU64, uint64_t, MbAtomicCasU64, u64)
MB_DEF_ATOMIC_UINT_OPS(MbAtomicUsize, size_t, MbAtomicCasUsize, usize)

#undef MB_DEF_ATOMIC_UINT_OPS

/* -------------------------------------------------------------------------
 * Signed integer atomics (MbAtomicI32, MbAtomicI64) — two's-complement
 * wrapping fetch_add / fetch_sub with ZERO signed integer overflow UB
 * ------------------------------------------------------------------------- */

#if MBLAZE_ATOMICS_HW
#define MB_DEF_ATOMIC_SINT_OPS(TName, CType, UType, CasType, pfx, to_u, to_s) \
    static inline TName mb_atomic_##pfx##_new(CType v) { TName a; a.val = v; return a; } \
    static inline CType mb_atomic_##pfx##_into_inner(TName a) { return a.val; } \
    static inline CType *mb_atomic_##pfx##_get_mut(TName *a) { return &a->val; } \
    static inline CType mb_atomic_##pfx##_load(const TName *a, MbOrdering ord) { \
        return __atomic_load_n(&a->val, mb_atom_mo_load(ord)); \
    } \
    static inline void mb_atomic_##pfx##_store(TName *a, CType v, MbOrdering ord) { \
        __atomic_store_n(&a->val, v, mb_atom_mo_store(ord)); \
    } \
    static inline CType mb_atomic_##pfx##_swap(TName *a, CType v, MbOrdering ord) { \
        return __atomic_exchange_n(&a->val, v, mb_atom_mo_rmw(ord)); \
    } \
    static inline CasType mb_atomic_##pfx##_compare_exchange( \
        TName *a, CType current, CType desired, MbOrdering success, MbOrdering failure) { \
        CasType r; \
        CType expected = current; \
        r.ok = __atomic_compare_exchange_n( \
            &a->val, &expected, desired, false, \
            mb_atom_mo_rmw(success), mb_atom_mo_cas_fail(success, failure)); \
        r.value = expected; \
        return r; \
    } \
    static inline CasType mb_atomic_##pfx##_compare_exchange_weak( \
        TName *a, CType current, CType desired, MbOrdering success, MbOrdering failure) { \
        CasType r; \
        CType expected = current; \
        r.ok = __atomic_compare_exchange_n( \
            &a->val, &expected, desired, true, \
            mb_atom_mo_rmw(success), mb_atom_mo_cas_fail(success, failure)); \
        r.value = expected; \
        return r; \
    } \
    static inline CType mb_atomic_##pfx##_fetch_add(TName *a, CType v, MbOrdering ord) { \
        int mo = mb_atom_mo_rmw(ord); \
        int fmo = mb_atom_mo_cas_fail(ord, ord); \
        CType cur = __atomic_load_n(&a->val, __ATOMIC_RELAXED); \
        for (;;) { \
            CType next = to_s((UType)(to_u(cur) + to_u(v))); \
            if (__atomic_compare_exchange_n(&a->val, &cur, next, true, mo, fmo)) { \
                return cur; \
            } \
        } \
    } \
    static inline CType mb_atomic_##pfx##_fetch_sub(TName *a, CType v, MbOrdering ord) { \
        int mo = mb_atom_mo_rmw(ord); \
        int fmo = mb_atom_mo_cas_fail(ord, ord); \
        CType cur = __atomic_load_n(&a->val, __ATOMIC_RELAXED); \
        for (;;) { \
            CType next = to_s((UType)(to_u(cur) - to_u(v))); \
            if (__atomic_compare_exchange_n(&a->val, &cur, next, true, mo, fmo)) { \
                return cur; \
            } \
        } \
    } \
    static inline CType mb_atomic_##pfx##_fetch_and(TName *a, CType v, MbOrdering ord) { \
        return __atomic_fetch_and(&a->val, v, mb_atom_mo_rmw(ord)); \
    } \
    static inline CType mb_atomic_##pfx##_fetch_or(TName *a, CType v, MbOrdering ord) { \
        return __atomic_fetch_or(&a->val, v, mb_atom_mo_rmw(ord)); \
    } \
    static inline CType mb_atomic_##pfx##_fetch_xor(TName *a, CType v, MbOrdering ord) { \
        return __atomic_fetch_xor(&a->val, v, mb_atom_mo_rmw(ord)); \
    } \
    static inline CType mb_atomic_##pfx##_fetch_min(TName *a, CType v, MbOrdering ord) { \
        int mo = mb_atom_mo_rmw(ord); \
        int fmo = mb_atom_mo_cas_fail(ord, ord); \
        CType cur = __atomic_load_n(&a->val, __ATOMIC_RELAXED); \
        for (;;) { \
            CType next = (v < cur) ? v : cur; \
            if (__atomic_compare_exchange_n(&a->val, &cur, next, true, mo, fmo)) { \
                return cur; \
            } \
        } \
    } \
    static inline CType mb_atomic_##pfx##_fetch_max(TName *a, CType v, MbOrdering ord) { \
        int mo = mb_atom_mo_rmw(ord); \
        int fmo = mb_atom_mo_cas_fail(ord, ord); \
        CType cur = __atomic_load_n(&a->val, __ATOMIC_RELAXED); \
        for (;;) { \
            CType next = (v > cur) ? v : cur; \
            if (__atomic_compare_exchange_n(&a->val, &cur, next, true, mo, fmo)) { \
                return cur; \
            } \
        } \
    }
#else
#define MB_DEF_ATOMIC_SINT_OPS(TName, CType, UType, CasType, pfx, to_u, to_s) \
    static inline TName mb_atomic_##pfx##_new(CType v) { TName a; a.val = v; return a; } \
    static inline CType mb_atomic_##pfx##_into_inner(TName a) { return a.val; } \
    static inline CType *mb_atomic_##pfx##_get_mut(TName *a) { return &a->val; } \
    static inline CType mb_atomic_##pfx##_load(const TName *a, MbOrdering ord) { \
        (void)ord; return a->val; \
    } \
    static inline void mb_atomic_##pfx##_store(TName *a, CType v, MbOrdering ord) { \
        (void)ord; a->val = v; \
    } \
    static inline CType mb_atomic_##pfx##_swap(TName *a, CType v, MbOrdering ord) { \
        CType old = a->val; (void)ord; a->val = v; return old; \
    } \
    static inline CasType mb_atomic_##pfx##_compare_exchange( \
        TName *a, CType current, CType desired, MbOrdering success, MbOrdering failure) { \
        CasType r; \
        (void)success; (void)failure; \
        if (a->val == current) { \
            a->val = desired; r.ok = true; r.value = current; \
        } else { \
            r.ok = false; r.value = a->val; \
        } \
        return r; \
    } \
    static inline CasType mb_atomic_##pfx##_compare_exchange_weak( \
        TName *a, CType current, CType desired, MbOrdering success, MbOrdering failure) { \
        return mb_atomic_##pfx##_compare_exchange(a, current, desired, success, failure); \
    } \
    static inline CType mb_atomic_##pfx##_fetch_add(TName *a, CType v, MbOrdering ord) { \
        CType old = a->val; \
        (void)ord; \
        a->val = to_s((UType)(to_u(old) + to_u(v))); \
        return old; \
    } \
    static inline CType mb_atomic_##pfx##_fetch_sub(TName *a, CType v, MbOrdering ord) { \
        CType old = a->val; \
        (void)ord; \
        a->val = to_s((UType)(to_u(old) - to_u(v))); \
        return old; \
    } \
    static inline CType mb_atomic_##pfx##_fetch_and(TName *a, CType v, MbOrdering ord) { \
        CType old = a->val; \
        (void)ord; \
        a->val = to_s((UType)(to_u(old) & to_u(v))); \
        return old; \
    } \
    static inline CType mb_atomic_##pfx##_fetch_or(TName *a, CType v, MbOrdering ord) { \
        CType old = a->val; \
        (void)ord; \
        a->val = to_s((UType)(to_u(old) | to_u(v))); \
        return old; \
    } \
    static inline CType mb_atomic_##pfx##_fetch_xor(TName *a, CType v, MbOrdering ord) { \
        CType old = a->val; \
        (void)ord; \
        a->val = to_s((UType)(to_u(old) ^ to_u(v))); \
        return old; \
    } \
    static inline CType mb_atomic_##pfx##_fetch_min(TName *a, CType v, MbOrdering ord) { \
        CType old = a->val; (void)ord; if (v < old) { a->val = v; } return old; \
    } \
    static inline CType mb_atomic_##pfx##_fetch_max(TName *a, CType v, MbOrdering ord) { \
        CType old = a->val; (void)ord; if (v > old) { a->val = v; } return old; \
    }
#endif /* MBLAZE_ATOMICS_HW */

MB_DEF_ATOMIC_SINT_OPS(MbAtomicI32, int32_t, uint32_t, MbAtomicCasI32, i32, mb_atom_i32_to_u32, mb_atom_u32_to_i32)
MB_DEF_ATOMIC_SINT_OPS(MbAtomicI64, int64_t, uint64_t, MbAtomicCasI64, i64, mb_atom_i64_to_u64, mb_atom_u64_to_i64)

#undef MB_DEF_ATOMIC_SINT_OPS

/* -------------------------------------------------------------------------
 * Rust-style MbAtomic<Ty>__<method> API wrappers
 *
 * When mblaze_core.h is already included, it defines 1/2-arg new/load/store/
 * swap/fetch_add/fetch_sub for Bool/U8/U32/U64/Usize; we guard those exact
 * symbols with #ifndef MBLAZE_CORE_H while unconditionally defining all new
 * types (U16, I32, I64, Ptr) and all extended methods (compare_exchange*,
 * fetch_{and,or,xor,min,max,nand}, into_inner, get_mut).
 * ------------------------------------------------------------------------- */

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
MB_DEF_ATOMIC_INT_METHODS_EXT(MbAtomicI32, int32_t, MbAtomicCasI32, i32)
MB_DEF_ATOMIC_INT_METHODS_EXT(MbAtomicI64, int64_t, MbAtomicCasI64, i64)

/* Always define base methods for types not in mblaze_core.h */
MB_DEF_ATOMIC_INT_METHODS_BASE(MbAtomicU16, uint16_t, u16)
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

#ifndef MBLAZE_CORE_H
static inline MbAtomicBool MbAtomicBool__new(bool v) { return mb_atomic_bool_new(v); }
static inline bool MbAtomicBool__load(const MbAtomicBool *a, MbOrdering ord) { return mb_atomic_bool_load(a, ord); }
static inline void MbAtomicBool__store(MbAtomicBool *a, bool v, MbOrdering ord) { mb_atomic_bool_store(a, v, ord); }
static inline bool MbAtomicBool__swap(MbAtomicBool *a, bool v, MbOrdering ord) { return mb_atomic_bool_swap(a, v, ord); }

MB_DEF_ATOMIC_INT_METHODS_BASE(MbAtomicU8, uint8_t, u8)
MB_DEF_ATOMIC_INT_METHODS_BASE(MbAtomicU32, uint32_t, u32)
MB_DEF_ATOMIC_INT_METHODS_BASE(MbAtomicU64, uint64_t, u64)
MB_DEF_ATOMIC_INT_METHODS_BASE(MbAtomicUsize, size_t, usize)
#endif /* MBLAZE_CORE_H */

#undef MB_DEF_ATOMIC_INT_METHODS_EXT
#undef MB_DEF_ATOMIC_INT_METHODS_BASE

#endif /* MBLAZE_ATOMICS_H */
