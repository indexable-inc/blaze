#include "const_eval.h"
#include "clone.h"
#include "resolve.h"

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* =========================================================================
 * Internal control-flow & helper definitions
 * ========================================================================= */

typedef enum MbFlowKind {
    MB_FLOW_NONE = 0,
    MB_FLOW_BREAK,
    MB_FLOW_CONTINUE,
    MB_FLOW_RETURN
} MbFlowKind;

typedef struct MbFlow {
    MbFlowKind kind;
    MbStr label;
    MbConstVal val;
    bool has_val;
} MbFlow;

static void mb_ce_oom(const char *where) {
    (void)fprintf(stderr, "mblaze const_eval fatal: out of memory (%s)\n", where);
    exit(1);
}

static size_t mb_ce_next_cap(size_t cap, size_t initial) {
    if (cap > SIZE_MAX / 2u) {
        mb_ce_oom("table capacity");
    }
    return cap == 0u ? initial : cap * 2u;
}

static void *mb_ce_realloc(void *ptr, size_t count, size_t elem_size, const char *where) {
    void *next;
    if (elem_size != 0u && count > SIZE_MAX / elem_size) {
        mb_ce_oom(where);
    }
    next = realloc(ptr, count * elem_size);
    if (next == NULL) {
        mb_ce_oom(where);
    }
    return next;
}

static void ce_set_err(MbConstEnv *env, MbConstErrKind kind, MbSpan span, const char *msg) {
    if (env == NULL) {
        return;
    }
    if (env->last_err.kind != MB_CERR_NONE) {
        return;
    }
    env->last_err.kind = kind;
    env->last_err.span = span;
    if (msg != NULL) {
        size_t n = strlen(msg);
        if (n >= sizeof(env->last_err.message)) {
            n = sizeof(env->last_err.message) - 1u;
        }
        if (n > 0u) {
            memcpy(env->last_err.message, msg, n);
        }
        env->last_err.message[n] = '\0';
    } else {
        env->last_err.message[0] = '\0';
    }
    if (env->err_out != NULL) {
        (void)fprintf(
            env->err_out,
            "mblaze const_eval error (%s) at %u:%u: %s\n",
            mb_const_err_name(kind),
            (unsigned)span.line,
            (unsigned)span.col,
            env->last_err.message
        );
    }
}

static void ce_set_err_named(
    MbConstEnv *env,
    MbConstErrKind kind,
    MbSpan span,
    const char *prefix,
    MbStr name
) {
    char buf[256];
    size_t plen = (prefix != NULL) ? strlen(prefix) : 0u;
    size_t pos = 0u;
    if (plen > 0u) {
        if (plen >= sizeof(buf) - 1u) {
            plen = sizeof(buf) - 1u;
        }
        memcpy(buf, prefix, plen);
        pos = plen;
    }
    if (name.len > 0u && name.ptr != NULL && pos + 2u < sizeof(buf)) {
        size_t avail = sizeof(buf) - 1u - pos;
        size_t take = (name.len < avail) ? name.len : avail;
        memcpy(buf + pos, name.ptr, take);
        pos += take;
    }
    buf[pos] = '\0';
    ce_set_err(env, kind, span, buf);
}

static bool ce_tick(MbConstEnv *env, MbSpan span) {
    if (env == NULL) {
        return false;
    }
    if (env->fuel_used >= env->fuel_limit) {
        ce_set_err(env, MB_CERR_FUEL_EXHAUSTED, span, "const evaluation step fuel limit exceeded");
        return false;
    }
    env->fuel_used += 1u;
    return true;
}

const char *mb_const_err_name(MbConstErrKind err) {
    switch (err) {
        case MB_CERR_NONE:                 return "none";
        case MB_CERR_FUEL_EXHAUSTED:       return "fuel_exhausted";
        case MB_CERR_RECURSION_LIMIT:      return "recursion_limit";
        case MB_CERR_DIV_BY_ZERO:          return "div_by_zero";
        case MB_CERR_OVERFLOW:             return "overflow";
        case MB_CERR_SHIFT_OVERFLOW:       return "shift_overflow";
        case MB_CERR_TYPE_MISMATCH:        return "type_mismatch";
        case MB_CERR_UNKNOWN_IDENT:        return "unknown_ident";
        case MB_CERR_UNKNOWN_FN:           return "unknown_fn";
        case MB_CERR_UNKNOWN_LAYOUT:       return "unknown_layout";
        case MB_CERR_UNKNOWN_FIELD:        return "unknown_field";
        case MB_CERR_INDEX_OUT_OF_BOUNDS:  return "index_out_of_bounds";
        case MB_CERR_NON_CONST_EXPR:       return "non_const_expr";
        case MB_CERR_IMMUTABLE_ASSIGN:     return "immutable_assign";
        case MB_CERR_CYCLE:                return "cycle";
        case MB_CERR_MATCH_NON_EXHAUSTIVE: return "match_non_exhaustive";
        case MB_CERR_ARITY_MISMATCH:       return "arity_mismatch";
        case MB_CERR_NEGATIVE_ARRAY_LEN:   return "negative_array_len";
        case MB_CERR_LIMIT_EXCEEDED:       return "limit_exceeded";
        case MB_CERR_INVALID_CAST:         return "invalid_cast";
        case MB_CERR_INVALID_FLOW:         return "invalid_flow";
    }
    return "unknown";
}

/* =========================================================================
 * Environment lifecycle & configuration
 * ========================================================================= */

void mb_const_env_init(MbConstEnv *env, MbArena *arena, FILE *err_out) {
    typedef struct { char pad; void *value; } PointerProbe;
    if (env == NULL) {
        return;
    }
    memset(env, 0, sizeof(*env));
    env->arena = arena;
    env->err_out = err_out;
    env->fuel_limit = 16000000u;
    env->fuel_used = 0u;
    env->max_call_depth = 128u;
    env->cur_call_depth = 0u;
    env->max_array_elems = 65536u;
    env->ptr_size = sizeof(void *);
    env->ptr_align = offsetof(PointerProbe, value);
    env->arith_mode = MB_CONST_ARITH_CHECKED;
}

void mb_const_env_free(MbConstEnv *env) {
    if (env == NULL) {
        return;
    }
    free(env->consts);
    free(env->fns);
    free(env->type_defs);
    free(env->layouts);
    free(env->const_idx.slots);
    free(env->fn_idx.slots);
    free(env->fn_next);
    free(env->type_def_idx.slots);
    free(env->layout_idx.slots);
    free(env->generic_frames);
    free(env->locals);
    free(env->monos);
    memset(env, 0, sizeof(*env));
}

void mb_const_env_reset_fuel(MbConstEnv *env) {
    if (env != NULL) {
        env->fuel_used = 0u;
    }
}

void mb_const_env_set_fuel_limit(MbConstEnv *env, uint64_t limit) {
    if (env != NULL) {
        env->fuel_limit = limit;
    }
}

void mb_const_env_set_max_call_depth(MbConstEnv *env, uint32_t max_depth) {
    if (env != NULL) {
        env->max_call_depth = (max_depth > 0u) ? max_depth : 1u;
    }
}

void mb_const_env_set_arith_mode(MbConstEnv *env, MbConstArithMode mode) {
    if (env != NULL) {
        env->arith_mode = mode;
    }
}

void mb_const_env_set_target_ptr(MbConstEnv *env, uint64_t ptr_size, uint64_t ptr_align) {
    if (env != NULL && (ptr_size == 4u || ptr_size == 8u) && ptr_align > 0u) {
        env->ptr_size = ptr_size;
        env->ptr_align = ptr_align;
    }
}

void mb_const_env_clear_err(MbConstEnv *env) {
    if (env != NULL) {
        memset(&env->last_err, 0, sizeof(env->last_err));
        env->fuel_used = 0u;
    }
}

/* =========================================================================
 * Bit-width & exact integer helpers (zero UB in ISO C99)
 * ========================================================================= */

static bool prim_is_signed_int(MbPrimKind p) {
    switch (p) {
        case MB_PRIM_I8:
        case MB_PRIM_I16:
        case MB_PRIM_I32:
        case MB_PRIM_I64:
        case MB_PRIM_I128:
        case MB_PRIM_ISIZE:
            return true;
        default:
            return false;
    }
}

static bool prim_is_unsigned_int(MbPrimKind p) {
    switch (p) {
        case MB_PRIM_U8:
        case MB_PRIM_U16:
        case MB_PRIM_U32:
        case MB_PRIM_U64:
        case MB_PRIM_U128:
        case MB_PRIM_USIZE:
            return true;
        default:
            return false;
    }
}

static unsigned prim_bit_width(MbPrimKind p, uint64_t ptr_size) {
    switch (p) {
        case MB_PRIM_I8:
        case MB_PRIM_U8:    return 8u;
        case MB_PRIM_I16:
        case MB_PRIM_U16:   return 16u;
        case MB_PRIM_I32:
        case MB_PRIM_U32:   return 32u;
        case MB_PRIM_I64:
        case MB_PRIM_U64:   return 64u;
        case MB_PRIM_ISIZE:
        case MB_PRIM_USIZE: return (ptr_size == 4u) ? 32u : 64u;
        case MB_PRIM_I128:
        case MB_PRIM_U128:  return 128u;
        default:            return 64u;
    }
}

static uint64_t u64_mask_bits(unsigned bits) {
    if (bits >= 64u) {
        return UINT64_MAX;
    }
    return ((uint64_t)1u << bits) - 1u;
}

static int64_t i64_sign_extend_bits(uint64_t raw, unsigned bits) {
    uint64_t mask = u64_mask_bits(bits);
    uint64_t sign_bit = (uint64_t)1u << (bits - 1u);
    uint64_t v = raw & mask;
    if ((v & sign_bit) != 0u) {
        v |= ~mask;
    }
    return mb_i64_from_bits(v);
}

static int64_t i64_min_for_bits(unsigned bits) {
    uint64_t sign_bit = (uint64_t)1u << (bits - 1u);
    return i64_sign_extend_bits(sign_bit, bits);
}

static int64_t i64_max_for_bits(unsigned bits) {
    uint64_t max_u = ((uint64_t)1u << (bits - 1u)) - 1u;
    return (int64_t)max_u;
}

static bool i64_fits_bits(int64_t v, unsigned bits) {
    return v >= i64_min_for_bits(bits) && v <= i64_max_for_bits(bits);
}

static bool u64_fits_bits(uint64_t v, unsigned bits) {
    return v <= u64_mask_bits(bits);
}

/* =========================================================================
 * Exact 128-bit arithmetic (pure ISO C99, zero UB)
 * ========================================================================= */

MbU128 mb_u128_from_u64(uint64_t lo) {
    MbU128 out;
    out.hi = 0u;
    out.lo = lo;
    return out;
}

MbU128 mb_u128_make(uint64_t hi, uint64_t lo) {
    MbU128 out;
    out.hi = hi;
    out.lo = lo;
    return out;
}

MbI128 mb_i128_from_i64(int64_t lo) {
    MbI128 out;
    out.lo = (uint64_t)lo;
    out.hi = (lo < 0) ? UINT64_MAX : 0u;
    return out;
}

MbI128 mb_i128_make(uint64_t hi, uint64_t lo) {
    MbI128 out;
    out.hi = hi;
    out.lo = lo;
    return out;
}

static bool i128_is_neg(MbI128 a) {
    return (a.hi >> 63u) != 0u;
}

static MbU128 u128_add_wrap(MbU128 a, MbU128 b, bool *carry_out) {
    MbU128 res;
    uint64_t lo = a.lo + b.lo;
    uint64_t carry_lo = (lo < a.lo) ? 1u : 0u;
    uint64_t hi1 = a.hi + b.hi;
    bool c1 = (hi1 < a.hi);
    uint64_t hi2 = hi1 + carry_lo;
    bool c2 = (hi2 < hi1);
    res.hi = hi2;
    res.lo = lo;
    if (carry_out != NULL) {
        *carry_out = (c1 || c2);
    }
    return res;
}

static MbU128 u128_sub_wrap(MbU128 a, MbU128 b, bool *borrow_out) {
    MbU128 res;
    uint64_t borrow_lo = (a.lo < b.lo) ? 1u : 0u;
    uint64_t lo = a.lo - b.lo;
    bool b1 = (a.hi < b.hi);
    uint64_t hi1 = a.hi - b.hi;
    bool b2 = (hi1 < borrow_lo);
    uint64_t hi2 = hi1 - borrow_lo;
    res.hi = hi2;
    res.lo = lo;
    if (borrow_out != NULL) {
        *borrow_out = (b1 || b2);
    }
    return res;
}

static MbU128 u128_neg_wrap(MbU128 a) {
    MbU128 inv;
    inv.hi = ~a.hi;
    inv.lo = ~a.lo;
    return u128_add_wrap(inv, mb_u128_from_u64(1u), NULL);
}

static MbU128 u64_mul_to_u128(uint64_t x, uint64_t y) {
    uint64_t x0 = x & 0xFFFFFFFFu;
    uint64_t x1 = x >> 32u;
    uint64_t y0 = y & 0xFFFFFFFFu;
    uint64_t y1 = y >> 32u;
    uint64_t p00 = x0 * y0;
    uint64_t p01 = x0 * y1;
    uint64_t p10 = x1 * y0;
    uint64_t p11 = x1 * y1;
    uint64_t mid = (p00 >> 32u) + (p01 & 0xFFFFFFFFu) + (p10 & 0xFFFFFFFFu);
    MbU128 res;
    res.lo = (p00 & 0xFFFFFFFFu) | (mid << 32u);
    res.hi = p11 + (p01 >> 32u) + (p10 >> 32u) + (mid >> 32u);
    return res;
}

static MbU128 u128_mul_wrap(MbU128 a, MbU128 b, bool *overflow_out) {
    MbU128 p_lo = u64_mul_to_u128(a.lo, b.lo);
    MbU128 p_ah_bl = u64_mul_to_u128(a.hi, b.lo);
    MbU128 p_al_bh = u64_mul_to_u128(a.lo, b.hi);
    uint64_t hi1 = p_lo.hi + p_ah_bl.lo;
    bool c1 = (hi1 < p_lo.hi);
    uint64_t hi2 = hi1 + p_al_bh.lo;
    bool c2 = (hi2 < hi1);
    MbU128 res;
    res.lo = p_lo.lo;
    res.hi = hi2;
    if (overflow_out != NULL) {
        *overflow_out = (a.hi != 0u && b.hi != 0u) ||
                        (p_ah_bl.hi != 0u) ||
                        (p_al_bh.hi != 0u) ||
                        c1 || c2;
    }
    return res;
}

static MbU128 u128_shl_bits(MbU128 a, unsigned shift) {
    MbU128 res;
    if (shift == 0u) {
        return a;
    }
    if (shift >= 128u) {
        res.hi = 0u;
        res.lo = 0u;
        return res;
    }
    if (shift >= 64u) {
        res.hi = a.lo << (shift - 64u);
        res.lo = 0u;
        return res;
    }
    res.hi = (a.hi << shift) | (a.lo >> (64u - shift));
    res.lo = a.lo << shift;
    return res;
}

static MbU128 u128_shr_bits(MbU128 a, unsigned shift) {
    MbU128 res;
    if (shift == 0u) {
        return a;
    }
    if (shift >= 128u) {
        res.hi = 0u;
        res.lo = 0u;
        return res;
    }
    if (shift >= 64u) {
        res.lo = a.hi >> (shift - 64u);
        res.hi = 0u;
        return res;
    }
    res.lo = (a.lo >> shift) | (a.hi << (64u - shift));
    res.hi = a.hi >> shift;
    return res;
}

static MbI128 i128_sar_bits(MbI128 a, unsigned shift) {
    MbU128 u;
    MbU128 shifted;
    MbI128 res;
    bool neg = i128_is_neg(a);
    u.hi = a.hi;
    u.lo = a.lo;
    if (shift == 0u) {
        return a;
    }
    shifted = u128_shr_bits(u, shift);
    if (neg) {
        if (shift >= 128u) {
            res.hi = UINT64_MAX;
            res.lo = UINT64_MAX;
            return res;
        }
        if (shift >= 64u) {
            unsigned rem = shift - 64u;
            uint64_t lo_fill = (rem == 0u) ? 0u : (~(uint64_t)0u << (64u - rem));
            res.hi = UINT64_MAX;
            res.lo = shifted.lo | lo_fill;
            return res;
        }
        res.hi = shifted.hi | (~(uint64_t)0u << (64u - shift));
        res.lo = shifted.lo;
        return res;
    }
    res.hi = shifted.hi;
    res.lo = shifted.lo;
    return res;
}

int mb_u128_cmp(MbU128 a, MbU128 b) {
    if (a.hi != b.hi) {
        return (a.hi < b.hi) ? -1 : 1;
    }
    if (a.lo != b.lo) {
        return (a.lo < b.lo) ? -1 : 1;
    }
    return 0;
}

int mb_i128_cmp(MbI128 a, MbI128 b) {
    bool na = i128_is_neg(a);
    bool nb = i128_is_neg(b);
    if (na != nb) {
        return na ? -1 : 1;
    }
    if (a.hi != b.hi) {
        return (a.hi < b.hi) ? -1 : 1;
    }
    if (a.lo != b.lo) {
        return (a.lo < b.lo) ? -1 : 1;
    }
    return 0;
}

bool mb_u128_checked_add(MbU128 a, MbU128 b, MbU128 *out) {
    bool carry = false;
    MbU128 res = u128_add_wrap(a, b, &carry);
    if (carry) {
        return false;
    }
    if (out != NULL) {
        *out = res;
    }
    return true;
}

bool mb_u128_checked_sub(MbU128 a, MbU128 b, MbU128 *out) {
    bool borrow = false;
    MbU128 res = u128_sub_wrap(a, b, &borrow);
    if (borrow) {
        return false;
    }
    if (out != NULL) {
        *out = res;
    }
    return true;
}

bool mb_u128_checked_mul(MbU128 a, MbU128 b, MbU128 *out) {
    bool overflow = false;
    MbU128 res = u128_mul_wrap(a, b, &overflow);
    if (overflow) {
        return false;
    }
    if (out != NULL) {
        *out = res;
    }
    return true;
}

bool mb_u128_divmod(MbU128 a, MbU128 b, MbU128 *out_q, MbU128 *out_r) {
    MbU128 q;
    MbU128 r;
    unsigned i;

    if (b.hi == 0u && b.lo == 0u) {
        return false;
    }
    if (mb_u128_cmp(a, b) < 0) {
        if (out_q != NULL) {
            *out_q = mb_u128_from_u64(0u);
        }
        if (out_r != NULL) {
            *out_r = a;
        }
        return true;
    }
    q = mb_u128_from_u64(0u);
    r = mb_u128_from_u64(0u);
    for (i = 128u; i > 0u; i -= 1u) {
        unsigned bit_idx = i - 1u;
        uint64_t bit;
        r = u128_shl_bits(r, 1u);
        if (bit_idx >= 64u) {
            bit = (a.hi >> (bit_idx - 64u)) & 1u;
        } else {
            bit = (a.lo >> bit_idx) & 1u;
        }
        r.lo |= bit;
        if (mb_u128_cmp(r, b) >= 0) {
            r = u128_sub_wrap(r, b, NULL);
            if (bit_idx >= 64u) {
                q.hi |= (uint64_t)1u << (bit_idx - 64u);
            } else {
                q.lo |= (uint64_t)1u << bit_idx;
            }
        }
    }
    if (out_q != NULL) {
        *out_q = q;
    }
    if (out_r != NULL) {
        *out_r = r;
    }
    return true;
}

bool mb_i128_checked_neg(MbI128 a, MbI128 *out) {
    MbU128 u;
    MbU128 neg;
    if (a.hi == ((uint64_t)1u << 63u) && a.lo == 0u) {
        return false;
    }
    u.hi = a.hi;
    u.lo = a.lo;
    neg = u128_neg_wrap(u);
    if (out != NULL) {
        out->hi = neg.hi;
        out->lo = neg.lo;
    }
    return true;
}

bool mb_i128_checked_add(MbI128 a, MbI128 b, MbI128 *out) {
    MbU128 ua = mb_u128_make(a.hi, a.lo);
    MbU128 ub = mb_u128_make(b.hi, b.lo);
    MbU128 ur = u128_add_wrap(ua, ub, NULL);
    bool sa = i128_is_neg(a);
    bool sb = i128_is_neg(b);
    bool sr = (ur.hi >> 63u) != 0u;
    if (sa == sb && sr != sa) {
        return false;
    }
    if (out != NULL) {
        out->hi = ur.hi;
        out->lo = ur.lo;
    }
    return true;
}

bool mb_i128_checked_sub(MbI128 a, MbI128 b, MbI128 *out) {
    MbU128 ua = mb_u128_make(a.hi, a.lo);
    MbU128 ub = mb_u128_make(b.hi, b.lo);
    MbU128 ur = u128_sub_wrap(ua, ub, NULL);
    bool sa = i128_is_neg(a);
    bool sb = i128_is_neg(b);
    bool sr = (ur.hi >> 63u) != 0u;
    if (sa != sb && sr != sa) {
        return false;
    }
    if (out != NULL) {
        out->hi = ur.hi;
        out->lo = ur.lo;
    }
    return true;
}

bool mb_i128_checked_mul(MbI128 a, MbI128 b, MbI128 *out) {
    bool na = i128_is_neg(a);
    bool nb = i128_is_neg(b);
    bool res_neg = (na != nb);
    MbU128 ua = na ? u128_neg_wrap(mb_u128_make(a.hi, a.lo)) : mb_u128_make(a.hi, a.lo);
    MbU128 ub = nb ? u128_neg_wrap(mb_u128_make(b.hi, b.lo)) : mb_u128_make(b.hi, b.lo);
    MbU128 prod;
    if (!mb_u128_checked_mul(ua, ub, &prod)) {
        return false;
    }
    if (!res_neg) {
        if ((prod.hi >> 63u) != 0u) {
            return false;
        }
        if (out != NULL) {
            out->hi = prod.hi;
            out->lo = prod.lo;
        }
        return true;
    }
    if (prod.hi > ((uint64_t)1u << 63u) ||
        (prod.hi == ((uint64_t)1u << 63u) && prod.lo != 0u)) {
        return false;
    }
    {
        MbU128 neg = u128_neg_wrap(prod);
        if (out != NULL) {
            out->hi = neg.hi;
            out->lo = neg.lo;
        }
        return true;
    }
}

bool mb_i128_checked_div(MbI128 a, MbI128 b, MbI128 *out) {
    bool na = i128_is_neg(a);
    bool nb = i128_is_neg(b);
    MbU128 ua;
    MbU128 ub;
    MbU128 q;
    if (b.hi == 0u && b.lo == 0u) {
        return false;
    }
    if (a.hi == ((uint64_t)1u << 63u) && a.lo == 0u &&
        b.hi == UINT64_MAX && b.lo == UINT64_MAX) {
        return false;
    }
    ua = na ? u128_neg_wrap(mb_u128_make(a.hi, a.lo)) : mb_u128_make(a.hi, a.lo);
    ub = nb ? u128_neg_wrap(mb_u128_make(b.hi, b.lo)) : mb_u128_make(b.hi, b.lo);
    if (!mb_u128_divmod(ua, ub, &q, NULL)) {
        return false;
    }
    if (na != nb) {
        q = u128_neg_wrap(q);
    }
    if (out != NULL) {
        out->hi = q.hi;
        out->lo = q.lo;
    }
    return true;
}

bool mb_i128_checked_rem(MbI128 a, MbI128 b, MbI128 *out) {
    bool na = i128_is_neg(a);
    bool nb = i128_is_neg(b);
    MbU128 ua;
    MbU128 ub;
    MbU128 r;
    if (b.hi == 0u && b.lo == 0u) {
        return false;
    }
    if (a.hi == ((uint64_t)1u << 63u) && a.lo == 0u &&
        b.hi == UINT64_MAX && b.lo == UINT64_MAX) {
        return false;
    }
    ua = na ? u128_neg_wrap(mb_u128_make(a.hi, a.lo)) : mb_u128_make(a.hi, a.lo);
    ub = nb ? u128_neg_wrap(mb_u128_make(b.hi, b.lo)) : mb_u128_make(b.hi, b.lo);
    if (!mb_u128_divmod(ua, ub, NULL, &r)) {
        return false;
    }
    if (na) {
        r = u128_neg_wrap(r);
    }
    if (out != NULL) {
        out->hi = r.hi;
        out->lo = r.lo;
    }
    return true;
}

/* =========================================================================
 * Value constructors, equality & formatting
 * ========================================================================= */

MbConstVal mb_cval_unit(void) {
    MbConstVal v;
    memset(&v, 0, sizeof(v));
    v.kind = MB_CVAL_UNIT;
    return v;
}

MbConstVal mb_cval_bool(bool b) {
    MbConstVal v;
    memset(&v, 0, sizeof(v));
    v.kind = MB_CVAL_BOOL;
    v.v.b = b;
    return v;
}

MbConstVal mb_cval_i64(int64_t val, MbPrimKind prim) {
    MbConstVal v;
    if (prim == MB_PRIM_I128 || prim == MB_PRIM_U128) {
        MbI128 wide = mb_i128_from_i64(val);
        return prim == MB_PRIM_I128 ? mb_cval_i128(wide)
                                    : mb_cval_u128(mb_u128_make(wide.hi, wide.lo));
    }
    memset(&v, 0, sizeof(v));
    v.kind = MB_CVAL_I64;
    v.int_prim = prim;
    v.v.i64 = val;
    return v;
}

MbConstVal mb_cval_u64(uint64_t val, MbPrimKind prim) {
    MbConstVal v;
    if (prim == MB_PRIM_U128) {
        return mb_cval_u128(mb_u128_from_u64(val));
    }
    if (prim == MB_PRIM_I128) {
        return mb_cval_i128(mb_i128_make(0u, val));
    }
    memset(&v, 0, sizeof(v));
    v.kind = MB_CVAL_U64;
    v.int_prim = prim;
    v.v.u64 = val;
    return v;
}

MbConstVal mb_cval_i128(MbI128 val) {
    MbConstVal v;
    memset(&v, 0, sizeof(v));
    v.kind = MB_CVAL_I128;
    v.int_prim = MB_PRIM_I128;
    v.v.i128 = val;
    return v;
}

MbConstVal mb_cval_u128(MbU128 val) {
    MbConstVal v;
    memset(&v, 0, sizeof(v));
    v.kind = MB_CVAL_U128;
    v.int_prim = MB_PRIM_U128;
    v.v.u128 = val;
    return v;
}

MbConstVal mb_cval_char(uint32_t ch) {
    MbConstVal v;
    memset(&v, 0, sizeof(v));
    v.kind = MB_CVAL_CHAR;
    v.v.ch = ch;
    return v;
}

MbConstVal mb_cval_str(MbStr s) {
    MbConstVal v;
    memset(&v, 0, sizeof(v));
    v.kind = MB_CVAL_STR;
    v.v.str = s;
    return v;
}

static MbConstVal mb_cval_bytes(MbStr s) {
    MbConstVal v = mb_cval_str(s);
    v.kind = MB_CVAL_BYTES;
    return v;
}

static MbConstVal mb_cval_mut_slice(MbConstVal *elems, size_t len) {
    MbConstVal v = mb_cval_unit();
    v.kind = MB_CVAL_MUT_SLICE;
    v.v.arr.elems = elems;
    v.v.arr.len = len;
    return v;
}

static MbConstVal mb_cval_mut_ref_ptr(MbConstVal *ptr) {
    MbConstVal v = mb_cval_unit();
    v.kind = MB_CVAL_MUT_REF;
    v.v.mut_ref.ptr = ptr;
    return v;
}

static MbConstVal mb_cval_mut_ref_local(size_t local_idx) {
    MbConstVal v = mb_cval_mut_ref_ptr(NULL);
    v.v.mut_ref.local_idx = local_idx;
    return v;
}

static MbConstVal *mut_ref_target(MbConstEnv *env, MbConstMutRef ref) {
    return ref.ptr != NULL ? ref.ptr :
           ref.local_idx < env->local_count ? &env->locals[ref.local_idx].val : NULL;
}

static MbConstVal *cval_auto_deref(MbConstEnv *env, MbConstVal *val) {
    unsigned depth = 0u;
    while (val != NULL && val->kind == MB_CVAL_MUT_REF) {
        if (depth >= 64u) {
            return NULL;
        }
        val = mut_ref_target(env, val->v.mut_ref);
        depth += 1u;
    }
    return val;
}

static bool cval_is_slice(const MbConstVal *val) {
    return val->kind == MB_CVAL_ARRAY || val->kind == MB_CVAL_BYTES ||
           val->kind == MB_CVAL_MUT_SLICE;
}

static size_t cval_seq_len(const MbConstVal *val) {
    return val->kind == MB_CVAL_BYTES || val->kind == MB_CVAL_STR
               ? val->v.str.len : val->v.arr.len;
}

static MbConstVal cval_slice_elem(const MbConstVal *val, size_t i) {
    if (val->kind == MB_CVAL_BYTES) {
        return mb_cval_u64((unsigned char)val->v.str.ptr[i], MB_PRIM_U8);
    }
    return val->v.arr.elems[i];
}

MbConstVal mb_cval_array(MbArena *arena, const MbConstVal *elems, size_t len) {
    MbConstVal v;
    memset(&v, 0, sizeof(v));
    v.kind = MB_CVAL_ARRAY;
    v.v.arr.len = len;
    if (len > 0u) {
        v.v.arr.elems = (MbConstVal *)mb_arena_alloc_array(arena, len, sizeof(MbConstVal), 8u);
        if (elems != NULL) {
            memcpy(v.v.arr.elems, elems, len * sizeof(MbConstVal));
        }
    }
    return v;
}

MbConstVal mb_cval_struct(
    MbArena *arena,
    MbStr type_name,
    const MbConstField *fields,
    size_t field_count,
    bool is_tuple
) {
    MbConstVal v;
    size_t i;
    memset(&v, 0, sizeof(v));
    v.kind = MB_CVAL_STRUCT;
    v.v.st.type_name = type_name;
    v.v.st.field_count = field_count;
    v.v.st.is_tuple = is_tuple;
    if (field_count > 0u) {
        v.v.st.fields = (MbConstField *)mb_arena_alloc_array(arena, field_count, sizeof(MbConstField), 8u);
        for (i = 0u; i < field_count; i += 1u) {
            v.v.st.fields[i].name = fields[i].name;
            v.v.st.fields[i].val = (MbConstVal *)mb_arena_alloc(arena, sizeof(MbConstVal), 8u);
            if (fields[i].val != NULL) {
                *v.v.st.fields[i].val = *fields[i].val;
            }
        }
    }
    return v;
}

MbConstVal mb_cval_enum_unit(MbStr enum_name, MbStr variant_name, int32_t variant_idx) {
    MbConstVal v;
    memset(&v, 0, sizeof(v));
    v.kind = MB_CVAL_ENUM;
    v.v.en.enum_name = enum_name;
    v.v.en.variant_name = variant_name;
    v.v.en.variant_idx = variant_idx;
    return v;
}

MbConstVal mb_cval_enum_tuple(
    MbArena *arena,
    MbStr enum_name,
    MbStr variant_name,
    int32_t variant_idx,
    const MbConstVal *vals,
    size_t count
) {
    MbConstVal v = mb_cval_enum_unit(enum_name, variant_name, variant_idx);
    v.v.en.tuple_count = count;
    if (count > 0u) {
        v.v.en.tuple_vals = (MbConstVal *)mb_arena_alloc_array(arena, count, sizeof(MbConstVal), 8u);
        if (vals != NULL) {
            memcpy(v.v.en.tuple_vals, vals, count * sizeof(MbConstVal));
        }
    }
    return v;
}

static MbConstVal cval_deep_clone(MbArena *arena, const MbConstVal *v) {
    MbConstVal out;
    size_t i;
    if (v == NULL) {
        return mb_cval_unit();
    }
    out = *v;
    if (v->kind == MB_CVAL_ARRAY && v->v.arr.len > 0u) {
        bool all_scalar = true;
        out.v.arr.elems = (MbConstVal *)mb_arena_alloc_array(arena, v->v.arr.len, sizeof(MbConstVal), 8u);
        for (i = 0u; i < v->v.arr.len && all_scalar; i += 1u) {
            switch (v->v.arr.elems[i].kind) {
                case MB_CVAL_UNIT:
                case MB_CVAL_BOOL:
                case MB_CVAL_I64:
                case MB_CVAL_U64:
                case MB_CVAL_I128:
                case MB_CVAL_U128:
                case MB_CVAL_CHAR:
                case MB_CVAL_STR:
                case MB_CVAL_BYTES:
                    break;
                default:
                    all_scalar = false;
                    break;
            }
        }
        if (all_scalar) {
            memcpy(out.v.arr.elems, v->v.arr.elems, v->v.arr.len * sizeof(MbConstVal));
        } else {
            for (i = 0u; i < v->v.arr.len; i += 1u) {
                out.v.arr.elems[i] = cval_deep_clone(arena, &v->v.arr.elems[i]);
            }
        }
    } else if (v->kind == MB_CVAL_STRUCT && v->v.st.field_count > 0u) {
        out.v.st.fields = (MbConstField *)mb_arena_alloc_array(
            arena, v->v.st.field_count, sizeof(MbConstField), 8u
        );
        for (i = 0u; i < v->v.st.field_count; i += 1u) {
            out.v.st.fields[i].name = v->v.st.fields[i].name;
            out.v.st.fields[i].val = (MbConstVal *)mb_arena_alloc(arena, sizeof(MbConstVal), 8u);
            *out.v.st.fields[i].val = cval_deep_clone(arena, v->v.st.fields[i].val);
        }
    } else if (v->kind == MB_CVAL_ENUM) {
        if (v->v.en.tuple_count > 0u) {
            out.v.en.tuple_vals = (MbConstVal *)mb_arena_alloc_array(
                arena, v->v.en.tuple_count, sizeof(MbConstVal), 8u
            );
            for (i = 0u; i < v->v.en.tuple_count; i += 1u) {
                out.v.en.tuple_vals[i] = cval_deep_clone(arena, &v->v.en.tuple_vals[i]);
            }
        }
        if (v->v.en.field_count > 0u) {
            out.v.en.fields = (MbConstField *)mb_arena_alloc_array(
                arena, v->v.en.field_count, sizeof(MbConstField), 8u
            );
            for (i = 0u; i < v->v.en.field_count; i += 1u) {
                out.v.en.fields[i].name = v->v.en.fields[i].name;
                out.v.en.fields[i].val = (MbConstVal *)mb_arena_alloc(arena, sizeof(MbConstVal), 8u);
                *out.v.en.fields[i].val = cval_deep_clone(arena, v->v.en.fields[i].val);
            }
        }
    }
    return out;
}

/* Public consumers use ordinary aggregate values. Keep live storage and
 * cached byte handles intact while building the public result. */
static MbConstVal materialize_cval_rec(MbConstEnv *env, MbConstVal val, unsigned depth, bool *ok) {
    size_t i;
    MbConstVal *target;
    if (depth >= 64u) {
        *ok = false;
        return mb_cval_unit();
    }
    target = cval_auto_deref(env, &val);
    if (target == NULL) {
        *ok = false;
        return mb_cval_unit();
    }
    val = *target;
    if (cval_is_slice(&val)) {
        size_t len = cval_seq_len(&val);
        MbConstVal out = mb_cval_array(env->arena, NULL, len);
        for (i = 0u; i < len; i += 1u) {
            out.v.arr.elems[i] = materialize_cval_rec(env, cval_slice_elem(&val, i), depth + 1u, ok);
            if (!*ok) {
                return mb_cval_unit();
            }
        }
        return out;
    }
    if (val.kind == MB_CVAL_STRUCT) {
        val = mb_cval_struct(env->arena, val.v.st.type_name, val.v.st.fields,
                            val.v.st.field_count, val.v.st.is_tuple);
        for (i = 0u; i < val.v.st.field_count; i += 1u) {
            MbConstVal *field = val.v.st.fields[i].val;
            *field = materialize_cval_rec(env, *field, depth + 1u, ok);
            if (!*ok) {
                return mb_cval_unit();
            }
        }
    } else if (val.kind == MB_CVAL_ENUM) {
        MbConstEnumVal src = val.v.en;
        val = mb_cval_enum_tuple(env->arena, src.enum_name, src.variant_name,
                                src.variant_idx, src.tuple_vals, src.tuple_count);
        for (i = 0u; i < src.tuple_count; i += 1u) {
            val.v.en.tuple_vals[i] = materialize_cval_rec(env, src.tuple_vals[i], depth + 1u, ok);
            if (!*ok) {
                return mb_cval_unit();
            }
        }
        val.v.en.field_count = src.field_count;
        if (src.field_count > 0u) {
            val.v.en.fields = (MbConstField *)mb_arena_alloc_array(
                env->arena, src.field_count, sizeof(MbConstField), 8u
            );
            for (i = 0u; i < src.field_count; i += 1u) {
                MbConstField *field = &val.v.en.fields[i];
                field->name = src.fields[i].name;
                field->val = (MbConstVal *)mb_arena_alloc(env->arena, sizeof(MbConstVal), 8u);
                *field->val = materialize_cval_rec(env, *src.fields[i].val, depth + 1u, ok);
                if (!*ok) {
                    return mb_cval_unit();
                }
            }
        }
    }
    return val;
}

static bool materialize_public_cval(MbConstEnv *env, MbConstVal *out, MbSpan span) {
    bool ok = true;
    *out = materialize_cval_rec(env, *out, 0u, &ok);
    if (!ok) {
        ce_set_err(env, MB_CERR_NON_CONST_EXPR, span, "expired or cyclic mutable reference in const result");
    }
    return ok;
}

bool mb_cval_as_u64(const MbConstVal *v, uint64_t *out) {
    if (v == NULL || out == NULL) {
        return false;
    }
    switch (v->kind) {
        case MB_CVAL_U64:
            *out = v->v.u64;
            return true;
        case MB_CVAL_I64:
            if (v->v.i64 < 0) {
                return false;
            }
            *out = (uint64_t)v->v.i64;
            return true;
        case MB_CVAL_U128:
            if (v->v.u128.hi != 0u) {
                return false;
            }
            *out = v->v.u128.lo;
            return true;
        case MB_CVAL_I128:
            if (v->v.i128.hi != 0u) {
                return false;
            }
            *out = v->v.i128.lo;
            return true;
        default:
            return false;
    }
}

bool mb_cval_as_i64(const MbConstVal *v, int64_t *out) {
    if (v == NULL || out == NULL) {
        return false;
    }
    switch (v->kind) {
        case MB_CVAL_I64:
            *out = v->v.i64;
            return true;
        case MB_CVAL_U64:
            if (v->v.u64 > (uint64_t)INT64_MAX) {
                return false;
            }
            *out = (int64_t)v->v.u64;
            return true;
        case MB_CVAL_I128:
            if (v->v.i128.hi == 0u && v->v.i128.lo <= (uint64_t)INT64_MAX) {
                *out = (int64_t)v->v.i128.lo;
                return true;
            }
            if (v->v.i128.hi == UINT64_MAX && v->v.i128.lo >= ((uint64_t)1u << 63u)) {
                *out = mb_i64_from_bits(v->v.i128.lo);
                return true;
            }
            return false;
        case MB_CVAL_U128:
            if (v->v.u128.hi == 0u && v->v.u128.lo <= (uint64_t)INT64_MAX) {
                *out = (int64_t)v->v.u128.lo;
                return true;
            }
            return false;
        default:
            return false;
    }
}

static bool cval_is_int(const MbConstVal *v) {
    if (v == NULL) {
        return false;
    }
    return v->kind == MB_CVAL_I64 || v->kind == MB_CVAL_U64 ||
           v->kind == MB_CVAL_I128 || v->kind == MB_CVAL_U128;
}

bool mb_cval_eq(const MbConstVal *a, const MbConstVal *b) {
    size_t i;
    if (a == NULL || b == NULL) {
        return a == b;
    }
    if (cval_is_slice(a) && cval_is_slice(b)) {
        size_t len = cval_seq_len(a);
        if (len != cval_seq_len(b)) {
            return false;
        }
        if (a->kind == MB_CVAL_BYTES && b->kind == MB_CVAL_BYTES) {
            return mb_str_eq(a->v.str, b->v.str);
        }
        for (i = 0u; i < len; i += 1u) {
            MbConstVal lhs = cval_slice_elem(a, i);
            MbConstVal rhs = cval_slice_elem(b, i);
            if (!mb_cval_eq(&lhs, &rhs)) {
                return false;
            }
        }
        return true;
    }
    if (a->kind != b->kind) {
        /* Allow comparing unsuffixed integer values with typed integers by exact value */
        if (cval_is_int(a) && cval_is_int(b)) {
            uint64_t ua = 0u, ub = 0u;
            int64_t ia = 0, ib = 0;
            if (mb_cval_as_u64(a, &ua) && mb_cval_as_u64(b, &ub)) {
                return ua == ub;
            }
            if (mb_cval_as_i64(a, &ia) && mb_cval_as_i64(b, &ib)) {
                return ia == ib;
            }
        }
        return false;
    }
    switch (a->kind) {
        case MB_CVAL_UNIT:
            return true;
        case MB_CVAL_BOOL:
            return a->v.b == b->v.b;
        case MB_CVAL_I64:
            return a->v.i64 == b->v.i64;
        case MB_CVAL_U64:
            return a->v.u64 == b->v.u64;
        case MB_CVAL_I128:
            return a->v.i128.hi == b->v.i128.hi && a->v.i128.lo == b->v.i128.lo;
        case MB_CVAL_U128:
            return a->v.u128.hi == b->v.u128.hi && a->v.u128.lo == b->v.u128.lo;
        case MB_CVAL_CHAR:
            return a->v.ch == b->v.ch;
        case MB_CVAL_STR:
            return mb_str_eq(a->v.str, b->v.str);
        case MB_CVAL_ARRAY:
        case MB_CVAL_BYTES:
        case MB_CVAL_MUT_SLICE:
            return false; /* Compared above, including mixed slice representations. */
        case MB_CVAL_MUT_REF:
            return a->v.mut_ref.ptr == b->v.mut_ref.ptr &&
                   (a->v.mut_ref.ptr != NULL || a->v.mut_ref.local_idx == b->v.mut_ref.local_idx);
        case MB_CVAL_STRUCT:
            if (!mb_str_eq(a->v.st.type_name, b->v.st.type_name) ||
                a->v.st.field_count != b->v.st.field_count) {
                return false;
            }
            for (i = 0u; i < a->v.st.field_count; i += 1u) {
                if (!mb_str_eq(a->v.st.fields[i].name, b->v.st.fields[i].name) ||
                    !mb_cval_eq(a->v.st.fields[i].val, b->v.st.fields[i].val)) {
                    return false;
                }
            }
            return true;
        case MB_CVAL_ENUM:
            if (!mb_str_eq(a->v.en.variant_name, b->v.en.variant_name) ||
                a->v.en.tuple_count != b->v.en.tuple_count ||
                a->v.en.field_count != b->v.en.field_count) {
                return false;
            }
            if (a->v.en.enum_name.len > 0u && b->v.en.enum_name.len > 0u &&
                !mb_str_eq(a->v.en.enum_name, b->v.en.enum_name)) {
                return false;
            }
            for (i = 0u; i < a->v.en.tuple_count; i += 1u) {
                if (!mb_cval_eq(&a->v.en.tuple_vals[i], &b->v.en.tuple_vals[i])) {
                    return false;
                }
            }
            for (i = 0u; i < a->v.en.field_count; i += 1u) {
                if (!mb_str_eq(a->v.en.fields[i].name, b->v.en.fields[i].name) ||
                    !mb_cval_eq(a->v.en.fields[i].val, b->v.en.fields[i].val)) {
                    return false;
                }
            }
            return true;
    }
    return false;
}

static void strbuf_push_hex_u64(MbStrBuf *sb, uint64_t val, unsigned min_digits) {
    static const char hex[] = "0123456789abcdef";
    char tmp[16];
    unsigned n = 0u;
    if (val == 0u) {
        tmp[n++] = '0';
    } else {
        while (val > 0u) {
            tmp[n++] = hex[val & 0xFu];
            val >>= 4u;
        }
    }
    while (n < min_digits && n < 16u) {
        tmp[n++] = '0';
    }
    while (n > 0u) {
        n -= 1u;
        mb_strbuf_push_char(sb, tmp[n]);
    }
}

static void strbuf_push_u128_dec(MbStrBuf *sb, MbU128 val) {
    char digits[40];
    size_t n = 0u;
    MbU128 ten = mb_u128_from_u64(10u);
    if (val.hi == 0u) {
        mb_strbuf_push_u64(sb, val.lo);
        return;
    }
    while (val.hi != 0u || val.lo != 0u) {
        MbU128 q;
        MbU128 r;
        (void)mb_u128_divmod(val, ten, &q, &r);
        digits[n++] = (char)('0' + (int)(r.lo % 10u));
        val = q;
    }
    while (n > 0u) {
        n -= 1u;
        mb_strbuf_push_char(sb, digits[n]);
    }
}

void mb_cval_format_into(MbStrBuf *sb, const MbConstVal *v) {
    size_t i;
    if (sb == NULL || v == NULL) {
        return;
    }
    switch (v->kind) {
        case MB_CVAL_UNIT:
            mb_strbuf_push_cstr(sb, "()");
            return;
        case MB_CVAL_BOOL:
            mb_strbuf_push_cstr(sb, v->v.b ? "true" : "false");
            return;
        case MB_CVAL_I64:
            mb_strbuf_push_i64(sb, v->v.i64);
            return;
        case MB_CVAL_U64:
            mb_strbuf_push_u64(sb, v->v.u64);
            return;
        case MB_CVAL_U128:
            strbuf_push_u128_dec(sb, v->v.u128);
            return;
        case MB_CVAL_I128:
            if (i128_is_neg(v->v.i128)) {
                MbU128 mag = u128_neg_wrap(mb_u128_make(v->v.i128.hi, v->v.i128.lo));
                mb_strbuf_push_char(sb, '-');
                strbuf_push_u128_dec(sb, mag);
            } else {
                strbuf_push_u128_dec(sb, mb_u128_make(v->v.i128.hi, v->v.i128.lo));
            }
            return;
        case MB_CVAL_CHAR:
            mb_strbuf_push_cstr(sb, "'\\u{");
            strbuf_push_hex_u64(sb, (uint64_t)v->v.ch, 1u);
            mb_strbuf_push_cstr(sb, "}'");
            return;
        case MB_CVAL_STR:
            mb_strbuf_push_char(sb, '"');
            mb_strbuf_push_str(sb, v->v.str);
            mb_strbuf_push_char(sb, '"');
            return;
        case MB_CVAL_ARRAY:
        case MB_CVAL_BYTES:
        case MB_CVAL_MUT_SLICE:
            mb_strbuf_push_char(sb, '[');
            for (i = 0u; i < cval_seq_len(v); i += 1u) {
                MbConstVal elem = cval_slice_elem(v, i);
                if (i > 0u) {
                    mb_strbuf_push_cstr(sb, ", ");
                }
                mb_cval_format_into(sb, &elem);
            }
            mb_strbuf_push_char(sb, ']');
            return;
        case MB_CVAL_MUT_REF:
            mb_strbuf_push_cstr(sb, "&mut");
            return;
        case MB_CVAL_STRUCT:
            if (v->v.st.is_tuple && v->v.st.type_name.len == 0u) {
                mb_strbuf_push_char(sb, '(');
                for (i = 0u; i < v->v.st.field_count; i += 1u) {
                    if (i > 0u) {
                        mb_strbuf_push_cstr(sb, ", ");
                    }
                    mb_cval_format_into(sb, v->v.st.fields[i].val);
                }
                mb_strbuf_push_char(sb, ')');
            } else {
                mb_strbuf_push_str(sb, v->v.st.type_name);
                mb_strbuf_push_cstr(sb, " { ");
                for (i = 0u; i < v->v.st.field_count; i += 1u) {
                    if (i > 0u) {
                        mb_strbuf_push_cstr(sb, ", ");
                    }
                    mb_strbuf_push_str(sb, v->v.st.fields[i].name);
                    mb_strbuf_push_cstr(sb, ": ");
                    mb_cval_format_into(sb, v->v.st.fields[i].val);
                }
                mb_strbuf_push_cstr(sb, " }");
            }
            return;
        case MB_CVAL_ENUM:
            if (v->v.en.enum_name.len > 0u) {
                mb_strbuf_push_str(sb, v->v.en.enum_name);
                mb_strbuf_push_cstr(sb, "::");
            }
            mb_strbuf_push_str(sb, v->v.en.variant_name);
            if (v->v.en.tuple_count > 0u) {
                mb_strbuf_push_char(sb, '(');
                for (i = 0u; i < v->v.en.tuple_count; i += 1u) {
                    if (i > 0u) {
                        mb_strbuf_push_cstr(sb, ", ");
                    }
                    mb_cval_format_into(sb, &v->v.en.tuple_vals[i]);
                }
                mb_strbuf_push_char(sb, ')');
            } else if (v->v.en.field_count > 0u) {
                mb_strbuf_push_cstr(sb, " { ");
                for (i = 0u; i < v->v.en.field_count; i += 1u) {
                    if (i > 0u) {
                        mb_strbuf_push_cstr(sb, ", ");
                    }
                    mb_strbuf_push_str(sb, v->v.en.fields[i].name);
                    mb_strbuf_push_cstr(sb, ": ");
                    mb_cval_format_into(sb, v->v.en.fields[i].val);
                }
                mb_strbuf_push_cstr(sb, " }");
            }
            return;
    }
}

/* =========================================================================
 * Registration & lookup helpers
 * ========================================================================= */

struct MbConstIndexSlot {
    MbStr owner;
    MbStr name;
    uint64_t hash;
    uint32_t index;
};

static uint64_t index_hash_bytes(uint64_t hash, MbStr str) {
    size_t i;
    for (i = 0u; i < str.len; i += 1u) {
        unsigned char ch = str.ptr != NULL ? (unsigned char)str.ptr[i] : 0u;
        hash = (hash ^ ch) * UINT64_C(1099511628211);
    }
    return hash;
}

static uint64_t index_hash(MbStr owner, MbStr name) {
    uint64_t hash = index_hash_bytes(UINT64_C(14695981039346656037), owner);
    /* Feed a separator byte between the two key components. */
    return index_hash_bytes(hash * UINT64_C(1099511628211), name);
}

static MbConstIndexSlot *index_slot(const MbConstIndex *table, MbStr owner, MbStr name, uint64_t hash) {
    size_t mask = table->cap - 1u;
    size_t i = (size_t)hash & mask;
    while (table->slots[i].name.len != 0u) {
        MbConstIndexSlot *slot = &table->slots[i];
        if (slot->hash == hash && mb_str_eq(slot->name, name) && mb_str_eq(slot->owner, owner)) {
            return slot;
        }
        i = (i + 1u) & mask;
    }
    return &table->slots[i];
}

static uint32_t index_find(const MbConstIndex *table, MbStr owner, MbStr name) {
    const MbConstIndexSlot *slot;
    if (table->cap == 0u) {
        return UINT32_MAX;
    }
    slot = index_slot(table, owner, name, index_hash(owner, name));
    return slot->name.len != 0u ? slot->index : UINT32_MAX;
}

static void index_set(MbConstIndex *table, MbStr owner, MbStr name, size_t index) {
    uint64_t hash = index_hash(owner, name);
    MbConstIndexSlot *slot = NULL;
    if (index >= UINT32_MAX) {
        mb_ce_oom("const index capacity");
    }
    if (table->cap != 0u) {
        slot = index_slot(table, owner, name, hash);
        if (slot->name.len != 0u) {
            slot->index = (uint32_t)index;
            return;
        }
    }
    if (table->count == table->cap / 2u) {
        MbConstIndex old = *table;
        size_t i;
        table->cap = mb_ce_next_cap(old.cap, 32u);
        table->slots = mb_ce_realloc(NULL, table->cap, sizeof(*table->slots), "const index");
        memset(table->slots, 0, table->cap * sizeof(*table->slots));
        for (i = 0u; i < old.cap; i += 1u) {
            MbConstIndexSlot entry = old.slots[i];
            if (entry.name.len != 0u) {
                *index_slot(table, entry.owner, entry.name, entry.hash) = entry;
            }
        }
        free(old.slots);
        slot = index_slot(table, owner, name, hash);
    }
    *slot = (MbConstIndexSlot){ owner, name, hash, (uint32_t)index };
    table->count += 1u;
}

static MbConstItemRec *find_const_rec(MbConstEnv *env, MbStr name) {
    uint32_t index = index_find(&env->const_idx, mb_str_empty(), name);
    return index == UINT32_MAX ? NULL : &env->consts[index];
}

/* A scope includes its final separator, so it can be prepended directly. */
static MbStr extract_scope_prefix(MbStr name) {
    size_t i;
    for (i = name.len; i > 1u; i -= 1u) {
        if (name.ptr[i - 2u] == '_' && name.ptr[i - 1u] == '_') {
            return (MbStr){ name.ptr, i };
        }
    }
    return mb_str_empty();
}

static MbStr parent_scope_prefix(MbStr scope) {
    if (scope.len < 2u) {
        return mb_str_empty();
    }
    scope.len -= 2u;
    return extract_scope_prefix(scope);
}

static MbStr join_name(MbArena *arena, MbStr prefix, const char *separator, MbStr name) {
    MbStrBuf sb;
    MbStr result;
    mb_strbuf_init(&sb);
    mb_strbuf_push_str(&sb, prefix);
    if (prefix.len > 0u) {
        mb_strbuf_push_cstr(&sb, separator);
    }
    mb_strbuf_push_str(&sb, name);
    result = mb_arena_copy_str(arena, mb_strbuf_as_str(&sb));
    mb_strbuf_free(&sb);
    return result;
}

enum { CE_JOIN_BUF_SIZE = 512 };

static MbStr join_probe(MbArena *arena, char buf[CE_JOIN_BUF_SIZE],
                        MbStr prefix, const char *separator, MbStr name) {
    size_t sep_len = prefix.len != 0u ? strlen(separator) : 0u;
    size_t len;
    char *dst;
    if (prefix.len > SIZE_MAX - sep_len || name.len >= SIZE_MAX - prefix.len - sep_len) {
        mb_ce_oom("scoped name");
    }
    len = prefix.len + sep_len + name.len;
    dst = len < CE_JOIN_BUF_SIZE ? buf : mb_arena_alloc(arena, len + 1u, 1u);
    if (prefix.len != 0u) {
        memcpy(dst, prefix.ptr, prefix.len);
        memcpy(dst + prefix.len, separator, sep_len);
    }
    if (name.len != 0u) {
        memcpy(dst + prefix.len + sep_len, name.ptr, name.len);
    }
    dst[len] = '\0';
    return (MbStr){ dst, len };
}

static MbConstItemRec *find_scoped_const_rec(MbConstEnv *env, MbStr name, bool bare) {
    MbStr scope;
    for (scope = env->cur_scope_prefix; scope.len > 0u; scope = parent_scope_prefix(scope)) {
        char buf[CE_JOIN_BUF_SIZE];
        MbConstItemRec *rec = find_const_rec(env, join_probe(env->arena, buf, scope, "", name));
        if (rec != NULL) {
            return rec;
        }
    }
    return bare ? find_const_rec(env, name) : NULL;
}

static MbConstItemRec *find_const_rec_scoped(MbConstEnv *env, MbStr name) {
    size_t i;
    for (i = 1u; i < name.len; i += 1u) {
        if ((name.ptr[i] == '_' || name.ptr[i] == ':') && name.ptr[i] == name.ptr[i - 1u]) {
            MbConstItemRec *exact = find_const_rec(env, name);
            return exact != NULL ? exact : find_scoped_const_rec(env, name, false);
        }
    }
    return find_scoped_const_rec(env, name, true);
}

/* A standalone evaluator may lack resolver annotations. Preserve every
 * component in either registration spelling, never just the final pair. */
static MbStr const_path_probe(MbArena *arena, char buf[CE_JOIN_BUF_SIZE], MbStr head,
                              const char *separator, const MbExpr *expr) {
    MbStrBuf path;
    MbStr result;
    size_t i;
    if (expr->path_seg_count == 2u) {
        return join_probe(arena, buf, head, separator, expr->path_segs[1]);
    }
    mb_strbuf_init(&path);
    mb_strbuf_push_str(&path, head);
    for (i = 1u; i < expr->path_seg_count; ++i) {
        mb_strbuf_push_cstr(&path, separator);
        mb_strbuf_push_str(&path, expr->path_segs[i]);
    }
    result = mb_arena_copy_str(arena, mb_strbuf_as_str(&path));
    mb_strbuf_free(&path);
    return result;
}

static MbConstItemRec *find_expr_const_rec(MbConstEnv *env, const MbExpr *expr) {
    MbConstItemRec *rec;
    MbStr head;
    MbStr tail;
    MbStr joined;
    MbStr dunder;
    char joined_buf[CE_JOIN_BUF_SIZE];
    char dunder_buf[CE_JOIN_BUF_SIZE];
    if (expr == NULL || (expr->kind != MB_EXPR_IDENT && expr->kind != MB_EXPR_PATH)) {
        return NULL;
    }
    if (expr->resolved_ident_c_name.len > 0u) {
        rec = find_const_rec(env, expr->resolved_ident_c_name);
        if (rec != NULL) {
            return rec;
        }
    }
    if (expr->kind == MB_EXPR_IDENT) {
        return find_const_rec_scoped(env, expr->name);
    }
    if (expr->path_seg_count == 0u) {
        return NULL;
    }
    tail = expr->path_segs[expr->path_seg_count - 1u];
    if (expr->path_seg_count == 1u) {
        return find_const_rec_scoped(env, tail);
    }
    head = expr->path_segs[0];
    if (mb_str_eq_cstr(head, "Self")) {
        if (env->cur_impl_type.len == 0u) {
            return NULL;
        }
        head = env->cur_impl_type;
    }
    joined = const_path_probe(env->arena, joined_buf, head, "::", expr);
    dunder = const_path_probe(env->arena, dunder_buf, head, "__", expr);
    rec = find_scoped_const_rec(env, dunder, false);
    if (rec == NULL) {
        rec = find_scoped_const_rec(env, joined, false);
    }
    if (rec == NULL) {
        rec = find_const_rec(env, joined);
    }
    if (rec == NULL) {
        rec = find_const_rec(env, dunder);
    }
    return rec;
}

static void set_const_definition_scope(MbConstEnv *env, const MbConstItemRec *rec) {
    MbStr prefix = extract_scope_prefix(rec->name);
    if (prefix.len > 0u) {
        env->cur_scope_prefix = prefix;
    }
    if (rec->owner_type.len > 0u) {
        env->cur_impl_type = rec->owner_type;
    }
}

static bool fn_exact_arity(const MbItem *item, size_t arg_count) {
    return item->param_count + (item->self_kind != MB_SELF_NONE ? 1u : 0u) == arg_count;
}

static MbStr fn_definition_scope(const MbConstFnRec *rec) {
    MbStr scope = extract_scope_prefix(rec->name);
    if (scope.len == 0u) {
        scope = extract_scope_prefix(rec->fn_item->name);
    }
    if (scope.len == 0u) {
        scope = extract_scope_prefix(rec->owner_type);
    }
    return scope;
}

/* The old backward scan visited the union of matching keys in reverse
 * registration order. Advance every cursor at the selected index. */
static const MbConstFnRec *next_fn_match(const MbConstEnv *env, uint32_t *heads, size_t count) {
    uint32_t newest = UINT32_MAX;
    size_t i;
    for (i = 0u; i < count; i += 1u) {
        if (heads[i] != UINT32_MAX && (newest == UINT32_MAX || heads[i] > newest)) {
            newest = heads[i];
        }
    }
    if (newest == UINT32_MAX) {
        return NULL;
    }
    for (i = 0u; i < count; i += 1u) {
        if (heads[i] == newest) {
            heads[i] = env->fn_next[newest];
        }
    }
    return &env->fns[newest];
}

static const MbConstFnRec *find_fn_rec_scoped(MbConstEnv *env, MbStr owner_type, MbStr name, size_t arg_count) {
    MbStr scope;
    MbStr empty = mb_str_empty();
    const MbConstFnRec *best = NULL;
    const MbConstFnRec *rec;
    unsigned best_rank = 0u;
    uint32_t heads[3];
    char qualified_buf[CE_JOIN_BUF_SIZE];
    MbStr qualified = owner_type.len > 0u ?
        join_probe(env->arena, qualified_buf, owner_type, "__", name) : name;
    for (scope = env->cur_scope_prefix; scope.len > 0u; scope = parent_scope_prefix(scope)) {
        char buf[CE_JOIN_BUF_SIZE];
        const MbConstFnRec *any = NULL;
        heads[0] = index_find(&env->fn_idx, owner_type, join_probe(env->arena, buf, scope, "", name));
        heads[1] = owner_type.len > 0u ?
            index_find(&env->fn_idx, join_probe(env->arena, buf, scope, "", owner_type), name) : UINT32_MAX;
        heads[2] = index_find(&env->fn_idx, empty, join_probe(env->arena, buf, scope, "", qualified));
        while ((rec = next_fn_match(env, heads, 3u)) != NULL) {
            if (rec->fn_item->is_const_fn && fn_exact_arity(rec->fn_item, arg_count)) {
                return rec;
            }
            if (any == NULL) {
                any = rec;
            }
        }
        if (any != NULL) {
            return any;
        }
    }
    heads[0] = index_find(&env->fn_idx, owner_type, name);
    heads[1] = index_find(&env->fn_idx, empty, qualified);
    while ((rec = next_fn_match(env, heads, 2u)) != NULL) {
        unsigned rank = (rec->fn_item->is_const_fn ? 2u : 0u) +
                        (fn_exact_arity(rec->fn_item, arg_count) ? 1u : 0u);
        if (best == NULL || rank > best_rank) {
            best = rec;
            best_rank = rank;
        }
    }
    return best;
}

static const MbItem *find_type_def(const MbConstEnv *env, MbStr name) {
    uint32_t index = index_find(&env->type_def_idx, mb_str_empty(), name);
    return index == UINT32_MAX ? NULL : env->type_defs[index].item;
}

static const MbItem *find_scoped_type_def(MbConstEnv *env, MbStr name) {
    const MbItem *item = find_type_def(env, name);
    MbStr scope;
    for (scope = env->cur_scope_prefix; item == NULL && scope.len > 0u;
         scope = parent_scope_prefix(scope)) {
        char buf[CE_JOIN_BUF_SIZE];
        item = find_type_def(env, join_probe(env->arena, buf, scope, "", name));
    }
    return item;
}

static const MbTypeLayout *find_layout(const MbConstEnv *env, MbStr name) {
    uint32_t index = index_find(&env->layout_idx, mb_str_empty(), name);
    return index == UINT32_MAX ? NULL : &env->layouts[index];
}

static const MbType *lookup_type_param(const MbConstEnv *env, MbStr name) {
    size_t f;
    size_t i;
    for (f = env->generic_frame_count; f > 0u; f -= 1u) {
        const MbConstGenericFrame *fr = &env->generic_frames[f - 1u];
        for (i = 0u; i < fr->ty_count; i += 1u) {
            if (mb_str_eq(fr->ty_binds[i].name, name)) {
                return fr->ty_binds[i].ty;
            }
        }
    }
    return NULL;
}

static bool lookup_const_param(const MbConstEnv *env, MbStr name, MbConstVal *out) {
    size_t f;
    size_t i;
    for (f = env->generic_frame_count; f > 0u; f -= 1u) {
        const MbConstGenericFrame *fr = &env->generic_frames[f - 1u];
        for (i = 0u; i < fr->const_count; i += 1u) {
            if (mb_str_eq(fr->const_binds[i].name, name)) {
                if (out != NULL) {
                    *out = fr->const_binds[i].val;
                }
                return true;
            }
        }
    }
    return false;
}

static MbConstLocal *lookup_local(MbConstEnv *env, MbStr name) {
    size_t i;
    for (i = env->local_count; i > env->local_base; i -= 1u) {
        if (mb_str_eq(env->locals[i - 1u].name, name)) {
            return &env->locals[i - 1u];
        }
    }
    return NULL;
}

static void push_local(MbConstEnv *env, MbStr name, MbConstVal val, bool is_mut, bool is_init) {
    if (env->local_count == env->local_cap) {
        size_t next_cap = mb_ce_next_cap(env->local_cap, 32u);
        env->locals = (MbConstLocal *)mb_ce_realloc(
            env->locals, next_cap, sizeof(MbConstLocal), "locals"
        );
        env->local_cap = next_cap;
    }
    env->locals[env->local_count].name = name;
    env->locals[env->local_count].val = is_init ? cval_deep_clone(env->arena, &val) : mb_cval_unit();
    env->locals[env->local_count].is_mut = is_mut;
    env->locals[env->local_count].is_init = is_init;
    env->locals[env->local_count].scope_depth = env->scope_depth;
    env->local_count += 1u;
}

static void pop_scope_locals(MbConstEnv *env, size_t target_depth) {
    while (env->local_count > env->local_base &&
           env->locals[env->local_count - 1u].scope_depth >= target_depth) {
        env->local_count -= 1u;
    }
}

bool mb_const_env_register_const(
    MbConstEnv *env,
    MbStr name,
    const MbType *ty,
    const MbExpr *expr
) {
    MbConstItemRec *existing;
    if (env == NULL || env->arena == NULL || name.len == 0u || name.ptr == NULL) {
        return false;
    }
    existing = find_const_rec(env, name);
    if (existing != NULL) {
        existing->ty = ty;
        existing->expr = expr;
        existing->state = MB_CEVAL_UNVISITED;
        existing->val = mb_cval_unit();
        return true;
    }
    if (env->const_count == env->const_cap) {
        size_t next_cap = mb_ce_next_cap(env->const_cap, 32u);
        env->consts = (MbConstItemRec *)mb_ce_realloc(
            env->consts, next_cap, sizeof(MbConstItemRec), "consts"
        );
        env->const_cap = next_cap;
    }
    env->consts[env->const_count].name = mb_arena_copy_str(env->arena, name);
    env->consts[env->const_count].owner_type = mb_str_empty();
    env->consts[env->const_count].ty = ty;
    env->consts[env->const_count].expr = expr;
    env->consts[env->const_count].val = mb_cval_unit();
    env->consts[env->const_count].state = MB_CEVAL_UNVISITED;
    index_set(&env->const_idx, mb_str_empty(), env->consts[env->const_count].name, env->const_count);
    env->const_count += 1u;
    return true;
}

bool mb_const_env_register_const_val(MbConstEnv *env, MbStr name, MbConstVal val) {
    MbConstItemRec *rec;
    if (!mb_const_env_register_const(env, name, NULL, NULL)) {
        return false;
    }
    rec = find_const_rec(env, name);
    rec->val = cval_deep_clone(env->arena, &val);
    rec->state = MB_CEVAL_DONE;
    return true;
}

bool mb_const_env_register_method(
    MbConstEnv *env,
    MbStr owner_type,
    MbStr method_name,
    const MbItem *fn_item
) {
    uint32_t head;
    uint32_t i;
    if (env == NULL || env->arena == NULL || method_name.len == 0u || method_name.ptr == NULL ||
        (owner_type.len != 0u && owner_type.ptr == NULL) || fn_item == NULL) {
        return false;
    }
    head = index_find(&env->fn_idx, owner_type, method_name);
    for (i = head; i != UINT32_MAX; i = env->fn_next[i]) {
        if (env->fns[i].fn_item == fn_item) {
            return true;
        }
    }
    if (env->fn_count == env->fn_cap) {
        size_t next_cap = mb_ce_next_cap(env->fn_cap, 32u);
        size_t j;
        env->fns = (MbConstFnRec *)mb_ce_realloc(
            env->fns, next_cap, sizeof(MbConstFnRec), "fns"
        );
        env->fn_next = mb_ce_realloc(env->fn_next, next_cap, sizeof(*env->fn_next), "fn_next");
        for (j = env->fn_cap; j < next_cap; j += 1u) {
            env->fn_next[j] = UINT32_MAX;
        }
        env->fn_cap = next_cap;
    }
    env->fns[env->fn_count].name = mb_arena_copy_str(env->arena, method_name);
    env->fns[env->fn_count].owner_type =
        (owner_type.len > 0u) ? mb_arena_copy_str(env->arena, owner_type) : mb_str_empty();
    env->fns[env->fn_count].fn_item = fn_item;
    env->fn_next[env->fn_count] = head;
    index_set(&env->fn_idx, env->fns[env->fn_count].owner_type,
              env->fns[env->fn_count].name, env->fn_count);
    env->fn_count += 1u;
    return true;
}

bool mb_const_env_register_fn(MbConstEnv *env, MbStr name, const MbItem *fn_item) {
    return mb_const_env_register_method(env, mb_str_empty(), name, fn_item);
}

static void register_type_def(MbConstEnv *env, MbStr name, const MbItem *item) {
    uint32_t index;
    if (env == NULL || name.len == 0u || item == NULL) {
        return;
    }
    index = index_find(&env->type_def_idx, mb_str_empty(), name);
    if (index != UINT32_MAX) {
        env->type_defs[index].item = item;
        return;
    }
    if (env->type_def_count == env->type_def_cap) {
        size_t next_cap = mb_ce_next_cap(env->type_def_cap, 32u);
        env->type_defs = (MbConstTypeDefRec *)mb_ce_realloc(
            env->type_defs, next_cap, sizeof(MbConstTypeDefRec), "type_defs"
        );
        env->type_def_cap = next_cap;
    }
    env->type_defs[env->type_def_count].name = mb_arena_copy_str(env->arena, name);
    env->type_defs[env->type_def_count].item = item;
    index_set(&env->type_def_idx, mb_str_empty(), env->type_defs[env->type_def_count].name,
              env->type_def_count);
    env->type_def_count += 1u;
}

bool mb_const_env_register_layout(MbConstEnv *env, const MbTypeLayout *layout) {
    MbTypeLayout copy;
    uint32_t index;
    size_t i;
    if (env == NULL || env->arena == NULL || layout == NULL || layout->type_name.len == 0u ||
        layout->type_name.ptr == NULL || (layout->field_count != 0u && layout->fields == NULL)) {
        return false;
    }
    copy.type_name = mb_arena_copy_str(env->arena, layout->type_name);
    copy.size = layout->size;
    copy.align = (layout->align > 0u) ? layout->align : 1u;
    copy.field_count = layout->field_count;
    copy.fields = NULL;
    if (layout->field_count > 0u) {
        copy.fields = (MbLayoutField *)mb_arena_alloc_array(
            env->arena, layout->field_count, sizeof(MbLayoutField), 8u
        );
        for (i = 0u; i < layout->field_count; i += 1u) {
            copy.fields[i] = layout->fields[i];
            copy.fields[i].name = mb_arena_copy_str(env->arena, layout->fields[i].name);
        }
    }
    index = index_find(&env->layout_idx, mb_str_empty(), copy.type_name);
    if (index != UINT32_MAX) {
        env->layouts[index] = copy;
        return true;
    }
    if (env->layout_count == env->layout_cap) {
        size_t next_cap = mb_ce_next_cap(env->layout_cap, 32u);
        env->layouts = (MbTypeLayout *)mb_ce_realloc(
            env->layouts, next_cap, sizeof(MbTypeLayout), "layouts"
        );
        env->layout_cap = next_cap;
    }
    env->layouts[env->layout_count] = copy;
    index_set(&env->layout_idx, mb_str_empty(), copy.type_name, env->layout_count);
    env->layout_count += 1u;
    return true;
}

static MbStr join_scoped_name(MbArena *arena, MbStr prefix, MbStr name) {
    return join_name(arena, prefix, "::", name);
}

static void register_assoc_const(MbConstEnv *env, MbStr name, MbStr owner, const MbItem *item) {
    if (mb_const_env_register_const(env, name, item->const_ty, item->const_val)) {
        find_const_rec(env, name)->owner_type = mb_arena_copy_str(env->arena, owner);
    }
}

bool mb_const_env_register_item(MbConstEnv *env, const MbItem *item) {
    size_t i;
    if (env == NULL || env->arena == NULL || item == NULL ||
        (item->method_count != 0u && item->methods == NULL) ||
        (item->assoc_const_count != 0u && item->assoc_consts == NULL) ||
        (item->mod_item_count != 0u && item->mod_items == NULL) ||
        (item->variant_count != 0u && item->variants == NULL)) {
        return false;
    }
    switch (item->kind) {
        case MB_ITEM_CONST:
            return mb_const_env_register_const(env, item->name, item->const_ty, item->const_val);
        case MB_ITEM_FN:
            if (item->is_const_fn) {
                return mb_const_env_register_fn(env, item->name, item);
            }
            return true;
        case MB_ITEM_STRUCT:
        case MB_ITEM_ENUM:
            register_type_def(env, item->name, item);
            return true;
        case MB_ITEM_IMPL: {
            MbStr owner = item->impl_type;
            if (owner.len == 0u && item->impl_target_ty != NULL) {
                owner = item->impl_target_ty->name;
                if (owner.len == 0u && item->impl_target_ty->path_seg_count > 0u) {
                    owner = item->impl_target_ty->path_segs[item->impl_target_ty->path_seg_count - 1u];
                }
            }
            for (i = 0u; i < item->method_count; i += 1u) {
                const MbItem *m = item->methods[i];
                if (m != NULL && m->is_const_fn) {
                    (void)mb_const_env_register_method(env, owner, m->name, m);
                }
            }
            for (i = 0u; owner.len > 0u && i < item->assoc_const_count; i += 1u) {
                const MbItem *ac = item->assoc_consts[i];
                if (ac != NULL && ac->kind == MB_ITEM_CONST) {
                    MbStr name = ac->name;
                    MbStr prefix = extract_scope_prefix(name);
                    /* The resolver prefixes concrete associated const items before registration. */
                    if (ac->impl_target_ty != NULL && prefix.len > 0u) {
                        MbStr qualified_owner = { name.ptr, prefix.len - 2u };
                        register_assoc_const(env, name, qualified_owner, ac);
                        name.ptr += prefix.len;
                        name.len -= prefix.len;
                    }
                    register_assoc_const(env, join_scoped_name(env->arena, owner, name), owner, ac);
                    register_assoc_const(env, join_name(env->arena, owner, "__", name), owner, ac);
                }
            }
            return true;
        }
        case MB_ITEM_MOD:
            for (i = 0u; i < item->mod_item_count; i += 1u) {
                if (!mb_const_env_register_item(env, item->mod_items[i])) {
                    return false;
                }
            }
            return true;
        default:
            return true;
    }
}

bool mb_const_env_register_module(MbConstEnv *env, const MbModule *mod) {
    size_t i;
    if (env == NULL || mod == NULL || (mod->item_count != 0u && mod->items == NULL)) {
        return false;
    }
    for (i = 0u; i < mod->item_count; i += 1u) {
        if (!mb_const_env_register_item(env, mod->items[i])) {
            return false;
        }
    }
    return true;
}

/* =========================================================================
 * Generic parameter scope push / pop
 * ========================================================================= */

MbGenericArg mb_garg_type(const MbType *ty) {
    MbGenericArg a;
    memset(&a, 0, sizeof(a));
    a.kind = MB_GARG_TYPE;
    a.ty = ty;
    return a;
}

MbGenericArg mb_garg_const(MbConstVal cval) {
    MbGenericArg a;
    memset(&a, 0, sizeof(a));
    a.kind = MB_GARG_CONST;
    a.cval = cval;
    return a;
}

bool mb_const_env_push_generic_scope(
    MbConstEnv *env,
    const MbTypeBinding *ty_binds,
    size_t ty_count,
    const MbConstBinding *const_binds,
    size_t const_count
) {
    MbConstGenericFrame fr;
    size_t i;
    if (env == NULL || (ty_count != 0u && ty_binds == NULL) ||
        (const_count != 0u && const_binds == NULL) ||
        ((ty_count != 0u || const_count != 0u) && env->arena == NULL)) {
        return false;
    }
    memset(&fr, 0, sizeof(fr));
    if (ty_count > 0u) {
        fr.ty_binds = (MbTypeBinding *)mb_arena_alloc_array(
            env->arena, ty_count, sizeof(MbTypeBinding), 8u
        );
        for (i = 0u; i < ty_count; i += 1u) {
            fr.ty_binds[i].name = mb_arena_copy_str(env->arena, ty_binds[i].name);
            fr.ty_binds[i].ty = ty_binds[i].ty;
        }
        fr.ty_count = ty_count;
    }
    if (const_count > 0u) {
        fr.const_binds = (MbConstBinding *)mb_arena_alloc_array(
            env->arena, const_count, sizeof(MbConstBinding), 8u
        );
        for (i = 0u; i < const_count; i += 1u) {
            fr.const_binds[i].name = mb_arena_copy_str(env->arena, const_binds[i].name);
            fr.const_binds[i].val = cval_deep_clone(env->arena, &const_binds[i].val);
        }
        fr.const_count = const_count;
    }
    if (env->generic_frame_count == env->generic_frame_cap) {
        size_t next_cap = mb_ce_next_cap(env->generic_frame_cap, 16u);
        env->generic_frames = (MbConstGenericFrame *)mb_ce_realloc(
            env->generic_frames, next_cap, sizeof(MbConstGenericFrame), "generic_frames"
        );
        env->generic_frame_cap = next_cap;
    }
    env->generic_frames[env->generic_frame_count] = fr;
    env->generic_frame_count += 1u;
    return true;
}

void mb_const_env_pop_generic_scope(MbConstEnv *env) {
    if (env != NULL && env->generic_frame_count > 0u) {
        env->generic_frame_count -= 1u;
    }
}

/* =========================================================================
 * Forward declarations for recursive evaluator
 * ========================================================================= */

static bool eval_expr_flow(
    MbConstEnv *env,
    const MbExpr *expr,
    MbPrimKind expected_prim,
    MbConstVal *out,
    MbFlow *flow
);

static bool eval_const_item_internal(MbConstEnv *env, MbStr name, MbConstVal *out);

static bool coerce_val_to_prim(
    MbConstEnv *env,
    const MbConstVal *v,
    MbPrimKind target,
    MbSpan span,
    MbConstVal *out
);

/* =========================================================================
 * Type layout calculation (size_of, align_of, offset_of)
 * ========================================================================= */

static bool align_up_checked(uint64_t val, uint64_t align, uint64_t *out) {
    uint64_t rem;
    uint64_t add;
    if (align <= 1u) {
        *out = val;
        return true;
    }
    rem = val % align;
    if (rem == 0u) {
        *out = val;
        return true;
    }
    add = align - rem;
    if (val > UINT64_MAX - add) {
        return false;
    }
    *out = val + add;
    return true;
}

/* Stored fields use the placeholders emitted by push_c_decl for unit values
 * and zero-length dimensions. Standalone size queries keep logical lengths. */
static bool compute_type_layout(MbConstEnv *env, const MbType *ty, MbTypeLayout *out_layout, bool stored);

static bool compute_struct_layout(
    MbConstEnv *env,
    const MbItem *st,
    MbStr concrete_name,
    MbTypeLayout *out_layout
) {
    if (st->atomic_storage != NULL) {
        if (!compute_type_layout(env, st->atomic_storage, out_layout, true)) { return false; }
        out_layout->type_name = concrete_name;
        return true;
    }
    /* Marker placeholders have no logical size in a containing record. */
    uint64_t offset = st->field_count == 0u && !st->is_phantom_data ? 1u : 0u;
    uint64_t max_align = st->repr_align != 0u ? st->repr_align : 1u;
    uint64_t total_size = 0u;
    MbLayoutField *fields = NULL;
    size_t i;

    if (env->arena == NULL || (st->field_count != 0u && st->fields == NULL)) {
        ce_set_err(env, MB_CERR_UNKNOWN_LAYOUT, st->span, "missing arena or struct fields");
        return false;
    }
    if (st->field_count > 0u) {
        fields = (MbLayoutField *)mb_arena_alloc_array(
            env->arena, st->field_count, sizeof(MbLayoutField), 8u
        );
    }
    for (i = 0u; i < st->field_count; i += 1u) {
        MbTypeLayout fl;
        uint64_t aligned_off = 0u;
        if (!compute_type_layout(env, st->fields[i].ty, &fl, true)) {
            return false;
        }
        if (fl.align == 0u) {
            fl.align = 1u;
        }
        if (fl.align > max_align) {
            max_align = fl.align;
        }
        if (!st->is_union && !align_up_checked(offset, fl.align, &aligned_off)) {
            ce_set_err(env, MB_CERR_OVERFLOW, st->fields[i].span, "struct field offset overflow");
            return false;
        }
        fields[i].name = mb_arena_copy_str(env->arena, st->fields[i].name);
        fields[i].ty = st->fields[i].ty;
        fields[i].offset = aligned_off;
        fields[i].size = fl.size;
        fields[i].align = fl.align;
        if (aligned_off > UINT64_MAX - fl.size) {
            ce_set_err(env, MB_CERR_OVERFLOW, st->fields[i].span, "struct size overflow");
            return false;
        }
        if (aligned_off + fl.size > offset) {
            offset = aligned_off + fl.size;
        }
    }
    if (!align_up_checked(offset, max_align, &total_size)) {
        ce_set_err(env, MB_CERR_OVERFLOW, st->span, "struct padded size overflow");
        return false;
    }
    out_layout->type_name = mb_arena_copy_str(env->arena, concrete_name);
    out_layout->size = total_size;
    out_layout->align = max_align;
    out_layout->fields = fields;
    out_layout->field_count = st->field_count;
    return true;
}

/* Primitive repr prefixes each variant with the tag. Other layouts place
 * the entire payload union after the tag, aligned for its widest variant. */
static bool compute_enum_layout(
    MbConstEnv *env,
    const MbItem *en,
    MbStr concrete_name,
    MbTypeLayout *out_layout,
    const MbVariantDecl *variant,
    size_t index,
    uint64_t *field_offset
) {
    MbType tag_ty = { .kind = MB_TY_PRIM, .prim = mb_enum_tag_prim(en), .span = en->span };
    MbTypeLayout tag;
    const bool prefixed = mb_enum_tag_in_variant(en);
    uint64_t max_payload_size = 0u;
    uint64_t max_payload_align = 1u;
    uint64_t payload_off;
    uint64_t relative = UINT64_MAX;
    size_t i;

    if (!mb_const_layout_of_type(env, &tag_ty, &tag)) { return false; }
    if (prefixed) { max_payload_size = tag.size; }
    for (i = 0u; i < en->variant_count; i += 1u) {
        const MbVariantDecl *vd = &en->variants[i];
        size_t count = vd->kind == MB_VAR_TUPLE ? vd->tuple_count : vd->field_count;
        uint64_t off = prefixed ? tag.size : 0u;
        uint64_t align = prefixed ? tag.align : 1u;
        size_t j;
        if (count != 0u && (vd->kind == MB_VAR_TUPLE ? vd->tuple_tys == NULL : vd->fields == NULL)) {
            ce_set_err(env, MB_CERR_UNKNOWN_LAYOUT, vd->span, "missing enum payload fields");
            return false;
        }
        for (j = 0u; j < count; j += 1u) {
            const MbType *ty = vd->kind == MB_VAR_TUPLE ? vd->tuple_tys[j] : vd->fields[j].ty;
            MbTypeLayout fl;
            if (!compute_type_layout(env, ty, &fl, true)) { return false; }
            if (fl.align > align) { align = fl.align; }
            if (!align_up_checked(off, fl.align, &off) || off > UINT64_MAX - fl.size) {
                ce_set_err(env, MB_CERR_OVERFLOW, vd->span, "enum payload size overflow");
                return false;
            }
            if (vd == variant && j == index) { relative = off; }
            off += fl.size;
        }
        if (!align_up_checked(off, align, &off)) {
            ce_set_err(env, MB_CERR_OVERFLOW, vd->span, "enum payload align overflow");
            return false;
        }
        if (off > max_payload_size) { max_payload_size = off; }
        if (align > max_payload_align) { max_payload_align = align; }
    }

    out_layout->type_name = mb_arena_copy_str(env->arena, concrete_name);
    out_layout->fields = NULL;
    out_layout->field_count = 0u;
    out_layout->align = max_payload_align > tag.align ? max_payload_align : tag.align;
    if (en->repr_align > out_layout->align) { out_layout->align = en->repr_align; }
    if (!align_up_checked(prefixed ? 0u : tag.size, max_payload_align, &payload_off) ||
        payload_off > UINT64_MAX - max_payload_size ||
        !align_up_checked(payload_off + max_payload_size, out_layout->align, &out_layout->size)) {
        ce_set_err(env, MB_CERR_OVERFLOW, en->span, "enum total size overflow");
        return false;
    }
    if (field_offset != NULL) {
        if (relative == UINT64_MAX || relative > max_payload_size) {
            ce_set_err(env, MB_CERR_INDEX_OUT_OF_BOUNDS, en->span, "invalid enum payload field");
            return false;
        }
        *field_offset = payload_off + relative;
    }
    return true;
}

bool mb_const_env_register_struct_layout(MbConstEnv *env, const MbItem *struct_item) {
    MbTypeLayout layout;
    if (env == NULL || struct_item == NULL || struct_item->kind != MB_ITEM_STRUCT) {
        return false;
    }
    register_type_def(env, struct_item->name, struct_item);
    if (!compute_struct_layout(env, struct_item, struct_item->name, &layout)) {
        return false;
    }
    return mb_const_env_register_layout(env, &layout);
}

static bool resolve_array_len_ident(MbConstEnv *env, MbStr ident, MbSpan span, uint64_t *out_len) {
    MbConstVal cv;
    MbConstItemRec *rec;
    if (lookup_const_param(env, ident, &cv)) {
        if (!mb_cval_as_u64(&cv, out_len)) {
            ce_set_err(env, MB_CERR_NEGATIVE_ARRAY_LEN, span, "const generic array length must be non-negative integer");
            return false;
        }
        return true;
    }
    rec = find_scoped_const_rec(env, ident, true);
    if (eval_const_item_internal(env, rec != NULL ? rec->name : ident, &cv)) {
        if (!mb_cval_as_u64(&cv, out_len)) {
            ce_set_err(env, MB_CERR_NEGATIVE_ARRAY_LEN, span, "const array length must be non-negative integer");
            return false;
        }
        return true;
    }
    return false;
}

static bool mb_const_layout_of_type_inner(MbConstEnv *env, const MbType *ty, MbTypeLayout *out_layout, bool stored);

bool mb_const_layout_of_type(MbConstEnv *env, const MbType *ty, MbTypeLayout *out_layout) {
    return compute_type_layout(env, ty, out_layout, false);
}

static bool compute_type_layout(MbConstEnv *env, const MbType *ty, MbTypeLayout *out_layout, bool stored) {
    bool ok;
    if (env == NULL || ty == NULL || out_layout == NULL) {
        return false;
    }
    if (env->layout_depth >= 32u) {
        ce_set_err(env, MB_CERR_CYCLE, ty->span, "cyclic or deeply nested type layout");
        return false;
    }
    env->layout_depth += 1u;
    ok = mb_const_layout_of_type_inner(env, ty, out_layout, stored);
    env->layout_depth -= 1u;
    return ok;
}

static bool mb_const_layout_of_type_inner(MbConstEnv *env, const MbType *ty, MbTypeLayout *out_layout, bool stored) {
    /* A 64-bit member can have four-byte alignment on 32-bit C targets. */
    typedef struct { char pad; uint64_t value; } U64Probe;
    typedef struct { char pad; double value; } F64Probe;
    memset(out_layout, 0, sizeof(*out_layout));
    switch (ty->kind) {
        case MB_TY_PRIM:
            switch (ty->prim) {
                case MB_PRIM_UNIT:
                case MB_PRIM_NEVER:
                case MB_PRIM_NONE:
                    out_layout->size = stored ? 1u : 0u;
                    out_layout->align = 1u;
                    return true;
                case MB_PRIM_BOOL:
                case MB_PRIM_U8:
                case MB_PRIM_I8:
                    out_layout->size = 1u;
                    out_layout->align = 1u;
                    return true;
                case MB_PRIM_U16:
                case MB_PRIM_I16:
                    out_layout->size = 2u;
                    out_layout->align = 2u;
                    return true;
                case MB_PRIM_U32:
                case MB_PRIM_I32:
                case MB_PRIM_F32:
                case MB_PRIM_CHAR:
                    out_layout->size = 4u;
                    out_layout->align = 4u;
                    return true;
                case MB_PRIM_U64:
                case MB_PRIM_I64:
                    out_layout->size = 8u;
                    out_layout->align = offsetof(U64Probe, value);
                    return true;
                case MB_PRIM_F64:
                    out_layout->size = 8u;
                    out_layout->align = offsetof(F64Probe, value);
                    return true;
                case MB_PRIM_U128:
                case MB_PRIM_I128:
                    /* mblaze_core.h stores two 64-bit limbs, never a native i128. */
                    out_layout->size = 16u;
                    out_layout->align = offsetof(U64Probe, value);
                    return true;
                case MB_PRIM_USIZE:
                case MB_PRIM_ISIZE:
                    out_layout->size = env->ptr_size;
                    out_layout->align = env->ptr_align;
                    return true;
                case MB_PRIM_STR:
                    ce_set_err(env, MB_CERR_UNKNOWN_LAYOUT, ty->span, "unsized str has no static layout");
                    return false;
            }
            return false;
        case MB_TY_INFER:
            ce_set_err(env, MB_CERR_UNKNOWN_LAYOUT, ty->span, "cannot compute the layout of an uninferred type");
            return false;
        case MB_TY_TYPE_PARAM: {
            const MbType *bound = lookup_type_param(env, ty->name);
            if (bound == NULL) {
                ce_set_err_named(env, MB_CERR_UNKNOWN_LAYOUT, ty->span, "unbound type parameter: ", ty->name);
                return false;
            }
            return compute_type_layout(env, bound, out_layout, stored);
        }
        case MB_TY_REF:
        case MB_TY_RAW_PTR:
            if (ty->inner != NULL &&
                ((ty->inner->kind == MB_TY_PRIM && ty->inner->prim == MB_PRIM_STR) ||
                 (ty->inner->kind == MB_TY_SLICE && ty->inner->is_unsized_slice) ||
                 ty->inner->is_dst_struct ||
                 ty->inner->kind == MB_TY_DYN_TRAIT)) {
                out_layout->size = env->ptr_size * 2u;
                out_layout->align = env->ptr_align;
                return true;
            }
            out_layout->size = env->ptr_size;
            out_layout->align = env->ptr_align;
            return true;
        case MB_TY_FN_PTR:
            out_layout->size = env->ptr_size;
            out_layout->align = env->ptr_align;
            return true;
        case MB_TY_SLICE:
            out_layout->size = env->ptr_size * 2u;
            out_layout->align = env->ptr_align;
            return true;
        case MB_TY_ARRAY: {
            MbTypeLayout elem_layout;
            uint64_t len = ty->array_len;
            if (ty->array_len_const.len > 0u) {
                if (!resolve_array_len_ident(env, ty->array_len_const, ty->span, &len)) {
                    return false;
                }
            }
            if (stored && len == 0u) { len = 1u; }
            if (!compute_type_layout(env, ty->inner, &elem_layout, stored)) {
                return false;
            }
            if (elem_layout.size != 0u && len > UINT64_MAX / elem_layout.size) {
                ce_set_err(env, MB_CERR_OVERFLOW, ty->span, "array size_of overflow");
                return false;
            }
            out_layout->size = elem_layout.size * len;
            out_layout->align = (elem_layout.align > 0u) ? elem_layout.align : 1u;
            return true;
        }
        case MB_TY_TUPLE: {
            uint64_t offset = stored && ty->type_arg_count == 0u ? 1u : 0u;
            if (ty->type_arg_count != 0u && (ty->type_args == NULL || env->arena == NULL)) {
                ce_set_err(env, MB_CERR_UNKNOWN_LAYOUT, ty->span, "missing arena or tuple elements");
                return false;
            }
            uint64_t max_align = 1u;
            uint64_t total_size = 0u;
            MbLayoutField *fields = NULL;
            size_t i;
            if (ty->type_arg_count > 0u) {
                fields = (MbLayoutField *)mb_arena_alloc_array(
                    env->arena, ty->type_arg_count, sizeof(MbLayoutField), 8u
                );
            }
            for (i = 0u; i < ty->type_arg_count; i += 1u) {
                MbTypeLayout fl;
                MbStrBuf nsb;
                uint64_t aligned_off = 0u;
                if (!compute_type_layout(env, ty->type_args[i], &fl, true)) {
                    return false;
                }
                if (fl.align > max_align) {
                    max_align = fl.align;
                }
                if (!align_up_checked(offset, fl.align, &aligned_off) ||
                    aligned_off > UINT64_MAX - fl.size) {
                    ce_set_err(env, MB_CERR_OVERFLOW, ty->span, "tuple layout size overflow");
                    return false;
                }
                mb_strbuf_init(&nsb);
                mb_strbuf_push_u64(&nsb, (uint64_t)i);
                fields[i].name = mb_arena_copy_str(env->arena, mb_strbuf_as_str(&nsb));
                fields[i].ty = ty->type_args[i];
                mb_strbuf_free(&nsb);
                fields[i].offset = aligned_off;
                fields[i].size = fl.size;
                fields[i].align = fl.align;
                offset = aligned_off + fl.size;
            }
            if (!align_up_checked(offset, max_align, &total_size)) {
                ce_set_err(env, MB_CERR_OVERFLOW, ty->span, "tuple padded size overflow");
                return false;
            }
            out_layout->type_name = ty->name;
            out_layout->size = total_size;
            out_layout->align = max_align;
            out_layout->fields = fields;
            out_layout->field_count = ty->type_arg_count;
            return true;
        }
        case MB_TY_NAMED: {
            const MbType *bound;
            const MbTypeLayout *reg;
            const MbItem *def;
            if (ty->type_arg_count == 0u) {
                bound = lookup_type_param(env, ty->name);
                if (bound != NULL) {
                    return compute_type_layout(env, bound, out_layout, stored);
                }
            }
            if (ty->type_arg_count > 0u) {
                MbStrBuf sb;
                MbStr mangled;
                mb_strbuf_init(&sb);
                mb_const_mangle_type_into(env, &sb, ty);
                mangled = mb_arena_copy_str(env->arena, mb_strbuf_as_str(&sb));
                mb_strbuf_free(&sb);
                reg = find_layout(env, mangled);
                if (reg != NULL) {
                    *out_layout = *reg;
                    return true;
                }
            }
            reg = find_layout(env, ty->name);
            if (reg != NULL) {
                *out_layout = *reg;
                return true;
            }
            def = find_scoped_type_def(env, ty->name);
            if (def != NULL) {
                if (def->kind == MB_ITEM_STRUCT) {
                    if (!compute_struct_layout(env, def, ty->name, out_layout)) {
                        return false;
                    }
                    return true;
                }
                if (def->kind == MB_ITEM_ENUM) {
                    return compute_enum_layout(env, def, ty->name, out_layout, NULL, 0u, NULL);
                }
            }
            ce_set_err_named(env, MB_CERR_UNKNOWN_LAYOUT, ty->span, "unknown layout for type: ", ty->name);
            return false;
        }
        default:
            ce_set_err(env, MB_CERR_UNKNOWN_LAYOUT, ty->span, "cannot compute static layout for type kind");
            return false;
    }
}

bool mb_const_size_of(MbConstEnv *env, const MbType *ty, uint64_t *out_size) {
    MbTypeLayout layout;
    if (!mb_const_layout_of_type(env, ty, &layout)) {
        return false;
    }
    if (out_size != NULL) {
        *out_size = layout.size;
    }
    return true;
}

bool mb_const_align_of(MbConstEnv *env, const MbType *ty, uint64_t *out_align) {
    MbTypeLayout layout;
    if (!mb_const_layout_of_type(env, ty, &layout)) {
        return false;
    }
    if (out_align != NULL) {
        *out_align = layout.align;
    }
    return true;
}

const MbType *mb_enum_offset_field(
    const MbItem *en,
    MbStr variant_name,
    MbStr field_name,
    const MbVariantDecl **variant,
    size_t *index
) {
    size_t i;
    if (field_name.len == 0u) { return NULL; }
    for (i = 0u; i < en->variant_count; i += 1u) {
        const MbVariantDecl *vd = &en->variants[i];
        size_t j;
        if (!mb_str_eq(vd->name, variant_name)) { continue; }
        if (vd->kind == MB_VAR_TUPLE) {
            size_t n = 0u;
            for (j = 0u; j < field_name.len; j += 1u) {
                char c = field_name.ptr[j];
                size_t digit;
                if (c < '0' || c > '9') { return NULL; }
                digit = (size_t)(c - '0');
                if (n > (SIZE_MAX - digit) / 10u) { return NULL; }
                n = n * 10u + digit;
            }
            if (n >= vd->tuple_count) { return NULL; }
            *variant = vd;
            *index = n;
            return vd->tuple_tys[n];
        }
        for (j = 0u; j < vd->field_count; j += 1u) {
            if (mb_str_eq(vd->fields[j].name, field_name)) {
                *variant = vd;
                *index = j;
                return vd->fields[j].ty;
            }
        }
        return NULL;
    }
    return NULL;
}

MbStr mb_offset_path_part(MbStr *path) {
    MbStr part = { path->ptr, 0u };
    while (part.len < path->len && path->ptr[part.len] != '.') { part.len += 1u; }
    if (part.len == path->len) {
        path->ptr = NULL;
        path->len = 0u;
    } else {
        path->ptr += part.len + 1u;
        path->len -= part.len + 1u;
    }
    return part;
}

bool mb_offset_field_matches(const MbItem *item, MbStr name, MbStr part) {
    /* The parser names tuple struct fields _0, _1, ... */
    if (item != NULL && item->is_tuple_struct && name.len != 0u && name.ptr[0] == '_' &&
        part.len != 0u && part.ptr[0] >= '0' && part.ptr[0] <= '9') {
        name.ptr += 1u;
        name.len -= 1u;
    }
    return mb_str_eq(name, part);
}

bool mb_const_offset_of(
    MbConstEnv *env,
    const MbType *ty,
    MbStr field_name,
    uint64_t *out_offset
) {
    uint64_t offset = 0u;
    MbStr path = field_name;
    if (env == NULL || ty == NULL) { return false; }
    for (;;) {
        MbTypeLayout layout;
        MbStr part = mb_offset_path_part(&path);
        const MbItem *def = ty->kind == MB_TY_NAMED ? find_scoped_type_def(env, ty->name) : NULL;
        const MbType *next = NULL;
        uint64_t step = 0u;
        bool found = false;
        if (def != NULL && def->kind == MB_ITEM_ENUM) {
            if (path.ptr != NULL) {
                const MbVariantDecl *variant = NULL;
                size_t index = 0u;
                MbStr name = part;
                part = mb_offset_path_part(&path);
                next = mb_enum_offset_field(def, name, part, &variant, &index);
                found = next != NULL;
                if (found &&
                    !compute_enum_layout(env, def, ty->name, &layout, variant, index, &step)) {
                    return false;
                }
            }
        } else {
            size_t i;
            if (!mb_const_layout_of_type(env, ty, &layout)) { return false; }
            for (i = 0u; i < layout.field_count; i += 1u) {
                if (mb_offset_field_matches(def, layout.fields[i].name, part)) {
                    next = layout.fields[i].ty;
                    step = layout.fields[i].offset;
                    found = true;
                    break;
                }
            }
        }
        if (!found || part.len == 0u || (path.ptr != NULL && next == NULL)) {
            ce_set_err_named(env, MB_CERR_UNKNOWN_FIELD, ty->span, "unknown field in offset_of: ", field_name);
            return false;
        }
        if (offset > UINT64_MAX - step) {
            ce_set_err(env, MB_CERR_OVERFLOW, ty->span, "nested field offset overflow");
            return false;
        }
        offset += step;
        if (path.ptr == NULL) { break; }
        ty = next;
    }
    if (out_offset != NULL) { *out_offset = offset; }
    return true;
}

/* =========================================================================
 * Integer coercion, casts & checked/wrapping arithmetic
 * ========================================================================= */

static bool coerce_val_to_prim(
    MbConstEnv *env,
    const MbConstVal *v,
    MbPrimKind target,
    MbSpan span,
    MbConstVal *out
) {
    if (target == MB_PRIM_NONE) {
        *out = *v;
        return true;
    }
    if (target == MB_PRIM_BOOL) {
        if (v->kind != MB_CVAL_BOOL) {
            ce_set_err(env, MB_CERR_TYPE_MISMATCH, span, "expected bool");
            return false;
        }
        *out = *v;
        return true;
    }
    if (target == MB_PRIM_CHAR) {
        if (v->kind != MB_CVAL_CHAR) {
            ce_set_err(env, MB_CERR_TYPE_MISMATCH, span, "expected char");
            return false;
        }
        *out = *v;
        return true;
    }
    if (target == MB_PRIM_U128) {
        if (v->kind == MB_CVAL_U128) {
            *out = *v;
            return true;
        }
        if (v->kind == MB_CVAL_U64) {
            *out = mb_cval_u128(mb_u128_from_u64(v->v.u64));
            return true;
        }
        if (v->kind == MB_CVAL_I64 && v->v.i64 >= 0) {
            *out = mb_cval_u128(mb_u128_from_u64((uint64_t)v->v.i64));
            return true;
        }
        ce_set_err(env, MB_CERR_OVERFLOW, span, "value out of range for u128");
        return false;
    }
    if (target == MB_PRIM_I128) {
        if (v->kind == MB_CVAL_I128) {
            *out = *v;
            return true;
        }
        if (v->kind == MB_CVAL_I64) {
            *out = mb_cval_i128(mb_i128_from_i64(v->v.i64));
            return true;
        }
        if (v->kind == MB_CVAL_U64) {
            *out = mb_cval_i128(mb_i128_make(0u, v->v.u64));
            return true;
        }
        if (v->kind == MB_CVAL_U128 && v->v.u128.hi <= (uint64_t)INT64_MAX) {
            *out = mb_cval_i128(mb_i128_make(v->v.u128.hi, v->v.u128.lo));
            return true;
        }
        ce_set_err(env, MB_CERR_OVERFLOW, span, "value out of range for i128");
        return false;
    }
    if (prim_is_unsigned_int(target)) {
        unsigned bits = prim_bit_width(target, env->ptr_size);
        uint64_t u = 0u;
        if (!mb_cval_as_u64(v, &u) || !u64_fits_bits(u, bits)) {
            ce_set_err(env, MB_CERR_OVERFLOW, span, "integer value out of range for unsigned target type");
            return false;
        }
        *out = mb_cval_u64(u, target);
        return true;
    }
    if (prim_is_signed_int(target)) {
        unsigned bits = prim_bit_width(target, env->ptr_size);
        int64_t sv = 0;
        if (!mb_cval_as_i64(v, &sv) || !i64_fits_bits(sv, bits)) {
            ce_set_err(env, MB_CERR_OVERFLOW, span, "integer value out of range for signed target type");
            return false;
        }
        *out = mb_cval_i64(sv, target);
        return true;
    }
    *out = *v;
    return true;
}

static bool eval_integer_literal(
    MbConstEnv *env, const MbExpr *lit, bool negative, MbPrimKind expected, MbConstVal *out
) {
    MbPrimKind pk = lit->int_suffix;
    MbU128 mag = mb_u128_make(lit->int_val_hi, lit->int_val);
    MbConstVal raw;
    if (pk == MB_PRIM_NONE && lit->resolved_ty != NULL && lit->resolved_ty->kind == MB_TY_PRIM) {
        pk = lit->resolved_ty->prim;
    }
    if (pk == MB_PRIM_NONE) {
        pk = expected;
    }
    if (negative) {
        /* Apply the sign before coercion so the signed minimum is representable. */
        MbU128 bits;
        if (prim_is_unsigned_int(pk)) {
            ce_set_err(env, MB_CERR_TYPE_MISMATCH, lit->span, "cannot negate unsigned integer literal");
            return false;
        }
        if (mb_u128_cmp(mag, mb_u128_make(UINT64_C(1) << 63, 0u)) > 0) {
            ce_set_err(env, MB_CERR_OVERFLOW, lit->span, "negated integer literal overflow");
            return false;
        }
        bits = u128_neg_wrap(mag);
        raw = mag.hi == 0u && mag.lo <= (UINT64_C(1) << 63)
            ? mb_cval_i64(mb_i64_from_bits(bits.lo), MB_PRIM_NONE)
            : mb_cval_i128(mb_i128_make(bits.hi, bits.lo));
    } else {
        raw = mag.hi == 0u ? mb_cval_u64(mag.lo, MB_PRIM_NONE) : mb_cval_u128(mag);
    }
    if (prim_is_signed_int(pk) || prim_is_unsigned_int(pk)) {
        return coerce_val_to_prim(env, &raw, pk, lit->span, out);
    }
    *out = raw;
    return true;
}

static bool eval_enum_discriminant(MbConstEnv *env, const MbConstVal *src, MbSpan span,
                                   MbConstVal *out) {
    const MbItem *en = find_scoped_type_def(env, src->v.en.enum_name);
    int32_t index = src->v.en.variant_idx;
    if (en == NULL || en->kind != MB_ITEM_ENUM || index < 0 || (size_t)index >= en->variant_count) {
        ce_set_err(env, MB_CERR_INVALID_CAST, span, "missing enum declaration for discriminant");
        return false;
    }
    uint64_t bits = en->variants[index].discriminant_value;
    MbPrimKind prim = mb_enum_discriminant_prim(en);
    *out = mb_enum_unsigned_repr(en) ? mb_cval_u64(bits, prim)
                                    : mb_cval_i64(mb_i64_from_bits(bits), prim);
    return true;
}

static bool eval_cast_prim(
    MbConstEnv *env,
    const MbConstVal *src,
    MbPrimKind dst,
    MbSpan span,
    MbConstVal *out
) {
    /* Rust `as` cast semantics: truncating / zero-extending / sign-extending */
    if (src->kind == MB_CVAL_ENUM) {
        MbConstVal number;
        if (!eval_enum_discriminant(env, src, span, &number)) { return false; }
        return eval_cast_prim(env, &number, dst, span, out);
    }
    if (dst == MB_PRIM_CHAR) {
        if (src->kind == MB_CVAL_CHAR) {
            *out = *src;
            return true;
        }
        if (src->kind == MB_CVAL_U64 && src->v.u64 <= 0xFFu) {
            *out = mb_cval_char((uint32_t)src->v.u64);
            return true;
        }
        ce_set_err(env, MB_CERR_INVALID_CAST, span, "only u8 can be cast to char");
        return false;
    }
    if (dst == MB_PRIM_BOOL) {
        if (src->kind == MB_CVAL_BOOL) {
            *out = *src;
            return true;
        }
        ce_set_err(env, MB_CERR_INVALID_CAST, span, "cannot cast non-bool to bool");
        return false;
    }
    if (dst == MB_PRIM_U128 || dst == MB_PRIM_I128) {
        MbU128 bits = mb_u128_from_u64(0u);
        switch (src->kind) {
            case MB_CVAL_BOOL:
                bits = mb_u128_from_u64(src->v.b ? 1u : 0u);
                break;
            case MB_CVAL_CHAR:
                bits = mb_u128_from_u64((uint64_t)src->v.ch);
                break;
            case MB_CVAL_U64:
                bits = mb_u128_from_u64(src->v.u64);
                break;
            case MB_CVAL_I64: {
                MbI128 ext = mb_i128_from_i64(src->v.i64);
                bits = mb_u128_make(ext.hi, ext.lo);
                break;
            }
            case MB_CVAL_U128:
                bits = src->v.u128;
                break;
            case MB_CVAL_I128:
                bits = mb_u128_make(src->v.i128.hi, src->v.i128.lo);
                break;
            default:
                ce_set_err(env, MB_CERR_INVALID_CAST, span, "invalid cast to 128-bit integer");
                return false;
        }
        if (dst == MB_PRIM_U128) {
            *out = mb_cval_u128(bits);
        } else {
            *out = mb_cval_i128(mb_i128_make(bits.hi, bits.lo));
        }
        return true;
    }
    if (prim_is_unsigned_int(dst) || prim_is_signed_int(dst)) {
        uint64_t raw = 0u;
        unsigned bits = prim_bit_width(dst, env->ptr_size);
        switch (src->kind) {
            case MB_CVAL_BOOL: raw = src->v.b ? 1u : 0u; break;
            case MB_CVAL_CHAR: raw = (uint64_t)src->v.ch; break;
            case MB_CVAL_U64:  raw = src->v.u64; break;
            case MB_CVAL_I64:  raw = (uint64_t)src->v.i64; break;
            case MB_CVAL_U128: raw = src->v.u128.lo; break;
            case MB_CVAL_I128: raw = src->v.i128.lo; break;
            default:
                ce_set_err(env, MB_CERR_INVALID_CAST, span, "cannot cast value to integer");
                return false;
        }
        if (prim_is_unsigned_int(dst)) {
            *out = mb_cval_u64(raw & u64_mask_bits(bits), dst);
        } else {
            *out = mb_cval_i64(i64_sign_extend_bits(raw, bits), dst);
        }
        return true;
    }
    ce_set_err(env, MB_CERR_INVALID_CAST, span, "unsupported const cast target type");
    return false;
}

static bool unify_int_operands(
    MbConstEnv *env,
    MbConstVal *a,
    MbConstVal *b,
    MbSpan span
) {
    if (!cval_is_int(a) || !cval_is_int(b)) {
        ce_set_err(env, MB_CERR_TYPE_MISMATCH, span, "expected integer operands");
        return false;
    }
    if (a->kind == b->kind && a->int_prim == b->int_prim) {
        return true;
    }
    if (a->int_prim == MB_PRIM_NONE && b->int_prim != MB_PRIM_NONE) {
        return coerce_val_to_prim(env, a, b->int_prim, span, a);
    }
    if (b->int_prim == MB_PRIM_NONE && a->int_prim != MB_PRIM_NONE) {
        return coerce_val_to_prim(env, b, a->int_prim, span, b);
    }
    if (a->int_prim == MB_PRIM_NONE && b->int_prim == MB_PRIM_NONE) {
        /* One is unsuffixed I64 and one is unsuffixed U64 -> promote to I64 if representable */
        if (a->kind == MB_CVAL_I64 && b->kind == MB_CVAL_U64) {
            int64_t ib = 0;
            if (!mb_cval_as_i64(b, &ib)) {
                ce_set_err(env, MB_CERR_OVERFLOW, span, "integer operand out of i64 range");
                return false;
            }
            *b = mb_cval_i64(ib, MB_PRIM_NONE);
            return true;
        }
        if (a->kind == MB_CVAL_U64 && b->kind == MB_CVAL_I64) {
            int64_t ia = 0;
            if (!mb_cval_as_i64(a, &ia)) {
                ce_set_err(env, MB_CERR_OVERFLOW, span, "integer operand out of i64 range");
                return false;
            }
            *a = mb_cval_i64(ia, MB_PRIM_NONE);
            return true;
        }
    }
    ce_set_err(env, MB_CERR_TYPE_MISMATCH, span, "mismatched integer types in binary operation");
    return false;
}

static bool int_storage_matches_prim(const MbConstVal *v) {
    return (v->kind == MB_CVAL_I128) == (v->int_prim == MB_PRIM_I128) &&
           (v->kind == MB_CVAL_U128) == (v->int_prim == MB_PRIM_U128);
}

static bool eval_int_binop(
    MbConstEnv *env,
    MbBinOp op,
    MbConstVal lhs,
    MbConstVal rhs,
    bool wrapping,
    MbSpan span,
    MbConstVal *out
) {
    /* Public values may have been assembled without the constructors. */
    if (!int_storage_matches_prim(&lhs) || !int_storage_matches_prim(&rhs)) {
        ce_set_err(env, MB_CERR_TYPE_MISMATCH, span, "integer storage does not match primitive width");
        return false;
    }
    /* Shift ops take any integer type as RHS */
    if (op == MB_BIN_SHL || op == MB_BIN_SHR) {
        unsigned bits;
        uint64_t shift_u = 0u;
        unsigned k;
        if (!cval_is_int(&lhs) || !cval_is_int(&rhs)) {
            ce_set_err(env, MB_CERR_TYPE_MISMATCH, span, "shift requires integer operands");
            return false;
        }
        bits = prim_bit_width(lhs.int_prim, env->ptr_size);
        if (!mb_cval_as_u64(&rhs, &shift_u)) {
            if (!wrapping) {
                ce_set_err(env, MB_CERR_SHIFT_OVERFLOW, span, "negative or huge shift count");
                return false;
            }
            /* Only the low seven bits can affect a wrapping shift. */
            shift_u = rhs.kind == MB_CVAL_U128 ? rhs.v.u128.lo :
                      rhs.kind == MB_CVAL_I128 ? rhs.v.i128.lo : (uint64_t)rhs.v.i64;
        }
        if (!wrapping && shift_u >= (uint64_t)bits) {
            ce_set_err(env, MB_CERR_SHIFT_OVERFLOW, span, "shift count >= integer bit width");
            return false;
        }
        k = (unsigned)(shift_u & (uint64_t)(bits - 1u));
        if (lhs.kind == MB_CVAL_U64) {
            uint64_t mask = u64_mask_bits(bits);
            uint64_t res = (op == MB_BIN_SHL) ? ((lhs.v.u64 << k) & mask) : ((lhs.v.u64 & mask) >> k);
            *out = mb_cval_u64(res, lhs.int_prim);
            return true;
        }
        if (lhs.kind == MB_CVAL_I64) {
            uint64_t mask = u64_mask_bits(bits);
            uint64_t raw = ((uint64_t)lhs.v.i64) & mask;
            uint64_t res_raw;
            if (op == MB_BIN_SHL) {
                res_raw = (raw << k) & mask;
            } else {
                uint64_t sign_bit = (uint64_t)1u << (bits - 1u);
                res_raw = raw >> k;
                if (k > 0u && (raw & sign_bit) != 0u) {
                    res_raw |= (~(uint64_t)0u << (bits - k)) & mask;
                }
            }
            *out = mb_cval_i64(i64_sign_extend_bits(res_raw, bits), lhs.int_prim);
            return true;
        }
        if (lhs.kind == MB_CVAL_U128) {
            MbU128 r = (op == MB_BIN_SHL) ? u128_shl_bits(lhs.v.u128, k) : u128_shr_bits(lhs.v.u128, k);
            *out = mb_cval_u128(r);
            return true;
        }
        if (lhs.kind == MB_CVAL_I128) {
            if (op == MB_BIN_SHL) {
                MbU128 s = u128_shl_bits(mb_u128_make(lhs.v.i128.hi, lhs.v.i128.lo), k);
                *out = mb_cval_i128(mb_i128_make(s.hi, s.lo));
            } else {
                *out = mb_cval_i128(i128_sar_bits(lhs.v.i128, k));
            }
            return true;
        }
        return false;
    }

    if (!unify_int_operands(env, &lhs, &rhs, span)) {
        return false;
    }

    /* Comparisons */
    if (op == MB_BIN_EQ || op == MB_BIN_NE || op == MB_BIN_LT ||
        op == MB_BIN_LE || op == MB_BIN_GT || op == MB_BIN_GE) {
        int cmp = 0;
        if (lhs.kind == MB_CVAL_U64) {
            cmp = (lhs.v.u64 < rhs.v.u64) ? -1 : ((lhs.v.u64 > rhs.v.u64) ? 1 : 0);
        } else if (lhs.kind == MB_CVAL_I64) {
            cmp = (lhs.v.i64 < rhs.v.i64) ? -1 : ((lhs.v.i64 > rhs.v.i64) ? 1 : 0);
        } else if (lhs.kind == MB_CVAL_U128) {
            cmp = mb_u128_cmp(lhs.v.u128, rhs.v.u128);
        } else if (lhs.kind == MB_CVAL_I128) {
            cmp = mb_i128_cmp(lhs.v.i128, rhs.v.i128);
        }
        switch (op) {
            case MB_BIN_EQ: *out = mb_cval_bool(cmp == 0); return true;
            case MB_BIN_NE: *out = mb_cval_bool(cmp != 0); return true;
            case MB_BIN_LT: *out = mb_cval_bool(cmp < 0); return true;
            case MB_BIN_LE: *out = mb_cval_bool(cmp <= 0); return true;
            case MB_BIN_GT: *out = mb_cval_bool(cmp > 0); return true;
            case MB_BIN_GE: *out = mb_cval_bool(cmp >= 0); return true;
            default: break;
        }
    }

    /* Unsigned 64-bit (and narrower u8/u16/u32/usize) */
    if (lhs.kind == MB_CVAL_U64) {
        unsigned bits = prim_bit_width(lhs.int_prim, env->ptr_size);
        uint64_t mask = u64_mask_bits(bits);
        uint64_t a = lhs.v.u64 & mask;
        uint64_t b = rhs.v.u64 & mask;
        switch (op) {
            case MB_BIN_ADD: {
                uint64_t sum = (a + b) & mask;
                if (!wrapping && (a > mask - b)) {
                    ce_set_err(env, MB_CERR_OVERFLOW, span, "unsigned addition overflow");
                    return false;
                }
                *out = mb_cval_u64(sum, lhs.int_prim);
                return true;
            }
            case MB_BIN_SUB: {
                uint64_t diff = (a - b) & mask;
                if (!wrapping && a < b) {
                    ce_set_err(env, MB_CERR_OVERFLOW, span, "unsigned subtraction underflow");
                    return false;
                }
                *out = mb_cval_u64(diff, lhs.int_prim);
                return true;
            }
            case MB_BIN_MUL: {
                MbU128 p = u64_mul_to_u128(a, b);
                if (!wrapping && (p.hi != 0u || p.lo > mask)) {
                    ce_set_err(env, MB_CERR_OVERFLOW, span, "unsigned multiplication overflow");
                    return false;
                }
                *out = mb_cval_u64(p.lo & mask, lhs.int_prim);
                return true;
            }
            case MB_BIN_DIV:
                if (b == 0u) {
                    ce_set_err(env, MB_CERR_DIV_BY_ZERO, span, "division by zero in const expression");
                    return false;
                }
                *out = mb_cval_u64(a / b, lhs.int_prim);
                return true;
            case MB_BIN_REM:
                if (b == 0u) {
                    ce_set_err(env, MB_CERR_DIV_BY_ZERO, span, "remainder by zero in const expression");
                    return false;
                }
                *out = mb_cval_u64(a % b, lhs.int_prim);
                return true;
            case MB_BIN_BIT_AND:
                *out = mb_cval_u64((a & b) & mask, lhs.int_prim);
                return true;
            case MB_BIN_BIT_OR:
                *out = mb_cval_u64((a | b) & mask, lhs.int_prim);
                return true;
            case MB_BIN_BIT_XOR:
                *out = mb_cval_u64((a ^ b) & mask, lhs.int_prim);
                return true;
            default:
                ce_set_err(env, MB_CERR_TYPE_MISMATCH, span, "unsupported binary op on unsigned integer");
                return false;
        }
    }

    /* Signed 64-bit (and narrower i8/i16/i32/isize) */
    if (lhs.kind == MB_CVAL_I64) {
        unsigned bits = prim_bit_width(lhs.int_prim, env->ptr_size);
        uint64_t mask = u64_mask_bits(bits);
        int64_t a = lhs.v.i64;
        int64_t b = rhs.v.i64;
        uint64_t ua = (uint64_t)a;
        uint64_t ub = (uint64_t)b;
        switch (op) {
            case MB_BIN_ADD: {
                uint64_t ur = (ua + ub) & mask;
                int64_t sr = i64_sign_extend_bits(ur, bits);
                if (!wrapping) {
                    bool ovf = ((a > 0 && b > 0 && sr < 0) || (a < 0 && b < 0 && sr >= 0));
                    if (ovf) {
                        ce_set_err(env, MB_CERR_OVERFLOW, span, "signed addition overflow");
                        return false;
                    }
                }
                *out = mb_cval_i64(sr, lhs.int_prim);
                return true;
            }
            case MB_BIN_SUB: {
                uint64_t ur = (ua - ub) & mask;
                int64_t sr = i64_sign_extend_bits(ur, bits);
                if (!wrapping) {
                    bool ovf = ((a >= 0 && b < 0 && sr < 0) || (a < 0 && b > 0 && sr >= 0));
                    if (ovf) {
                        ce_set_err(env, MB_CERR_OVERFLOW, span, "signed subtraction overflow");
                        return false;
                    }
                }
                *out = mb_cval_i64(sr, lhs.int_prim);
                return true;
            }
            case MB_BIN_MUL: {
                MbI128 ia = mb_i128_from_i64(a);
                MbI128 ib = mb_i128_from_i64(b);
                MbI128 prod;
                if (!mb_i128_checked_mul(ia, ib, &prod)) {
                    ce_set_err(env, MB_CERR_OVERFLOW, span, "signed multiplication overflow");
                    return false;
                }
                {
                    int64_t wrapped = i64_sign_extend_bits(prod.lo, bits);
                    if (!wrapping) {
                        MbI128 expected = mb_i128_from_i64(wrapped);
                        if (expected.hi != prod.hi || expected.lo != prod.lo ||
                            !i64_fits_bits(wrapped, bits)) {
                            ce_set_err(env, MB_CERR_OVERFLOW, span, "signed multiplication overflow");
                            return false;
                        }
                    }
                    *out = mb_cval_i64(wrapped, lhs.int_prim);
                    return true;
                }
            }
            case MB_BIN_DIV:
                if (b == 0) {
                    ce_set_err(env, MB_CERR_DIV_BY_ZERO, span, "division by zero in const expression");
                    return false;
                }
                if (b == -1 && (a == INT64_MIN || a == i64_min_for_bits(bits))) {
                    if (!wrapping) {
                        ce_set_err(env, MB_CERR_OVERFLOW, span, "signed division overflow (MIN / -1)");
                        return false;
                    }
                    *out = mb_cval_i64(a, lhs.int_prim);
                    return true;
                }
                *out = mb_cval_i64(a / b, lhs.int_prim);
                return true;
            case MB_BIN_REM:
                if (b == 0) {
                    ce_set_err(env, MB_CERR_DIV_BY_ZERO, span, "remainder by zero in const expression");
                    return false;
                }
                if (b == -1 && (a == INT64_MIN || a == i64_min_for_bits(bits))) {
                    if (!wrapping) {
                        ce_set_err(env, MB_CERR_OVERFLOW, span, "signed remainder overflow (MIN % -1)");
                        return false;
                    }
                    *out = mb_cval_i64(0, lhs.int_prim);
                    return true;
                }
                *out = mb_cval_i64(a % b, lhs.int_prim);
                return true;
            case MB_BIN_BIT_AND:
                *out = mb_cval_i64(i64_sign_extend_bits((ua & ub) & mask, bits), lhs.int_prim);
                return true;
            case MB_BIN_BIT_OR:
                *out = mb_cval_i64(i64_sign_extend_bits((ua | ub) & mask, bits), lhs.int_prim);
                return true;
            case MB_BIN_BIT_XOR:
                *out = mb_cval_i64(i64_sign_extend_bits((ua ^ ub) & mask, bits), lhs.int_prim);
                return true;
            default:
                ce_set_err(env, MB_CERR_TYPE_MISMATCH, span, "unsupported binary op on signed integer");
                return false;
        }
    }

    /* Unsigned 128-bit */
    if (lhs.kind == MB_CVAL_U128) {
        MbU128 a = lhs.v.u128;
        MbU128 b = rhs.v.u128;
        MbU128 r;
        switch (op) {
            case MB_BIN_ADD:
                if (wrapping) {
                    *out = mb_cval_u128(u128_add_wrap(a, b, NULL));
                    return true;
                }
                if (!mb_u128_checked_add(a, b, &r)) {
                    ce_set_err(env, MB_CERR_OVERFLOW, span, "u128 addition overflow");
                    return false;
                }
                *out = mb_cval_u128(r);
                return true;
            case MB_BIN_SUB:
                if (wrapping) {
                    *out = mb_cval_u128(u128_sub_wrap(a, b, NULL));
                    return true;
                }
                if (!mb_u128_checked_sub(a, b, &r)) {
                    ce_set_err(env, MB_CERR_OVERFLOW, span, "u128 subtraction underflow");
                    return false;
                }
                *out = mb_cval_u128(r);
                return true;
            case MB_BIN_MUL:
                if (wrapping) {
                    *out = mb_cval_u128(u128_mul_wrap(a, b, NULL));
                    return true;
                }
                if (!mb_u128_checked_mul(a, b, &r)) {
                    ce_set_err(env, MB_CERR_OVERFLOW, span, "u128 multiplication overflow");
                    return false;
                }
                *out = mb_cval_u128(r);
                return true;
            case MB_BIN_DIV:
                if (!mb_u128_divmod(a, b, &r, NULL)) {
                    ce_set_err(env, MB_CERR_DIV_BY_ZERO, span, "u128 division by zero");
                    return false;
                }
                *out = mb_cval_u128(r);
                return true;
            case MB_BIN_REM:
                if (!mb_u128_divmod(a, b, NULL, &r)) {
                    ce_set_err(env, MB_CERR_DIV_BY_ZERO, span, "u128 remainder by zero");
                    return false;
                }
                *out = mb_cval_u128(r);
                return true;
            case MB_BIN_BIT_AND:
                *out = mb_cval_u128(mb_u128_make(a.hi & b.hi, a.lo & b.lo));
                return true;
            case MB_BIN_BIT_OR:
                *out = mb_cval_u128(mb_u128_make(a.hi | b.hi, a.lo | b.lo));
                return true;
            case MB_BIN_BIT_XOR:
                *out = mb_cval_u128(mb_u128_make(a.hi ^ b.hi, a.lo ^ b.lo));
                return true;
            default:
                ce_set_err(env, MB_CERR_TYPE_MISMATCH, span, "unsupported binary op on u128");
                return false;
        }
    }

    /* Signed 128-bit */
    if (lhs.kind == MB_CVAL_I128) {
        MbI128 a = lhs.v.i128;
        MbI128 b = rhs.v.i128;
        MbI128 r;
        switch (op) {
            case MB_BIN_ADD:
                if (wrapping) {
                    MbU128 w = u128_add_wrap(mb_u128_make(a.hi, a.lo), mb_u128_make(b.hi, b.lo), NULL);
                    *out = mb_cval_i128(mb_i128_make(w.hi, w.lo));
                    return true;
                }
                if (!mb_i128_checked_add(a, b, &r)) {
                    ce_set_err(env, MB_CERR_OVERFLOW, span, "i128 addition overflow");
                    return false;
                }
                *out = mb_cval_i128(r);
                return true;
            case MB_BIN_SUB:
                if (wrapping) {
                    MbU128 w = u128_sub_wrap(mb_u128_make(a.hi, a.lo), mb_u128_make(b.hi, b.lo), NULL);
                    *out = mb_cval_i128(mb_i128_make(w.hi, w.lo));
                    return true;
                }
                if (!mb_i128_checked_sub(a, b, &r)) {
                    ce_set_err(env, MB_CERR_OVERFLOW, span, "i128 subtraction overflow");
                    return false;
                }
                *out = mb_cval_i128(r);
                return true;
            case MB_BIN_MUL:
                if (wrapping) {
                    MbU128 w = u128_mul_wrap(mb_u128_make(a.hi, a.lo), mb_u128_make(b.hi, b.lo), NULL);
                    *out = mb_cval_i128(mb_i128_make(w.hi, w.lo));
                    return true;
                }
                if (!mb_i128_checked_mul(a, b, &r)) {
                    ce_set_err(env, MB_CERR_OVERFLOW, span, "i128 multiplication overflow");
                    return false;
                }
                *out = mb_cval_i128(r);
                return true;
            case MB_BIN_DIV:
                if (b.hi == 0u && b.lo == 0u) {
                    ce_set_err(env, MB_CERR_DIV_BY_ZERO, span, "i128 division by zero");
                    return false;
                }
                if (!mb_i128_checked_div(a, b, &r)) {
                    if (wrapping) {
                        *out = mb_cval_i128(a);
                        return true;
                    }
                    ce_set_err(env, MB_CERR_OVERFLOW, span, "i128 division overflow");
                    return false;
                }
                *out = mb_cval_i128(r);
                return true;
            case MB_BIN_REM:
                if (b.hi == 0u && b.lo == 0u) {
                    ce_set_err(env, MB_CERR_DIV_BY_ZERO, span, "i128 remainder by zero");
                    return false;
                }
                if (!mb_i128_checked_rem(a, b, &r)) {
                    if (wrapping) {
                        *out = mb_cval_i128(mb_i128_from_i64(0));
                        return true;
                    }
                    ce_set_err(env, MB_CERR_OVERFLOW, span, "i128 remainder overflow");
                    return false;
                }
                *out = mb_cval_i128(r);
                return true;
            case MB_BIN_BIT_AND:
                *out = mb_cval_i128(mb_i128_make(a.hi & b.hi, a.lo & b.lo));
                return true;
            case MB_BIN_BIT_OR:
                *out = mb_cval_i128(mb_i128_make(a.hi | b.hi, a.lo | b.lo));
                return true;
            case MB_BIN_BIT_XOR:
                *out = mb_cval_i128(mb_i128_make(a.hi ^ b.hi, a.lo ^ b.lo));
                return true;
            default:
                ce_set_err(env, MB_CERR_TYPE_MISMATCH, span, "unsupported binary op on i128");
                return false;
        }
    }

    return false;
}

/* =========================================================================
 * Primitive associated constants (u32::MAX, u64::BITS, i64::MIN, etc.)
 * ========================================================================= */

static bool eval_integer_assoc_const(const MbConstEnv *env, MbPrimKind pk, MbStr const_name, MbConstVal *out);

static bool eval_prim_assoc_const(
    const MbConstEnv *env,
    MbStr type_name,
    MbStr const_name,
    MbConstVal *out
) {
    MbPrimKind pk = MB_PRIM_NONE;
    if (mb_str_eq_cstr(type_name, "char")) {
        if (mb_str_eq_cstr(const_name, "MIN")) { *out = mb_cval_char(0u); return true; }
        if (mb_str_eq_cstr(const_name, "MAX")) { *out = mb_cval_char(0x10ffffu); return true; }
        return false;
    }
    if (mb_str_eq_cstr(type_name, "u8"))         { pk = MB_PRIM_U8; }
    else if (mb_str_eq_cstr(type_name, "u16"))   { pk = MB_PRIM_U16; }
    else if (mb_str_eq_cstr(type_name, "u32"))   { pk = MB_PRIM_U32; }
    else if (mb_str_eq_cstr(type_name, "u64"))   { pk = MB_PRIM_U64; }
    else if (mb_str_eq_cstr(type_name, "usize")) { pk = MB_PRIM_USIZE; }
    else if (mb_str_eq_cstr(type_name, "u128"))  { pk = MB_PRIM_U128; }
    else if (mb_str_eq_cstr(type_name, "i8"))    { pk = MB_PRIM_I8; }
    else if (mb_str_eq_cstr(type_name, "i16"))   { pk = MB_PRIM_I16; }
    else if (mb_str_eq_cstr(type_name, "i32"))   { pk = MB_PRIM_I32; }
    else if (mb_str_eq_cstr(type_name, "i64"))   { pk = MB_PRIM_I64; }
    else if (mb_str_eq_cstr(type_name, "isize")) { pk = MB_PRIM_ISIZE; }
    else if (mb_str_eq_cstr(type_name, "i128"))  { pk = MB_PRIM_I128; }
    else { return false; }
    return eval_integer_assoc_const(env, pk, const_name, out);
}

static bool eval_integer_assoc_const(const MbConstEnv *env, MbPrimKind pk, MbStr const_name, MbConstVal *out) {
    {
        unsigned bits = prim_bit_width(pk, env->ptr_size);
        if (mb_str_eq_cstr(const_name, "BITS")) {
            *out = mb_cval_u64((uint64_t)bits, MB_PRIM_U32);
            return true;
        }
        if (pk == MB_PRIM_U128) {
            if (mb_str_eq_cstr(const_name, "MIN")) {
                *out = mb_cval_u128(mb_u128_from_u64(0u));
                return true;
            }
            if (mb_str_eq_cstr(const_name, "MAX")) {
                *out = mb_cval_u128(mb_u128_make(UINT64_MAX, UINT64_MAX));
                return true;
            }
            return false;
        }
        if (pk == MB_PRIM_I128) {
            if (mb_str_eq_cstr(const_name, "MIN")) {
                *out = mb_cval_i128(mb_i128_make((uint64_t)1u << 63u, 0u));
                return true;
            }
            if (mb_str_eq_cstr(const_name, "MAX")) {
                *out = mb_cval_i128(mb_i128_make(((uint64_t)1u << 63u) - 1u, UINT64_MAX));
                return true;
            }
            return false;
        }
        if (prim_is_unsigned_int(pk)) {
            if (mb_str_eq_cstr(const_name, "MIN")) {
                *out = mb_cval_u64(0u, pk);
                return true;
            }
            if (mb_str_eq_cstr(const_name, "MAX")) {
                *out = mb_cval_u64(u64_mask_bits(bits), pk);
                return true;
            }
            return false;
        }
        if (prim_is_signed_int(pk)) {
            if (mb_str_eq_cstr(const_name, "MIN")) {
                *out = mb_cval_i64(i64_min_for_bits(bits), pk);
                return true;
            }
            if (mb_str_eq_cstr(const_name, "MAX")) {
                *out = mb_cval_i64(i64_max_for_bits(bits), pk);
                return true;
            }
            return false;
        }
    }
    return false;
}

/* =========================================================================
 * Pattern matching (for match, if let, while let, let destructuring)
 * ========================================================================= */

/* Preserve all 128 bits, including the magnitude of i128::MIN. */
MbU128 mb_cval_integer_magnitude(const MbConstVal *v, bool *negative) {
    *negative = false;
    if (v->kind == MB_CVAL_U128) {
        return v->v.u128;
    }
    if (v->kind == MB_CVAL_I128) {
        MbU128 raw = mb_u128_make(v->v.i128.hi, v->v.i128.lo);
        *negative = i128_is_neg(v->v.i128);
        return *negative ? u128_neg_wrap(raw) : raw;
    }
    if (v->kind == MB_CVAL_I64) {
        uint64_t raw = (uint64_t)v->v.i64;
        *negative = v->v.i64 < 0;
        return mb_u128_from_u64(*negative ? 0u - raw : raw);
    }
    return mb_u128_from_u64(v->v.u64);
}

static int compare_pat_bound(MbU128 mag, bool neg, MbU128 bound, bool bound_neg) {
    int cmp;
    if (neg != (bound_neg && (bound.hi != 0u || bound.lo != 0u))) {
        return neg ? -1 : 1;
    }
    cmp = mb_u128_cmp(mag, bound);
    return neg ? -cmp : cmp;
}

static MbConstVal cval_subseq(
    MbArena *arena, const MbConstVal *val, size_t start, size_t end, bool live
);

/* Const functions can be evaluated before their pattern paths are resolved.
 * Read the bound in the current scope without mutating the shared pattern. */
static bool eval_range_bound(MbConstEnv *env, MbSpan span, MbStr *segs, size_t count,
                             MbStr resolved, MbU128 *magnitude, bool *negative) {
    MbExpr path = { .kind = MB_EXPR_PATH, .span = span, .path_segs = segs,
                    .path_seg_count = count, .resolved_enum_idx = -1, .resolved_variant_idx = -1 };
    MbConstVal value;
    MbFlow flow = {0};
    if (resolved.len != 0u) {
        if (!eval_const_item_internal(env, resolved, &value)) { return false; }
    } else if (!eval_expr_flow(env, &path, MB_PRIM_NONE, &value, &flow)) { return false; }
    if (value.kind == MB_CVAL_CHAR) {
        *magnitude = mb_u128_from_u64(value.v.ch);
        *negative = false;
    } else if (cval_is_int(&value)) {
        *magnitude = mb_cval_integer_magnitude(&value, negative);
    } else {
        ce_set_err(env, MB_CERR_TYPE_MISMATCH, span, "expected integer or char range bound");
        return false;
    }
    return true;
}

static bool match_pat_rec(
    MbConstEnv *env,
    const MbPat *pat,
    const MbConstVal *val,
    bool bind_locals
) {
    size_t i;
    if (pat == NULL || val == NULL) {
        return false;
    }
    switch (pat->kind) {
        case MB_PAT_WILDCARD:
            return true;
        case MB_PAT_BOOL:
            return val->kind == MB_CVAL_BOOL && val->v.b == pat->bool_val;
        case MB_PAT_CHAR:
            return val->kind == MB_CVAL_CHAR && val->v.ch == pat->char_val;
        case MB_PAT_STR:
            if (val->kind == MB_CVAL_STR) {
                return mb_str_eq(val->v.str, pat->name);
            }
            if (cval_is_slice(val)) {
                MbConstVal literal = mb_cval_bytes(pat->name);
                return mb_cval_eq(val, &literal);
            }
            return false;
        case MB_PAT_INT:
        case MB_PAT_RANGE: {
            MbU128 mag;
            MbU128 start = mb_u128_make(pat->int_val_hi, pat->int_val);
            bool neg = false;
            bool start_neg = pat->is_neg;
            bool end_neg = pat->range_end_neg;
            MbU128 end = mb_u128_make(pat->range_end_val_hi, pat->range_end_val);
            if (pat->kind == MB_PAT_RANGE && val->kind == MB_CVAL_CHAR) {
                mag = mb_u128_from_u64(val->v.ch);
            } else {
                if (!cval_is_int(val)) {
                    return false;
                }
                mag = mb_cval_integer_magnitude(val, &neg);
            }
            if (pat->kind == MB_PAT_INT) {
                return compare_pat_bound(mag, neg, start, pat->is_neg) == 0;
            }
            if ((pat->path_seg_count != 0u &&
                 !eval_range_bound(env, pat->span, pat->path_segs, pat->path_seg_count,
                                   pat->resolved_range_start, &start, &start_neg)) ||
                (pat->range_end_seg_count != 0u &&
                 !eval_range_bound(env, pat->span, pat->range_end_segs, pat->range_end_seg_count,
                                   pat->resolved_range_end, &end, &end_neg))) {
                return false;
            }
            if (!pat->range_no_start && compare_pat_bound(mag, neg, start, start_neg) < 0) {
                return false;
            }
            if (!pat->range_no_end) {
                int cmp = compare_pat_bound(mag, neg, end, end_neg);
                return pat->range_inclusive ? cmp <= 0 : cmp < 0;
            }
            return true;
        }
        case MB_PAT_IDENT: {
            /* If it matches a known const (and not marked mut), compare as const pattern */
            if (!pat->is_mut) {
                MbConstVal cv;
                MbConstItemRec *rec;
                if (lookup_const_param(env, pat->name, &cv)) {
                    return mb_cval_eq(val, &cv);
                }
                rec = find_scoped_const_rec(env, pat->name, true);
                if (rec != NULL) {
                    if (eval_const_item_internal(env, rec->name, &cv)) {
                        return mb_cval_eq(val, &cv);
                    }
                    return false;
                }
                if (val->kind == MB_CVAL_ENUM &&
                    val->v.en.tuple_count == 0u && val->v.en.field_count == 0u &&
                    mb_str_eq(val->v.en.variant_name, pat->name)) {
                    return true;
                }
            }
            if (bind_locals && pat->name.len > 0u && !mb_str_eq_cstr(pat->name, "_")) {
                push_local(env, pat->name, *val, pat->is_mut, true);
            }
            return true;
        }
        case MB_PAT_REF:
            return match_pat_rec(env, pat->inner, val, bind_locals);
        case MB_PAT_BIND_AT: {
            size_t saved = env->local_count;
            if (!match_pat_rec(env, pat->inner, val, bind_locals)) {
                env->local_count = saved;
                return false;
            }
            if (bind_locals && pat->name.len > 0u) {
                push_local(env, pat->name, *val, pat->is_mut, true);
            }
            return true;
        }
        case MB_PAT_OR: {
            for (i = 0u; i < pat->sub_pat_count; i += 1u) {
                size_t saved = env->local_count;
                if (match_pat_rec(env, pat->sub_pats[i], val, bind_locals)) {
                    return true;
                }
                env->local_count = saved;
            }
            return false;
        }
        case MB_PAT_TUPLE: {
            if (pat->sub_pat_count == 0u && val->kind == MB_CVAL_UNIT) {
                return true;
            }
            if (val->kind != MB_CVAL_STRUCT || !val->v.st.is_tuple) {
                return false;
            }
            if (!pat->has_rest && val->v.st.field_count != pat->sub_pat_count) {
                return false;
            }
            if (pat->sub_pat_count > val->v.st.field_count) {
                return false;
            }
            for (i = 0u; i < pat->sub_pat_count; i += 1u) {
                if (!match_pat_rec(env, pat->sub_pats[i], val->v.st.fields[i].val, bind_locals)) {
                    return false;
                }
            }
            return true;
        }
        case MB_PAT_ARRAY: {
            size_t len;
            size_t rest = pat->sub_pat_count;
            size_t fixed;
            /* A row bound from a mutable outer slice is an &mut [T; N].
             * Matching it as a slice reborrows the original row's storage. */
            MbConstVal view;
            if (val->kind == MB_CVAL_MUT_REF) {
                MbConstVal *row = cval_auto_deref(env, mut_ref_target(env, val->v.mut_ref));
                if (row == NULL || (row->kind != MB_CVAL_ARRAY && row->kind != MB_CVAL_MUT_SLICE)) {
                    return false;
                }
                view = mb_cval_mut_slice(row->v.arr.elems, row->v.arr.len);
                val = &view;
            }
            if (!cval_is_slice(val)) {
                return false;
            }
            for (i = 0u; i < pat->sub_pat_count; i += 1u) {
                if (mb_pat_is_slice_rest(pat->sub_pats[i])) {
                    rest = i;
                    break;
                }
            }
            fixed = pat->sub_pat_count - (rest < pat->sub_pat_count ? 1u : 0u);
            len = cval_seq_len(val);
            if ((!pat->has_rest && rest == pat->sub_pat_count && len != fixed) || len < fixed) {
                return false;
            }
            for (i = 0u; i < pat->sub_pat_count; i += 1u) {
                size_t index = i > rest ? len - (pat->sub_pat_count - i) : i;
                MbConstVal elem = i == rest ?
                    cval_subseq(env->arena, val, i, len - (pat->sub_pat_count - i - 1u),
                                val->kind == MB_CVAL_MUT_SLICE) :
                    cval_slice_elem(val, index);
                /* A binding in a borrowed slice pattern denotes the element
                 * itself. Copying it here would discard writes via *binding. */
                if (i != rest && val->kind == MB_CVAL_MUT_SLICE &&
                    pat->sub_pats[i]->kind == MB_PAT_IDENT &&
                    pat->sub_pats[i]->resolved_ident_ty != NULL &&
                    pat->sub_pats[i]->resolved_ident_ty->kind == MB_TY_REF &&
                    pat->sub_pats[i]->resolved_ident_ty->is_mut) {
                    elem = mb_cval_mut_ref_ptr(&val->v.arr.elems[index]);
                }
                if (!match_pat_rec(env, pat->sub_pats[i], &elem, bind_locals)) {
                    return false;
                }
            }
            return true;
        }
        case MB_PAT_STRUCT: {
            size_t j;
            if (val->kind != MB_CVAL_STRUCT) {
                return false;
            }
            if (pat->path_seg_count > 0u &&
                !mb_str_eq(val->v.st.type_name, pat->path_segs[pat->path_seg_count - 1u])) {
                return false;
            }
            for (i = 0u; i < pat->field_pat_count; i += 1u) {
                const MbFieldPat *fp = &pat->field_pats[i];
                const MbConstVal *fv = NULL;
                for (j = 0u; j < val->v.st.field_count; j += 1u) {
                    if (mb_str_eq(val->v.st.fields[j].name, fp->field_name)) {
                        fv = val->v.st.fields[j].val;
                        break;
                    }
                }
                if (fv == NULL) {
                    return false;
                }
                if (fp->pat != NULL) {
                    if (!match_pat_rec(env, fp->pat, fv, bind_locals)) {
                        return false;
                    }
                } else if (bind_locals && fp->bind_name.len > 0u &&
                           !mb_str_eq_cstr(fp->bind_name, "_")) {
                    push_local(env, fp->bind_name, *fv, false, true);
                }
            }
            return true;
        }
        case MB_PAT_VARIANT: {
            MbStr vname;
            size_t j;
            if (val->kind != MB_CVAL_ENUM) {
                return false;
            }
            vname = (pat->path_seg_count > 0u) ? pat->path_segs[pat->path_seg_count - 1u] : pat->name;
            if (!mb_str_eq(val->v.en.variant_name, vname)) {
                return false;
            }
            if (pat->path_seg_count >= 2u && val->v.en.enum_name.len > 0u) {
                MbStr ename = pat->const_enum_owner.len > 0u ? pat->const_enum_owner :
                              pat->path_segs[pat->path_seg_count - 2u];
                if (mb_str_eq_cstr(ename, "Self") && env->cur_impl_type.len > 0u) {
                    ename = env->cur_impl_type;
                }
                const MbResolvedProgram *prog = env->resolved_program;
                bool resolved_match = prog != NULL && pat->resolved_enum_idx >= 0 &&
                    (size_t)pat->resolved_enum_idx < prog->enum_count &&
                    mb_str_eq(val->v.en.enum_name, prog->enums[pat->resolved_enum_idx]->name);
                if (!resolved_match && !mb_str_eq(val->v.en.enum_name, ename)) {
                    return false;
                }
            }
            if (pat->var_kind == MB_VAR_UNIT) {
                return val->v.en.tuple_count == 0u && val->v.en.field_count == 0u;
            }
            if (pat->var_kind == MB_VAR_TUPLE) {
                if (pat->sub_pat_count > 0u) {
                    if (!pat->has_rest && val->v.en.tuple_count != pat->sub_pat_count) {
                        return false;
                    }
                    if (pat->sub_pat_count > val->v.en.tuple_count) {
                        return false;
                    }
                    for (i = 0u; i < pat->sub_pat_count; i += 1u) {
                        if (!match_pat_rec(env, pat->sub_pats[i], &val->v.en.tuple_vals[i], bind_locals)) {
                            return false;
                        }
                    }
                    return true;
                }
                if (!pat->has_rest && val->v.en.tuple_count != pat->tuple_bind_count) {
                    return false;
                }
                for (i = 0u; i < pat->tuple_bind_count && i < val->v.en.tuple_count; i += 1u) {
                    if (bind_locals && pat->tuple_binds[i].len > 0u &&
                        !mb_str_eq_cstr(pat->tuple_binds[i], "_")) {
                        push_local(env, pat->tuple_binds[i], val->v.en.tuple_vals[i], false, true);
                    }
                }
                return true;
            }
            if (pat->var_kind == MB_VAR_STRUCT) {
                for (i = 0u; i < pat->field_pat_count; i += 1u) {
                    const MbFieldPat *fp = &pat->field_pats[i];
                    const MbConstVal *fv = NULL;
                    for (j = 0u; j < val->v.en.field_count; j += 1u) {
                        if (mb_str_eq(val->v.en.fields[j].name, fp->field_name)) {
                            fv = val->v.en.fields[j].val;
                            break;
                        }
                    }
                    if (fv == NULL) {
                        return false;
                    }
                    if (fp->pat != NULL) {
                        if (!match_pat_rec(env, fp->pat, fv, bind_locals)) {
                            return false;
                        }
                    } else if (bind_locals && fp->bind_name.len > 0u &&
                               !mb_str_eq_cstr(fp->bind_name, "_")) {
                        push_local(env, fp->bind_name, *fv, false, true);
                    }
                }
                return true;
            }
            return false;
        }
    }
    return false;
}

/* =========================================================================
 * Builtin integer / array / str methods in const context
 * ========================================================================= */

static unsigned count_ones_u64(uint64_t x) {
    unsigned c = 0u;
    while (x != 0u) {
        x &= (x - 1u);
        c += 1u;
    }
    return c;
}

/* Integer builtins operate on finite-width unsigned bit patterns. */
static MbU128 integer_builtin_bits(const MbConstVal *v, unsigned width) {
    MbU128 raw;
    if (v->kind == MB_CVAL_U128) {
        return v->v.u128;
    }
    if (v->kind == MB_CVAL_I128) {
        return mb_u128_make(v->v.i128.hi, v->v.i128.lo);
    }
    raw = mb_u128_from_u64(v->kind == MB_CVAL_I64 ? (uint64_t)v->v.i64 : v->v.u64);
    raw.lo &= u64_mask_bits(width);
    return raw;
}

static MbConstVal integer_builtin_value(MbU128 raw, MbPrimKind prim, unsigned width, bool sign) {
    if (width == 128u) {
        return sign ? mb_cval_i128(mb_i128_make(raw.hi, raw.lo)) : mb_cval_u128(raw);
    }
    return sign ? mb_cval_i64(i64_sign_extend_bits(raw.lo, width), prim)
                : mb_cval_u64(raw.lo & u64_mask_bits(width), prim);
}

static bool eval_integer_narrow(
    MbConstEnv *env, const MbConstVal *src, MbPrimKind dst, bool saturate, MbSpan span, MbConstVal *out
) {
    bool sign = prim_is_signed_int(dst);
    unsigned width = prim_bit_width(dst, env->ptr_size);
    bool negative;
    MbU128 mag;
    MbU128 limit;
    if (!cval_is_int(src) || (!sign && !prim_is_unsigned_int(dst))) {
        ce_set_err(env, MB_CERR_INVALID_CAST, span, "integer conversion requires integer types");
        return false;
    }
    mag = mb_cval_integer_magnitude(src, &negative);
    if (negative) {
        limit = sign ? u128_shl_bits(mb_u128_from_u64(1u), width - 1u) : mb_u128_from_u64(0u);
    } else {
        limit = u128_shr_bits(mb_u128_make(UINT64_MAX, UINT64_MAX), 128u - width + (sign ? 1u : 0u));
    }
    if (mb_u128_cmp(mag, limit) > 0) {
        if (!saturate) {
            ce_set_err(env, MB_CERR_OVERFLOW, span, "integer out of range in Cast::narrow_or_stop");
            return false;
        }
        mag = limit;
    }
    *out = integer_builtin_value(negative ? u128_neg_wrap(mag) : mag, dst, width, sign);
    return true;
}

MbPrimKind mb_integer_sign_prim(MbPrimKind prim, bool sign) {
    switch (prim) {
        case MB_PRIM_I8: case MB_PRIM_U8: return sign ? MB_PRIM_I8 : MB_PRIM_U8;
        case MB_PRIM_I16: case MB_PRIM_U16: return sign ? MB_PRIM_I16 : MB_PRIM_U16;
        case MB_PRIM_I32: case MB_PRIM_U32: return sign ? MB_PRIM_I32 : MB_PRIM_U32;
        case MB_PRIM_I64: case MB_PRIM_U64: return sign ? MB_PRIM_I64 : MB_PRIM_U64;
        case MB_PRIM_I128: case MB_PRIM_U128: return sign ? MB_PRIM_I128 : MB_PRIM_U128;
        case MB_PRIM_ISIZE: case MB_PRIM_USIZE: return sign ? MB_PRIM_ISIZE : MB_PRIM_USIZE;
        default: return prim;
    }
}

static MbConstVal integer_builtin_option(MbConstEnv *env, const MbConstVal *value) {
    return value != NULL
        ? mb_cval_enum_tuple(env->arena, mb_str_from_cstr("Option"), mb_str_from_cstr("Some"), 1, value, 1u)
        : mb_cval_enum_unit(mb_str_from_cstr("Option"), mb_str_from_cstr("None"), 0);
}

static bool integer_builtin_native_little_endian(void) {
    /* Supported targets execute natively; inspect the C99 object representation. */
    const uint16_t one = 1u;
    return ((const unsigned char *)&one)[0] == 1u;
}

static bool eval_integer_from_bytes(
    MbConstEnv *env, MbStr type_name, MbStr method, const MbConstVal *args,
    size_t arg_count, MbSpan span, MbConstVal *out, bool *handled
) {
    MbPrimKind prim = MB_PRIM_NONE;
    unsigned width;
    size_t len;
    size_t i;
    bool little;
    const MbConstVal *bytes;
    MbU128 raw = mb_u128_from_u64(0u);
    *handled = false;
    if (!mb_str_eq_cstr(method, "from_le_bytes") &&
        !mb_str_eq_cstr(method, "from_be_bytes") &&
        !mb_str_eq_cstr(method, "from_ne_bytes")) {
        return true;
    }
    if (mb_str_eq_cstr(type_name, "u8")) prim = MB_PRIM_U8;
    else if (mb_str_eq_cstr(type_name, "i8")) prim = MB_PRIM_I8;
    else if (mb_str_eq_cstr(type_name, "u16")) prim = MB_PRIM_U16;
    else if (mb_str_eq_cstr(type_name, "u32")) prim = MB_PRIM_U32;
    else if (mb_str_eq_cstr(type_name, "u64")) prim = MB_PRIM_U64;
    else if (mb_str_eq_cstr(type_name, "u128")) prim = MB_PRIM_U128;
    else if (mb_str_eq_cstr(type_name, "usize")) prim = MB_PRIM_USIZE;
    else if (mb_str_eq_cstr(type_name, "i16")) prim = MB_PRIM_I16;
    else if (mb_str_eq_cstr(type_name, "i32")) prim = MB_PRIM_I32;
    else if (mb_str_eq_cstr(type_name, "i64")) prim = MB_PRIM_I64;
    else if (mb_str_eq_cstr(type_name, "i128")) prim = MB_PRIM_I128;
    else if (mb_str_eq_cstr(type_name, "isize")) prim = MB_PRIM_ISIZE;
    else return true;
    *handled = true;
    if (arg_count != 1u) {
        ce_set_err(env, MB_CERR_TYPE_MISMATCH, span, "integer from_bytes requires exactly one byte array");
        return false;
    }
    bytes = &args[0];
    width = prim_bit_width(prim, env->ptr_size);
    len = width / 8u;
    if ((bytes->kind != MB_CVAL_ARRAY && bytes->kind != MB_CVAL_MUT_SLICE && bytes->kind != MB_CVAL_BYTES) ||
        (bytes->kind == MB_CVAL_BYTES ? bytes->v.str.len : bytes->v.arr.len) != len) {
        ce_set_err(env, MB_CERR_TYPE_MISMATCH, span, "integer from_bytes requires a byte array of exactly the integer width");
        return false;
    }
    little = mb_str_eq_cstr(method, "from_le_bytes") ||
             (mb_str_eq_cstr(method, "from_ne_bytes") && integer_builtin_native_little_endian());
    for (i = 0u; i < len; i += 1u) {
        uint64_t byte;
        unsigned shift = (unsigned)(little ? i : len - 1u - i) * 8u;
        if (bytes->kind == MB_CVAL_BYTES) {
            byte = ((const unsigned char *)bytes->v.str.ptr)[i];
        } else {
            const MbConstVal *elem = &bytes->v.arr.elems[i];
            if (!cval_is_int(elem) || (elem->int_prim != MB_PRIM_U8 && elem->int_prim != MB_PRIM_NONE) ||
                !mb_cval_as_u64(elem, &byte) || byte > UINT8_MAX) {
                ce_set_err(env, MB_CERR_TYPE_MISMATCH, span, "integer from_bytes elements must be u8 or unsuffixed integers in 0..=255");
                return false;
            }
        }
        if (shift < 64u) raw.lo |= byte << shift;
        else raw.hi |= byte << (shift - 64u);
    }
    *out = integer_builtin_value(raw, prim, width, prim_is_signed_int(prim));
    return true;
}

static bool ce_ascii_whitespace(uint64_t ch) {
    return ch == 9u || ch == 10u || ch == 12u || ch == 13u || ch == 32u;
}

static MbConstVal cval_pair(MbArena *arena, MbConstVal a, MbConstVal b) {
    MbConstField fields[2] = {{mb_str_from_cstr("0"), &a}, {mb_str_from_cstr("1"), &b}};
    return mb_cval_struct(arena, mb_str_empty(), fields, 2u, true);
}

static bool eval_integer_builtin_method(
    MbConstEnv *env, const MbConstVal *recv, MbStr method, const MbConstVal *args,
    size_t arg_count, MbSpan span, MbConstVal *out, bool *handled
) {
    static const char *const ascii_methods[] = {
        "is_ascii", "is_ascii_digit", "is_ascii_hexdigit", "is_ascii_alphabetic",
        "is_ascii_alphanumeric", "is_ascii_whitespace", "is_ascii_lowercase",
        "is_ascii_uppercase", "is_ascii_control", "is_ascii_graphic", "is_ascii_punctuation",
        "to_ascii_lowercase", "to_ascii_uppercase"
    };
    static const char *const integer_methods[] = {
        "div_ceil", "is_multiple_of", "next_multiple_of", "checked_next_multiple_of",
        "checked_add", "checked_sub", "checked_mul", "saturating_add", "saturating_sub", "saturating_mul",
        "checked_add_signed", "saturating_add_signed",
        "overflowing_add", "overflowing_sub", "overflowing_mul", "checked_next_power_of_two",
        "checked_div", "checked_div_euclid", "checked_rem", "checked_shl", "checked_shr", "checked_neg",
        "checked_abs", "checked_ilog2", "signum", "rem_euclid", "div_euclid",
        "wrapping_div", "wrapping_rem", "next_power_of_two", "ilog2", "swap_bytes",
        "reverse_bits", "rotate_left", "rotate_right", "abs", "unsigned_abs", "abs_diff",
        "to_le_bytes", "to_be_bytes", "to_ne_bytes", "cast_signed", "cast_unsigned"
    };
    size_t i;
    bool ascii = false;
    bool sign;
    bool negative;
    unsigned width;
    MbU128 raw;
    MbU128 sign_bit;
    MbConstVal lhs = *recv;
    MbConstVal rhs = mb_cval_unit();
    bool binary;
    *handled = false;
    for (i = 0u; i < sizeof(ascii_methods) / sizeof(ascii_methods[0]); i += 1u) {
        if (mb_str_eq_cstr(method, ascii_methods[i])) {
            ascii = true;
            break;
        }
    }
    if (ascii) {
        uint64_t ch = 0u;
        bool lower;
        bool upper;
        bool digit;
        bool result;
        /* String/slice ASCII methods belong to their own builtin dispatcher. */
        if (!cval_is_int(recv) && recv->kind != MB_CVAL_CHAR) return true;
        *handled = true;
        if (arg_count != 0u ||
            (recv->kind != MB_CVAL_CHAR &&
             ((recv->int_prim != MB_PRIM_U8 && recv->int_prim != MB_PRIM_NONE) ||
              !mb_cval_as_u64(recv, &ch) || ch > UINT8_MAX))) {
            ce_set_err(env, MB_CERR_TYPE_MISMATCH, span, "ASCII integer methods require a u8 or char receiver and no arguments");
            return false;
        }
        if (recv->kind == MB_CVAL_CHAR) ch = recv->v.ch;
        lower = ch >= 'a' && ch <= 'z';
        upper = ch >= 'A' && ch <= 'Z';
        digit = ch >= '0' && ch <= '9';
        if (mb_str_eq_cstr(method, "to_ascii_lowercase") || mb_str_eq_cstr(method, "to_ascii_uppercase")) {
            if (mb_str_eq_cstr(method, "to_ascii_lowercase") && upper) ch += 'a' - 'A';
            if (mb_str_eq_cstr(method, "to_ascii_uppercase") && lower) ch -= 'a' - 'A';
            *out = recv->kind == MB_CVAL_CHAR ? mb_cval_char((uint32_t)ch) : mb_cval_u64(ch, MB_PRIM_U8);
            return true;
        }
        if (mb_str_eq_cstr(method, "is_ascii")) result = ch <= 127u;
        else if (mb_str_eq_cstr(method, "is_ascii_digit")) result = digit;
        else if (mb_str_eq_cstr(method, "is_ascii_hexdigit")) result = digit || (ch >= 'a' && ch <= 'f') || (ch >= 'A' && ch <= 'F');
        else if (mb_str_eq_cstr(method, "is_ascii_alphabetic")) result = lower || upper;
        else if (mb_str_eq_cstr(method, "is_ascii_alphanumeric")) result = lower || upper || digit;
        else if (mb_str_eq_cstr(method, "is_ascii_whitespace")) result = ce_ascii_whitespace(ch);
        else if (mb_str_eq_cstr(method, "is_ascii_lowercase")) result = lower;
        else if (mb_str_eq_cstr(method, "is_ascii_uppercase")) result = upper;
        else if (mb_str_eq_cstr(method, "is_ascii_control")) result = ch < 32u || ch == 127u;
        else if (mb_str_eq_cstr(method, "is_ascii_graphic")) result = ch >= 33u && ch <= 126u;
        else result = ch >= 33u && ch <= 126u && !lower && !upper && !digit;
        *out = mb_cval_bool(result);
        return true;
    }
    if (!cval_is_int(recv)) return true;
    for (i = 0u; i < sizeof(integer_methods) / sizeof(integer_methods[0]); i += 1u) {
        if (mb_str_eq_cstr(method, integer_methods[i])) {
            *handled = true;
            break;
        }
    }
    if (!*handled) return true;
    bool overflow_add = mb_str_eq_cstr(method, "overflowing_add");
    bool overflow_sub = mb_str_eq_cstr(method, "overflowing_sub");
    bool overflow_mul = mb_str_eq_cstr(method, "overflowing_mul");
    bool signed_add = mb_str_eq_cstr(method, "checked_add_signed") || mb_str_eq_cstr(method, "saturating_add_signed");
    bool add = overflow_add || signed_add || mb_str_eq_cstr(method, "checked_add") || mb_str_eq_cstr(method, "saturating_add");
    bool sub = overflow_sub || mb_str_eq_cstr(method, "checked_sub") || mb_str_eq_cstr(method, "saturating_sub");
    bool mul = overflow_mul || mb_str_eq_cstr(method, "checked_mul") || mb_str_eq_cstr(method, "saturating_mul");
    bool ceil_div = mb_str_eq_cstr(method, "div_ceil");
    bool divisible = mb_str_eq_cstr(method, "is_multiple_of");
    bool checked_next = mb_str_eq_cstr(method, "checked_next_multiple_of");
    bool next = checked_next || mb_str_eq_cstr(method, "next_multiple_of");
    binary = ceil_div || divisible || next || add || sub || mul || mb_str_eq_cstr(method, "checked_div_euclid") ||
             mb_str_eq_cstr(method, "checked_div") || mb_str_eq_cstr(method, "checked_rem") ||
             mb_str_eq_cstr(method, "rem_euclid") || mb_str_eq_cstr(method, "div_euclid") ||
             mb_str_eq_cstr(method, "checked_shl") || mb_str_eq_cstr(method, "checked_shr") ||
             mb_str_eq_cstr(method, "wrapping_div") || mb_str_eq_cstr(method, "wrapping_rem") ||
             mb_str_eq_cstr(method, "rotate_left") || mb_str_eq_cstr(method, "rotate_right") ||
             mb_str_eq_cstr(method, "abs_diff");
    if (!cval_is_int(recv) || arg_count != (binary ? 1u : 0u)) {
        ce_set_err(env, MB_CERR_TYPE_MISMATCH, span, "integer builtin requires an integer receiver and the correct argument count");
        return false;
    }
    if (binary) {
        rhs = args[0];
        if (mb_str_eq_cstr(method, "checked_shl") || mb_str_eq_cstr(method, "checked_shr") ||
            mb_str_eq_cstr(method, "rotate_left") || mb_str_eq_cstr(method, "rotate_right")) {
            uint64_t count;
            if (!cval_is_int(&rhs) || (rhs.int_prim != MB_PRIM_U32 && rhs.int_prim != MB_PRIM_NONE) ||
                !mb_cval_as_u64(&rhs, &count) || count > UINT32_MAX) {
                ce_set_err(env, MB_CERR_TYPE_MISMATCH, span, "integer shift or rotation requires a u32 count");
                return false;
            }
            rhs = mb_cval_u64(count, MB_PRIM_U32);
        } else if (signed_add) {
            if (!prim_is_unsigned_int(lhs.int_prim)) {
                ce_set_err(env, MB_CERR_TYPE_MISMATCH, span, "adding a signed delta requires an unsigned receiver");
                return false;
            }
            width = prim_bit_width(lhs.int_prim, env->ptr_size);
            MbConstVal delta = integer_builtin_value(mb_u128_from_u64(0u),
                                                     mb_integer_sign_prim(lhs.int_prim, true), width, true);
            if (!unify_int_operands(env, &delta, &rhs, span)) return false;
            /* Reduce to unsigned add/sub without negating signed MIN. */
            sub = rhs.kind == MB_CVAL_I128 ? i128_is_neg(rhs.v.i128) : rhs.v.i64 < 0;
            add = !sub;
            raw = integer_builtin_bits(&rhs, width);
            rhs = integer_builtin_value(sub ? u128_neg_wrap(raw) : raw, lhs.int_prim, width, false);
        } else if (!unify_int_operands(env, &lhs, &rhs, span)) {
            return false;
        }
    }
    sign = lhs.kind == MB_CVAL_I64 || lhs.kind == MB_CVAL_I128;
    width = prim_bit_width(lhs.int_prim, env->ptr_size);
    raw = integer_builtin_bits(&lhs, width);
    if (mb_str_eq_cstr(method, "cast_signed") || mb_str_eq_cstr(method, "cast_unsigned")) {
        bool result_signed = mb_str_eq_cstr(method, "cast_signed");
        MbPrimKind result_prim = mb_integer_sign_prim(lhs.int_prim, result_signed);
        if (sign == result_signed && lhs.int_prim != MB_PRIM_NONE) {
            ce_set_err(env, MB_CERR_TYPE_MISMATCH, span, "integer cast requires the opposite signedness");
            return false;
        }
        *out = integer_builtin_value(raw, result_prim, width, result_signed);
        return true;
    }
    if (ceil_div || divisible || next) {
        MbConstVal rem, delta, quot;
        MbU128 divisor = integer_builtin_bits(&rhs, width);
        bool rem_negative, divisor_negative;
        if (divisible && sign) {
            ce_set_err(env, MB_CERR_TYPE_MISMATCH, span, "is_multiple_of requires an unsigned integer");
            return false;
        }
        if ((divisible || checked_next) && divisor.hi == 0u && divisor.lo == 0u) {
            *out = divisible ? mb_cval_bool(raw.hi == 0u && raw.lo == 0u) : integer_builtin_option(env, NULL);
            return true;
        }
        if (ceil_div && !eval_int_binop(env, MB_BIN_DIV, lhs, rhs, false, span, &quot)) { return false; }
        /* MIN is a multiple of -1 even though the quotient overflows. */
        if (!eval_int_binop(env, MB_BIN_REM, lhs, rhs, next, span, &rem)) { return false; }
        MbU128 magnitude = mb_cval_integer_magnitude(&rem, &rem_negative);
        bool exact = magnitude.hi == 0u && magnitude.lo == 0u;
        if (divisible) {
            *out = mb_cval_bool(exact);
            return true;
        }
        (void)mb_cval_integer_magnitude(&rhs, &divisor_negative);
        if (ceil_div) {
            if (exact || rem_negative != divisor_negative) { *out = quot; return true; }
            MbConstVal one = integer_builtin_value(mb_u128_from_u64(1u), lhs.int_prim, width, sign);
            return eval_int_binop(env, MB_BIN_ADD, quot, one, false, span, out);
        }
        if (exact || rem_negative != divisor_negative) {
            /* Truncating towards zero cannot increase the magnitude. */
            if (!exact && !eval_int_binop(env, MB_BIN_SUB, lhs, rem, false, span, &lhs)) { return false; }
            *out = checked_next ? integer_builtin_option(env, &lhs) : lhs;
            return true;
        }
        if (!eval_int_binop(env, MB_BIN_SUB, rhs, rem, false, span, &delta)) { return false; }
        if (!checked_next) { return eval_int_binop(env, MB_BIN_ADD, lhs, delta, false, span, out); }
        /* Only the final addition can overflow. Use the checked_add path below. */
        rhs = delta;
        add = true;
    }
    sign_bit = u128_shl_bits(mb_u128_from_u64(1u), width - 1u);
    negative = sign && ((raw.hi & sign_bit.hi) != 0u || (raw.lo & sign_bit.lo) != 0u);
    if (mb_str_eq_cstr(method, "rem_euclid") || mb_str_eq_cstr(method, "div_euclid") ||
        mb_str_eq_cstr(method, "checked_div_euclid")) {
        bool checked = mb_str_eq_cstr(method, "checked_div_euclid");
        MbConstVal quot;
        MbConstVal rem;
        if (checked) {
            MbU128 divisor = integer_builtin_bits(&rhs, width);
            if ((divisor.hi == 0u && divisor.lo == 0u) ||
                (sign && mb_u128_cmp(raw, sign_bit) == 0 &&
                 ((rhs.kind == MB_CVAL_I64 && rhs.v.i64 == -1) ||
                  (rhs.kind == MB_CVAL_I128 && rhs.v.i128.hi == UINT64_MAX && rhs.v.i128.lo == UINT64_MAX)))) {
                *out = integer_builtin_option(env, NULL);
                return true;
            }
        }
        if (!eval_int_binop(env, MB_BIN_DIV, lhs, rhs, false, span, &quot) ||
            !eval_int_binop(env, MB_BIN_REM, lhs, rhs, false, span, &rem)) { return false; }
        if ((rem.kind == MB_CVAL_I64 && rem.v.i64 < 0) ||
            (rem.kind == MB_CVAL_I128 && i128_is_neg(rem.v.i128))) {
            bool rhs_negative = (rhs.kind == MB_CVAL_I64 && rhs.v.i64 < 0) ||
                                (rhs.kind == MB_CVAL_I128 && i128_is_neg(rhs.v.i128));
            MbConstVal one = integer_builtin_value(mb_u128_from_u64(1u), lhs.int_prim, width, sign);
            if (!eval_int_binop(env, rhs_negative ? MB_BIN_SUB : MB_BIN_ADD, rem, rhs, false, span, &rem) ||
                !eval_int_binop(env, rhs_negative ? MB_BIN_ADD : MB_BIN_SUB, quot, one, false, span, &quot)) { return false; }
        }
        *out = checked ? integer_builtin_option(env, &quot) :
               mb_str_eq_cstr(method, "rem_euclid") ? rem : quot;
        return true;
    }
    if (mb_str_eq_cstr(method, "signum") || mb_str_eq_cstr(method, "checked_abs")) {
        MbConstVal result;
        if (!sign) {
            ce_set_err(env, MB_CERR_TYPE_MISMATCH, span, "signum and checked_abs require a signed integer");
            return false;
        }
        if (mb_str_eq_cstr(method, "signum")) {
            raw = negative ? u128_neg_wrap(mb_u128_from_u64(1u)) :
                  mb_u128_from_u64(raw.hi != 0u || raw.lo != 0u ? 1u : 0u);
            *out = integer_builtin_value(raw, lhs.int_prim, width, true);
        } else if (mb_u128_cmp(raw, sign_bit) == 0) {
            *out = integer_builtin_option(env, NULL);
        } else {
            result = integer_builtin_value(negative ? u128_neg_wrap(raw) : raw, lhs.int_prim, width, true);
            *out = integer_builtin_option(env, &result);
        }
        return true;
    }
    if (mb_str_eq_cstr(method, "checked_ilog2")) {
        unsigned log = 0u;
        MbConstVal result;
        if (negative || (raw.hi == 0u && raw.lo == 0u)) {
            *out = integer_builtin_option(env, NULL);
            return true;
        }
        while (raw.hi != 0u || raw.lo > 1u) {
            raw = u128_shr_bits(raw, 1u);
            log += 1u;
        }
        result = mb_cval_u64(log, MB_PRIM_U32);
        *out = integer_builtin_option(env, &result);
        return true;
    }
    if (add || sub || mul || mb_str_eq_cstr(method, "checked_div") || mb_str_eq_cstr(method, "checked_rem") ||
        mb_str_eq_cstr(method, "wrapping_div") || mb_str_eq_cstr(method, "wrapping_rem")) {
        bool saturating = mb_str_eq_cstr(method, "saturating_add") || mb_str_eq_cstr(method, "saturating_sub") ||
                          mb_str_eq_cstr(method, "saturating_mul") || mb_str_eq_cstr(method, "saturating_add_signed");
        MbBinOp op = add ? MB_BIN_ADD : sub ? MB_BIN_SUB : mul ? MB_BIN_MUL :
                     (mb_str_eq_cstr(method, "checked_div") || mb_str_eq_cstr(method, "wrapping_div")) ? MB_BIN_DIV : MB_BIN_REM;
        MbConstVal result;
        MbConstDiag saved_err;
        MbConstDiag failure;
        FILE *saved_out;
        bool ok;
        if (mb_str_eq_cstr(method, "wrapping_div") || mb_str_eq_cstr(method, "wrapping_rem")) {
            return eval_int_binop(env, op, lhs, rhs, true, span, out);
        }
        saved_err = env->last_err;
        saved_out = env->err_out;
        env->err_out = NULL;
        memset(&env->last_err, 0, sizeof(env->last_err));
        ok = eval_int_binop(env, op, lhs, rhs, false, span, &result);
        failure = env->last_err;
        env->err_out = saved_out;
        env->last_err = saved_err;
        if (!ok && failure.kind != MB_CERR_OVERFLOW && failure.kind != MB_CERR_DIV_BY_ZERO) {
            ce_set_err(env, failure.kind, failure.span, failure.message);
            return false;
        }
        if (overflow_add || overflow_sub || overflow_mul) {
            /* Recover the low bits using the same width as the checked operation. */
            if (!ok && !eval_int_binop(env, op, lhs, rhs, true, span, &result)) { return false; }
            *out = cval_pair(env->arena, result, mb_cval_bool(!ok));
        } else if (saturating) {
            if (ok) {
                *out = result;
            } else {
                bool rhs_negative = (rhs.kind == MB_CVAL_I64 && rhs.v.i64 < 0) ||
                                    (rhs.kind == MB_CVAL_I128 && i128_is_neg(rhs.v.i128));
                bool lower = sign ? (mul ? negative != rhs_negative : negative) : sub;
                MbU128 bound = sign ? sign_bit : mb_u128_from_u64(0u);
                if (!lower) { bound = u128_sub_wrap(bound, mb_u128_from_u64(1u), NULL); }
                *out = integer_builtin_value(bound, lhs.int_prim, width, sign);
            }
        } else {
            *out = integer_builtin_option(env, ok ? &result : NULL);
        }
        return true;
    }
    if (mb_str_eq_cstr(method, "checked_shl") || mb_str_eq_cstr(method, "checked_shr")) {
        MbConstVal result;
        if (rhs.v.u64 >= width) {
            *out = integer_builtin_option(env, NULL);
            return true;
        }
        if (!eval_int_binop(env, mb_str_eq_cstr(method, "checked_shl") ? MB_BIN_SHL : MB_BIN_SHR,
                            lhs, rhs, false, span, &result)) return false;
        *out = integer_builtin_option(env, &result);
        return true;
    }
    if (mb_str_eq_cstr(method, "checked_neg")) {
        MbConstVal result;
        if ((!sign && (raw.hi != 0u || raw.lo != 0u)) ||
            (sign && mb_u128_cmp(raw, sign_bit) == 0)) {
            *out = integer_builtin_option(env, NULL);
            return true;
        }
        result = integer_builtin_value(u128_neg_wrap(raw), lhs.int_prim, width, sign);
        *out = integer_builtin_option(env, &result);
        return true;
    }
    if (mb_str_eq_cstr(method, "abs") || mb_str_eq_cstr(method, "unsigned_abs")) {
        bool unsigned_result = mb_str_eq_cstr(method, "unsigned_abs");
        if (!sign) {
            ce_set_err(env, MB_CERR_TYPE_MISMATCH, span, "abs and unsigned_abs require a signed integer");
            return false;
        }
        if (!unsigned_result && mb_u128_cmp(raw, sign_bit) == 0) {
            ce_set_err(env, MB_CERR_OVERFLOW, span, "signed abs overflow (MIN)");
            return false;
        }
        if (negative) raw = u128_neg_wrap(raw);
        *out = integer_builtin_value(raw, unsigned_result ? mb_integer_sign_prim(lhs.int_prim, false) : lhs.int_prim,
                                     width, !unsigned_result);
        return true;
    }
    if (mb_str_eq_cstr(method, "abs_diff")) {
        MbU128 other = integer_builtin_bits(&rhs, width);
        bool other_negative = sign && ((other.hi & sign_bit.hi) != 0u || (other.lo & sign_bit.lo) != 0u);
        bool less = negative != other_negative ? negative : mb_u128_cmp(raw, other) < 0;
        raw = less ? u128_sub_wrap(other, raw, NULL) : u128_sub_wrap(raw, other, NULL);
        *out = integer_builtin_value(raw, mb_integer_sign_prim(lhs.int_prim, false), width, false);
        return true;
    }
    if (mb_str_eq_cstr(method, "next_power_of_two") || mb_str_eq_cstr(method, "checked_next_power_of_two")) {
        bool checked = mb_str_eq_cstr(method, "checked_next_power_of_two");
        MbU128 power = mb_u128_from_u64(1u);
        unsigned bit = 0u;
        if (sign) {
            ce_set_err(env, MB_CERR_TYPE_MISMATCH, span, "next_power_of_two requires an unsigned integer");
            return false;
        }
        while (mb_u128_cmp(power, raw) < 0) {
            bit += 1u;
            if (bit >= width) {
                if (checked) {
                    *out = integer_builtin_option(env, NULL);
                    return true;
                }
                ce_set_err(env, MB_CERR_OVERFLOW, span, "next_power_of_two overflow");
                return false;
            }
            power = u128_shl_bits(power, 1u);
        }
        MbConstVal result = integer_builtin_value(power, lhs.int_prim, width, false);
        *out = checked ? integer_builtin_option(env, &result) : result;
        return true;
    }
    if (mb_str_eq_cstr(method, "ilog2")) {
        unsigned log = 0u;
        if (negative || (raw.hi == 0u && raw.lo == 0u)) {
            ce_set_err(env, MB_CERR_OVERFLOW, span, "ilog2 requires a positive integer");
            return false;
        }
        while (raw.hi != 0u || raw.lo > 1u) {
            raw = u128_shr_bits(raw, 1u);
            log += 1u;
        }
        *out = mb_cval_u64(log, MB_PRIM_U32);
        return true;
    }
    if (mb_str_eq_cstr(method, "to_le_bytes") || mb_str_eq_cstr(method, "to_be_bytes") ||
        mb_str_eq_cstr(method, "to_ne_bytes")) {
        MbConstVal elems[16];
        size_t len = width / 8u;
        bool little = mb_str_eq_cstr(method, "to_le_bytes") ||
                      (mb_str_eq_cstr(method, "to_ne_bytes") && integer_builtin_native_little_endian());
        for (i = 0u; i < len; i += 1u) {
            unsigned shift = (unsigned)(little ? i : len - 1u - i) * 8u;
            MbU128 byte = u128_shr_bits(raw, shift);
            elems[i] = mb_cval_u64(byte.lo & UINT8_MAX, MB_PRIM_U8);
        }
        *out = mb_cval_array(env->arena, elems, len);
        return true;
    }
    if (mb_str_eq_cstr(method, "rotate_left") || mb_str_eq_cstr(method, "rotate_right")) {
        unsigned shift = (unsigned)(rhs.v.u64 % width);
        if (shift != 0u) {
            MbU128 a;
            MbU128 b;
            if (mb_str_eq_cstr(method, "rotate_left")) {
                a = u128_shl_bits(raw, shift);
                b = u128_shr_bits(raw, width - shift);
            } else {
                a = u128_shr_bits(raw, shift);
                b = u128_shl_bits(raw, width - shift);
            }
            raw = mb_u128_make(a.hi | b.hi, a.lo | b.lo);
        }
    } else {
        MbU128 reversed = mb_u128_from_u64(0u);
        unsigned unit = mb_str_eq_cstr(method, "swap_bytes") ? 8u : 1u;
        unsigned bit;
        uint64_t mask = unit == 8u ? UINT8_MAX : 1u;
        for (bit = 0u; bit < width; bit += unit) {
            MbU128 part = u128_shr_bits(raw, bit);
            reversed = u128_shl_bits(reversed, unit);
            reversed.lo |= part.lo & mask;
        }
        raw = reversed;
    }
    *out = integer_builtin_value(raw, lhs.int_prim, width, sign);
    return true;
}

static bool is_mut_slice_method(MbStr method) {
    return mb_str_eq_cstr(method, "each_mut") ||
           mb_str_eq_cstr(method, "as_mut_slice") || mb_str_eq_cstr(method, "split_at_mut") ||
           mb_str_eq_cstr(method, "split_at_mut_checked") || mb_str_eq_cstr(method, "first_chunk_mut") ||
           mb_str_eq_cstr(method, "last_chunk_mut") || mb_str_eq_cstr(method, "split_first_chunk_mut") ||
           mb_str_eq_cstr(method, "split_last_chunk_mut") ||
           mb_str_eq_cstr(method, "as_chunks_mut") || mb_str_eq_cstr(method, "as_rchunks_mut") ||
           mb_str_eq_cstr(method, "first_mut") || mb_str_eq_cstr(method, "last_mut") ||
           mb_str_eq_cstr(method, "get_mut") || mb_str_eq_cstr(method, "split_first_mut") ||
           mb_str_eq_cstr(method, "split_last_mut") || mb_str_eq_cstr(method, "copy_from_slice") ||
           mb_str_eq_cstr(method, "swap");
}

static MbConstVal cval_subseq(
    MbArena *arena, const MbConstVal *val, size_t start, size_t end, bool live
) {
    size_t len = end - start;
    if (val->kind == MB_CVAL_STR || val->kind == MB_CVAL_BYTES) {
        MbConstVal out = *val;
        if (start != 0u) {
            out.v.str.ptr += start;
        }
        out.v.str.len = len;
        return out;
    }
    if (live) {
        MbConstVal *elems = val->v.arr.elems;
        return mb_cval_mut_slice(start == 0u ? elems : elems + start, len);
    }
    {
        MbConstVal out = mb_cval_array(arena, NULL, len);
        for (size_t i = 0u; i < len; i += 1u) {
            out.v.arr.elems[i] = cval_deep_clone(arena, &val->v.arr.elems[start + i]);
        }
        return out;
    }
}

static bool utf8_boundary(MbStr value, size_t idx) {
    return idx == 0u || idx == value.len ||
           (idx < value.len && ((unsigned char)value.ptr[idx] & 0xC0u) != 0x80u);
}

static MbConstVal cval_option(MbArena *arena, const MbConstVal *payload) {
    MbStr name = mb_str_from_cstr("Option");
    return payload == NULL ? mb_cval_enum_unit(name, mb_str_from_cstr("None"), 0) :
           mb_cval_enum_tuple(arena, name, mb_str_from_cstr("Some"), 1, payload, 1u);
}

static bool eval_nonzero_ctor(MbConstEnv *env, MbStr name, bool checked,
                              MbConstVal value, MbSpan span, MbConstVal *out) {
    MbU128 bits;
    MbConstVal wrapped;
    MbConstField field = { mb_str_from_cstr("value"), &value };
    if (!cval_is_int(&value)) {
        ce_set_err(env, MB_CERR_TYPE_MISMATCH, span, "NonZero requires an integer");
        return false;
    }
    bits = integer_builtin_bits(&value, prim_bit_width(value.int_prim, env->ptr_size));
    if (bits.lo == 0u && bits.hi == 0u) {
        if (!checked) {
            ce_set_err(env, MB_CERR_NON_CONST_EXPR, span, "NonZero::new_unchecked received zero");
            return false;
        }
        *out = cval_option(env->arena, NULL);
        return true;
    }
    wrapped = mb_cval_struct(env->arena, name, &field, 1u, false);
    *out = checked ? cval_option(env->arena, &wrapped) : wrapped;
    return true;
}

static bool cval_has_affix(const MbConstVal *val, const MbConstVal *needle, bool suffix) {
    size_t len = cval_seq_len(val);
    size_t n = cval_seq_len(needle);
    size_t offset;
    if (n > len) {
        return false;
    }
    if (n == 0u) {
        return true;
    }
    offset = suffix ? len - n : 0u;
    if (val->kind == MB_CVAL_STR || (val->kind == MB_CVAL_BYTES && needle->kind == MB_CVAL_BYTES)) {
        return memcmp(val->v.str.ptr + offset, needle->v.str.ptr, n) == 0;
    }
    for (size_t i = 0u; i < n; i += 1u) {
        MbConstVal lhs = cval_slice_elem(val, offset + i);
        MbConstVal rhs = cval_slice_elem(needle, i);
        if (!mb_cval_eq(&lhs, &rhs)) {
            return false;
        }
    }
    return true;
}

static bool eval_const_generic_arg(MbConstEnv *env, const MbType *arg, MbSpan span, MbConstVal *out) {
    MbExpr ident = {0};
    MbFlow flow = {0};
    const MbExpr *value;
    if (arg->kind == MB_TY_CONST_VAL) {
        value = arg->array_len_expr;
        if (value == NULL) {
            *out = arg->const_is_bool ? mb_cval_bool(arg->array_len != 0u) :
                   mb_cval_u64(arg->array_len, MB_PRIM_NONE);
            return true;
        }
    } else if (arg->kind == MB_TY_NAMED || arg->kind == MB_TY_TYPE_PARAM) {
        ident.kind = arg->path_seg_count > 1u ? MB_EXPR_PATH : MB_EXPR_IDENT;
        ident.name = arg->name;
        ident.path_segs = arg->path_segs;
        ident.path_seg_count = arg->path_seg_count;
        ident.span = span;
        value = &ident;
    } else {
        ce_set_err(env, MB_CERR_TYPE_MISMATCH, span, "expected const generic argument");
        return false;
    }
    if (!eval_expr_flow(env, value, MB_PRIM_NONE, out, &flow)) { return false; }
    if (flow.kind != MB_FLOW_NONE) {
        ce_set_err(env, MB_CERR_INVALID_FLOW, span, "control flow in const generic argument");
        return false;
    }
    return true;
}

static bool eval_sequence_method(
    MbConstEnv *env, const MbConstVal *recv, const MbExpr *expr, const MbConstVal *args, MbConstVal *out
) {
    MbStr method = expr->name;
    MbSpan span = expr->span;
    size_t arg_count = expr->arg_count;
    size_t len = cval_seq_len(recv);
    bool is_str = recv->kind == MB_CVAL_STR;
    bool mut = is_mut_slice_method(method);
    bool checked_split = mb_str_eq_cstr(method, "split_at_checked") ||
                         mb_str_eq_cstr(method, "split_at_mut_checked");
    uint64_t idx;
    if (mut && recv->kind != MB_CVAL_MUT_SLICE) {
        return false;
    }
    if (!is_str && arg_count == 0u && expr->type_arg_count == 0u &&
        (mb_str_eq_cstr(method, "each_ref") || mb_str_eq_cstr(method, "each_mut"))) {
        if (len > env->max_array_elems) {
            ce_set_err(env, MB_CERR_LIMIT_EXCEEDED, span, "const reference array length exceeds limit");
            return false;
        }
        *out = mb_cval_array(env->arena, NULL, len);
        for (size_t i = 0u; i < len; ++i) {
            if (!ce_tick(env, span)) { return false; }
            if (mut) {
                out->v.arr.elems[i] = mb_cval_mut_ref_ptr(&recv->v.arr.elems[i]);
            } else {
                MbConstVal elem = cval_slice_elem(recv, i);
                out->v.arr.elems[i] = cval_deep_clone(env->arena, &elem);
            }
        }
        return true;
    }
    if (arg_count == 0u) {
        bool split_first = mb_str_eq_cstr(method, "split_first_chunk") || mb_str_eq_cstr(method, "split_first_chunk_mut");
        bool split_last = mb_str_eq_cstr(method, "split_last_chunk") || mb_str_eq_cstr(method, "split_last_chunk_mut");
        bool first_chunk = split_first || mb_str_eq_cstr(method, "first_chunk") || mb_str_eq_cstr(method, "first_chunk_mut");
        bool last_chunk = split_last || mb_str_eq_cstr(method, "last_chunk") || mb_str_eq_cstr(method, "last_chunk_mut");
        bool as_rchunks = mb_str_eq_cstr(method, "as_rchunks") || mb_str_eq_cstr(method, "as_rchunks_mut");
        if (!is_str && (first_chunk || last_chunk || as_rchunks ||
                        mb_str_eq_cstr(method, "as_chunks") || mb_str_eq_cstr(method, "as_chunks_mut"))) {
            uint64_t width;
            if (expr->rt_method == MB_RT_SLICE_FIRST_CHUNK || expr->rt_method == MB_RT_SLICE_LAST_CHUNK ||
                expr->rt_method == MB_RT_SLICE_SPLIT_FIRST_CHUNK || expr->rt_method == MB_RT_SLICE_SPLIT_LAST_CHUNK ||
                expr->rt_method == MB_RT_SLICE_AS_CHUNKS) {
                width = expr->resolved_array_len;
            } else {
                /* A const fn template may be evaluated before method resolution. */
                MbConstVal arg;
                if (expr->type_arg_count != 1u || expr->type_args == NULL || expr->type_args[0] == NULL) {
                    ce_set_err(env, MB_CERR_TYPE_MISMATCH, span, "missing const chunk length");
                    return false;
                }
                if (!eval_const_generic_arg(env, expr->type_args[0], span, &arg)) { return false; }
                if ((arg.int_prim != MB_PRIM_NONE && arg.int_prim != MB_PRIM_USIZE) ||
                    !mb_cval_as_u64(&arg, &width) || (env->ptr_size == 4u && width > UINT32_MAX)) {
                    ce_set_err(env, MB_CERR_TYPE_MISMATCH, span, "chunk length must be a usize");
                    return false;
                }
            }
            if (first_chunk || last_chunk) {
                if (width > (uint64_t)len) {
                    *out = cval_option(env->arena, NULL);
                } else {
                    size_t cut = last_chunk ? len - (size_t)width : (size_t)width;
                    MbConstVal payload;
                    if (split_first || split_last) {
                        payload = cval_pair(env->arena, cval_subseq(env->arena, recv, 0u, cut, mut),
                                            cval_subseq(env->arena, recv, cut, len, mut));
                    } else {
                        payload = cval_subseq(env->arena, recv, last_chunk ? cut : 0u, last_chunk ? len : cut, mut);
                    }
                    *out = cval_option(env->arena, &payload);
                }
                return true;
            }
            if (width == 0u) {
                ce_set_err(env, MB_CERR_INDEX_OUT_OF_BOUNDS, span, as_rchunks
                           ? "as_rchunks requires a nonzero chunk length" : "as_chunks requires a nonzero chunk length");
                return false;
            }
            size_t count = (size_t)((uint64_t)len / width);
            if (count > env->max_array_elems) {
                ce_set_err(env, MB_CERR_LIMIT_EXCEEDED, span, "const chunk count exceeds limit");
                return false;
            }
            MbConstVal chunks = mb_cval_array(env->arena, NULL, count);
            size_t prefix = as_rchunks ? (size_t)((uint64_t)len % width) : 0u;
            size_t start = prefix;
            for (size_t i = 0u; i < count; ++i) {
                if (!ce_tick(env, span)) { return false; }
                chunks.v.arr.elems[i] = cval_subseq(env->arena, recv, start, start + (size_t)width, mut);
                start += (size_t)width;
            }
            if (mut) { chunks.kind = MB_CVAL_MUT_SLICE; }
            *out = as_rchunks
                ? cval_pair(env->arena, cval_subseq(env->arena, recv, 0u, prefix, mut), chunks)
                : cval_pair(env->arena, chunks, cval_subseq(env->arena, recv, start, len, mut));
            return true;
        }
        if (mb_str_eq_cstr(method, "len")) {
            *out = mb_cval_u64((uint64_t)len, MB_PRIM_USIZE);
            return true;
        }
        if (mb_str_eq_cstr(method, "is_empty")) {
            *out = mb_cval_bool(len == 0u);
            return true;
        }
        if (mb_str_eq_cstr(method, "trim_ascii") || mb_str_eq_cstr(method, "trim_ascii_start") ||
            mb_str_eq_cstr(method, "trim_ascii_end")) {
            size_t lo = 0u, hi = len;
            for (unsigned side = 0u; side < 2u; ++side) {
                bool front = side == 0u;
                if (mb_str_eq_cstr(method, front ? "trim_ascii_end" : "trim_ascii_start")) { continue; }
                while (lo < hi) {
                    size_t at = front ? lo : hi - 1u;
                    uint64_t byte;
                    if (!ce_tick(env, span)) { return false; }
                    if (is_str || recv->kind == MB_CVAL_BYTES) {
                        byte = (unsigned char)recv->v.str.ptr[at];
                    } else {
                        const MbConstVal *elem = &recv->v.arr.elems[at];
                        if ((elem->int_prim != MB_PRIM_U8 && elem->int_prim != MB_PRIM_NONE) ||
                            !mb_cval_as_u64(elem, &byte) || byte > UINT8_MAX) {
                            ce_set_err(env, MB_CERR_TYPE_MISMATCH, span, "trim_ascii requires str or [u8]");
                            return false;
                        }
                    }
                    if (!ce_ascii_whitespace(byte)) { break; }
                    if (front) { ++lo; } else { --hi; }
                }
            }
            *out = cval_subseq(env->arena, recv, lo, hi, false);
            return true;
        }
        if (is_str && mb_str_eq_cstr(method, "as_bytes")) {
            *out = mb_cval_bytes(recv->v.str);
            return true;
        }
        if (is_str && mb_str_eq_cstr(method, "as_str")) {
            *out = *recv;
            return true;
        }
        if (!is_str && mb_str_eq_cstr(method, "as_mut_slice")) {
            *out = *recv;
            return true;
        }
        if (!is_str && (mb_str_eq_cstr(method, "as_slice") || mb_str_eq_cstr(method, "as_bytes"))) {
            *out = recv->kind == MB_CVAL_MUT_SLICE
                       ? cval_subseq(env->arena, recv, 0u, len, false) : *recv;
            return true;
        }
    }
    bool boundary = is_str && (mb_str_eq_cstr(method, "is_char_boundary") ||
                               mb_str_eq_cstr(method, "floor_char_boundary") ||
                               mb_str_eq_cstr(method, "ceil_char_boundary"));
    if (arg_count == 1u &&
        (boundary || checked_split || mb_str_eq_cstr(method, "split_at") || mb_str_eq_cstr(method, "split_at_mut"))) {
        if ((args[0].int_prim != MB_PRIM_NONE && args[0].int_prim != MB_PRIM_USIZE) ||
            !mb_cval_as_u64(&args[0], &idx) || (env->ptr_size == 4u && idx > UINT32_MAX)) {
            ce_set_err(env, MB_CERR_TYPE_MISMATCH, span, boundary ? "character boundary requires a usize index" :
                                                                  "split_at requires a usize index");
            return false;
        }
        if (boundary) {
            if (mb_str_eq_cstr(method, "is_char_boundary")) {
                *out = mb_cval_bool(idx <= len && utf8_boundary(recv->v.str, (size_t)idx));
            } else {
                bool floor = mb_str_eq_cstr(method, "floor_char_boundary");
                size_t at = idx < len ? (size_t)idx : len;
                while (!utf8_boundary(recv->v.str, at)) {
                    if (!ce_tick(env, span)) { return false; }
                    if (floor) { --at; } else { ++at; }
                }
                *out = mb_cval_u64(at, MB_PRIM_USIZE);
            }
            return true;
        }
        if (idx > (uint64_t)len || (is_str && !utf8_boundary(recv->v.str, (size_t)idx))) {
            if (checked_split) { *out = cval_option(env->arena, NULL); return true; }
            ce_set_err(env, MB_CERR_INDEX_OUT_OF_BOUNDS, span, "invalid split_at boundary");
            return false;
        }
        MbConstVal pair = cval_pair(env->arena, cval_subseq(env->arena, recv, 0u, (size_t)idx, mut),
                                   cval_subseq(env->arena, recv, (size_t)idx, len, mut));
        *out = checked_split ? cval_option(env->arena, &pair) : pair;
        return true;
    }
    if (arg_count == 1u) {
        bool suffix = mb_str_eq_cstr(method, "ends_with") || mb_str_eq_cstr(method, "strip_suffix");
        bool strip = mb_str_eq_cstr(method, "strip_prefix") || mb_str_eq_cstr(method, "strip_suffix");
        if (suffix || strip || mb_str_eq_cstr(method, "starts_with")) {
            MbConstVal arg = args[0];
            const MbConstVal *needle = cval_auto_deref(env, &arg);
            bool found;
            if (needle == NULL || (is_str ? needle->kind != MB_CVAL_STR : !cval_is_slice(needle))) {
                ce_set_err(env, MB_CERR_TYPE_MISMATCH, span, "invalid prefix or suffix argument");
                return false;
            }
            found = cval_has_affix(recv, needle, suffix);
            if (!strip) {
                *out = mb_cval_bool(found);
            } else if (found) {
                size_t n = cval_seq_len(needle);
                MbConstVal rest = cval_subseq(env->arena, recv, suffix ? 0u : n,
                                              suffix ? len - n : len, false);
                *out = cval_option(env->arena, &rest);
            } else {
                *out = cval_option(env->arena, NULL);
            }
            return true;
        }
    }
    if (!is_str) {
        bool last = mb_str_eq_cstr(method, "last") || mb_str_eq_cstr(method, "last_mut") ||
                    mb_str_eq_cstr(method, "split_last") || mb_str_eq_cstr(method, "split_last_mut");
        bool split = mb_str_eq_cstr(method, "split_first") || mb_str_eq_cstr(method, "split_first_mut") ||
                     mb_str_eq_cstr(method, "split_last") || mb_str_eq_cstr(method, "split_last_mut");
        bool first = mb_str_eq_cstr(method, "first") || mb_str_eq_cstr(method, "first_mut");
        bool get = arg_count == 1u && (mb_str_eq_cstr(method, "get") || mb_str_eq_cstr(method, "get_mut"));
        if ((arg_count == 0u && (first || last || split)) || get) {
            idx = last && len > 0u ? (uint64_t)(len - 1u) : 0u;
            if (get && !mb_cval_as_u64(&args[0], &idx)) {
                ce_set_err(env, MB_CERR_TYPE_MISMATCH, span, "slice get expects an integer index");
                return false;
            }
            if (idx >= (uint64_t)len) {
                *out = cval_option(env->arena, NULL);
            } else {
                MbConstVal elem = mut ? mb_cval_mut_ref_ptr(&recv->v.arr.elems[(size_t)idx]) :
                                  cval_slice_elem(recv, (size_t)idx);
                if (!mut) {
                    elem = cval_deep_clone(env->arena, &elem);
                }
                if (split) {
                    MbConstVal rest = cval_subseq(env->arena, recv, last ? 0u : 1u, last ? len - 1u : len, mut);
                    elem = cval_pair(env->arena, elem, rest);
                }
                *out = cval_option(env->arena, &elem);
            }
            return true;
        }
        if (arg_count == 1u && mb_str_eq_cstr(method, "copy_from_slice")) {
            MbConstVal arg = args[0];
            const MbConstVal *src = cval_auto_deref(env, &arg);
            if (src == NULL || !cval_is_slice(src) || cval_seq_len(src) != len) {
                ce_set_err(env, MB_CERR_TYPE_MISMATCH, span, "copy_from_slice requires slices of equal lengths");
                return false;
            }
            if (src->kind == MB_CVAL_BYTES) {
                for (size_t i = 0u; i < len; i += 1u) {
                    recv->v.arr.elems[i] = cval_slice_elem(src, i);
                }
            } else if (len != 0u) {
                MbConstVal copy = cval_subseq(env->arena, src, 0u, len, false);
                memcpy(recv->v.arr.elems, copy.v.arr.elems, len * sizeof(MbConstVal));
            }
            *out = mb_cval_unit();
            return true;
        }
        if (arg_count == 2u && mb_str_eq_cstr(method, "swap")) {
            uint64_t other;
            MbConstVal tmp;
            if (!mb_cval_as_u64(&args[0], &idx) || !mb_cval_as_u64(&args[1], &other) ||
                idx >= (uint64_t)len || other >= (uint64_t)len) {
                ce_set_err(env, MB_CERR_INDEX_OUT_OF_BOUNDS, span, "swap index out of bounds");
                return false;
            }
            tmp = recv->v.arr.elems[(size_t)idx];
            recv->v.arr.elems[(size_t)idx] = recv->v.arr.elems[(size_t)other];
            recv->v.arr.elems[(size_t)other] = tmp;
            *out = mb_cval_unit();
            return true;
        }
    }
    return false;
}

static bool eval_option_result_method(
    MbConstEnv *env, const MbConstVal *recv, MbStr method, const MbConstVal *args,
    size_t arg_count, MbSpan span, MbConstVal *out
) {
    MbStr name = recv->v.en.enum_name;
    bool option = mb_str_eq_cstr(name, "Option") ||
                  (name.len > 8u && memcmp(name.ptr, "Option__", 8u) == 0);
    bool present;
    if (!option && !mb_str_eq_cstr(name, "Result") &&
        !(name.len > 8u && memcmp(name.ptr, "Result__", 8u) == 0)) {
        return false;
    }
    present = mb_str_eq_cstr(recv->v.en.variant_name, option ? "Some" : "Ok");
    if (arg_count == 0u) {
        if (mb_str_eq_cstr(method, option ? "is_some" : "is_ok")) {
            *out = mb_cval_bool(present);
            return true;
        }
        if (mb_str_eq_cstr(method, option ? "is_none" : "is_err")) {
            *out = mb_cval_bool(!present);
            return true;
        }
    }
    if ((arg_count == 0u && mb_str_eq_cstr(method, "unwrap")) ||
        (arg_count == 1u && (mb_str_eq_cstr(method, "expect") || mb_str_eq_cstr(method, "unwrap_or")))) {
        if (present && recv->v.en.tuple_count == 1u) {
            *out = cval_deep_clone(env->arena, &recv->v.en.tuple_vals[0]);
            return true;
        }
        if (arg_count == 1u && mb_str_eq_cstr(method, "unwrap_or")) {
            *out = cval_deep_clone(env->arena, &args[0]);
            return true;
        }
        if (arg_count == 1u && args[0].kind == MB_CVAL_STR) {
            ce_set_err_named(env, MB_CERR_NON_CONST_EXPR, span, "const expect failed: ", args[0].v.str);
        } else {
            ce_set_err(env, MB_CERR_NON_CONST_EXPR, span, "const unwrap failed");
        }
    }
    return false;
}

static bool eval_integer_from_str_radix(
    MbConstEnv *env, const MbExpr *expr, const MbConstVal *text, const MbConstVal *base, MbConstVal *out
) {
    MbPrimKind pk = expr->rt_extra_ty->prim;
    unsigned width = prim_bit_width(pk, env->ptr_size);
    bool sign = prim_is_signed_int(pk);
    bool negative = false;
    uint64_t radix;
    uint8_t error = 0u;
    size_t at = 0u;
    MbU128 acc = mb_u128_from_u64(0u);
    MbU128 limit;
    MbConstVal payload;
    if (text->kind != MB_CVAL_STR || !mb_cval_as_u64(base, &radix) || radix < 2u || radix > 36u) {
        ce_set_err(env, MB_CERR_TYPE_MISMATCH, expr->span, "from_str_radix requires a string and radix in 2..=36");
        return false;
    }
    if (text->v.str.len == 0u) { error = 1u; }
    else if (text->v.str.ptr[0] == '+' || (sign && text->v.str.ptr[0] == '-')) {
        negative = text->v.str.ptr[0] == '-';
        at = 1u;
        if (at == text->v.str.len) { error = 2u; }
    }
    if (sign) {
        limit = u128_shl_bits(mb_u128_from_u64(1u), width - 1u);
        if (!negative) { limit = u128_sub_wrap(limit, mb_u128_from_u64(1u), NULL); }
    } else {
        limit = width == 128u ? mb_u128_make(UINT64_MAX, UINT64_MAX) : mb_u128_from_u64(u64_mask_bits(width));
    }
    for (; error == 0u && at < text->v.str.len; ++at) {
        unsigned char c = (unsigned char)text->v.str.ptr[at];
        uint32_t digit = c >= '0' && c <= '9' ? (uint32_t)(c - '0') :
                         c >= 'a' && c <= 'z' ? (uint32_t)(c - 'a') + 10u :
                         c >= 'A' && c <= 'Z' ? (uint32_t)(c - 'A') + 10u : 36u;
        MbU128 next;
        if (!ce_tick(env, expr->span)) { return false; }
        if (digit >= radix) { error = 2u; break; }
        if (!mb_u128_checked_mul(acc, mb_u128_from_u64(radix), &next) ||
            !mb_u128_checked_add(next, mb_u128_from_u64(digit), &next) || mb_u128_cmp(next, limit) > 0) {
            error = negative ? 4u : 3u;
            break;
        }
        acc = next;
    }
    if (error == 0u) {
        payload = integer_builtin_value(negative ? u128_neg_wrap(acc) : acc, pk, width, sign);
    } else {
        MbConstVal kind = mb_cval_u64(error, MB_PRIM_U8);
        MbConstField field = {mb_str_from_cstr("_invalid_integer"), &kind};
        payload = mb_cval_struct(env->arena, mb_str_from_cstr("MbParseIntError"), &field, 1u, false);
    }
    *out = mb_cval_enum_tuple(env->arena, expr->resolved_ty->name,
        mb_str_from_cstr(error == 0u ? "Ok" : "Err"), error == 0u ? 0 : 1, &payload, 1u);
    return true;
}

static bool eval_builtin_method(
    MbConstEnv *env,
    const MbConstVal *recv,
    const MbExpr *expr,
    const MbConstVal *args,
    MbConstVal *out
) {
    MbStr method = expr->name;
    size_t arg_count = expr->arg_count;
    MbSpan span = expr->span;
    bool integer_handled = false;
    MbStr nonzero = mb_str_empty();
    if (expr->rt_method == MB_RT_NONZERO_CHECKED_ADD) {
        /* Resolution already projected the receiver to its integer field. */
        if (env->resolved_program == NULL || expr->resolved_struct_idx < 0 ||
            (size_t)expr->resolved_struct_idx >= env->resolved_program->struct_count) {
            ce_set_err(env, MB_CERR_TYPE_MISMATCH, span, "missing NonZero checked_add type");
            return false;
        }
        nonzero = env->resolved_program->structs[expr->resolved_struct_idx]->name;
    } else if (recv->kind == MB_CVAL_STRUCT &&
               (mb_str_eq_cstr(method, "checked_add") || (arg_count == 0u && mb_str_eq_cstr(method, "get"))) &&
               recv->v.st.type_name.len >= 7u && memcmp(recv->v.st.type_name.ptr, "NonZero", 7u) == 0 &&
               recv->v.st.field_count == 1u && mb_str_eq_cstr(recv->v.st.fields[0].name, "value")) {
        const MbItem *td = find_scoped_type_def(env, recv->v.st.type_name);
        if (expr->rt_method == MB_RT_CELL_GET || (td != NULL && td->format_as_field)) {
            nonzero = recv->v.st.type_name;
            recv = recv->v.st.fields[0].val;
            if (mb_str_eq_cstr(method, "get")) {
                *out = *recv;
                return true;
            }
        }
    }
    if (cval_is_int(recv) && !int_storage_matches_prim(recv)) {
        ce_set_err(env, MB_CERR_TYPE_MISMATCH, span, "integer storage does not match primitive width");
        return false;
    }
    if (!eval_integer_builtin_method(env, recv, method, args, arg_count, span, out, &integer_handled)) {
        return false;
    }
    if (integer_handled) {
        /* Preserve None on overflow. The checked constructor rejects zero. */
        if (nonzero.len != 0u && out->kind == MB_CVAL_ENUM && out->v.en.tuple_count == 1u) {
            return eval_nonzero_ctor(env, nonzero, true, out->v.en.tuple_vals[0], span, out);
        }
        return true;
    }
    if ((recv->kind == MB_CVAL_STR || cval_is_slice(recv)) &&
        eval_sequence_method(env, recv, expr, args, out)) {
        return true;
    }
    if (env->last_err.kind != MB_CERR_NONE) {
        return false;
    }
    if (recv->kind == MB_CVAL_ENUM &&
        eval_option_result_method(env, recv, method, args, arg_count, span, out)) {
        return true;
    }
    if (cval_is_int(recv)) {
        if (mb_str_eq_cstr(method, "wrapping_add") && arg_count == 1u) {
            return eval_int_binop(env, MB_BIN_ADD, *recv, args[0], true, span, out);
        }
        if (mb_str_eq_cstr(method, "wrapping_sub") && arg_count == 1u) {
            return eval_int_binop(env, MB_BIN_SUB, *recv, args[0], true, span, out);
        }
        if (mb_str_eq_cstr(method, "wrapping_mul") && arg_count == 1u) {
            return eval_int_binop(env, MB_BIN_MUL, *recv, args[0], true, span, out);
        }
        if (mb_str_eq_cstr(method, "wrapping_shl") && arg_count == 1u) {
            return eval_int_binop(env, MB_BIN_SHL, *recv, args[0], true, span, out);
        }
        if (mb_str_eq_cstr(method, "wrapping_shr") && arg_count == 1u) {
            return eval_int_binop(env, MB_BIN_SHR, *recv, args[0], true, span, out);
        }
        if (mb_str_eq_cstr(method, "wrapping_neg") && arg_count == 0u) {
            MbConstVal zero = (recv->kind == MB_CVAL_U128)
                                  ? mb_cval_u128(mb_u128_from_u64(0u))
                                  : ((recv->kind == MB_CVAL_I128)
                                         ? mb_cval_i128(mb_i128_from_i64(0))
                                         : ((recv->kind == MB_CVAL_I64)
                                                ? mb_cval_i64(0, recv->int_prim)
                                                : mb_cval_u64(0u, recv->int_prim)));
            return eval_int_binop(env, MB_BIN_SUB, zero, *recv, true, span, out);
        }
        if (arg_count == 0u) {
            unsigned width = prim_bit_width(recv->int_prim, env->ptr_size);
            MbU128 bits = integer_builtin_bits(recv, width);
            bool leading = mb_str_eq_cstr(method, "leading_zeros") || mb_str_eq_cstr(method, "leading_ones");
            bool trailing = mb_str_eq_cstr(method, "trailing_zeros") || mb_str_eq_cstr(method, "trailing_ones");
            if (leading || trailing) {
                unsigned count = 0u;
                bool ones = mb_str_eq_cstr(method, "leading_ones") || mb_str_eq_cstr(method, "trailing_ones");
                while (count < width) {
                    unsigned bit = leading ? width - count - 1u : count;
                    uint64_t word = bit < 64u ? bits.lo : bits.hi;
                    if (((word >> (bit % 64u)) & 1u) != (ones ? 1u : 0u)) { break; }
                    ++count;
                }
                *out = mb_cval_u64(count, MB_PRIM_U32);
                return true;
            }
            if (mb_str_eq_cstr(method, "count_ones")) {
                *out = mb_cval_u64(count_ones_u64(bits.hi) + count_ones_u64(bits.lo), MB_PRIM_U32);
                return true;
            }
            if (mb_str_eq_cstr(method, "is_power_of_two") &&
                (recv->kind == MB_CVAL_U64 || recv->kind == MB_CVAL_U128)) {
                *out = mb_cval_bool(count_ones_u64(bits.hi) + count_ones_u64(bits.lo) == 1u);
                return true;
            }
        }
        if ((mb_str_eq_cstr(method, "min") || mb_str_eq_cstr(method, "max")) && arg_count == 1u) {
            MbConstVal cmp_res;
            if (!eval_int_binop(env, MB_BIN_LT, *recv, args[0], false, span, &cmp_res)) {
                return false;
            }
            if (mb_str_eq_cstr(method, "min")) {
                *out = cmp_res.v.b ? *recv : args[0];
            } else {
                *out = cmp_res.v.b ? args[0] : *recv;
            }
            return true;
        }
    }
    return false;
}

/* =========================================================================
 * Call execution for registered const fn
 * ========================================================================= */

static bool eval_const_fn_item(
    MbConstEnv *env,
    const MbItem *fn_item,
    const MbConstVal *args,
    size_t arg_count,
    MbSpan call_span,
    MbConstVal *out
) {
    size_t saved_local_base;
    size_t saved_local_count;
    size_t saved_scope_depth;
    size_t i;
    MbFlow flow;
    MbConstVal ret_val;
    MbPrimKind ret_prim = MB_PRIM_NONE;

    if (fn_item == NULL || fn_item->body == NULL) {
        ce_set_err(env, MB_CERR_UNKNOWN_FN, call_span, "const fn has no body");
        return false;
    }
    if ((arg_count != 0u && args == NULL) || (fn_item->param_count != 0u && fn_item->params == NULL)) {
        ce_set_err(env, MB_CERR_ARITY_MISMATCH, call_span, "missing const fn arguments or parameters");
        return false;
    }
    /* This evaluator's call frame contains only explicit arguments. Even an
     * unused hidden parameter may invoke a provider at the call site. */
    if (fn_item->using_count != 0u || fn_item->resolved_self_drop_with != NULL) {
        ce_set_err(env, MB_CERR_NON_CONST_EXPR, call_span,
                   "cannot evaluate a function requiring a using provider at compile time");
        return false;
    }
    for (i = 0u; i < fn_item->param_count; ++i) {
        if (fn_item->params[i].resolved_drop_with != NULL) {
            ce_set_err(env, MB_CERR_NON_CONST_EXPR, call_span,
                       "cannot perform contextual parameter teardown at compile time");
            return false;
        }
    }
    if (!ce_tick(env, call_span)) {
        return false;
    }
    if (env->cur_call_depth >= env->max_call_depth) {
        ce_set_err(env, MB_CERR_RECURSION_LIMIT, call_span, "const fn recursion depth limit exceeded");
        return false;
    }
    size_t has_self = (fn_item->self_kind != MB_SELF_NONE) ? 1u : 0u;
    if (arg_count != fn_item->param_count + has_self) {
        ce_set_err(env, MB_CERR_ARITY_MISMATCH, call_span, "const fn argument count mismatch");
        return false;
    }

    if (fn_item->ret_ty != NULL && fn_item->ret_ty->kind == MB_TY_PRIM) {
        ret_prim = fn_item->ret_ty->prim;
    }

    saved_local_base = env->local_base;
    saved_local_count = env->local_count;
    saved_scope_depth = env->scope_depth;

    env->local_base = env->local_count;
    env->scope_depth += 1u;
    env->cur_call_depth += 1u;

    if (has_self != 0u) {
        push_local(env, mb_str_from_cstr("self"), args[0], fn_item->self_kind != MB_SELF_REF, true);
    }

    for (i = 0u; i < fn_item->param_count; i += 1u) {
        MbConstVal arg_v = args[i + has_self];
        if (fn_item->params[i].ty != NULL && fn_item->params[i].ty->kind == MB_TY_PRIM) {
            if (!coerce_val_to_prim(env, &arg_v, fn_item->params[i].ty->prim, call_span, &arg_v)) {
                env->cur_call_depth -= 1u;
                env->local_count = saved_local_count;
                env->local_base = saved_local_base;
                env->scope_depth = saved_scope_depth;
                return false;
            }
        }
        push_local(env, fn_item->params[i].name, arg_v, fn_item->params[i].is_mut, true);
    }

    memset(&flow, 0, sizeof(flow));
    ret_val = mb_cval_unit();
    if (!eval_expr_flow(env, fn_item->body, ret_prim, &ret_val, &flow)) {
        env->cur_call_depth -= 1u;
        env->local_count = saved_local_count;
        env->local_base = saved_local_base;
        env->scope_depth = saved_scope_depth;
        return false;
    }

    env->cur_call_depth -= 1u;
    env->local_count = saved_local_count;
    env->local_base = saved_local_base;
    env->scope_depth = saved_scope_depth;

    if (flow.kind == MB_FLOW_RETURN) {
        ret_val = flow.has_val ? flow.val : mb_cval_unit();
    } else if (flow.kind != MB_FLOW_NONE) {
        ce_set_err(env, MB_CERR_INVALID_FLOW, call_span, "uncaught break/continue escaped const fn");
        return false;
    }

    if (ret_prim != MB_PRIM_NONE && ret_prim != MB_PRIM_UNIT) {
        if (!coerce_val_to_prim(env, &ret_val, ret_prim, call_span, &ret_val)) {
            return false;
        }
    }
    *out = ret_val;
    return true;
}

static bool push_call_generic_scope(
    MbConstEnv *env, const MbItem *fn_item, MbType *const *targs, size_t targ_count,
    MbSpan span, bool *pushed
) {
    MbConstBinding *const_binds;
    MbTypeBinding *type_binds;
    size_t const_count = 0u;
    size_t type_count = 0u;
    *pushed = false;
    if (targ_count == 0u) {
        return true;
    }
    if (targ_count > fn_item->generic_count) {
        ce_set_err(env, MB_CERR_ARITY_MISMATCH, span, "too many const fn generic arguments");
        return false;
    }
    const_binds = (MbConstBinding *)mb_arena_alloc_array(env->arena, targ_count, sizeof(*const_binds), 8u);
    type_binds = (MbTypeBinding *)mb_arena_alloc_array(env->arena, targ_count, sizeof(*type_binds), 8u);
    for (size_t i = 0u; i < targ_count; i += 1u) {
        const MbType *arg = targs[i];
        const MbGenericParam *param = &fn_item->generics[i];
        if (arg == NULL) {
            ce_set_err(env, MB_CERR_TYPE_MISMATCH, span, "missing const fn generic argument");
            return false;
        }
        if (param->is_const) {
            MbConstVal val;
            if (!eval_const_generic_arg(env, arg, span, &val)) { return false; }
            if (param->const_ty != NULL && param->const_ty->kind == MB_TY_PRIM &&
                !coerce_val_to_prim(env, &val, param->const_ty->prim, span, &val)) {
                return false;
            }
            const_binds[const_count].name = param->name;
            const_binds[const_count].val = val;
            const_count += 1u;
        } else {
            const MbType *bound = NULL;
            if (arg->kind == MB_TY_TYPE_PARAM || (arg->kind == MB_TY_NAMED && arg->path_seg_count <= 1u)) {
                bound = lookup_type_param(env, arg->name);
            }
            type_binds[type_count].name = param->name;
            type_binds[type_count].ty = bound != NULL ? bound : arg;
            type_count += 1u;
        }
    }
    *pushed = mb_const_env_push_generic_scope(env, type_binds, type_count, const_binds, const_count);
    return *pushed;
}

static bool eval_registered_const_call(
    MbConstEnv *env, const MbConstFnRec *rec, const MbExpr *site, const MbExpr *generic_site,
    const MbConstVal *args, size_t arg_count, MbConstVal *out
) {
    const MbItem *item = rec->fn_item;
    MbStr saved_impl = env->cur_impl_type;
    MbStr saved_scope = env->cur_scope_prefix;
    MbStr owner = rec->owner_type;
    MbStr scope = fn_definition_scope(rec);
    bool pushed = false;
    bool ok;
    if (item->generic_count > 0u &&
        !push_call_generic_scope(env, item, generic_site->type_args, generic_site->type_arg_count,
                                 site->span, &pushed)) {
        return false;
    }
    if (scope.len > 0u) {
        env->cur_scope_prefix = scope;
    }
    env->cur_impl_type = owner;
    ok = eval_const_fn_item(env, item, args, arg_count, site->span, out);
    env->cur_impl_type = saved_impl;
    env->cur_scope_prefix = saved_scope;
    if (pushed) {
        mb_const_env_pop_generic_scope(env);
    }
    return ok;
}

static bool resolved_const_fn(const MbConstEnv *env, const MbExpr *site, MbConstFnRec *rec) {
    const MbResolvedProgram *prog = env->resolved_program;
    const MbItem *fn;
    if (prog == NULL || site->resolved_fn_idx < 0 ||
        (size_t)site->resolved_fn_idx >= prog->fn_count) {
        return false;
    }
    fn = prog->fns[site->resolved_fn_idx];
    if (!fn->is_const_fn) {
        return false;
    }
    *rec = (MbConstFnRec){ fn->name, fn->impl_type, fn };
    return true;
}

static const MbItem *resolved_const_enum(const MbConstEnv *env, const MbExpr *expr) {
    const MbResolvedProgram *prog = env->resolved_program;
    const MbItem *en;
    if (prog == NULL || expr->resolved_enum_idx < 0 || expr->resolved_variant_idx < 0 ||
        (size_t)expr->resolved_enum_idx >= prog->enum_count) {
        return NULL;
    }
    en = prog->enums[expr->resolved_enum_idx];
    return (size_t)expr->resolved_variant_idx < en->variant_count ? en : NULL;
}

/* =========================================================================
 * Mutable place resolution for assignments (x = v, a[i] = v, s.f = v)
 * ========================================================================= */

/* Project through a mutable reference even when its binding is immutable.
 * Local handles are resolved after recursive evaluation, which may grow locals. */
static bool eval_range_index(
    MbConstEnv *env, const MbExpr *range, const MbConstVal *base, MbConstVal *out, MbFlow *flow
);

static bool resolve_place(
    MbConstEnv *env, const MbExpr *lhs, bool projection, bool assignment, MbConstMutRef *out_ref
) {
    MbConstMutRef base_ref;
    MbConstVal *base;
    if (lhs == NULL) {
        return false;
    }
    if (lhs->kind == MB_EXPR_IDENT) {
        MbConstLocal *loc = lookup_local(env, lhs->name);
        if (loc == NULL) {
            return false;
        }
        if (!loc->is_mut && !(assignment && !loc->is_init) &&
            !(projection && (loc->val.kind == MB_CVAL_MUT_REF || loc->val.kind == MB_CVAL_MUT_SLICE))) {
            if (assignment) {
                ce_set_err_named(env, MB_CERR_IMMUTABLE_ASSIGN, lhs->span,
                                 "cannot assign to immutable local: ", lhs->name);
            }
            return false;
        }
        if (!loc->is_init && (!assignment || projection)) {
            ce_set_err_named(env, MB_CERR_UNKNOWN_IDENT, lhs->span, "use of uninitialized local: ", lhs->name);
            return false;
        }
        *out_ref = mb_cval_mut_ref_local((size_t)(loc - env->locals)).v.mut_ref;
        return true;
    }
    if (lhs->kind == MB_EXPR_UNARY && lhs->un_op == MB_UN_DEREF) {
        MbConstVal inner;
        MbFlow flow = {0};
        if (!eval_expr_flow(env, lhs->lhs, MB_PRIM_NONE, &inner, &flow)) {
            return false;
        }
        if (flow.kind != MB_FLOW_NONE) {
            ce_set_err(env, MB_CERR_INVALID_FLOW, lhs->span, "control flow escaped mutable place");
            return false;
        }
        if (inner.kind == MB_CVAL_MUT_REF) {
            *out_ref = inner.v.mut_ref;
            return true;
        }
        if (inner.kind == MB_CVAL_MUT_SLICE && (projection || assignment)) {
            base = (MbConstVal *)mb_arena_alloc(env->arena, sizeof(MbConstVal), 8u);
            *base = inner;
            *out_ref = mb_cval_mut_ref_ptr(base).v.mut_ref;
            return true;
        }
        return false;
    }
    if (lhs->kind != MB_EXPR_INDEX && lhs->kind != MB_EXPR_FIELD && lhs->kind != MB_EXPR_TUPLE_INDEX) {
        return false;
    }
    if (!resolve_place(env, lhs->lhs, true, assignment, &base_ref)) {
        return false;
    }
    if (lhs->kind == MB_EXPR_INDEX && lhs->rhs != NULL && lhs->rhs->kind != MB_EXPR_RANGE) {
        MbConstVal idx_v;
        MbFlow flow = {0};
        uint64_t idx;
        if (!eval_expr_flow(env, lhs->rhs, MB_PRIM_USIZE, &idx_v, &flow)) {
            return false;
        }
        if (flow.kind != MB_FLOW_NONE) {
            ce_set_err(env, MB_CERR_INVALID_FLOW, lhs->span, "control flow escaped mutable index");
            return false;
        }
        base = cval_auto_deref(env, mut_ref_target(env, base_ref));
        if (base == NULL || (base->kind != MB_CVAL_ARRAY && base->kind != MB_CVAL_MUT_SLICE)) {
            ce_set_err(env, MB_CERR_TYPE_MISMATCH, lhs->span, "cannot index-assign non-array");
            return false;
        }
        if (!mb_cval_as_u64(&idx_v, &idx) || idx >= (uint64_t)base->v.arr.len) {
            ce_set_err(env, MB_CERR_INDEX_OUT_OF_BOUNDS, lhs->span, "const array index out of bounds");
            return false;
        }
        *out_ref = mb_cval_mut_ref_ptr(&base->v.arr.elems[(size_t)idx]).v.mut_ref;
        return true;
    }
    if (lhs->kind == MB_EXPR_INDEX) {
        MbConstVal slice;
        MbConstVal *cell;
        MbFlow flow = {0};
        base = cval_auto_deref(env, mut_ref_target(env, base_ref));
        if (lhs->rhs == NULL || base == NULL ||
            (base->kind != MB_CVAL_ARRAY && base->kind != MB_CVAL_MUT_SLICE)) {
            return false;
        }
        slice = mb_cval_mut_slice(base->v.arr.elems, base->v.arr.len);
        if (!eval_range_index(env, lhs->rhs, &slice, &slice, &flow)) {
            return false;
        }
        if (flow.kind != MB_FLOW_NONE) {
            ce_set_err(env, MB_CERR_INVALID_FLOW, lhs->span, "control flow escaped mutable range index");
            return false;
        }
        cell = (MbConstVal *)mb_arena_alloc(env->arena, sizeof(MbConstVal), 8u);
        *cell = slice;
        *out_ref = mb_cval_mut_ref_ptr(cell).v.mut_ref;
        return true;
    }
    base = cval_auto_deref(env, mut_ref_target(env, base_ref));
    if (base == NULL || base->kind != MB_CVAL_STRUCT) {
        ce_set_err(env, MB_CERR_TYPE_MISMATCH, lhs->span, "cannot field-assign non-struct");
        return false;
    }
    if (lhs->kind == MB_EXPR_TUPLE_INDEX) {
        if ((size_t)lhs->tuple_idx >= base->v.st.field_count) {
            ce_set_err(env, MB_CERR_INDEX_OUT_OF_BOUNDS, lhs->span, "tuple index out of bounds");
            return false;
        }
        *out_ref = mb_cval_mut_ref_ptr(base->v.st.fields[lhs->tuple_idx].val).v.mut_ref;
        return true;
    }
    for (size_t i = 0u; i < base->v.st.field_count; i += 1u) {
        if (mb_str_eq(base->v.st.fields[i].name, lhs->name)) {
            *out_ref = mb_cval_mut_ref_ptr(base->v.st.fields[i].val).v.mut_ref;
            return true;
        }
    }
    ce_set_err_named(env, MB_CERR_UNKNOWN_FIELD, lhs->span, "unknown struct field in assignment: ", lhs->name);
    return false;
}

static bool resolve_mut_place_ref(MbConstEnv *env, const MbExpr *lhs, MbSpan span, MbConstMutRef *out_ref) {
    (void)span;
    return resolve_place(env, lhs, false, false, out_ref);
}

static MbConstVal *resolve_mut_place(MbConstEnv *env, const MbExpr *lhs, MbSpan span) {
    MbConstMutRef ref;
    if (resolve_place(env, lhs, false, true, &ref)) {
        if (ref.ptr == NULL && ref.local_idx < env->local_count) {
            env->locals[ref.local_idx].is_init = true;
        }
        return mut_ref_target(env, ref);
    }
    ce_set_err(env, MB_CERR_NON_CONST_EXPR, span, "unsupported assignment target in const context");
    return NULL;
}

static bool is_assign_binop(MbBinOp op, MbBinOp *compound_base) {
    switch (op) {
        case MB_BIN_ASSIGN:         return true;
        case MB_BIN_ADD_ASSIGN:     *compound_base = MB_BIN_ADD; return true;
        case MB_BIN_SUB_ASSIGN:     *compound_base = MB_BIN_SUB; return true;
        case MB_BIN_MUL_ASSIGN:     *compound_base = MB_BIN_MUL; return true;
        case MB_BIN_DIV_ASSIGN:     *compound_base = MB_BIN_DIV; return true;
        case MB_BIN_REM_ASSIGN:     *compound_base = MB_BIN_REM; return true;
        case MB_BIN_BIT_AND_ASSIGN: *compound_base = MB_BIN_BIT_AND; return true;
        case MB_BIN_BIT_OR_ASSIGN:  *compound_base = MB_BIN_BIT_OR; return true;
        case MB_BIN_BIT_XOR_ASSIGN: *compound_base = MB_BIN_BIT_XOR; return true;
        case MB_BIN_SHL_ASSIGN:     *compound_base = MB_BIN_SHL; return true;
        case MB_BIN_SHR_ASSIGN:     *compound_base = MB_BIN_SHR; return true;
        default:                    return false;
    }
}

/* =========================================================================
 * Core recursive expression evaluator
 * ========================================================================= */

static bool label_matches(MbStr loop_label, MbStr flow_label) {
    if (flow_label.len == 0u) {
        return true;
    }
    return mb_str_eq(loop_label, flow_label);
}

/* A failed bound evaluation must stop the match before another arm runs. */
static bool match_in_scope(MbConstEnv *env, const MbPat *pat, const MbConstVal *val,
                           bool *matched) {
    bool result = match_pat_rec(env, pat, val, true);
    if (env->last_err.kind != MB_CERR_NONE) {
        pop_scope_locals(env, env->scope_depth);
        env->scope_depth -= 1u;
        return false;
    }
    if (matched != NULL) { *matched = result; }
    return true;
}

static bool const_pattern_supported(MbConstEnv *env, const MbPat *pat) {
    if (pat == NULL) { return true; }
    if (pat->resolved_drop_with != NULL) {
        ce_set_err(env, MB_CERR_NON_CONST_EXPR, pat->span,
                   "cannot perform contextual pattern teardown at compile time");
        return false;
    }
    if (!const_pattern_supported(env, pat->inner)) { return false; }
    for (size_t i = 0u; i < pat->sub_pat_count; ++i) {
        if (!const_pattern_supported(env, pat->sub_pats[i])) { return false; }
    }
    for (size_t i = 0u; i < pat->field_pat_count; ++i) {
        if (!const_pattern_supported(env, pat->field_pats[i].pat)) { return false; }
    }
    return true;
}

static bool eval_stmt_flow(MbConstEnv *env, const MbStmt *st, MbFlow *flow) {
    MbConstVal init_v;
    MbPrimKind hint = MB_PRIM_NONE;
    if (st == NULL) {
        return true;
    }
    if (!ce_tick(env, st->span)) {
        return false;
    }
    if (st->resolved_drop_with != NULL) {
        ce_set_err(env, MB_CERR_NON_CONST_EXPR, st->span,
                   "cannot perform contextual teardown at compile time");
        return false;
    }
    switch (st->kind) {
        case MB_STMT_ITEM:
            return mb_const_env_register_item(env, st->item);
        case MB_STMT_EXPR: {
            MbConstVal ignored;
            return eval_expr_flow(env, st->expr, MB_PRIM_NONE, &ignored, flow);
        }
        case MB_STMT_LET: {
            if (st->ty != NULL && st->ty->kind == MB_TY_PRIM) {
                hint = st->ty->prim;
            }
            if (st->init == NULL) {
                push_local(env, st->name, mb_cval_unit(), st->is_mut, false);
                return true;
            }
            if (!eval_expr_flow(env, st->init, hint, &init_v, flow)) {
                return false;
            }
            if (flow->kind != MB_FLOW_NONE) {
                return true;
            }
            if (hint != MB_PRIM_NONE && hint != MB_PRIM_UNIT) {
                if (!coerce_val_to_prim(env, &init_v, hint, st->span, &init_v)) {
                    return false;
                }
            }
            if (st->pat != NULL) {
                size_t saved = env->local_count;
                bool matched;
                if (!const_pattern_supported(env, st->pat)) { return false; }
                matched = match_pat_rec(env, st->pat, &init_v, true);
                if (!matched || env->last_err.kind != MB_CERR_NONE) {
                    env->local_count = saved;
                    if (env->last_err.kind != MB_CERR_NONE) { return false; }
                    if (st->else_branch != NULL) {
                        MbConstVal ignored;
                        return eval_expr_flow(env, st->else_branch, MB_PRIM_NONE, &ignored, flow);
                    }
                    ce_set_err(env, MB_CERR_MATCH_NON_EXHAUSTIVE, st->span, "let pattern failed to match");
                    return false;
                }
                return true;
            }
            push_local(env, st->name, init_v, st->is_mut, true);
            return true;
        }
    }
    return false;
}

static bool cval_valid_utf8(MbStr text, size_t *valid_up_to, size_t *error_len) {
    size_t i = 0u;
    while (i < text.len) {
        size_t start = i;
        unsigned lead = (unsigned char)text.ptr[i++];
        unsigned lower = 0x80u;
        unsigned upper = 0xbfu;
        size_t continuation;
        if (lead < 0x80u) {
            continue;
        }
        if (lead >= 0xc2u && lead <= 0xdfu) {
            continuation = 1u;
        } else if (lead >= 0xe0u && lead <= 0xefu) {
            continuation = 2u;
            if (lead == 0xe0u) { lower = 0xa0u; }
            if (lead == 0xedu) { upper = 0x9fu; }
        } else if (lead >= 0xf0u && lead <= 0xf4u) {
            continuation = 3u;
            if (lead == 0xf0u) { lower = 0x90u; }
            if (lead == 0xf4u) { upper = 0x8fu; }
        } else {
            *valid_up_to = start;
            *error_len = 1u;
            return false;
        }
        do {
            unsigned byte;
            if (i == text.len) {
                *valid_up_to = start;
                *error_len = 0u;
                return false;
            }
            byte = (unsigned char)text.ptr[i];
            if (byte < lower || byte > upper) {
                *valid_up_to = start;
                *error_len = i - start;
                return false;
            }
            i += 1u;
            lower = 0x80u;
            upper = 0xbfu;
        } while (--continuation != 0u);
    }
    return true;
}

static bool eval_from_utf8(
    MbConstEnv *env, const MbConstVal *bytes, bool checked, MbSpan span, MbConstVal *out
) {
    MbStr text;
    MbConstVal payload;
    size_t valid_up_to;
    size_t error_len;
    if (!cval_is_slice(bytes)) {
        ce_set_err(env, MB_CERR_TYPE_MISMATCH, span, "from_utf8 expects a byte slice");
        return false;
    }
    if (bytes->kind == MB_CVAL_BYTES) {
        text = bytes->v.str;
    } else {
        size_t len = bytes->v.arr.len;
        unsigned char *buf = (unsigned char *)mb_arena_alloc(env->arena, len + 1u, 1u);
        size_t i;
        for (i = 0u; i < len; i += 1u) {
            uint64_t byte;
            if (!mb_cval_as_u64(&bytes->v.arr.elems[i], &byte) || byte > UINT8_MAX) {
                ce_set_err(env, MB_CERR_TYPE_MISMATCH, span, "from_utf8 expects a byte slice");
                return false;
            }
            buf[i] = (unsigned char)byte;
        }
        buf[len] = 0u;
        text = (MbStr){ (const char *)buf, len };
    }
    if (!checked) {
        *out = mb_cval_str(text);
    } else if (cval_valid_utf8(text, &valid_up_to, &error_len)) {
        payload = mb_cval_str(text);
        *out = mb_cval_enum_tuple(env->arena, mb_str_from_cstr("Result"), mb_str_from_cstr("Ok"), 0, &payload, 1u);
    } else {
        MbConstVal valid = mb_cval_u64((uint64_t)valid_up_to, MB_PRIM_USIZE);
        MbConstVal len = mb_cval_u64((uint64_t)error_len, MB_PRIM_USIZE);
        MbConstField fields[] = {
            { mb_str_from_cstr("valid_up_to"), &valid },
            { mb_str_from_cstr("error_len"), &len }
        };
        payload = mb_cval_struct(env->arena, mb_str_from_cstr("MbUtf8Error"), fields, 2u, false);
        *out = mb_cval_enum_tuple(env->arena, mb_str_from_cstr("Result"), mb_str_from_cstr("Err"), 1, &payload, 1u);
    }
    return true;
}

static MbConstVal reflect_const_id(MbArena *arena, uint64_t id) {
    MbConstVal hash = mb_cval_u64(id, MB_PRIM_U64);
    MbConstField field = { mb_str_from_cstr("hash"), &hash };
    return mb_cval_struct(arena, mb_str_from_cstr("MbTypeId"), &field, 1u, false);
}

MbStr mb_reflect_field_name(MbArena *arena, const MbItem *def, const MbVariantDecl *variant, size_t index) {
    if (variant != NULL ? variant->kind == MB_VAR_TUPLE : def->is_tuple_struct) {
        MbStrBuf buf;
        MbStr name;
        mb_strbuf_init(&buf);
        mb_strbuf_push_u64(&buf, (uint64_t)index);
        name = mb_arena_copy_str(arena, mb_strbuf_as_str(&buf));
        mb_strbuf_free(&buf);
        return name;
    }
    return variant == NULL ? def->fields[index].name : variant->fields[index].name;
}

static bool reflect_field_offset(MbConstEnv *env, const MbReflectType *type,
                                 const MbVariantDecl *variant, size_t index, uint64_t *offset) {
    MbTypeLayout layout;
    if (variant == NULL) {
        if (type->ty->kind == MB_TY_TUPLE) {
            if (!mb_const_layout_of_type(env, type->ty, &layout)) { return false; }
        } else if (!compute_struct_layout(env, type->definition, type->ty->name, &layout)) {
            return false;
        }
        *offset = layout.fields[index].offset;
        return true;
    }
    return compute_enum_layout(env, type->definition, type->ty->name, &layout, variant, index, offset);
}

static uint64_t reflect_hash_uint(uint64_t hash, uint64_t value) {
    size_t i;
    for (i = 0u; i < 8u; i += 1u) {
        hash ^= value & UINT64_C(255);
        hash *= UINT64_C(1099511628211);
        value >>= 8u;
    }
    return hash;
}

static uint64_t reflect_hash_type(uint64_t hash, const MbType *ty) {
    size_t i;
    if (ty == NULL) { return reflect_hash_uint(hash, UINT64_MAX); }
    hash = reflect_hash_uint(hash, (uint64_t)ty->kind);
    switch (ty->kind) {
        case MB_TY_INFER:
            return hash;
        case MB_TY_PRIM:
            return reflect_hash_uint(hash, (uint64_t)ty->prim);
        case MB_TY_NAMED:
        case MB_TY_TYPE_PARAM:
        case MB_TY_ASSOC_PROJ:
        case MB_TY_DYN_TRAIT:
        case MB_TY_IMPL_TRAIT:
            hash = reflect_hash_uint(hash, (uint64_t)ty->name.len);
            for (i = 0u; i < ty->name.len; i += 1u) {
                hash ^= (uint64_t)(uint8_t)ty->name.ptr[i];
                hash *= UINT64_C(1099511628211);
            }
            return reflect_hash_type(hash, ty->inner);
        case MB_TY_REF:
        case MB_TY_RAW_PTR:
        case MB_TY_SLICE:
            return reflect_hash_type(reflect_hash_uint(hash, ty->is_mut ? 1u : 0u), ty->inner);
        case MB_TY_ARRAY:
            return reflect_hash_type(reflect_hash_uint(hash, ty->array_len), ty->inner);
        case MB_TY_CONST_VAL:
            return reflect_hash_uint(reflect_hash_uint(hash, ty->const_is_bool ? 1u : 0u), ty->array_len);
        case MB_TY_TUPLE:
        case MB_TY_FN_PTR:
            hash = reflect_hash_uint(hash, (uint64_t)ty->type_arg_count);
            for (i = 0u; i < ty->type_arg_count; i += 1u) {
                hash = reflect_hash_type(hash, ty->type_args[i]);
            }
            return reflect_hash_type(hash, ty->inner);
    }
    return hash;
}

uint64_t mb_reflect_type_id(const MbType *ty) {
    return reflect_hash_type(UINT64_C(14695981039346656037), ty);
}

static bool eval_reflect_method(
    MbConstEnv *env, const MbExpr *expr, const MbConstVal *recv, const MbConstVal *args, MbConstVal *out
) {
    const MbReflectType *type = NULL;
    const MbItem *def;
    const MbVariantDecl *variant = NULL;
    uint64_t hash;
    uint64_t variant_index;
    uint64_t field_index;
    uint64_t offset;
    size_t count = 0u;
    size_t i;
    if (expr->rt_method >= MB_RT_REFLECT_OFFSET && expr->rt_method <= MB_RT_REFLECT_FIELD_ID) {
        if (recv->kind == MB_CVAL_STRUCT && recv->v.st.field_count == 3u) {
            size_t field = expr->rt_method == MB_RT_REFLECT_OFFSET ? 0u :
                           expr->rt_method == MB_RT_REFLECT_FIELD_ID ? 1u : 2u;
            *out = *recv->v.st.fields[field].val;
            return true;
        }
    } else if (recv->kind == MB_CVAL_STRUCT && recv->v.st.field_count == 1u &&
               mb_cval_as_u64(recv->v.st.fields[0].val, &hash)) {
        for (i = 0u; i < env->reflect_type_count; i += 1u) {
            if (env->reflect_types[i].id == hash) {
                type = &env->reflect_types[i];
                break;
            }
        }
        if (type == NULL) {
            ce_set_err(env, MB_CERR_UNKNOWN_LAYOUT, expr->span, "unknown reflected type ID");
            return false;
        }
        def = type->definition;
        if (expr->rt_method == MB_RT_REFLECT_VARIANTS) {
            size_t variants = def != NULL && type->ty->is_enum_ty ? def->variant_count : 0u;
            *out = mb_cval_u64((uint64_t)variants, MB_PRIM_USIZE);
            return true;
        }
        if (mb_cval_as_u64(&args[0], &variant_index)) {
            if (def != NULL) {
                if (type->ty->is_enum_ty && variant_index < (uint64_t)def->variant_count) {
                    variant = &def->variants[(size_t)variant_index];
                    count = variant->kind == MB_VAR_TUPLE ? variant->tuple_count : variant->field_count;
                } else if (!type->ty->is_enum_ty && variant_index == 0u) {
                    count = def->field_count;
                }
            }
            if (expr->rt_method == MB_RT_REFLECT_FIELDS) {
                *out = mb_cval_u64((uint64_t)count, MB_PRIM_USIZE);
                return true;
            }
            if (mb_cval_as_u64(&args[1], &field_index) && field_index < (uint64_t)count) {
                size_t fi = (size_t)field_index;
                const MbType *field_ty = variant == NULL ? def->fields[fi].ty :
                    variant->kind == MB_VAR_TUPLE ? variant->tuple_tys[fi] : variant->fields[fi].ty;
                MbConstVal field_id = reflect_const_id(env->arena, mb_reflect_type_id(field_ty));
                MbConstVal field_name = mb_cval_str(mb_reflect_field_name(env->arena, def, variant, fi));
                MbConstVal field_offset;
                MbConstField fields[] = {
                    { mb_str_from_cstr("offset"), &field_offset },
                    { mb_str_from_cstr("type_id"), &field_id },
                    { mb_str_from_cstr("name"), &field_name }
                };
                if (!reflect_field_offset(env, type, variant, fi, &offset)) { return false; }
                field_offset = mb_cval_u64(offset, MB_PRIM_USIZE);
                *out = mb_cval_struct(env->arena, mb_str_from_cstr("MbTypeInfoField"), fields, 3u, false);
                return true;
            }
            ce_set_err(env, MB_CERR_INDEX_OUT_OF_BOUNDS, expr->span, "reflected field index out of bounds");
            return false;
        }
    }
    ce_set_err(env, MB_CERR_TYPE_MISMATCH, expr->span, "invalid operands for reflected type query");
    return false;
}

static bool eval_layout_intrinsic_call(
    MbConstEnv *env,
    const MbExpr *expr,
    MbConstVal *out,
    MbFlow *flow,
    bool *handled
) {
    MbType sequence = {0};
    bool is_size_of = false;
    bool is_align_of = false;
    bool is_offset_of = false;
    const MbType *target_ty = NULL;
    MbStr field_name = mb_str_empty();

    *handled = false;
    if (expr->rt_method == MB_RT_MEM_SIZE_OF) {
        is_size_of = true;
        target_ty = (expr->rt_extra_ty != NULL)
                        ? expr->rt_extra_ty
                        : ((expr->callee != NULL && expr->callee->type_arg_count == 1u)
                               ? expr->callee->type_args[0]
                               : NULL);
    } else if (expr->rt_method == MB_RT_MEM_ALIGN_OF) {
        is_align_of = true;
        target_ty = (expr->rt_extra_ty != NULL)
                        ? expr->rt_extra_ty
                        : ((expr->callee != NULL && expr->callee->type_arg_count == 1u)
                               ? expr->callee->type_args[0]
                               : NULL);
    } else if (expr->rt_method == MB_RT_MEM_OFFSET_OF) {
        is_offset_of = true;
        target_ty = (expr->rt_extra_ty != NULL)
                        ? expr->rt_extra_ty
                        : ((expr->callee != NULL && expr->callee->type_arg_count == 1u)
                               ? expr->callee->type_args[0]
                               : NULL);
        field_name = expr->rt_name;
    } else if (expr->callee != NULL) {
        MbStr cname = mb_str_empty();
        if (expr->callee->kind == MB_EXPR_IDENT) {
            cname = expr->callee->name;
        } else if (expr->callee->kind == MB_EXPR_PATH && expr->callee->path_seg_count > 0u) {
            cname = expr->callee->path_segs[expr->callee->path_seg_count - 1u];
        }
        if (expr->callee->type_arg_count == 1u) {
            if (mb_str_eq_cstr(cname, "size_of") && expr->arg_count == 0u) {
                is_size_of = true;
                target_ty = expr->callee->type_args[0];
            } else if (mb_str_eq_cstr(cname, "align_of") && expr->arg_count == 0u) {
                is_align_of = true;
                target_ty = expr->callee->type_args[0];
            } else if ((mb_str_eq_cstr(cname, "__mb_offset_of") || mb_str_eq_cstr(cname, "offset_of")) &&
                       expr->arg_count == 1u && expr->args[0] != NULL &&
                       expr->args[0]->kind == MB_EXPR_STR) {
                is_offset_of = true;
                target_ty = expr->callee->type_args[0];
                field_name = expr->args[0]->str_val;
            }
        }
    }

    if (!is_size_of && !is_align_of && !is_offset_of) {
        return true;
    }
    *handled = true;
    if (target_ty == NULL) {
        ce_set_err(env, MB_CERR_UNKNOWN_LAYOUT, expr->span, "layout intrinsic missing target type argument");
        return false;
    }
    if ((is_size_of || is_align_of) && expr->arg_count == 1u) {
        /* *_of_val measures the referent. A slice argument carries its
         * length, whereas a reference to a slice reference measures the pair. */
        const MbType *arg = expr->args[0]->resolved_ty;
        MbConstVal val;
        if (!eval_expr_flow(env, expr->args[0], MB_PRIM_NONE, &val, flow)) { return false; }
        if (flow->kind != MB_FLOW_NONE) { return true; }
        if (target_ty->kind == MB_TY_PRIM && target_ty->prim == MB_PRIM_STR && val.kind == MB_CVAL_STR) {
            *out = mb_cval_u64(is_size_of ? (uint64_t)val.v.str.len : 1u, MB_PRIM_USIZE);
            return true;
        }
        if (target_ty->kind == MB_TY_SLICE &&
            (target_ty->is_unsized_slice || (arg != NULL && arg->kind == MB_TY_SLICE))) {
            if (!cval_is_slice(&val)) {
                ce_set_err(env, MB_CERR_UNKNOWN_LAYOUT, expr->span, "slice length unavailable for value layout");
                return false;
            }
            sequence.kind = MB_TY_ARRAY;
            sequence.span = expr->span;
            sequence.inner = target_ty->inner;
            sequence.array_len = (uint64_t)cval_seq_len(&val);
            target_ty = &sequence;
        }
    }
    if (is_size_of) {
        uint64_t sz = 0u;
        if (!mb_const_size_of(env, target_ty, &sz)) {
            return false;
        }
        *out = mb_cval_u64(sz, MB_PRIM_USIZE);
        return true;
    }
    if (is_align_of) {
        uint64_t al = 0u;
        if (!mb_const_align_of(env, target_ty, &al)) {
            return false;
        }
        *out = mb_cval_u64(al, MB_PRIM_USIZE);
        return true;
    }
    {
        uint64_t off = 0u;
        if (!mb_const_offset_of(env, target_ty, field_name, &off)) {
            return false;
        }
        *out = mb_cval_u64(off, MB_PRIM_USIZE);
        return true;
    }
}

static bool eval_range_index(
    MbConstEnv *env, const MbExpr *range, const MbConstVal *base, MbConstVal *out, MbFlow *flow
) {
    MbConstVal bound;
    uint64_t start = 0u;
    uint64_t end;
    size_t len;
    if (base->kind != MB_CVAL_STR && !cval_is_slice(base)) {
        ce_set_err(env, MB_CERR_TYPE_MISMATCH, range->span, "range index requires a string or slice");
        return false;
    }
    len = cval_seq_len(base);
    end = (uint64_t)len;
    if (range->lhs != NULL) {
        if (!eval_expr_flow(env, range->lhs, MB_PRIM_USIZE, &bound, flow)) {
            return false;
        }
        if (flow->kind != MB_FLOW_NONE) {
            return true;
        }
        if (!mb_cval_as_u64(&bound, &start)) {
            ce_set_err(env, MB_CERR_INDEX_OUT_OF_BOUNDS, range->span, "invalid range start");
            return false;
        }
    }
    if (range->rhs != NULL) {
        if (!eval_expr_flow(env, range->rhs, MB_PRIM_USIZE, &bound, flow)) {
            return false;
        }
        if (flow->kind != MB_FLOW_NONE) {
            return true;
        }
        if (!mb_cval_as_u64(&bound, &end) || (range->range_inclusive && end >= (uint64_t)len)) {
            ce_set_err(env, MB_CERR_INDEX_OUT_OF_BOUNDS, range->span, "invalid range end");
            return false;
        }
        if (range->range_inclusive) {
            end += 1u;
        }
    }
    if (start > end || end > (uint64_t)len ||
        (base->kind == MB_CVAL_STR &&
         (!utf8_boundary(base->v.str, (size_t)start) || !utf8_boundary(base->v.str, (size_t)end)))) {
        ce_set_err(env, MB_CERR_INDEX_OUT_OF_BOUNDS, range->span, "invalid slice range");
        return false;
    }
    *out = cval_subseq(env->arena, base, (size_t)start, (size_t)end, base->kind == MB_CVAL_MUT_SLICE);
    return true;
}

static const MbExpr *unwrap_const_refs(const MbExpr *expr) {
    while (expr != NULL && expr->kind == MB_EXPR_UNARY &&
           (expr->un_op == MB_UN_REF || expr->un_op == MB_UN_REF_MUT)) {
        expr = expr->lhs;
    }
    return expr;
}

/* Length does not require materializing (or evaluating) the elements. */
static bool eval_syntax_len(MbConstEnv *env, const MbExpr *expr, uint64_t *len, bool *handled) {
    expr = unwrap_const_refs(expr);
    *handled = false;
    if (expr == NULL) {
        return true;
    }
    if (expr->kind == MB_EXPR_ARRAY_LIT) {
        *handled = true;
        if (expr->is_array_repeat) {
            *len = expr->repeat_count;
            if (expr->repeat_count_expr != NULL) {
                return mb_const_eval_array_len(env, expr->repeat_count_expr, len);
            }
        } else {
            *len = (uint64_t)expr->elem_count;
        }
    } else if (expr->kind == MB_EXPR_STR || expr->kind == MB_EXPR_BYTE_STR) {
        *handled = true;
        *len = (uint64_t)expr->str_val.len;
    }
    return true;
}

static bool eval_const_initializer_len(
    MbConstEnv *env, const MbExpr *expr, uint64_t *len, bool *handled
) {
    MbConstItemRec *rec = find_expr_const_rec(env, unwrap_const_refs(expr));
    MbStr saved_scope = env->cur_scope_prefix;
    MbStr saved_impl = env->cur_impl_type;
    MbStr name;
    MbConstEvalState state;
    bool ok;
    *handled = false;
    if (rec == NULL || rec->expr == NULL || rec->state == MB_CEVAL_EVALUATING) {
        return true;
    }
    name = rec->name;
    state = rec->state;
    rec->state = MB_CEVAL_EVALUATING;
    set_const_definition_scope(env, rec);
    ok = eval_syntax_len(env, rec->expr, len, handled);
    find_const_rec(env, name)->state = state;
    env->cur_scope_prefix = saved_scope;
    env->cur_impl_type = saved_impl;
    return ok;
}

/* Match identifier evaluation's local and const-parameter shadowing. */
static MbConstVal *peek_ident_array(MbConstEnv *env, const MbExpr *expr) {
    MbConstLocal *local;
    MbConstItemRec *rec;
    MbConstVal *value;
    if (expr == NULL || expr->kind != MB_EXPR_IDENT) {
        return NULL;
    }
    local = lookup_local(env, expr->name);
    if (local != NULL) {
        value = local->is_init ? &local->val : NULL;
    } else {
        if (lookup_const_param(env, expr->name, NULL)) {
            return NULL;
        }
        rec = find_expr_const_rec(env, expr);
        if (rec == NULL || rec->state != MB_CEVAL_DONE ||
            lookup_const_param(env, rec->name, NULL)) {
            return NULL;
        }
        value = &rec->val;
    }
    value = cval_auto_deref(env, value);
    return value != NULL && value->kind == MB_CVAL_ARRAY ? value : NULL;
}

/* A lazy const can execute code. Borrow only across expressions that
 * cannot execute user code or write through an alias. */
static bool index_rhs_is_read_only(MbConstEnv *env, const MbExpr *expr, unsigned depth) {
    MbBinOp compound_op;
    MbConstItemRec *rec;
    if (expr == NULL || depth == 0u) {
        return false;
    }
    switch (expr->kind) {
        case MB_EXPR_UNIT:
        case MB_EXPR_INT:
        case MB_EXPR_BOOL:
        case MB_EXPR_CHAR:
        case MB_EXPR_STR:
        case MB_EXPR_BYTE_STR:
            return true;
        case MB_EXPR_IDENT:
            if (lookup_local(env, expr->name) != NULL || lookup_const_param(env, expr->name, NULL)) {
                return true;
            }
            rec = find_expr_const_rec(env, expr);
            return rec != NULL && rec->state == MB_CEVAL_DONE;
        case MB_EXPR_UNARY:
            return expr->un_op != MB_UN_REF_MUT &&
                   index_rhs_is_read_only(env, expr->lhs, depth - 1u);
        case MB_EXPR_CAST:
        case MB_EXPR_FIELD:
        case MB_EXPR_TUPLE_INDEX:
            return index_rhs_is_read_only(env, expr->lhs, depth - 1u);
        case MB_EXPR_BINARY:
            if (is_assign_binop(expr->bin_op, &compound_op)) {
                return false;
            }
            /* fall through */
        case MB_EXPR_INDEX:
            return index_rhs_is_read_only(env, expr->lhs, depth - 1u) &&
                   index_rhs_is_read_only(env, expr->rhs, depth - 1u);
        default:
            return false;
    }
}

static bool eval_expr_flow(
    MbConstEnv *env,
    const MbExpr *expr,
    MbPrimKind expected_prim,
    MbConstVal *out,
    MbFlow *flow
) {
    size_t i;
    if (env == NULL || expr == NULL || out == NULL || flow == NULL) {
        return false;
    }
    if (!ce_tick(env, expr->span)) {
        return false;
    }
    if ((expr->arg_count != 0u && expr->args == NULL) ||
        (expr->path_seg_count != 0u && expr->path_segs == NULL) ||
        (expr->type_arg_count != 0u && expr->type_args == NULL) ||
        (expr->elem_count != 0u && expr->elems == NULL) ||
        (expr->field_count != 0u && expr->fields == NULL)) {
        ce_set_err(env, MB_CERR_NON_CONST_EXPR, expr->span, "missing expression data");
        return false;
    }
    if (expr->resolved_using_arg_count != 0u || expr->container_init != NULL ||
        expr->resolved_drop_with != NULL) {
        ce_set_err(env, MB_CERR_NON_CONST_EXPR, expr->span,
                   "cannot evaluate a capability-dependent call at compile time");
        return false;
    }
    if ((expr->let_pat && !const_pattern_supported(env, expr->let_pat)) ||
        (expr->for_pat && !const_pattern_supported(env, expr->for_pat))) { return false; }
    if (env->resolved_program != NULL && expr->resolved_const_cval != NULL) {
        *out = cval_deep_clone(env->arena, (const MbConstVal *)expr->resolved_const_cval);
        return true;
    }

    switch (expr->kind) {
        case MB_EXPR_UNIT:
            *out = mb_cval_unit();
            return true;

        case MB_EXPR_BOOL:
            *out = mb_cval_bool(expr->bool_val);
            return true;

        case MB_EXPR_CHAR:
            *out = mb_cval_char(expr->char_val);
            return true;

        case MB_EXPR_STR:
            *out = mb_cval_str(expr->str_val);
            return true;

        case MB_EXPR_BYTE_STR:
            *out = mb_cval_bytes(expr->str_val);
            return true;

        case MB_EXPR_INT:
            return eval_integer_literal(env, expr, false, expected_prim, out);

        case MB_EXPR_IDENT: {
            MbConstLocal *loc = lookup_local(env, expr->name);
            MbConstItemRec *rec;
            if (loc != NULL) {
                if (!loc->is_init) {
                    ce_set_err_named(env, MB_CERR_UNKNOWN_IDENT, expr->span, "use of uninitialized local: ", expr->name);
                    return false;
                }
                *out = cval_deep_clone(env->arena, &loc->val);
                return true;
            }
            if (lookup_const_param(env, expr->name, out)) {
                return true;
            }
            rec = find_expr_const_rec(env, expr);
            if (rec != NULL) {
                return eval_const_item_internal(env, rec->name, out);
            }
            /* Check unit enum variants like None */
            if (mb_str_eq_cstr(expr->name, "None")) {
                *out = mb_cval_enum_unit(mb_str_from_cstr("Option"), mb_str_from_cstr("None"), 0);
                return true;
            }
            ce_set_err_named(env, MB_CERR_UNKNOWN_IDENT, expr->span, "unknown const identifier: ", expr->name);
            return false;
        }

        case MB_EXPR_PATH: {
            const MbItem *en = resolved_const_enum(env, expr);
            if (en != NULL) {
                const MbVariantDecl *vd = &en->variants[expr->resolved_variant_idx];
                *out = mb_cval_enum_unit(en->name, vd->name, expr->resolved_variant_idx);
                return true;
            }
            if (expr->path_seg_count == 0u) {
                MbConstItemRec *rec = find_expr_const_rec(env, expr);
                if (rec != NULL) {
                    return eval_const_item_internal(env, rec->name, out);
                }
                ce_set_err(env, MB_CERR_UNKNOWN_IDENT, expr->span, "empty path in const expression");
                return false;
            }
            if (expr->path_seg_count == 1u) {
                MbExpr id;
                memset(&id, 0, sizeof(id));
                id.kind = MB_EXPR_IDENT;
                id.span = expr->span;
                id.name = expr->path_segs[0];
                id.resolved_ident_c_name = expr->resolved_ident_c_name;
                return eval_expr_flow(env, &id, expected_prim, out, flow);
            }
            {
                MbStr head = expr->const_enum_owner.len > 0u ? expr->const_enum_owner :
                             expr->path_segs[expr->path_seg_count - 2u];
                MbStr tail = expr->path_segs[expr->path_seg_count - 1u];
                MbStr joined;
                MbConstItemRec *rec = find_expr_const_rec(env, expr);
                if (mb_str_eq_cstr(head, "Self") && env->cur_impl_type.len > 0u) {
                    head = env->cur_impl_type;
                }
                joined = join_scoped_name(env->arena, head, tail);
                if (expr->resolved_ident_c_name.len > 0u && rec != NULL &&
                    mb_str_eq(rec->name, expr->resolved_ident_c_name)) {
                    return eval_const_item_internal(env, rec->name, out);
                }
                if (expr->path_seg_count == 2u && eval_prim_assoc_const(env, head, tail, out)) {
                    return true;
                }
                if (mb_str_eq_cstr(tail, "MIN") || mb_str_eq_cstr(tail, "MAX")) {
                    MbStr owner = expr->resolved_ty != NULL && expr->resolved_ty->name.len != 0u
                        ? expr->resolved_ty->name : head;
                    const MbItem *td = owner.len > 7u && memcmp(owner.ptr, "NonZero", 7u) == 0
                        ? find_scoped_type_def(env, owner) : NULL;
                    if (td != NULL && td->format_as_field && td->field_count == 1u &&
                        td->fields[0].ty != NULL && td->fields[0].ty->kind == MB_TY_PRIM) {
                        MbPrimKind pk = td->fields[0].ty->prim;
                        MbConstVal bound;
                        if (prim_is_unsigned_int(pk) && mb_str_eq_cstr(tail, "MIN")) {
                            bound = integer_builtin_value(mb_u128_from_u64(1u), pk, prim_bit_width(pk, env->ptr_size), false);
                        } else if (!eval_integer_assoc_const(env, pk, tail, &bound)) {
                            return false;
                        }
                        return eval_nonzero_ctor(env, owner, false, bound, expr->span, out);
                    }
                }
                if (rec != NULL) {
                    return eval_const_item_internal(env, rec->name, out);
                }
                /* Unit enum variant Enum::Variant */
                {
                    const MbItem *td = find_scoped_type_def(env, head);
                    if (td != NULL && td->kind == MB_ITEM_ENUM) {
                        for (i = 0u; i < td->variant_count; i += 1u) {
                            if (mb_str_eq(td->variants[i].name, tail)) {
                                *out = mb_cval_enum_unit(head, tail, (int32_t)i);
                                return true;
                            }
                        }
                    }
                    if (mb_str_eq_cstr(head, "Option") && mb_str_eq_cstr(tail, "None")) {
                        *out = mb_cval_enum_unit(head, tail, 0);
                        return true;
                    }
                }
                if (expr->resolved_ty != NULL && expr->resolved_ty->is_enum_ty &&
                    expr->resolved_enum_idx >= 0 && expr->resolved_variant_idx >= 0) {
                    *out = mb_cval_enum_unit(expr->resolved_ty->name, tail, expr->resolved_variant_idx);
                    return true;
                }
                ce_set_err_named(env, MB_CERR_UNKNOWN_IDENT, expr->span, "unknown const path: ", joined);
                return false;
            }
        }

        case MB_EXPR_UNARY: {
            if (expr->un_op == MB_UN_NEG) {
                if (expr->lhs != NULL && expr->lhs->kind == MB_EXPR_INT) {
                    return eval_integer_literal(env, expr->lhs, true, expected_prim, out);
                }
                {
                    MbConstVal v;
                    if (!eval_expr_flow(env, expr->lhs, expected_prim, &v, flow)) {
                        return false;
                    }
                    if (flow->kind != MB_FLOW_NONE) {
                        return true;
                    }
                    if (v.kind == MB_CVAL_U64 && v.int_prim == MB_PRIM_NONE) {
                        if (v.v.u64 == ((uint64_t)INT64_MAX + 1u)) {
                            *out = mb_cval_i64(INT64_MIN, MB_PRIM_NONE);
                            return true;
                        }
                        if (v.v.u64 <= (uint64_t)INT64_MAX) {
                            *out = mb_cval_i64(-(int64_t)v.v.u64, MB_PRIM_NONE);
                            return true;
                        }
                        ce_set_err(env, MB_CERR_OVERFLOW, expr->span, "unary negation overflow");
                        return false;
                    }
                    if (v.kind == MB_CVAL_I64) {
                        unsigned bits = prim_bit_width(v.int_prim, env->ptr_size);
                        if (!int_storage_matches_prim(&v)) {
                            ce_set_err(env, MB_CERR_TYPE_MISMATCH, expr->span, "invalid signed integer width");
                            return false;
                        }
                        if (v.v.i64 == INT64_MIN || v.v.i64 == i64_min_for_bits(bits)) {
                            if (env->arith_mode == MB_CONST_ARITH_WRAPPING) {
                                *out = v;
                                return true;
                            }
                            ce_set_err(env, MB_CERR_OVERFLOW, expr->span, "signed negation overflow");
                            return false;
                        }
                        *out = mb_cval_i64(-v.v.i64, v.int_prim);
                        return true;
                    }
                    if (v.kind == MB_CVAL_I128) {
                        MbI128 r;
                        if (!mb_i128_checked_neg(v.v.i128, &r)) {
                            if (env->arith_mode == MB_CONST_ARITH_WRAPPING) {
                                *out = v;
                                return true;
                            }
                            ce_set_err(env, MB_CERR_OVERFLOW, expr->span, "i128 negation overflow");
                            return false;
                        }
                        *out = mb_cval_i128(r);
                        return true;
                    }
                    ce_set_err(env, MB_CERR_TYPE_MISMATCH, expr->span, "cannot negate unsigned or non-integer value");
                    return false;
                }
            }
            if (expr->un_op == MB_UN_NOT) {
                MbConstVal v;
                if (!eval_expr_flow(env, expr->lhs, expected_prim, &v, flow)) {
                    return false;
                }
                if (flow->kind != MB_FLOW_NONE) {
                    return true;
                }
                if (v.kind == MB_CVAL_BOOL) {
                    *out = mb_cval_bool(!v.v.b);
                    return true;
                }
                if (v.kind == MB_CVAL_U64) {
                    unsigned bits = prim_bit_width(v.int_prim, env->ptr_size);
                    *out = mb_cval_u64((~v.v.u64) & u64_mask_bits(bits), v.int_prim);
                    return true;
                }
                if (v.kind == MB_CVAL_I64) {
                    unsigned bits = prim_bit_width(v.int_prim, env->ptr_size);
                    if (!int_storage_matches_prim(&v)) {
                        ce_set_err(env, MB_CERR_TYPE_MISMATCH, expr->span, "invalid signed integer width");
                        return false;
                    }
                    uint64_t raw = (~(uint64_t)v.v.i64) & u64_mask_bits(bits);
                    *out = mb_cval_i64(i64_sign_extend_bits(raw, bits), v.int_prim);
                    return true;
                }
                if (v.kind == MB_CVAL_U128) {
                    *out = mb_cval_u128(mb_u128_make(~v.v.u128.hi, ~v.v.u128.lo));
                    return true;
                }
                if (v.kind == MB_CVAL_I128) {
                    *out = mb_cval_i128(mb_i128_make(~v.v.i128.hi, ~v.v.i128.lo));
                    return true;
                }
                ce_set_err(env, MB_CERR_TYPE_MISMATCH, expr->span, "cannot apply `!` to value");
                return false;
            }
            if (expr->un_op == MB_UN_REF_MUT) {
                MbConstMutRef ref;
                MbConstVal *target;
                if (resolve_mut_place_ref(env, expr->lhs, expr->span, &ref)) {
                    target = mut_ref_target(env, ref);
                } else {
                    if (env->last_err.kind != MB_CERR_NONE) {
                        return false;
                    }
                    target = (MbConstVal *)mb_arena_alloc(env->arena, sizeof(MbConstVal), 8u);
                    if (!eval_expr_flow(env, expr->lhs, expected_prim, target, flow)) {
                        return false;
                    }
                    if (flow->kind != MB_FLOW_NONE) {
                        return true;
                    }
                    ref = mb_cval_mut_ref_ptr(target).v.mut_ref;
                }
                if (target == NULL) {
                    ce_set_err(env, MB_CERR_NON_CONST_EXPR, expr->span, "expired mutable reference");
                    return false;
                }
                if (target->kind == MB_CVAL_ARRAY) {
                    *out = mb_cval_mut_slice(target->v.arr.elems, target->v.arr.len);
                } else if (target->kind == MB_CVAL_MUT_SLICE) {
                    *out = *target;
                } else {
                    *out = ref.ptr != NULL ? mb_cval_mut_ref_ptr(ref.ptr) :
                           mb_cval_mut_ref_local(ref.local_idx);
                }
                return true;
            }
            if (expr->un_op == MB_UN_DEREF || expr->un_op == MB_UN_REF) {
                if (!eval_expr_flow(env, expr->lhs, expected_prim, out, flow)) {
                    return false;
                }
                if (flow->kind == MB_FLOW_NONE && expr->un_op == MB_UN_DEREF && out->kind == MB_CVAL_MUT_REF) {
                    MbConstVal *target = mut_ref_target(env, out->v.mut_ref);
                    if (target == NULL) {
                        ce_set_err(env, MB_CERR_NON_CONST_EXPR, expr->span, "expired mutable reference");
                        return false;
                    }
                    *out = cval_deep_clone(env->arena, target);
                }
                return true;
            }
            ce_set_err(env, MB_CERR_NON_CONST_EXPR, expr->span, "unsupported unary operator in const context");
            return false;
        }

        case MB_EXPR_BINARY: {
            MbBinOp compound_op = MB_BIN_ADD;
            if (is_assign_binop(expr->bin_op, &compound_op)) {
                MbConstVal rhs_v;
                MbConstVal *place;
                if (!eval_expr_flow(env, expr->rhs, MB_PRIM_NONE, &rhs_v, flow)) {
                    return false;
                }
                if (flow->kind != MB_FLOW_NONE) {
                    return true;
                }
                place = resolve_mut_place(env, expr->lhs, expr->span);
                if (place == NULL) {
                    return false;
                }
                if (expr->bin_op == MB_BIN_ASSIGN) {
                    if (place->int_prim != MB_PRIM_NONE && cval_is_int(&rhs_v) &&
                        rhs_v.int_prim == MB_PRIM_NONE) {
                        if (!coerce_val_to_prim(env, &rhs_v, place->int_prim, expr->span, &rhs_v)) {
                            return false;
                        }
                    }
                    if (place->kind == MB_CVAL_MUT_SLICE && cval_is_slice(&rhs_v) &&
                        ((expr->lhs->resolved_ty != NULL && expr->lhs->resolved_ty->kind == MB_TY_ARRAY) ||
                         (expr->lhs->resolved_ty == NULL && rhs_v.kind == MB_CVAL_ARRAY &&
                          (expr->lhs->kind == MB_EXPR_INDEX || expr->lhs->kind == MB_EXPR_UNARY)))) {
                        /* A chunk is a view into the original array. Replacing its
                         * descriptor would leave the borrowed elements untouched. */
                        if (cval_seq_len(&rhs_v) != place->v.arr.len) {
                            ce_set_err(env, MB_CERR_TYPE_MISMATCH, expr->span, "chunk assignment length mismatch");
                            return false;
                        }
                        MbConstVal copy = cval_subseq(env->arena, &rhs_v, 0u, place->v.arr.len, false);
                        for (i = 0u; i < place->v.arr.len; ++i) {
                            place->v.arr.elems[i] = cval_slice_elem(&copy, i);
                        }
                    } else {
                        *place = cval_deep_clone(env->arena, &rhs_v);
                    }
                } else {
                    MbConstVal updated;
                    bool wrapping = (env->arith_mode == MB_CONST_ARITH_WRAPPING);
                    if (!eval_int_binop(env, compound_op, *place, rhs_v, wrapping, expr->span, &updated)) {
                        return false;
                    }
                    *place = updated;
                }
                *out = mb_cval_unit();
                return true;
            }

            /* Short-circuiting logical AND / OR */
            if (expr->bin_op == MB_BIN_AND || expr->bin_op == MB_BIN_OR) {
                MbConstVal lv;
                MbConstVal rv;
                if (!eval_expr_flow(env, expr->lhs, MB_PRIM_BOOL, &lv, flow)) {
                    return false;
                }
                if (flow->kind != MB_FLOW_NONE) {
                    return true;
                }
                if (lv.kind != MB_CVAL_BOOL) {
                    ce_set_err(env, MB_CERR_TYPE_MISMATCH, expr->span, "logical operator requires bool LHS");
                    return false;
                }
                if (expr->bin_op == MB_BIN_AND && !lv.v.b) {
                    *out = mb_cval_bool(false);
                    return true;
                }
                if (expr->bin_op == MB_BIN_OR && lv.v.b) {
                    *out = mb_cval_bool(true);
                    return true;
                }
                if (!eval_expr_flow(env, expr->rhs, MB_PRIM_BOOL, &rv, flow)) {
                    return false;
                }
                if (flow->kind != MB_FLOW_NONE) {
                    return true;
                }
                if (rv.kind != MB_CVAL_BOOL) {
                    ce_set_err(env, MB_CERR_TYPE_MISMATCH, expr->span, "logical operator requires bool RHS");
                    return false;
                }
                *out = mb_cval_bool(rv.v.b);
                return true;
            }

            {
                MbConstVal lv;
                MbConstVal rv;
                MbPrimKind sub_hint =
                    (expr->bin_op == MB_BIN_EQ || expr->bin_op == MB_BIN_NE ||
                     expr->bin_op == MB_BIN_LT || expr->bin_op == MB_BIN_LE ||
                     expr->bin_op == MB_BIN_GT || expr->bin_op == MB_BIN_GE)
                        ? MB_PRIM_NONE
                        : expected_prim;
                if (!eval_expr_flow(env, expr->lhs, sub_hint, &lv, flow)) {
                    return false;
                }
                if (flow->kind != MB_FLOW_NONE) {
                    return true;
                }
                if (!eval_expr_flow(
                        env,
                        expr->rhs,
                        (expr->bin_op == MB_BIN_SHL || expr->bin_op == MB_BIN_SHR) ? MB_PRIM_NONE : sub_hint,
                        &rv,
                        flow
                    )) {
                    return false;
                }
                if (flow->kind != MB_FLOW_NONE) {
                    return true;
                }
                if (cval_is_int(&lv) && cval_is_int(&rv)) {
                    bool wrapping = (env->arith_mode == MB_CONST_ARITH_WRAPPING);
                    return eval_int_binop(env, expr->bin_op, lv, rv, wrapping, expr->span, out);
                }
                if (lv.kind == MB_CVAL_BOOL && rv.kind == MB_CVAL_BOOL) {
                    switch (expr->bin_op) {
                        case MB_BIN_EQ:      *out = mb_cval_bool(lv.v.b == rv.v.b); return true;
                        case MB_BIN_NE:      *out = mb_cval_bool(lv.v.b != rv.v.b); return true;
                        case MB_BIN_BIT_AND: *out = mb_cval_bool(lv.v.b && rv.v.b); return true;
                        case MB_BIN_BIT_OR:  *out = mb_cval_bool(lv.v.b || rv.v.b); return true;
                        case MB_BIN_BIT_XOR: *out = mb_cval_bool(lv.v.b != rv.v.b); return true;
                        default: break;
                    }
                }
                if (lv.kind == MB_CVAL_CHAR && rv.kind == MB_CVAL_CHAR) {
                    switch (expr->bin_op) {
                        case MB_BIN_EQ: *out = mb_cval_bool(lv.v.ch == rv.v.ch); return true;
                        case MB_BIN_NE: *out = mb_cval_bool(lv.v.ch != rv.v.ch); return true;
                        case MB_BIN_LT: *out = mb_cval_bool(lv.v.ch < rv.v.ch); return true;
                        case MB_BIN_LE: *out = mb_cval_bool(lv.v.ch <= rv.v.ch); return true;
                        case MB_BIN_GT: *out = mb_cval_bool(lv.v.ch > rv.v.ch); return true;
                        case MB_BIN_GE: *out = mb_cval_bool(lv.v.ch >= rv.v.ch); return true;
                        default: break;
                    }
                }
                if (expr->bin_op == MB_BIN_EQ) {
                    *out = mb_cval_bool(mb_cval_eq(&lv, &rv));
                    return true;
                }
                if (expr->bin_op == MB_BIN_NE) {
                    *out = mb_cval_bool(!mb_cval_eq(&lv, &rv));
                    return true;
                }
                ce_set_err(env, MB_CERR_TYPE_MISMATCH, expr->span, "incompatible operands for binary operator");
                return false;
            }
        }

        case MB_EXPR_CAST: {
            MbConstVal src;
            const MbType *dst_ty = expr->cast_ty;
            if (!eval_expr_flow(env, expr->lhs, MB_PRIM_NONE, &src, flow)) {
                return false;
            }
            if (flow->kind != MB_FLOW_NONE) {
                return true;
            }
            if (dst_ty != NULL && dst_ty->kind == MB_TY_TYPE_PARAM) {
                const MbType *b = lookup_type_param(env, dst_ty->name);
                if (b != NULL) {
                    dst_ty = b;
                }
            }
            if (dst_ty == NULL || dst_ty->kind != MB_TY_PRIM) {
                ce_set_err(env, MB_CERR_INVALID_CAST, expr->span, "const cast requires primitive target type");
                return false;
            }
            return eval_cast_prim(env, &src, dst_ty->prim, expr->span, out);
        }

        case MB_EXPR_CALL: {
            bool handled = false;
            MbConstVal *eval_args = NULL;
            MbConstFnRec resolved_fn;
            const MbItem *en;
            if (expr->callee != NULL &&
                ((expr->callee->type_arg_count != 0u && expr->callee->type_args == NULL) ||
                 (expr->callee->path_seg_count != 0u && expr->callee->path_segs == NULL))) {
                ce_set_err(env, MB_CERR_UNKNOWN_FN, expr->span, "missing callee type arguments or path");
                return false;
            }
            if (expr->rt_method == MB_RT_REFLECT_ID) {
                *out = reflect_const_id(env->arena, expr->resolved_array_len);
                return true;
            }
            if (!eval_layout_intrinsic_call(env, expr, out, flow, &handled)) {
                return false;
            }
            if (handled) {
                return true;
            }
            /* Lowered NonZero arithmetic and integer parsing carry the
             * selected operation directly, without a callee expression. */
            if (expr->callee == NULL && expr->rt_method != MB_RT_NONZERO_NEW_UNCHECKED &&
                expr->rt_method != MB_RT_INT_FROM_STR_RADIX) {
                ce_set_err(env, MB_CERR_UNKNOWN_FN, expr->span, "null callee in const call");
                return false;
            }
            if (expr->arg_count > 0u) {
                eval_args = (MbConstVal *)mb_arena_alloc_array(
                    env->arena, expr->arg_count, sizeof(MbConstVal), 8u
                );
                for (i = 0u; i < expr->arg_count; i += 1u) {
                    if (!eval_expr_flow(env, expr->args[i], MB_PRIM_NONE, &eval_args[i], flow)) {
                        return false;
                    }
                    if (flow->kind != MB_FLOW_NONE) {
                        return true;
                    }
                }
            }
            if (expr->rt_method == MB_RT_NONZERO_NEW || expr->rt_method == MB_RT_NONZERO_NEW_UNCHECKED) {
                bool checked = expr->rt_method == MB_RT_NONZERO_NEW;
                const MbType *nz = checked ? expr->rt_extra_ty : expr->resolved_ty;
                if (nz == NULL || expr->arg_count != 1u) {
                    ce_set_err(env, MB_CERR_TYPE_MISMATCH, expr->span, "missing NonZero type or argument");
                    return false;
                }
                return eval_nonzero_ctor(env, nz->name, checked, eval_args[0], expr->span, out);
            }
            if (expr->rt_method == MB_RT_INT_FROM_STR_RADIX) {
                if (expr->arg_count != 2u || expr->rt_extra_ty == NULL || expr->resolved_ty == NULL) {
                    ce_set_err(env, MB_CERR_TYPE_MISMATCH, expr->span, "from_str_radix requires two arguments and a type");
                    return false;
                }
                return eval_integer_from_str_radix(env, expr, &eval_args[0], &eval_args[1], out);
            }
            if (expr->rt_method == MB_RT_ATOMIC_NEW && expr->arg_count == 1u &&
                expr->resolved_ty != NULL && expr->resolved_ty->kind == MB_TY_NAMED &&
                !mb_str_eq_cstr(expr->resolved_ty->name, "MbAtomicPtr")) {
                /* Scalar atomic initialization inside a const fn is a value
                 * constructor. No atomic load or store takes place here. */
                MbConstField field = { mb_str_from_cstr("val"), &eval_args[0] };
                *out = mb_cval_struct(env->arena, expr->resolved_ty->name, &field, 1u, false);
                return true;
            }
            if (expr->rt_method == MB_RT_INTRINSIC_DISCRIMINANT && expr->arg_count == 1u) {
                const MbConstVal *arg = &eval_args[0];
                MbConstVal number = mb_cval_u64(0u, MB_PRIM_U8);
                if (expr->resolved_ty == NULL) {
                    ce_set_err(env, MB_CERR_TYPE_MISMATCH, expr->span, "missing discriminant result type");
                    return false;
                }
                if (expr->rt_extra_ty != NULL && expr->rt_extra_ty->is_enum_ty) {
                    if (arg->kind == MB_CVAL_MUT_REF) { arg = mut_ref_target(env, arg->v.mut_ref); }
                    if (arg == NULL || arg->kind != MB_CVAL_ENUM) {
                        ce_set_err(env, MB_CERR_TYPE_MISMATCH, expr->span, "expected enum for discriminant");
                        return false;
                    }
                    if (!eval_enum_discriminant(env, arg, expr->span, &number)) { return false; }
                }
                if (expr->resolved_ty->kind == MB_TY_NAMED) {
                    MbConstField field = { mb_str_from_cstr("_mb_variant"), &number };
                    *out = mb_cval_struct(env->arena, expr->resolved_ty->name, &field, 1u, false);
                } else {
                    *out = number;
                }
                return true;
            }
            if (resolved_const_fn(env, expr, &resolved_fn)) {
                return eval_registered_const_call(env, &resolved_fn, expr, expr->callee,
                                                  eval_args, expr->arg_count, out);
            }
            en = resolved_const_enum(env, expr);
            if (en != NULL) {
                const MbVariantDecl *vd = &en->variants[expr->resolved_variant_idx];
                *out = mb_cval_enum_tuple(env->arena, en->name, vd->name,
                                         expr->resolved_variant_idx, eval_args, expr->arg_count);
                return true;
            }
            if (env->resolved_program != NULL &&
                (expr->rt_method == MB_RT_NONE || expr->rt_method == MB_RT_CELL_NEW) &&
                expr->resolved_struct_idx >= 0 &&
                (size_t)expr->resolved_struct_idx < env->resolved_program->struct_count) {
                const MbItem *st = env->resolved_program->structs[expr->resolved_struct_idx];
                if ((st->is_tuple_struct || expr->rt_method == MB_RT_CELL_NEW) && st->field_count == expr->arg_count) {
                    MbConstField *fields = mb_arena_alloc_array(env->arena, expr->arg_count,
                                                               sizeof(*fields), 8u);
                    for (i = 0u; i < expr->arg_count; i += 1u) {
                        fields[i] = (MbConstField){ st->fields[i].name, &eval_args[i] };
                    }
                    *out = mb_cval_struct(env->arena, st->name, fields, expr->arg_count, st->is_tuple_struct);
                    return true;
                }
            }
            /* Check free const fn by ident */
            if (expr->callee->kind == MB_EXPR_IDENT ||
                (expr->callee->kind == MB_EXPR_PATH && expr->callee->path_seg_count == 1u)) {
                MbStr name = expr->callee->kind == MB_EXPR_IDENT ? expr->callee->name : expr->callee->path_segs[0];
                const MbConstFnRec *frec = NULL;
                const MbItem *td;
                if (expr->callee->resolved_ident_c_name.len > 0u) {
                    frec = find_fn_rec_scoped(env, mb_str_empty(), expr->callee->resolved_ident_c_name, expr->arg_count);
                }
                if (frec == NULL) {
                    frec = find_fn_rec_scoped(env, mb_str_empty(), name, expr->arg_count);
                }
                if (frec != NULL) {
                    return eval_registered_const_call(env, frec, expr, expr->callee, eval_args, expr->arg_count, out);
                }
                /* Tuple struct constructor */
                if (mb_str_eq_cstr(name, "Self") && env->cur_impl_type.len > 0u) {
                    name = env->cur_impl_type;
                }
                td = find_scoped_type_def(env, name);
                if (td != NULL && td->kind == MB_ITEM_STRUCT && td->is_tuple_struct) {
                    MbConstField *fields = NULL;
                    if (expr->arg_count != td->field_count) {
                        ce_set_err(env, MB_CERR_ARITY_MISMATCH, expr->span, "tuple struct field count mismatch");
                        return false;
                    }
                    if (expr->arg_count > 0u) {
                        fields = (MbConstField *)mb_arena_alloc_array(
                            env->arena, expr->arg_count, sizeof(MbConstField), 8u
                        );
                        for (i = 0u; i < expr->arg_count; i += 1u) {
                            fields[i].name = td->fields[i].name;
                            fields[i].val = &eval_args[i];
                        }
                    }
                    *out = mb_cval_struct(env->arena, name, fields, expr->arg_count, true);
                    return true;
                }
                if (mb_str_eq_cstr(name, "idx") && expr->arg_count == 1u) {
                    return eval_cast_prim(env, &eval_args[0], MB_PRIM_USIZE, expr->span, out);
                }
                /* Builtin Option::Some / Result::Ok / Result::Err */
                if (mb_str_eq_cstr(name, "Some") && expr->arg_count == 1u) {
                    *out = mb_cval_enum_tuple(
                        env->arena, mb_str_from_cstr("Option"), mb_str_from_cstr("Some"), 1, eval_args, 1u
                    );
                    return true;
                }
                if (mb_str_eq_cstr(name, "Ok") && expr->arg_count == 1u) {
                    *out = mb_cval_enum_tuple(
                        env->arena, mb_str_from_cstr("Result"), mb_str_from_cstr("Ok"), 0, eval_args, 1u
                    );
                    return true;
                }
                if (mb_str_eq_cstr(name, "Err") && expr->arg_count == 1u) {
                    *out = mb_cval_enum_tuple(
                        env->arena, mb_str_from_cstr("Result"), mb_str_from_cstr("Err"), 1, eval_args, 1u
                    );
                    return true;
                }
                ce_set_err_named(env, MB_CERR_UNKNOWN_FN, expr->span, "unknown const fn: ", name);
                return false;
            }
            /* Check path call: Type::const_fn(...) or Enum::Variant(...) */
            if (expr->callee->kind == MB_EXPR_PATH && expr->callee->path_seg_count >= 2u) {
                MbStr head = expr->callee->const_enum_owner.len > 0u ? expr->callee->const_enum_owner :
                             expr->callee->path_segs[expr->callee->path_seg_count - 2u];
                MbStr tail = expr->callee->path_segs[expr->callee->path_seg_count - 1u];
                const MbConstFnRec *frec;
                const MbItem *td;
                bool integer_bytes_handled = false;
                if (mb_str_eq_cstr(head, "Self") && env->cur_impl_type.len > 0u) {
                    head = env->cur_impl_type;
                }
                /* Registered const fn templates precede runtime-method resolution. */
                if (mb_str_eq_cstr(head, "mem") && mb_str_eq_cstr(tail, "transmute") &&
                    expr->arg_count == 1u && eval_args[0].kind == MB_CVAL_ENUM &&
                    expr->callee->type_arg_count == 2u && expr->callee->type_args[1] != NULL &&
                    expr->callee->type_args[1]->kind == MB_TY_PRIM) {
                    MbPrimKind dst = expr->callee->type_args[1]->prim;
                    td = find_scoped_type_def(env, eval_args[0].v.en.enum_name);
                    if (td != NULL && td->kind == MB_ITEM_ENUM && td->repr_tag_prim != MB_PRIM_NONE &&
                        (prim_is_signed_int(dst) || prim_is_unsigned_int(dst)) &&
                        prim_bit_width(td->repr_tag_prim, env->ptr_size) == prim_bit_width(dst, env->ptr_size)) {
                        for (i = 0u; i < td->variant_count; i += 1u) {
                            if (td->variants[i].kind != MB_VAR_UNIT) { break; }
                        }
                        if (i == td->variant_count) {
                            return eval_cast_prim(env, &eval_args[0], dst, expr->span, out);
                        }
                    }
                }
                if (head.len > 7u && memcmp(head.ptr, "NonZero", 7u) == 0 && expr->arg_count == 1u &&
                    (mb_str_eq_cstr(tail, "new") || mb_str_eq_cstr(tail, "new_unchecked"))) {
                    td = find_scoped_type_def(env, head);
                    if (td != NULL && td->format_as_field && td->field_count == 1u &&
                        td->fields[0].ty != NULL && td->fields[0].ty->kind == MB_TY_PRIM) {
                        MbConstVal val;
                        if (!coerce_val_to_prim(env, eval_args, td->fields[0].ty->prim, expr->span, &val)) {
                            return false;
                        }
                        return eval_nonzero_ctor(env, head, mb_str_eq_cstr(tail, "new"), val, expr->span, out);
                    }
                }
                if (!eval_integer_from_bytes(env, head, tail, eval_args, expr->arg_count,
                                             expr->span, out, &integer_bytes_handled)) {
                    return false;
                }
                if (integer_bytes_handled) {
                    return true;
                }
                if (mb_str_eq_cstr(head, "Cast") &&
                    (mb_str_eq_cstr(tail, "widen") || mb_str_eq_cstr(tail, "truncate") ||
                     mb_str_eq_cstr(tail, "narrow_or_stop") || mb_str_eq_cstr(tail, "saturate")) &&
                    expr->arg_count == 1u) {
                    MbPrimKind dst_p = MB_PRIM_USIZE;
                    if (expr->resolved_ty != NULL && expr->resolved_ty->kind == MB_TY_PRIM) {
                        dst_p = expr->resolved_ty->prim;
                    } else if (expr->callee->type_arg_count >= 2u && expr->callee->type_args[1] != NULL &&
                               expr->callee->type_args[1]->kind == MB_TY_PRIM) {
                        dst_p = expr->callee->type_args[1]->prim;
                    } else if (expected_prim != MB_PRIM_NONE) {
                        dst_p = expected_prim;
                    }
                    if (mb_str_eq_cstr(tail, "saturate") || mb_str_eq_cstr(tail, "narrow_or_stop")) {
                        return eval_integer_narrow(env, &eval_args[0], dst_p, mb_str_eq_cstr(tail, "saturate"),
                                                   expr->span, out);
                    }
                    return eval_cast_prim(env, &eval_args[0], dst_p, expr->span, out);
                }
                frec = NULL;
                if (expr->callee->resolved_ident_c_name.len > 0u) {
                    frec = find_fn_rec_scoped(env, mb_str_empty(), expr->callee->resolved_ident_c_name, expr->arg_count);
                }
                if (frec == NULL) {
                    frec = find_fn_rec_scoped(env, head, tail, expr->arg_count);
                }
                if (frec != NULL) {
                    return eval_registered_const_call(env, frec, expr, expr->callee, eval_args, expr->arg_count, out);
                }
                frec = find_fn_rec_scoped(env, mb_str_empty(), tail, expr->arg_count);
                if (frec != NULL) {
                    return eval_registered_const_call(env, frec, expr, expr->callee, eval_args, expr->arg_count, out);
                }
                td = find_scoped_type_def(env, head);
                if (td != NULL && td->kind == MB_ITEM_ENUM) {
                    for (i = 0u; i < td->variant_count; i += 1u) {
                        if (mb_str_eq(td->variants[i].name, tail)) {
                            *out = mb_cval_enum_tuple(env->arena, head, tail, (int32_t)i, eval_args, expr->arg_count);
                            return true;
                        }
                    }
                }
                if (expr->resolved_ty != NULL && expr->resolved_ty->is_enum_ty &&
                    expr->resolved_enum_idx >= 0 && expr->resolved_variant_idx >= 0) {
                    *out = mb_cval_enum_tuple(env->arena, expr->resolved_ty->name, tail,
                                              expr->resolved_variant_idx, eval_args, expr->arg_count);
                    return true;
                }
                if (mb_str_eq_cstr(head, "Simd") && mb_str_eq_cstr(tail, "from_array") && expr->arg_count == 1u) {
                    MbConstField *fld = (MbConstField *)mb_arena_alloc(env->arena, sizeof(MbConstField), 8u);
                    fld->name = mb_str_from_cstr("lanes");
                    fld->val = &eval_args[0];
                    *out = mb_cval_struct(env->arena, mb_str_from_cstr("Simd"), fld, 1u, false);
                    return true;
                }
                if (mb_str_eq_cstr(head, "str") &&
                    (mb_str_eq_cstr(tail, "from_utf8") || mb_str_eq_cstr(tail, "from_utf8_unchecked")) &&
                    expr->arg_count == 1u) {
                    return eval_from_utf8(env, &eval_args[0], mb_str_eq_cstr(tail, "from_utf8"), expr->span, out);
                }
                if (mb_str_eq_cstr(head, "Option") && mb_str_eq_cstr(tail, "Some") && expr->arg_count == 1u) {
                    *out = mb_cval_enum_tuple(env->arena, head, tail, 1, eval_args, 1u);
                    return true;
                }
                if (mb_str_eq_cstr(head, "Result") &&
                    (mb_str_eq_cstr(tail, "Ok") || mb_str_eq_cstr(tail, "Err")) && expr->arg_count == 1u) {
                    *out = mb_cval_enum_tuple(
                        env->arena, head, tail, mb_str_eq_cstr(tail, "Ok") ? 0 : 1, eval_args, 1u
                    );
                    return true;
                }
                ce_set_err_named(env, MB_CERR_UNKNOWN_FN, expr->span, "unknown const path fn: ", tail);
                return false;
            }
            ce_set_err(env, MB_CERR_UNKNOWN_FN, expr->span, "unsupported callee expression in const call");
            return false;
        }

        case MB_EXPR_METHOD_CALL: {
            MbConstVal recv;
            MbConstVal recv_value;
            MbConstMutRef recv_ref;
            bool live;
            MbConstVal *target;
            MbConstVal *eval_args = NULL;
            bool length_method = expr->arg_count == 0u &&
                                 (mb_str_eq_cstr(expr->name, "len") || mb_str_eq_cstr(expr->name, "is_empty"));
            const MbExpr *lhs = unwrap_const_refs(expr->lhs);
            bool tentative = length_method && lhs != NULL &&
                             (lhs->kind == MB_EXPR_ARRAY_LIT || lhs->kind == MB_EXPR_STR ||
                              lhs->kind == MB_EXPR_BYTE_STR || lhs->kind == MB_EXPR_IDENT ||
                              lhs->kind == MB_EXPR_PATH) &&
                             env->last_err.kind == MB_CERR_NONE;
            FILE *saved_err_out = env->err_out;
            bool receiver_ok = true;
            if (tentative) {
                env->err_out = NULL;
            }
            live = resolve_mut_place_ref(env, expr->lhs, expr->span, &recv_ref);
            if (live) {
                target = mut_ref_target(env, recv_ref);
            } else {
                MbConstVal *array = tentative && env->last_err.kind == MB_CERR_NONE &&
                    (expr->rt_method < MB_RT_REFLECT_VARIANTS || expr->rt_method > MB_RT_REFLECT_FIELD_ID) ?
                    peek_ident_array(env, expr->lhs) : NULL;
                if (array != NULL) {
                    receiver_ok = ce_tick(env, expr->lhs->span);
                    recv_value = *array;
                } else if (env->last_err.kind != MB_CERR_NONE ||
                           !eval_expr_flow(env, expr->lhs, MB_PRIM_NONE, &recv_value, flow)) {
                    receiver_ok = false;
                }
                target = &recv_value;
                if (receiver_ok && flow->kind == MB_FLOW_NONE && recv_value.kind == MB_CVAL_MUT_REF) {
                    live = true;
                    recv_ref = recv_value.v.mut_ref;
                }
            }
            env->err_out = saved_err_out;
            if (!receiver_ok) {
                if (tentative) {
                    MbConstDiag receiver_err = env->last_err;
                    uint64_t len = 0u;
                    bool handled = false;
                    memset(&env->last_err, 0, sizeof(env->last_err));
                    if (!eval_syntax_len(env, expr->lhs, &len, &handled)) {
                        return false;
                    }
                    if (!handled && !eval_const_initializer_len(env, expr->lhs, &len, &handled)) {
                        return false;
                    }
                    if (handled) {
                        *out = mb_str_eq_cstr(expr->name, "len") ? mb_cval_u64(len, MB_PRIM_USIZE) :
                               mb_cval_bool(len == 0u);
                        return true;
                    }
                    ce_set_err(env, receiver_err.kind, receiver_err.span, receiver_err.message);
                }
                return false;
            }
            if (flow->kind != MB_FLOW_NONE) {
                return true;
            }
            target = cval_auto_deref(env, target);
            if (target == NULL) {
                ce_set_err(env, MB_CERR_NON_CONST_EXPR, expr->span, "expired mutable method receiver");
                return false;
            }
            recv = *target;
            if (recv.kind == MB_CVAL_ARRAY && is_mut_slice_method(expr->name) &&
                (live || (expr->lhs != NULL && expr->lhs->kind != MB_EXPR_IDENT))) {
                recv = mb_cval_mut_slice(recv.v.arr.elems, recv.v.arr.len);
            }
            if (expr->arg_count > 0u) {
                eval_args = (MbConstVal *)mb_arena_alloc_array(
                    env->arena, expr->arg_count, sizeof(MbConstVal), 8u
                );
                for (i = 0u; i < expr->arg_count; i += 1u) {
                    if (!eval_expr_flow(env, expr->args[i], MB_PRIM_NONE, &eval_args[i], flow)) {
                        return false;
                    }
                    if (flow->kind != MB_FLOW_NONE) {
                        return true;
                    }
                }
            }
            if (expr->rt_method >= MB_RT_REFLECT_VARIANTS && expr->rt_method <= MB_RT_REFLECT_FIELD_ID) {
                return eval_reflect_method(env, expr, &recv, eval_args, out);
            }
            if (eval_builtin_method(env, &recv, expr, eval_args, out)) {
                return true;
            }
            if (env->last_err.kind != MB_CERR_NONE) {
                return false;
            }
            /* Inherent const fn method on struct / enum */
            {
                MbStr owner = mb_str_empty();
                if (recv.kind == MB_CVAL_STRUCT) {
                    owner = recv.v.st.type_name;
                } else if (recv.kind == MB_CVAL_ENUM) {
                    owner = recv.v.en.enum_name;
                }
                MbConstFnRec resolved_fn;
                const MbConstFnRec *mrec = resolved_const_fn(env, expr, &resolved_fn) ? &resolved_fn :
                    owner.len > 0u ? find_fn_rec_scoped(env, owner, expr->name, expr->arg_count + 1u) : NULL;
                    if (mrec != NULL) {
                        MbConstVal *full_args = (MbConstVal *)mb_arena_alloc_array(
                            env->arena, expr->arg_count + 1u, sizeof(MbConstVal), 8u
                        );
                        if (mrec->fn_item->self_kind == MB_SELF_REF_MUT) {
                            if (!live) {
                                target = (MbConstVal *)mb_arena_alloc(env->arena, sizeof(MbConstVal), 8u);
                                *target = recv;
                                recv_ref = mb_cval_mut_ref_ptr(target).v.mut_ref;
                            }
                            full_args[0] = mb_cval_mut_ref_ptr(recv_ref.ptr);
                            full_args[0].v.mut_ref = recv_ref;
                        } else {
                            full_args[0] = cval_deep_clone(env->arena, &recv);
                        }
                        for (i = 0u; i < expr->arg_count; i += 1u) {
                            full_args[i + 1u] = eval_args[i];
                        }
                        return eval_registered_const_call(env, mrec, expr, expr, full_args, expr->arg_count + 1u, out);
                }
            }
            ce_set_err_named(env, MB_CERR_UNKNOWN_FN, expr->span, "unknown const method: ", expr->name);
            return false;
        }

        case MB_EXPR_FIELD: {
            MbConstVal base;
            if (!eval_expr_flow(env, expr->lhs, MB_PRIM_NONE, &base, flow)) {
                return false;
            }
            if (flow->kind != MB_FLOW_NONE) {
                return true;
            }
            if (base.kind == MB_CVAL_MUT_REF) {
                MbConstVal *target = cval_auto_deref(env, &base);
                if (target == NULL) {
                    ce_set_err(env, MB_CERR_NON_CONST_EXPR, expr->span, "expired mutable reference");
                    return false;
                }
                base = *target;
            }
            if (base.kind != MB_CVAL_STRUCT) {
                ce_set_err(env, MB_CERR_TYPE_MISMATCH, expr->span, "field access on non-struct const value");
                return false;
            }
            for (i = 0u; i < base.v.st.field_count; i += 1u) {
                if (mb_str_eq(base.v.st.fields[i].name, expr->name)) {
                    *out = cval_deep_clone(env->arena, base.v.st.fields[i].val);
                    return true;
                }
            }
            ce_set_err_named(env, MB_CERR_UNKNOWN_FIELD, expr->span, "unknown struct field: ", expr->name);
            return false;
        }

        case MB_EXPR_TUPLE_INDEX: {
            MbConstVal base;
            if (!eval_expr_flow(env, expr->lhs, MB_PRIM_NONE, &base, flow)) {
                return false;
            }
            if (flow->kind != MB_FLOW_NONE) {
                return true;
            }
            if (base.kind == MB_CVAL_MUT_REF) {
                MbConstVal *target = cval_auto_deref(env, &base);
                if (target == NULL) {
                    ce_set_err(env, MB_CERR_NON_CONST_EXPR, expr->span, "expired mutable reference");
                    return false;
                }
                base = *target;
            }
            if (base.kind != MB_CVAL_STRUCT || (size_t)expr->tuple_idx >= base.v.st.field_count) {
                ce_set_err(env, MB_CERR_INDEX_OUT_OF_BOUNDS, expr->span, "tuple index out of bounds");
                return false;
            }
            *out = cval_deep_clone(env->arena, base.v.st.fields[expr->tuple_idx].val);
            return true;
        }

        case MB_EXPR_INDEX: {
            MbConstVal base;
            MbConstVal idx_v;
            MbConstVal *target;
            uint64_t idx;
            target = peek_ident_array(env, expr->lhs);
            if (target != NULL && index_rhs_is_read_only(env, expr->rhs, 64u)) {
                if (!ce_tick(env, expr->lhs->span)) {
                    return false;
                }
                if (flow->kind != MB_FLOW_NONE) {
                    return true;
                }
                /* Keep the header by value, independent of the local/const record. */
                base = *target;
            } else {
                if (!eval_expr_flow(env, expr->lhs, MB_PRIM_NONE, &base, flow)) {
                    return false;
                }
                if (flow->kind != MB_FLOW_NONE) {
                    return true;
                }
                target = cval_auto_deref(env, &base);
                if (target == NULL) {
                    ce_set_err(env, MB_CERR_NON_CONST_EXPR, expr->span, "expired mutable reference");
                    return false;
                }
                base = *target;
            }
            if (expr->rhs != NULL && expr->rhs->kind == MB_EXPR_RANGE) {
                return eval_range_index(env, expr->rhs, &base, out, flow);
            }
            if (!eval_expr_flow(env, expr->rhs, MB_PRIM_USIZE, &idx_v, flow)) {
                return false;
            }
            if (flow->kind != MB_FLOW_NONE) {
                return true;
            }
            if (!cval_is_slice(&base)) {
                ce_set_err(env, MB_CERR_TYPE_MISMATCH, expr->span, "cannot index non-array in const eval");
                return false;
            }
            if (!mb_cval_as_u64(&idx_v, &idx) || idx >= (uint64_t)cval_seq_len(&base)) {
                ce_set_err(env, MB_CERR_INDEX_OUT_OF_BOUNDS, expr->span, "const array index out of bounds");
                return false;
            }
            *out = cval_slice_elem(&base, (size_t)idx);
            *out = cval_deep_clone(env->arena, out);
            return true;
        }

        case MB_EXPR_ARRAY_LIT: {
            if (expr->is_array_repeat) {
                MbConstVal elem_v;
                uint64_t cnt = expr->repeat_count;
                MbConstVal *arr_elems = NULL;
                const MbExpr *val_e = (expr->lhs != NULL)
                                          ? expr->lhs
                                          : ((expr->elem_count > 0u && expr->elems != NULL) ? expr->elems[0] : NULL);
                if (val_e == NULL) {
                    ce_set_err(env, MB_CERR_NON_CONST_EXPR, expr->span, "empty array repeat literal");
                    return false;
                }
                if (!eval_expr_flow(env, val_e, MB_PRIM_NONE, &elem_v, flow)) {
                    return false;
                }
                if (flow->kind != MB_FLOW_NONE) {
                    return true;
                }
                if (expr->repeat_count_expr != NULL) {
                    if (!mb_const_eval_array_len(env, expr->repeat_count_expr, &cnt)) {
                        return false;
                    }
                }
                if (cnt > (uint64_t)env->max_array_elems) {
                    ce_set_err(env, MB_CERR_LIMIT_EXCEEDED, expr->span, "const array repeat length exceeds limit");
                    return false;
                }
                if (cnt > 0u) {
                    arr_elems = (MbConstVal *)mb_arena_alloc_array(
                        env->arena, (size_t)cnt, sizeof(MbConstVal), 8u
                    );
                    for (i = 0u; i < (size_t)cnt; i += 1u) {
                        arr_elems[i] = cval_deep_clone(env->arena, &elem_v);
                    }
                }
                *out = mb_cval_array(env->arena, arr_elems, (size_t)cnt);
                return true;
            }
            {
                MbConstVal *arr_elems = NULL;
                if (expr->elem_count > env->max_array_elems) {
                    ce_set_err(env, MB_CERR_LIMIT_EXCEEDED, expr->span, "const array length exceeds limit");
                    return false;
                }
                if (expr->elem_count > 0u) {
                    arr_elems = (MbConstVal *)mb_arena_alloc_array(
                        env->arena, expr->elem_count, sizeof(MbConstVal), 8u
                    );
                    for (i = 0u; i < expr->elem_count; i += 1u) {
                        if (!eval_expr_flow(env, expr->elems[i], MB_PRIM_NONE, &arr_elems[i], flow)) {
                            return false;
                        }
                        if (flow->kind != MB_FLOW_NONE) {
                            return true;
                        }
                    }
                }
                *out = mb_cval_array(env->arena, arr_elems, expr->elem_count);
                return true;
            }
        }

        case MB_EXPR_TUPLE: {
            MbConstField *fields = NULL;
            if (expr->elem_count > 0u) {
                fields = (MbConstField *)mb_arena_alloc_array(
                    env->arena, expr->elem_count, sizeof(MbConstField), 8u
                );
                for (i = 0u; i < expr->elem_count; i += 1u) {
                    MbStrBuf nsb;
                    MbConstVal *fv = (MbConstVal *)mb_arena_alloc(env->arena, sizeof(MbConstVal), 8u);
                    if (!eval_expr_flow(env, expr->elems[i], MB_PRIM_NONE, fv, flow)) {
                        return false;
                    }
                    if (flow->kind != MB_FLOW_NONE) {
                        return true;
                    }
                    mb_strbuf_init(&nsb);
                    mb_strbuf_push_u64(&nsb, (uint64_t)i);
                    fields[i].name = mb_arena_copy_str(env->arena, mb_strbuf_as_str(&nsb));
                    mb_strbuf_free(&nsb);
                    fields[i].val = fv;
                }
            }
            *out = mb_cval_struct(env->arena, mb_str_empty(), fields, expr->elem_count, true);
            return true;
        }

        case MB_EXPR_STRUCT_LIT: {
            MbStr sname = (expr->path_seg_count > 0u)
                              ? expr->path_segs[expr->path_seg_count - 1u]
                              : expr->name;
            if (mb_str_eq_cstr(sname, "Self")) {
                if (expr->resolved_ty != NULL && expr->resolved_ty->name.len > 0u) {
                    sname = expr->resolved_ty->name;
                } else if (env->cur_impl_type.len > 0u) {
                    sname = env->cur_impl_type;
                }
            }
            bool is_enum_variant = false;
            MbStr ename = mb_str_empty();
            int32_t vidx = 0;

            if (expr->path_seg_count >= 2u) {
                MbStr head = expr->path_segs[expr->path_seg_count - 2u];
                const MbItem *td = find_scoped_type_def(env, head);
                if (td != NULL && td->kind == MB_ITEM_ENUM) {
                    for (i = 0u; i < td->variant_count; i += 1u) {
                        if (mb_str_eq(td->variants[i].name, sname)) {
                            is_enum_variant = true;
                            ename = head;
                            vidx = (int32_t)i;
                            break;
                        }
                    }
                }
            }
            if (!is_enum_variant && expr->resolved_ty != NULL && expr->resolved_ty->is_enum_ty &&
                expr->resolved_enum_idx >= 0 && expr->resolved_variant_idx >= 0) {
                is_enum_variant = true;
                ename = expr->resolved_ty->name;
                vidx = expr->resolved_variant_idx;
            }

            {
                MbConstVal base_v;
                bool has_base = false;
                size_t total_fields = expr->field_count;
                MbConstField *fields = NULL;
                size_t j;

                if (expr->struct_base != NULL) {
                    if (!eval_expr_flow(env, expr->struct_base, MB_PRIM_NONE, &base_v, flow)) {
                        return false;
                    }
                    if (flow->kind != MB_FLOW_NONE) {
                        return true;
                    }
                    if (base_v.kind != MB_CVAL_STRUCT) {
                        ce_set_err(env, MB_CERR_TYPE_MISMATCH, expr->span, "struct update base must be struct");
                        return false;
                    }
                    has_base = true;
                }

                if (has_base) {
                    /* Start from base fields, then overwrite explicitly provided fields */
                    total_fields = base_v.v.st.field_count;
                    fields = (MbConstField *)mb_arena_alloc_array(
                        env->arena, total_fields, sizeof(MbConstField), 8u
                    );
                    for (i = 0u; i < total_fields; i += 1u) {
                        fields[i].name = base_v.v.st.fields[i].name;
                        fields[i].val = (MbConstVal *)mb_arena_alloc(env->arena, sizeof(MbConstVal), 8u);
                        *fields[i].val = cval_deep_clone(env->arena, base_v.v.st.fields[i].val);
                    }
                    for (i = 0u; i < expr->field_count; i += 1u) {
                        MbConstVal fv;
                        if (!eval_expr_flow(env, expr->fields[i].value, MB_PRIM_NONE, &fv, flow)) {
                            return false;
                        }
                        if (flow->kind != MB_FLOW_NONE) {
                            return true;
                        }
                        for (j = 0u; j < total_fields; j += 1u) {
                            if (mb_str_eq(fields[j].name, expr->fields[i].name)) {
                                *fields[j].val = fv;
                                break;
                            }
                        }
                    }
                } else if (expr->field_count > 0u) {
                    fields = (MbConstField *)mb_arena_alloc_array(
                        env->arena, expr->field_count, sizeof(MbConstField), 8u
                    );
                    for (i = 0u; i < expr->field_count; i += 1u) {
                        MbConstVal *fv = (MbConstVal *)mb_arena_alloc(env->arena, sizeof(MbConstVal), 8u);
                        if (!eval_expr_flow(env, expr->fields[i].value, MB_PRIM_NONE, fv, flow)) {
                            return false;
                        }
                        if (flow->kind != MB_FLOW_NONE) {
                            return true;
                        }
                        fields[i].name = expr->fields[i].name;
                        fields[i].val = fv;
                    }
                }

                if (is_enum_variant) {
                    MbConstVal ev = mb_cval_enum_unit(ename, sname, vidx);
                    ev.v.en.fields = fields;
                    ev.v.en.field_count = total_fields;
                    *out = ev;
                } else {
                    *out = mb_cval_struct(env->arena, sname, fields, total_fields, false);
                }
                return true;
            }
        }

        case MB_EXPR_BLOCK: {
            size_t enter_depth = env->scope_depth + 1u;
            MbConstVal result = mb_cval_unit();
            env->scope_depth = enter_depth;
            for (i = 0u; i < expr->stmt_count; i += 1u) {
                if (!eval_stmt_flow(env, expr->stmts[i], flow)) {
                    pop_scope_locals(env, enter_depth);
                    env->scope_depth = enter_depth - 1u;
                    return false;
                }
                if (flow->kind != MB_FLOW_NONE) {
                    break;
                }
            }
            if (flow->kind == MB_FLOW_NONE && expr->tail != NULL) {
                if (!eval_expr_flow(env, expr->tail, expected_prim, &result, flow)) {
                    pop_scope_locals(env, enter_depth);
                    env->scope_depth = enter_depth - 1u;
                    return false;
                }
            }
            pop_scope_locals(env, enter_depth);
            env->scope_depth = enter_depth - 1u;

            /* Labeled block `break 'lbl val` */
            if (flow->kind == MB_FLOW_BREAK && expr->label.len > 0u &&
                mb_str_eq(expr->label, flow->label)) {
                result = flow->has_val ? flow->val : mb_cval_unit();
                memset(flow, 0, sizeof(*flow));
            }
            *out = result;
            return true;
        }

        case MB_EXPR_IF: {
            if (expr->let_pat != NULL) {
                MbConstVal scrut;
                size_t enter_depth = env->scope_depth + 1u;
                bool matched;
                if (!eval_expr_flow(env, expr->let_scrut, MB_PRIM_NONE, &scrut, flow)) {
                    return false;
                }
                if (flow->kind != MB_FLOW_NONE) {
                    return true;
                }
                env->scope_depth = enter_depth;
                if (!match_in_scope(env, expr->let_pat, &scrut, &matched)) { return false; }
                if (matched && expr->let_guard != NULL) {
                    MbConstVal gv;
                    if (!eval_expr_flow(env, expr->let_guard, MB_PRIM_BOOL, &gv, flow)) {
                        pop_scope_locals(env, enter_depth);
                        env->scope_depth = enter_depth - 1u;
                        return false;
                    }
                    if (flow->kind != MB_FLOW_NONE) {
                        pop_scope_locals(env, enter_depth);
                        env->scope_depth = enter_depth - 1u;
                        return true;
                    }
                    matched = (gv.kind == MB_CVAL_BOOL && gv.v.b);
                }
                if (matched) {
                    bool ok = eval_expr_flow(env, expr->then_branch, expected_prim, out, flow);
                    pop_scope_locals(env, enter_depth);
                    env->scope_depth = enter_depth - 1u;
                    return ok;
                }
                pop_scope_locals(env, enter_depth);
                env->scope_depth = enter_depth - 1u;
                if (expr->else_branch != NULL) {
                    return eval_expr_flow(env, expr->else_branch, expected_prim, out, flow);
                }
                *out = mb_cval_unit();
                return true;
            }
            {
                MbConstVal cond_v;
                if (!eval_expr_flow(env, expr->cond, MB_PRIM_BOOL, &cond_v, flow)) {
                    return false;
                }
                if (flow->kind != MB_FLOW_NONE) {
                    return true;
                }
                if (cond_v.kind != MB_CVAL_BOOL) {
                    ce_set_err(env, MB_CERR_TYPE_MISMATCH, expr->span, "if condition must evaluate to bool");
                    return false;
                }
                if (cond_v.v.b) {
                    return eval_expr_flow(env, expr->then_branch, expected_prim, out, flow);
                }
                if (expr->else_branch != NULL) {
                    return eval_expr_flow(env, expr->else_branch, expected_prim, out, flow);
                }
                *out = mb_cval_unit();
                return true;
            }
        }

        case MB_EXPR_WHILE: {
            for (;;) {
                MbConstVal body_v;
                if (!ce_tick(env, expr->span)) {
                    return false;
                }
                if (expr->let_pat != NULL) {
                    MbConstVal scrut;
                    size_t enter_depth = env->scope_depth + 1u;
                    if (!eval_expr_flow(env, expr->let_scrut, MB_PRIM_NONE, &scrut, flow)) {
                        return false;
                    }
                    if (flow->kind != MB_FLOW_NONE) {
                        return true;
                    }
                    bool matched;
                    env->scope_depth = enter_depth;
                    if (!match_in_scope(env, expr->let_pat, &scrut, &matched)) { return false; }
                    if (!matched) {
                        pop_scope_locals(env, enter_depth);
                        env->scope_depth = enter_depth - 1u;
                        break;
                    }
                    if (!eval_expr_flow(env, expr->then_branch, MB_PRIM_NONE, &body_v, flow)) {
                        pop_scope_locals(env, enter_depth);
                        env->scope_depth = enter_depth - 1u;
                        return false;
                    }
                    pop_scope_locals(env, enter_depth);
                    env->scope_depth = enter_depth - 1u;
                } else {
                    MbConstVal cond_v;
                    if (!eval_expr_flow(env, expr->cond, MB_PRIM_BOOL, &cond_v, flow)) {
                        return false;
                    }
                    if (flow->kind != MB_FLOW_NONE) {
                        return true;
                    }
                    if (cond_v.kind != MB_CVAL_BOOL) {
                        ce_set_err(env, MB_CERR_TYPE_MISMATCH, expr->span, "while condition must be bool");
                        return false;
                    }
                    if (!cond_v.v.b) {
                        break;
                    }
                    if (!eval_expr_flow(env, expr->then_branch, MB_PRIM_NONE, &body_v, flow)) {
                        return false;
                    }
                }
                if (flow->kind == MB_FLOW_BREAK && label_matches(expr->label, flow->label)) {
                    memset(flow, 0, sizeof(*flow));
                    break;
                }
                if (flow->kind == MB_FLOW_CONTINUE && label_matches(expr->label, flow->label)) {
                    memset(flow, 0, sizeof(*flow));
                    continue;
                }
                if (flow->kind != MB_FLOW_NONE) {
                    return true;
                }
            }
            *out = mb_cval_unit();
            return true;
        }

        case MB_EXPR_LOOP: {
            *out = mb_cval_unit();
            for (;;) {
                MbConstVal body_v;
                if (!ce_tick(env, expr->span)) {
                    return false;
                }
                if (!eval_expr_flow(env, expr->then_branch, MB_PRIM_NONE, &body_v, flow)) {
                    return false;
                }
                if (flow->kind == MB_FLOW_BREAK && label_matches(expr->label, flow->label)) {
                    *out = flow->has_val ? flow->val : mb_cval_unit();
                    memset(flow, 0, sizeof(*flow));
                    return true;
                }
                if (flow->kind == MB_FLOW_CONTINUE && label_matches(expr->label, flow->label)) {
                    memset(flow, 0, sizeof(*flow));
                    continue;
                }
                if (flow->kind != MB_FLOW_NONE) {
                    return true;
                }
            }
        }

        case MB_EXPR_FOR: {
            /* Support `for x in start..end`, `start..=end`, and `for x in array` */
            if (expr->lhs != NULL && expr->lhs->kind == MB_EXPR_RANGE) {
                MbConstVal sv;
                MbConstVal ev;
                int64_t cur = 0;
                int64_t end = 0;
                if (!eval_expr_flow(env, expr->lhs->lhs, MB_PRIM_NONE, &sv, flow)) {
                    return false;
                }
                if (flow->kind != MB_FLOW_NONE) {
                    return true;
                }
                if (!eval_expr_flow(env, expr->lhs->rhs, sv.int_prim, &ev, flow)) {
                    return false;
                }
                if (flow->kind != MB_FLOW_NONE) {
                    return true;
                }
                if (!mb_cval_as_i64(&sv, &cur) || !mb_cval_as_i64(&ev, &end)) {
                    ce_set_err(env, MB_CERR_TYPE_MISMATCH, expr->span, "for range bounds must be integers");
                    return false;
                }
                while (expr->lhs->range_inclusive ? (cur <= end) : (cur < end)) {
                    size_t enter_depth = env->scope_depth + 1u;
                    MbConstVal item_v = (sv.kind == MB_CVAL_U64)
                                            ? mb_cval_u64((uint64_t)cur, sv.int_prim)
                                            : mb_cval_i64(cur, sv.int_prim);
                    MbConstVal body_v;
                    if (!ce_tick(env, expr->span)) {
                        return false;
                    }
                    env->scope_depth = enter_depth;
                    if (expr->for_pat != NULL) {
                        if (!match_in_scope(env, expr->for_pat, &item_v, NULL)) { return false; }
                    } else if (expr->name.len > 0u) {
                        push_local(env, expr->name, item_v, false, true);
                    }
                    if (!eval_expr_flow(env, expr->then_branch, MB_PRIM_NONE, &body_v, flow)) {
                        pop_scope_locals(env, enter_depth);
                        env->scope_depth = enter_depth - 1u;
                        return false;
                    }
                    pop_scope_locals(env, enter_depth);
                    env->scope_depth = enter_depth - 1u;
                    if (flow->kind == MB_FLOW_BREAK && label_matches(expr->label, flow->label)) {
                        memset(flow, 0, sizeof(*flow));
                        break;
                    }
                    if (flow->kind == MB_FLOW_CONTINUE && label_matches(expr->label, flow->label)) {
                        memset(flow, 0, sizeof(*flow));
                    } else if (flow->kind != MB_FLOW_NONE) {
                        return true;
                    }
                    if (cur == INT64_MAX) {
                        break;
                    }
                    cur += 1;
                }
                *out = mb_cval_unit();
                return true;
            }
            {
                MbConstVal arr_v;
                if (!eval_expr_flow(env, expr->lhs, MB_PRIM_NONE, &arr_v, flow)) {
                    return false;
                }
                if (flow->kind != MB_FLOW_NONE) {
                    return true;
                }
                if (!cval_is_slice(&arr_v)) {
                    ce_set_err(env, MB_CERR_TYPE_MISMATCH, expr->span, "for loop requires range or array");
                    return false;
                }
                for (i = 0u; i < cval_seq_len(&arr_v); i += 1u) {
                    size_t enter_depth = env->scope_depth + 1u;
                    MbConstVal elem = cval_slice_elem(&arr_v, i);
                    MbConstVal body_v;
                    if (!ce_tick(env, expr->span)) {
                        return false;
                    }
                    env->scope_depth = enter_depth;
                    if (expr->for_pat != NULL) {
                        if (!match_in_scope(env, expr->for_pat, &elem, NULL)) { return false; }
                    } else if (expr->name.len > 0u) {
                        push_local(env, expr->name, elem, false, true);
                    }
                    if (!eval_expr_flow(env, expr->then_branch, MB_PRIM_NONE, &body_v, flow)) {
                        pop_scope_locals(env, enter_depth);
                        env->scope_depth = enter_depth - 1u;
                        return false;
                    }
                    pop_scope_locals(env, enter_depth);
                    env->scope_depth = enter_depth - 1u;
                    if (flow->kind == MB_FLOW_BREAK && label_matches(expr->label, flow->label)) {
                        memset(flow, 0, sizeof(*flow));
                        break;
                    }
                    if (flow->kind == MB_FLOW_CONTINUE && label_matches(expr->label, flow->label)) {
                        memset(flow, 0, sizeof(*flow));
                    } else if (flow->kind != MB_FLOW_NONE) {
                        return true;
                    }
                }
                *out = mb_cval_unit();
                return true;
            }
        }

        case MB_EXPR_MATCH: {
            MbConstVal scrut;
            const MbExpr *scrut_e = (expr->cond != NULL) ? expr->cond : expr->lhs;
            if (!eval_expr_flow(env, scrut_e, MB_PRIM_NONE, &scrut, flow)) {
                return false;
            }
            if (flow->kind != MB_FLOW_NONE) {
                return true;
            }
            for (i = 0u; i < expr->arm_count; i += 1u) {
                const MbMatchArm *arm = &expr->arms[i];
                size_t enter_depth = env->scope_depth + 1u;
                bool matched;
                if (!const_pattern_supported(env, arm->pat) ||
                    !const_pattern_supported(env, arm->guard_pat)) { return false; }
                env->scope_depth = enter_depth;
                if (!match_in_scope(env, arm->pat, &scrut, &matched)) { return false; }
                if (matched && arm->guard_pat != NULL && arm->guard_scrut != NULL) {
                    MbConstVal gs;
                    if (!eval_expr_flow(env, arm->guard_scrut, MB_PRIM_NONE, &gs, flow)) {
                        pop_scope_locals(env, enter_depth);
                        env->scope_depth = enter_depth - 1u;
                        return false;
                    }
                    if (flow->kind != MB_FLOW_NONE) {
                        pop_scope_locals(env, enter_depth);
                        env->scope_depth = enter_depth - 1u;
                        return true;
                    }
                    if (!match_in_scope(env, arm->guard_pat, &gs, &matched)) { return false; }
                }
                if (matched && arm->guard != NULL) {
                    MbConstVal gv;
                    if (!eval_expr_flow(env, arm->guard, MB_PRIM_BOOL, &gv, flow)) {
                        pop_scope_locals(env, enter_depth);
                        env->scope_depth = enter_depth - 1u;
                        return false;
                    }
                    if (flow->kind != MB_FLOW_NONE) {
                        pop_scope_locals(env, enter_depth);
                        env->scope_depth = enter_depth - 1u;
                        return true;
                    }
                    matched = (gv.kind == MB_CVAL_BOOL && gv.v.b);
                }
                if (matched) {
                    bool ok = eval_expr_flow(env, arm->body, expected_prim, out, flow);
                    pop_scope_locals(env, enter_depth);
                    env->scope_depth = enter_depth - 1u;
                    return ok;
                }
                pop_scope_locals(env, enter_depth);
                env->scope_depth = enter_depth - 1u;
            }
            ce_set_err(env, MB_CERR_MATCH_NON_EXHAUSTIVE, expr->span, "no match arm matched in const match");
            return false;
        }

        case MB_EXPR_BREAK: {
            MbConstVal bv = mb_cval_unit();
            bool has_v = false;
            if (expr->lhs != NULL) {
                if (!eval_expr_flow(env, expr->lhs, MB_PRIM_NONE, &bv, flow)) {
                    return false;
                }
                if (flow->kind != MB_FLOW_NONE) {
                    return true;
                }
                has_v = true;
            }
            flow->kind = MB_FLOW_BREAK;
            flow->label = expr->label;
            flow->val = bv;
            flow->has_val = has_v;
            *out = mb_cval_unit();
            return true;
        }

        case MB_EXPR_CONTINUE:
            flow->kind = MB_FLOW_CONTINUE;
            flow->label = expr->label;
            flow->has_val = false;
            *out = mb_cval_unit();
            return true;

        case MB_EXPR_RETURN: {
            MbConstVal rv = mb_cval_unit();
            bool has_v = false;
            if (expr->lhs != NULL) {
                if (!eval_expr_flow(env, expr->lhs, MB_PRIM_NONE, &rv, flow)) {
                    return false;
                }
                if (flow->kind != MB_FLOW_NONE) {
                    return true;
                }
                has_v = true;
            }
            flow->kind = MB_FLOW_RETURN;
            flow->label = mb_str_empty();
            flow->val = rv;
            flow->has_val = has_v;
            *out = mb_cval_unit();
            return true;
        }

        default:
            ce_set_err(env, MB_CERR_NON_CONST_EXPR, expr->span, "expression kind is not supported in const evaluation");
            return false;
    }
}

/* =========================================================================
 * Public evaluation entry points
 * ========================================================================= */

static bool eval_expr_in_scope(MbConstEnv *env, const MbExpr *expr, const MbStr *scope, MbConstVal *out) {
    MbFlow flow;
    MbStr saved_scope;
    MbStr saved_impl;
    bool ok;
    if (env == NULL || expr == NULL || out == NULL) {
        return false;
    }
    saved_scope = env->cur_scope_prefix;
    saved_impl = env->cur_impl_type;
    if (scope != NULL) {
        env->cur_scope_prefix = *scope;
    } else if (saved_scope.len == 0u) {
        const MbConstItemRec *best = NULL;
        size_t best_len = 0u;
        size_t i;
        for (i = 0u; i < env->const_count; i += 1u) {
            const MbConstItemRec *rec = &env->consts[i];
            if (rec->expr == expr) {
                size_t len = extract_scope_prefix(rec->name).len;
                if (len > best_len) {
                    best = rec;
                    best_len = len;
                }
            }
        }
        if (best != NULL) {
            set_const_definition_scope(env, best);
        }
    }
    memset(&flow, 0, sizeof(flow));
    ok = eval_expr_flow(env, expr, MB_PRIM_NONE, out, &flow);
    env->cur_scope_prefix = saved_scope;
    env->cur_impl_type = saved_impl;
    if (!ok) {
        return false;
    }
    if (flow.kind != MB_FLOW_NONE) {
        ce_set_err(env, MB_CERR_INVALID_FLOW, expr->span, "break/continue/return outside enclosing loop or fn");
        return false;
    }
    return materialize_public_cval(env, out, expr->span);
}

bool mb_const_eval_expr(MbConstEnv *env, const MbExpr *expr, MbConstVal *out) {
    return eval_expr_in_scope(env, expr, NULL, out);
}

bool mb_const_eval_in_scope(MbConstEnv *env, const MbExpr *expr, MbStr scope, MbConstVal *out) {
    return eval_expr_in_scope(env, expr, &scope, out);
}

static bool eval_const_item_internal(MbConstEnv *env, MbStr name, MbConstVal *out) {
    MbConstItemRec *rec;
    MbFlow flow;
    MbConstVal val;
    MbPrimKind hint = MB_PRIM_NONE;
    MbSpan zero_span;

    memset(&zero_span, 0, sizeof(zero_span));
    if (env == NULL || out == NULL) {
        return false;
    }
    if (lookup_const_param(env, name, out)) {
        return true;
    }
    rec = find_const_rec(env, name);
    if (rec == NULL) {
        ce_set_err_named(env, MB_CERR_UNKNOWN_IDENT, zero_span, "unknown const item: ", name);
        return false;
    }
    name = rec->name;
    if (rec->state == MB_CEVAL_DONE) {
        *out = cval_deep_clone(env->arena, &rec->val);
        return true;
    }
    if (rec->state == MB_CEVAL_EVALUATING) {
        ce_set_err_named(env, MB_CERR_CYCLE, zero_span, "cyclic const dependency: ", name);
        return false;
    }
    if (rec->expr == NULL) {
        ce_set_err_named(env, MB_CERR_NON_CONST_EXPR, zero_span, "const item has no initializer: ", name);
        return false;
    }

    if (rec->ty != NULL && rec->ty->kind == MB_TY_PRIM) {
        hint = rec->ty->prim;
    }

    rec->state = MB_CEVAL_EVALUATING;
    memset(&flow, 0, sizeof(flow));
    val = mb_cval_unit();
    {
        MbStr saved_scope = env->cur_scope_prefix;
        MbStr saved_impl = env->cur_impl_type;
        bool ok;
        set_const_definition_scope(env, rec);
        ok = eval_expr_flow(env, rec->expr, hint, &val, &flow);
        env->cur_scope_prefix = saved_scope;
        env->cur_impl_type = saved_impl;
        /* A block-local item may grow the const table during evaluation. */
        rec = find_const_rec(env, name);
        if (!ok) {
            rec->state = MB_CEVAL_UNVISITED;
            return false;
        }
    }
    if (flow.kind != MB_FLOW_NONE) {
        rec->state = MB_CEVAL_UNVISITED;
        ce_set_err(env, MB_CERR_INVALID_FLOW, rec->expr->span, "control flow escaped const item");
        return false;
    }
    if (hint != MB_PRIM_NONE && hint != MB_PRIM_UNIT) {
        if (!coerce_val_to_prim(env, &val, hint, rec->expr->span, &val)) {
            rec->state = MB_CEVAL_UNVISITED;
            return false;
        }
    }
    rec->val = cval_deep_clone(env->arena, &val);
    rec->state = MB_CEVAL_DONE;
    *out = val;
    return true;
}

bool mb_const_eval_const(MbConstEnv *env, MbStr name, MbConstVal *out) {
    MbSpan span = {0};
    MbConstItemRec *rec;
    if (env == NULL || out == NULL) {
        return false;
    }
    if (lookup_const_param(env, name, out)) {
        return materialize_public_cval(env, out, span);
    }
    rec = find_const_rec_scoped(env, name);
    if (rec != NULL) {
        name = rec->name;
    }
    if (!eval_const_item_internal(env, name, out)) {
        return false;
    }
    return materialize_public_cval(env, out, span);
}

bool mb_const_eval_fn_call(
    MbConstEnv *env,
    MbStr fn_name,
    const MbConstVal *args,
    size_t arg_count,
    MbConstVal *out
) {
    const MbConstFnRec *rec;
    const MbItem *item;
    MbStr saved_scope;
    MbStr saved_impl;
    bool ok;
    MbSpan zero_span;
    memset(&zero_span, 0, sizeof(zero_span));
    if (env == NULL || out == NULL) {
        return false;
    }
    rec = find_fn_rec_scoped(env, mb_str_empty(), fn_name, arg_count);
    if (rec == NULL) {
        ce_set_err_named(env, MB_CERR_UNKNOWN_FN, zero_span, "unknown const fn: ", fn_name);
        return false;
    }
    item = rec->fn_item;
    saved_scope = env->cur_scope_prefix;
    saved_impl = env->cur_impl_type;
    env->cur_scope_prefix = fn_definition_scope(rec);
    env->cur_impl_type = rec->owner_type;
    ok = eval_const_fn_item(env, item, args, arg_count, item->span, out);
    env->cur_scope_prefix = saved_scope;
    env->cur_impl_type = saved_impl;
    if (!ok) {
        return false;
    }
    return materialize_public_cval(env, out, item->span);
}

bool mb_const_eval_array_len(MbConstEnv *env, const MbExpr *len_expr, uint64_t *out_len) {
    MbConstVal v;
    MbFlow flow;
    uint64_t len = 0u;
    if (env == NULL || len_expr == NULL || out_len == NULL) {
        return false;
    }
    memset(&flow, 0, sizeof(flow));
    if (!eval_expr_flow(env, len_expr, MB_PRIM_USIZE, &v, &flow)) {
        return false;
    }
    if (flow.kind != MB_FLOW_NONE) {
        ce_set_err(env, MB_CERR_INVALID_FLOW, len_expr->span, "control flow in array length expr");
        return false;
    }
    if (!mb_cval_as_u64(&v, &len)) {
        ce_set_err(env, MB_CERR_NEGATIVE_ARRAY_LEN, len_expr->span, "array length must be a non-negative usize");
        return false;
    }
    *out_len = len;
    return true;
}

/* =========================================================================
 * Type substitution & array instantiation under active generic bindings
 * ========================================================================= */

bool mb_const_subst_type(MbConstEnv *env, const MbType *ty, MbType **out_ty) {
    MbType *dst;
    size_t i;
    if (env == NULL || out_ty == NULL) {
        return false;
    }
    if (ty == NULL) {
        *out_ty = NULL;
        return true;
    }
    if (ty->kind == MB_TY_TYPE_PARAM) {
        const MbType *bound = lookup_type_param(env, ty->name);
        if (bound != NULL) {
            return mb_const_subst_type(env, bound, out_ty);
        }
    }
    if (ty->kind == MB_TY_NAMED && ty->type_arg_count == 0u) {
        const MbType *bound = lookup_type_param(env, ty->name);
        if (bound != NULL) {
            return mb_const_subst_type(env, bound, out_ty);
        }
    }

    dst = (MbType *)mb_arena_alloc(env->arena, sizeof(MbType), 8u);
    *dst = *ty;
    if (ty->inner != NULL) {
        if (!mb_const_subst_type(env, ty->inner, &dst->inner)) {
            return false;
        }
    }
    if (ty->type_arg_count > 0u) {
        dst->type_args = (MbType **)mb_arena_alloc_array(
            env->arena, ty->type_arg_count, sizeof(MbType *), 8u
        );
        for (i = 0u; i < ty->type_arg_count; i += 1u) {
            if (!mb_const_subst_type(env, ty->type_args[i], &dst->type_args[i])) {
                return false;
            }
        }
    }
    if (ty->kind == MB_TY_ARRAY && ty->array_len_const.len > 0u) {
        uint64_t len = 0u;
        if (!resolve_array_len_ident(env, ty->array_len_const, ty->span, &len)) {
            return false;
        }
        dst->array_len = len;
        dst->array_len_const = mb_str_empty();
    }
    *out_ty = dst;
    return true;
}

bool mb_const_instantiate_array_type(
    MbConstEnv *env,
    const MbType *elem_ty,
    const MbExpr *len_expr,
    MbType **out_ty
) {
    MbType *subst_elem = NULL;
    MbType *arr;
    uint64_t len = 0u;
    if (env == NULL || elem_ty == NULL || len_expr == NULL || out_ty == NULL) {
        return false;
    }
    if (!mb_const_subst_type(env, elem_ty, &subst_elem)) {
        return false;
    }
    if (!mb_const_eval_array_len(env, len_expr, &len)) {
        return false;
    }
    arr = (MbType *)mb_arena_alloc(env->arena, sizeof(MbType), 8u);
    arr->kind = MB_TY_ARRAY;
    arr->span = len_expr->span;
    arr->inner = subst_elem;
    arr->array_len = len;
    arr->array_len_const = mb_str_empty();
    arr->resolved_sym_idx = -1;
    arr->closure_id = -1;
    arr->dyn_trait_idx = -1;
    *out_ty = arr;
    return true;
}

/* =========================================================================
 * Canonical deterministic C99 mangling & monomorphization cache
 * ========================================================================= */

static const char *ce_prim_mangle_name(MbPrimKind p) {
    switch (p) {
        case MB_PRIM_UNIT:  return "unit";
        case MB_PRIM_BOOL:  return "bool";
        case MB_PRIM_U8:    return "u8";
        case MB_PRIM_U16:   return "u16";
        case MB_PRIM_U32:   return "u32";
        case MB_PRIM_U64:   return "u64";
        case MB_PRIM_U128:  return "u128";
        case MB_PRIM_USIZE: return "usize";
        case MB_PRIM_I8:    return "i8";
        case MB_PRIM_I16:   return "i16";
        case MB_PRIM_I32:   return "i32";
        case MB_PRIM_I64:   return "i64";
        case MB_PRIM_I128:  return "i128";
        case MB_PRIM_ISIZE: return "isize";
        case MB_PRIM_F32:   return "f32";
        case MB_PRIM_F64:   return "f64";
        case MB_PRIM_CHAR:  return "char";
        case MB_PRIM_STR:   return "str";
        case MB_PRIM_NEVER: return "never";
        case MB_PRIM_NONE:  return "unit";
    }
    return "unit";
}

static void mangle_ident_sanitized(MbStrBuf *sb, MbStr s) {
    size_t i;
    for (i = 0u; i < s.len; i += 1u) {
        unsigned char c = (unsigned char)s.ptr[i];
        if ((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') ||
            (c >= '0' && c <= '9') || c == '_') {
            mb_strbuf_push_char(sb, (char)c);
        } else {
            mb_strbuf_push_char(sb, '_');
        }
    }
}

void mb_const_mangle_val_into(MbStrBuf *sb, const MbConstVal *val) {
    size_t i;
    if (sb == NULL || val == NULL) {
        return;
    }
    switch (val->kind) {
        case MB_CVAL_UNIT:
            mb_strbuf_push_cstr(sb, "cunit");
            return;
        case MB_CVAL_BOOL:
            mb_strbuf_push_cstr(sb, val->v.b ? "ctrue" : "cfalse");
            return;
        case MB_CVAL_U64:
            mb_strbuf_push_char(sb, 'c');
            mb_strbuf_push_u64(sb, val->v.u64);
            return;
        case MB_CVAL_I64:
            if (val->v.i64 < 0) {
                uint64_t mag = (uint64_t)(-(val->v.i64 + 1)) + 1u;
                mb_strbuf_push_cstr(sb, "cn");
                mb_strbuf_push_u64(sb, mag);
            } else {
                mb_strbuf_push_char(sb, 'c');
                mb_strbuf_push_u64(sb, (uint64_t)val->v.i64);
            }
            return;
        case MB_CVAL_U128:
            if (val->v.u128.hi == 0u) {
                mb_strbuf_push_char(sb, 'c');
                mb_strbuf_push_u64(sb, val->v.u128.lo);
            } else {
                mb_strbuf_push_cstr(sb, "cu128_");
                strbuf_push_hex_u64(sb, val->v.u128.hi, 1u);
                mb_strbuf_push_char(sb, '_');
                strbuf_push_hex_u64(sb, val->v.u128.lo, 16u);
            }
            return;
        case MB_CVAL_I128: {
            int64_t s64 = 0;
            if (mb_cval_as_i64(val, &s64)) {
                MbConstVal tmp = mb_cval_i64(s64, MB_PRIM_I64);
                mb_const_mangle_val_into(sb, &tmp);
            } else if (i128_is_neg(val->v.i128)) {
                MbU128 mag = u128_neg_wrap(mb_u128_make(val->v.i128.hi, val->v.i128.lo));
                mb_strbuf_push_cstr(sb, "ci128n_");
                strbuf_push_hex_u64(sb, mag.hi, 1u);
                mb_strbuf_push_char(sb, '_');
                strbuf_push_hex_u64(sb, mag.lo, 16u);
            } else {
                mb_strbuf_push_cstr(sb, "ci128_");
                strbuf_push_hex_u64(sb, val->v.i128.hi, 1u);
                mb_strbuf_push_char(sb, '_');
                strbuf_push_hex_u64(sb, val->v.i128.lo, 16u);
            }
            return;
        }
        case MB_CVAL_CHAR:
            mb_strbuf_push_cstr(sb, "cch");
            strbuf_push_hex_u64(sb, (uint64_t)val->v.ch, 1u);
            return;
        case MB_CVAL_STR: {
            static const char hex[] = "0123456789abcdef";
            mb_strbuf_push_cstr(sb, "cstr");
            mb_strbuf_push_u64(sb, (uint64_t)val->v.str.len);
            mb_strbuf_push_char(sb, '_');
            for (i = 0u; i < val->v.str.len; i += 1u) {
                unsigned char b = (unsigned char)val->v.str.ptr[i];
                mb_strbuf_push_char(sb, hex[(b >> 4u) & 0xFu]);
                mb_strbuf_push_char(sb, hex[b & 0xFu]);
            }
            return;
        }
        case MB_CVAL_ARRAY:
        case MB_CVAL_BYTES:
        case MB_CVAL_MUT_SLICE:
            mb_strbuf_push_cstr(sb, "carr");
            mb_strbuf_push_u64(sb, (uint64_t)cval_seq_len(val));
            for (i = 0u; i < cval_seq_len(val); i += 1u) {
                MbConstVal elem = cval_slice_elem(val, i);
                mb_strbuf_push_char(sb, '_');
                mb_const_mangle_val_into(sb, &elem);
            }
            return;
        case MB_CVAL_MUT_REF:
            mb_strbuf_push_cstr(sb, "cmutref");
            return;
        case MB_CVAL_STRUCT:
            mb_strbuf_push_cstr(sb, "cst_");
            mangle_ident_sanitized(sb, val->v.st.type_name);
            for (i = 0u; i < val->v.st.field_count; i += 1u) {
                mb_strbuf_push_char(sb, '_');
                mb_const_mangle_val_into(sb, val->v.st.fields[i].val);
            }
            return;
        case MB_CVAL_ENUM:
            mb_strbuf_push_cstr(sb, "cen_");
            mangle_ident_sanitized(sb, val->v.en.enum_name);
            mb_strbuf_push_char(sb, '_');
            mangle_ident_sanitized(sb, val->v.en.variant_name);
            for (i = 0u; i < val->v.en.tuple_count; i += 1u) {
                mb_strbuf_push_char(sb, '_');
                mb_const_mangle_val_into(sb, &val->v.en.tuple_vals[i]);
            }
            for (i = 0u; i < val->v.en.field_count; i += 1u) {
                mb_strbuf_push_char(sb, '_');
                mb_const_mangle_val_into(sb, val->v.en.fields[i].val);
            }
            return;
    }
}

void mb_const_mangle_type_into(MbConstEnv *env, MbStrBuf *sb, const MbType *ty) {
    size_t i;
    if (sb == NULL) {
        return;
    }
    if (ty == NULL) {
        mb_strbuf_push_cstr(sb, "unit");
        return;
    }
    switch (ty->kind) {
        case MB_TY_INFER:
            mb_strbuf_push_char(sb, '_');
            return;
        case MB_TY_PRIM:
            mb_strbuf_push_cstr(sb, ce_prim_mangle_name(ty->prim));
            return;
        case MB_TY_CONST_VAL:
            if (ty->const_is_bool) {
                mb_strbuf_push_cstr(sb, ty->array_len != 0u ? "ctrue" : "cfalse");
            } else {
                mb_strbuf_push_char(sb, 'c');
                mb_strbuf_push_u64(sb, ty->array_len);
            }
            return;
        case MB_TY_TYPE_PARAM: {
            const MbType *bound = (env != NULL) ? lookup_type_param(env, ty->name) : NULL;
            if (bound != NULL) {
                mb_const_mangle_type_into(env, sb, bound);
            } else {
                mangle_ident_sanitized(sb, ty->name);
            }
            return;
        }
        case MB_TY_NAMED: {
            if (env != NULL && ty->type_arg_count == 0u) {
                const MbType *bound = lookup_type_param(env, ty->name);
                if (bound != NULL) {
                    mb_const_mangle_type_into(env, sb, bound);
                    return;
                }
            }
            mb_mangle_named_prefix(sb, ty->name);
            mangle_ident_sanitized(sb, ty->name);
            for (i = 0u; i < ty->type_arg_count; i += 1u) {
                mb_strbuf_push_cstr(sb, "__");
                mb_const_mangle_type_into(env, sb, ty->type_args[i]);
            }
            return;
        }
        case MB_TY_REF:
            if (ty->inner != NULL && ty->inner->kind == MB_TY_SLICE && ty->inner->is_unsized_slice) {
                mb_strbuf_push_cstr(sb, mb_slice_mangle_prefix(ty));
                mb_const_mangle_type_into(env, sb, ty->inner->inner);
                return;
            }
            if (ty->inner != NULL && ty->inner->kind == MB_TY_PRIM && ty->inner->prim == MB_PRIM_STR) {
                mb_strbuf_push_cstr(sb, "str");
                return;
            }
            mb_strbuf_push_cstr(sb, ty->is_mut ? "mutref_" : "ref_");
            mb_const_mangle_type_into(env, sb, ty->inner);
            return;
        case MB_TY_RAW_PTR:
            mb_strbuf_push_cstr(sb, ty->is_mut ? "mptr_" : "cptr_");
            mb_const_mangle_type_into(env, sb, ty->inner);
            return;
        case MB_TY_SLICE:
            mb_strbuf_push_cstr(sb, mb_slice_mangle_prefix(ty));
            mb_const_mangle_type_into(env, sb, ty->inner);
            return;
        case MB_TY_ARRAY: {
            uint64_t len = ty->array_len;
            if (env != NULL && ty->array_len_const.len > 0u) {
                uint64_t resolved = 0u;
                if (resolve_array_len_ident(env, ty->array_len_const, ty->span, &resolved)) {
                    len = resolved;
                }
            }
            mb_strbuf_push_cstr(sb, "arr");
            mb_strbuf_push_u64(sb, len);
            mb_strbuf_push_char(sb, '_');
            mb_const_mangle_type_into(env, sb, ty->inner);
            return;
        }
        case MB_TY_TUPLE:
            mb_strbuf_push_cstr(sb, "MbTuple");
            mb_strbuf_push_u64(sb, (uint64_t)ty->type_arg_count);
            for (i = 0u; i < ty->type_arg_count; i += 1u) {
                mb_strbuf_push_cstr(sb, "__");
                mb_const_mangle_type_into(env, sb, ty->type_args[i]);
            }
            return;
        case MB_TY_ASSOC_PROJ:
            mb_strbuf_push_cstr(sb, "assoc_");
            mb_const_mangle_type_into(env, sb, ty->inner);
            mb_strbuf_push_cstr(sb, "__");
            mangle_ident_sanitized(sb, ty->name);
            return;
        case MB_TY_IMPL_TRAIT:
            mb_strbuf_push_cstr(sb, "impl_");
            mangle_ident_sanitized(sb, ty->name);
            return;
        case MB_TY_DYN_TRAIT:
            mb_strbuf_push_cstr(sb, "dyn_");
            mangle_ident_sanitized(sb, ty->name);
            return;
        case MB_TY_FN_PTR:
            mb_strbuf_push_cstr(sb, "fnptr");
            for (i = 0u; i < ty->type_arg_count; i += 1u) {
                mb_strbuf_push_char(sb, '_');
                mb_const_mangle_type_into(env, sb, ty->type_args[i]);
            }
            return;
    }
}

MbStr mb_const_mangle_inst_key(
    MbConstEnv *env,
    MbStr base_name,
    const MbGenericArg *args,
    size_t arg_count
) {
    MbStrBuf sb;
    MbStr out;
    size_t i;
    if (env == NULL || env->arena == NULL || (arg_count != 0u && args == NULL)) {
        return mb_str_empty();
    }
    mb_strbuf_init(&sb);
    mangle_ident_sanitized(&sb, base_name);
    for (i = 0u; i < arg_count; i += 1u) {
        mb_strbuf_push_cstr(&sb, "__");
        if (args[i].kind == MB_GARG_TYPE) {
            mb_const_mangle_type_into(env, &sb, args[i].ty);
        } else {
            mb_const_mangle_val_into(&sb, &args[i].cval);
        }
    }
    out = mb_arena_copy_str(env->arena, mb_strbuf_as_str(&sb));
    mb_strbuf_free(&sb);
    return out;
}

const MbConstMonoEntry *mb_const_find_mono(const MbConstEnv *env, MbStr mangled_key) {
    size_t i;
    if (env == NULL) {
        return NULL;
    }
    for (i = 0u; i < env->mono_count; i += 1u) {
        if (mb_str_eq(env->monos[i].mangled_key, mangled_key)) {
            return &env->monos[i];
        }
    }
    return NULL;
}

bool mb_const_instantiate_struct(
    MbConstEnv *env,
    const MbItem *struct_tmpl,
    const MbGenericArg *args,
    size_t arg_count,
    MbStr *out_mangled_name,
    MbTypeLayout *out_layout
) {
    MbStr mangled;
    const MbConstMonoEntry *cached;
    MbTypeBinding *ty_binds = NULL;
    size_t ty_count = 0u;
    MbConstBinding *const_binds = NULL;
    size_t const_count = 0u;
    MbTypeLayout layout;
    MbConstMonoEntry entry;
    size_t i;

    if (env == NULL || env->arena == NULL || struct_tmpl == NULL || struct_tmpl->kind != MB_ITEM_STRUCT ||
        (arg_count != 0u && (args == NULL || struct_tmpl->generics == NULL))) {
        return false;
    }
    if (arg_count != struct_tmpl->generic_count) {
        ce_set_err(env, MB_CERR_ARITY_MISMATCH, struct_tmpl->span, "generic argument count mismatch");
        return false;
    }

    mangled = mb_const_mangle_inst_key(env, struct_tmpl->name, args, arg_count);
    cached = mb_const_find_mono(env, mangled);
    if (cached != NULL) {
        if (out_mangled_name != NULL) {
            *out_mangled_name = cached->mangled_key;
        }
        if (out_layout != NULL && cached->has_layout) {
            *out_layout = cached->layout;
        }
        return true;
    }

    if (arg_count > 0u) {
        ty_binds = (MbTypeBinding *)mb_arena_alloc_array(
            env->arena, arg_count, sizeof(MbTypeBinding), 8u
        );
        const_binds = (MbConstBinding *)mb_arena_alloc_array(
            env->arena, arg_count, sizeof(MbConstBinding), 8u
        );
        for (i = 0u; i < arg_count; i += 1u) {
            if (args[i].kind == MB_GARG_TYPE) {
                ty_binds[ty_count].name = struct_tmpl->generics[i].name;
                ty_binds[ty_count].ty = args[i].ty;
                ty_count += 1u;
            } else {
                const_binds[const_count].name = struct_tmpl->generics[i].name;
                const_binds[const_count].val = args[i].cval;
                const_count += 1u;
            }
        }
    }

    if (!mb_const_env_push_generic_scope(env, ty_binds, ty_count, const_binds, const_count)) {
        return false;
    }
    if (!compute_struct_layout(env, struct_tmpl, mangled, &layout)) {
        mb_const_env_pop_generic_scope(env);
        return false;
    }
    mb_const_env_pop_generic_scope(env);

    (void)mb_const_env_register_layout(env, &layout);

    memset(&entry, 0, sizeof(entry));
    entry.mangled_key = mangled;
    entry.base_name = mb_arena_copy_str(env->arena, struct_tmpl->name);
    entry.arg_count = arg_count;
    if (arg_count > 0u) {
        entry.args = (MbGenericArg *)mb_arena_alloc_array(
            env->arena, arg_count, sizeof(MbGenericArg), 8u
        );
        for (i = 0u; i < arg_count; i += 1u) {
            entry.args[i] = args[i];
            if (args[i].kind == MB_GARG_CONST) {
                entry.args[i].cval = cval_deep_clone(env->arena, &args[i].cval);
            }
        }
    }
    entry.layout = layout;
    entry.has_layout = true;

    if (env->mono_count == env->mono_cap) {
        size_t next_cap = mb_ce_next_cap(env->mono_cap, 16u);
        env->monos = (MbConstMonoEntry *)mb_ce_realloc(
            env->monos, next_cap, sizeof(MbConstMonoEntry), "monos"
        );
        env->mono_cap = next_cap;
    }
    env->monos[env->mono_count] = entry;
    env->mono_count += 1u;

    if (out_mangled_name != NULL) {
        *out_mangled_name = mangled;
    }
    if (out_layout != NULL) {
        *out_layout = layout;
    }
    return true;
}
