#include "const_eval.h"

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
    if (env == NULL) {
        return;
    }
    memset(env, 0, sizeof(*env));
    env->arena = arena;
    env->err_out = err_out;
    env->fuel_limit = 4000000u;
    env->fuel_used = 0u;
    env->max_call_depth = 128u;
    env->cur_call_depth = 0u;
    env->max_array_elems = 65536u;
    env->ptr_size = 8u;
    env->ptr_align = 8u;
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

static int64_t u64_to_i64_bits(uint64_t u) {
    if (u <= (uint64_t)INT64_MAX) {
        return (int64_t)u;
    }
    return -(int64_t)(~u) - 1;
}

static int64_t i64_sign_extend_bits(uint64_t raw, unsigned bits) {
    uint64_t mask = u64_mask_bits(bits);
    uint64_t sign_bit = (uint64_t)1u << (bits - 1u);
    uint64_t v = raw & mask;
    if ((v & sign_bit) != 0u) {
        v |= ~mask;
    }
    return u64_to_i64_bits(v);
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
    memset(&v, 0, sizeof(v));
    v.kind = MB_CVAL_I64;
    v.int_prim = prim;
    v.v.i64 = val;
    return v;
}

MbConstVal mb_cval_u64(uint64_t val, MbPrimKind prim) {
    MbConstVal v;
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
        out.v.arr.elems = (MbConstVal *)mb_arena_alloc_array(arena, v->v.arr.len, sizeof(MbConstVal), 8u);
        for (i = 0u; i < v->v.arr.len; i += 1u) {
            out.v.arr.elems[i] = cval_deep_clone(arena, &v->v.arr.elems[i]);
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
                *out = u64_to_i64_bits(v->v.i128.lo);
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
            if (a->v.arr.len != b->v.arr.len) {
                return false;
            }
            for (i = 0u; i < a->v.arr.len; i += 1u) {
                if (!mb_cval_eq(&a->v.arr.elems[i], &b->v.arr.elems[i])) {
                    return false;
                }
            }
            return true;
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
            mb_strbuf_push_char(sb, '[');
            for (i = 0u; i < v->v.arr.len; i += 1u) {
                if (i > 0u) {
                    mb_strbuf_push_cstr(sb, ", ");
                }
                mb_cval_format_into(sb, &v->v.arr.elems[i]);
            }
            mb_strbuf_push_char(sb, ']');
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

static MbConstItemRec *find_const_rec(MbConstEnv *env, MbStr name) {
    size_t i;
    for (i = env->const_count; i > 0u; i -= 1u) {
        if (mb_str_eq(env->consts[i - 1u].name, name)) {
            return &env->consts[i - 1u];
        }
    }
    return NULL;
}

static const MbConstFnRec *find_fn_rec(const MbConstEnv *env, MbStr owner_type, MbStr name) {
    size_t i;
    for (i = env->fn_count; i > 0u; i -= 1u) {
        const MbConstFnRec *rec = &env->fns[i - 1u];
        if (mb_str_eq(rec->owner_type, owner_type) && mb_str_eq(rec->name, name)) {
            return rec;
        }
    }
    return NULL;
}

static const MbItem *find_type_def(const MbConstEnv *env, MbStr name) {
    size_t i;
    for (i = env->type_def_count; i > 0u; i -= 1u) {
        if (mb_str_eq(env->type_defs[i - 1u].name, name)) {
            return env->type_defs[i - 1u].item;
        }
    }
    return NULL;
}

static const MbTypeLayout *find_layout(const MbConstEnv *env, MbStr name) {
    size_t i;
    for (i = env->layout_count; i > 0u; i -= 1u) {
        if (mb_str_eq(env->layouts[i - 1u].type_name, name)) {
            return &env->layouts[i - 1u];
        }
    }
    return NULL;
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
        size_t next_cap = (env->local_cap == 0u) ? 32u : (env->local_cap * 2u);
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
    if (env == NULL || name.len == 0u) {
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
        size_t next_cap = (env->const_cap == 0u) ? 32u : (env->const_cap * 2u);
        env->consts = (MbConstItemRec *)mb_ce_realloc(
            env->consts, next_cap, sizeof(MbConstItemRec), "consts"
        );
        env->const_cap = next_cap;
    }
    env->consts[env->const_count].name = mb_arena_copy_str(env->arena, name);
    env->consts[env->const_count].ty = ty;
    env->consts[env->const_count].expr = expr;
    env->consts[env->const_count].val = mb_cval_unit();
    env->consts[env->const_count].state = MB_CEVAL_UNVISITED;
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
    size_t i;
    if (env == NULL || method_name.len == 0u || fn_item == NULL) {
        return false;
    }
    for (i = 0u; i < env->fn_count; i += 1u) {
        if (mb_str_eq(env->fns[i].owner_type, owner_type) &&
            mb_str_eq(env->fns[i].name, method_name)) {
            env->fns[i].fn_item = fn_item;
            return true;
        }
    }
    if (env->fn_count == env->fn_cap) {
        size_t next_cap = (env->fn_cap == 0u) ? 32u : (env->fn_cap * 2u);
        env->fns = (MbConstFnRec *)mb_ce_realloc(
            env->fns, next_cap, sizeof(MbConstFnRec), "fns"
        );
        env->fn_cap = next_cap;
    }
    env->fns[env->fn_count].name = mb_arena_copy_str(env->arena, method_name);
    env->fns[env->fn_count].owner_type =
        (owner_type.len > 0u) ? mb_arena_copy_str(env->arena, owner_type) : mb_str_empty();
    env->fns[env->fn_count].fn_item = fn_item;
    env->fn_count += 1u;
    return true;
}

bool mb_const_env_register_fn(MbConstEnv *env, MbStr name, const MbItem *fn_item) {
    return mb_const_env_register_method(env, mb_str_empty(), name, fn_item);
}

static void register_type_def(MbConstEnv *env, MbStr name, const MbItem *item) {
    size_t i;
    if (env == NULL || name.len == 0u || item == NULL) {
        return;
    }
    for (i = 0u; i < env->type_def_count; i += 1u) {
        if (mb_str_eq(env->type_defs[i].name, name)) {
            env->type_defs[i].item = item;
            return;
        }
    }
    if (env->type_def_count == env->type_def_cap) {
        size_t next_cap = (env->type_def_cap == 0u) ? 32u : (env->type_def_cap * 2u);
        env->type_defs = (MbConstTypeDefRec *)mb_ce_realloc(
            env->type_defs, next_cap, sizeof(MbConstTypeDefRec), "type_defs"
        );
        env->type_def_cap = next_cap;
    }
    env->type_defs[env->type_def_count].name = mb_arena_copy_str(env->arena, name);
    env->type_defs[env->type_def_count].item = item;
    env->type_def_count += 1u;
}

bool mb_const_env_register_layout(MbConstEnv *env, const MbTypeLayout *layout) {
    MbTypeLayout copy;
    size_t i;
    if (env == NULL || layout == NULL || layout->type_name.len == 0u) {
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
    for (i = 0u; i < env->layout_count; i += 1u) {
        if (mb_str_eq(env->layouts[i].type_name, copy.type_name)) {
            env->layouts[i] = copy;
            return true;
        }
    }
    if (env->layout_count == env->layout_cap) {
        size_t next_cap = (env->layout_cap == 0u) ? 32u : (env->layout_cap * 2u);
        env->layouts = (MbTypeLayout *)mb_ce_realloc(
            env->layouts, next_cap, sizeof(MbTypeLayout), "layouts"
        );
        env->layout_cap = next_cap;
    }
    env->layouts[env->layout_count] = copy;
    env->layout_count += 1u;
    return true;
}

static MbStr join_scoped_name(MbArena *arena, MbStr prefix, MbStr name) {
    MbStrBuf sb;
    MbStr res;
    if (prefix.len == 0u) {
        return mb_arena_copy_str(arena, name);
    }
    mb_strbuf_init(&sb);
    mb_strbuf_push_str(&sb, prefix);
    mb_strbuf_push_cstr(&sb, "::");
    mb_strbuf_push_str(&sb, name);
    res = mb_arena_copy_str(arena, mb_strbuf_as_str(&sb));
    mb_strbuf_free(&sb);
    return res;
}

bool mb_const_env_register_item(MbConstEnv *env, const MbItem *item) {
    size_t i;
    if (env == NULL || item == NULL) {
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
            if (owner.len == 0u && item->impl_target_ty != NULL &&
                item->impl_target_ty->kind == MB_TY_NAMED) {
                owner = item->impl_target_ty->name;
            }
            for (i = 0u; i < item->method_count; i += 1u) {
                const MbItem *m = item->methods[i];
                if (m != NULL && m->is_const_fn) {
                    (void)mb_const_env_register_method(env, owner, m->name, m);
                }
            }
            for (i = 0u; i < item->assoc_const_count; i += 1u) {
                const MbItem *ac = item->assoc_consts[i];
                if (ac != NULL && ac->kind == MB_ITEM_CONST) {
                    MbStr full = join_scoped_name(env->arena, owner, ac->name);
                    (void)mb_const_env_register_const(env, full, ac->const_ty, ac->const_val);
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
    if (env == NULL || mod == NULL) {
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
    if (env == NULL) {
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
        size_t next_cap = (env->generic_frame_cap == 0u) ? 16u : (env->generic_frame_cap * 2u);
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

static bool compute_struct_layout(
    MbConstEnv *env,
    const MbItem *st,
    MbStr concrete_name,
    MbTypeLayout *out_layout
) {
    uint64_t offset = 0u;
    uint64_t max_align = 1u;
    uint64_t total_size = 0u;
    MbLayoutField *fields = NULL;
    size_t i;

    if (st->field_count > 0u) {
        fields = (MbLayoutField *)mb_arena_alloc_array(
            env->arena, st->field_count, sizeof(MbLayoutField), 8u
        );
    }
    for (i = 0u; i < st->field_count; i += 1u) {
        MbTypeLayout fl;
        uint64_t aligned_off = 0u;
        if (!mb_const_layout_of_type(env, st->fields[i].ty, &fl)) {
            return false;
        }
        if (fl.align == 0u) {
            fl.align = 1u;
        }
        if (fl.align > max_align) {
            max_align = fl.align;
        }
        if (!align_up_checked(offset, fl.align, &aligned_off)) {
            ce_set_err(env, MB_CERR_OVERFLOW, st->fields[i].span, "struct field offset overflow");
            return false;
        }
        fields[i].name = mb_arena_copy_str(env->arena, st->fields[i].name);
        fields[i].offset = aligned_off;
        fields[i].size = fl.size;
        fields[i].align = fl.align;
        if (aligned_off > UINT64_MAX - fl.size) {
            ce_set_err(env, MB_CERR_OVERFLOW, st->fields[i].span, "struct size overflow");
            return false;
        }
        offset = aligned_off + fl.size;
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

static bool compute_enum_layout(
    MbConstEnv *env,
    const MbItem *en,
    MbStr concrete_name,
    MbTypeLayout *out_layout
) {
    uint64_t max_payload_size = 0u;
    uint64_t max_payload_align = 1u;
    bool has_payload = false;
    size_t i;
    size_t j;

    for (i = 0u; i < en->variant_count; i += 1u) {
        const MbVariantDecl *vd = &en->variants[i];
        if (vd->kind == MB_VAR_TUPLE && vd->tuple_count > 0u) {
            uint64_t off = 0u;
            uint64_t align = 1u;
            uint64_t sz = 0u;
            has_payload = true;
            for (j = 0u; j < vd->tuple_count; j += 1u) {
                MbTypeLayout tl;
                if (!mb_const_layout_of_type(env, vd->tuple_tys[j], &tl)) {
                    return false;
                }
                if (tl.align > align) {
                    align = tl.align;
                }
                if (!align_up_checked(off, tl.align, &off) || off > UINT64_MAX - tl.size) {
                    ce_set_err(env, MB_CERR_OVERFLOW, vd->span, "enum payload size overflow");
                    return false;
                }
                off += tl.size;
            }
            if (!align_up_checked(off, align, &sz)) {
                ce_set_err(env, MB_CERR_OVERFLOW, vd->span, "enum payload align overflow");
                return false;
            }
            if (sz > max_payload_size) {
                max_payload_size = sz;
            }
            if (align > max_payload_align) {
                max_payload_align = align;
            }
        } else if (vd->kind == MB_VAR_STRUCT && vd->field_count > 0u) {
            uint64_t off = 0u;
            uint64_t align = 1u;
            uint64_t sz = 0u;
            has_payload = true;
            for (j = 0u; j < vd->field_count; j += 1u) {
                MbTypeLayout fl;
                if (!mb_const_layout_of_type(env, vd->fields[j].ty, &fl)) {
                    return false;
                }
                if (fl.align > align) {
                    align = fl.align;
                }
                if (!align_up_checked(off, fl.align, &off) || off > UINT64_MAX - fl.size) {
                    ce_set_err(env, MB_CERR_OVERFLOW, vd->span, "enum payload size overflow");
                    return false;
                }
                off += fl.size;
            }
            if (!align_up_checked(off, align, &sz)) {
                ce_set_err(env, MB_CERR_OVERFLOW, vd->span, "enum payload align overflow");
                return false;
            }
            if (sz > max_payload_size) {
                max_payload_size = sz;
            }
            if (align > max_payload_align) {
                max_payload_align = align;
            }
        }
    }

    out_layout->type_name = mb_arena_copy_str(env->arena, concrete_name);
    out_layout->fields = NULL;
    out_layout->field_count = 0u;
    if (!has_payload) {
        /* C-style unit enum discriminant (int32_t / C enum) */
        out_layout->size = 4u;
        out_layout->align = 4u;
        return true;
    }
    {
        uint64_t tag_size = 4u;
        uint64_t tag_align = 4u;
        uint64_t total_align = (max_payload_align > tag_align) ? max_payload_align : tag_align;
        uint64_t payload_off = 0u;
        uint64_t total_size = 0u;
        if (!align_up_checked(tag_size, max_payload_align, &payload_off) ||
            payload_off > UINT64_MAX - max_payload_size ||
            !align_up_checked(payload_off + max_payload_size, total_align, &total_size)) {
            ce_set_err(env, MB_CERR_OVERFLOW, en->span, "enum total size overflow");
            return false;
        }
        out_layout->size = total_size;
        out_layout->align = total_align;
        return true;
    }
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
    if (lookup_const_param(env, ident, &cv)) {
        if (!mb_cval_as_u64(&cv, out_len)) {
            ce_set_err(env, MB_CERR_NEGATIVE_ARRAY_LEN, span, "const generic array length must be non-negative integer");
            return false;
        }
        return true;
    }
    if (mb_const_eval_const(env, ident, &cv)) {
        if (!mb_cval_as_u64(&cv, out_len)) {
            ce_set_err(env, MB_CERR_NEGATIVE_ARRAY_LEN, span, "const array length must be non-negative integer");
            return false;
        }
        return true;
    }
    return false;
}

static bool mb_const_layout_of_type_inner(MbConstEnv *env, const MbType *ty, MbTypeLayout *out_layout);

bool mb_const_layout_of_type(MbConstEnv *env, const MbType *ty, MbTypeLayout *out_layout) {
    bool ok;
    if (env == NULL || ty == NULL || out_layout == NULL) {
        return false;
    }
    if (env->layout_depth >= 32u) {
        ce_set_err(env, MB_CERR_CYCLE, ty->span, "cyclic or deeply nested type layout");
        return false;
    }
    env->layout_depth += 1u;
    ok = mb_const_layout_of_type_inner(env, ty, out_layout);
    env->layout_depth -= 1u;
    return ok;
}

static bool mb_const_layout_of_type_inner(MbConstEnv *env, const MbType *ty, MbTypeLayout *out_layout) {
    MbSpan zero_span;
    memset(&zero_span, 0, sizeof(zero_span));
    memset(out_layout, 0, sizeof(*out_layout));
    switch (ty->kind) {
        case MB_TY_PRIM:
            switch (ty->prim) {
                case MB_PRIM_UNIT:
                case MB_PRIM_NEVER:
                case MB_PRIM_NONE:
                    out_layout->size = 0u;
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
                case MB_PRIM_F64:
                    out_layout->size = 8u;
                    out_layout->align = 8u;
                    return true;
                case MB_PRIM_U128:
                case MB_PRIM_I128:
                    out_layout->size = 16u;
                    out_layout->align = 16u;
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
        case MB_TY_TYPE_PARAM: {
            const MbType *bound = lookup_type_param(env, ty->name);
            if (bound == NULL) {
                ce_set_err_named(env, MB_CERR_UNKNOWN_LAYOUT, ty->span, "unbound type parameter: ", ty->name);
                return false;
            }
            return mb_const_layout_of_type(env, bound, out_layout);
        }
        case MB_TY_REF:
        case MB_TY_RAW_PTR:
            if (ty->inner != NULL &&
                ((ty->inner->kind == MB_TY_PRIM && ty->inner->prim == MB_PRIM_STR) ||
                 ty->inner->kind == MB_TY_SLICE ||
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
            if (!mb_const_layout_of_type(env, ty->inner, &elem_layout)) {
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
            uint64_t offset = 0u;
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
                if (!mb_const_layout_of_type(env, ty->type_args[i], &fl)) {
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
                    return mb_const_layout_of_type(env, bound, out_layout);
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
            def = find_type_def(env, ty->name);
            if (def != NULL) {
                if (def->kind == MB_ITEM_STRUCT) {
                    if (!compute_struct_layout(env, def, ty->name, out_layout)) {
                        return false;
                    }
                    return true;
                }
                if (def->kind == MB_ITEM_ENUM) {
                    if (!compute_enum_layout(env, def, ty->name, out_layout)) {
                        return false;
                    }
                    return true;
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

bool mb_const_offset_of(
    MbConstEnv *env,
    const MbType *ty,
    MbStr field_name,
    uint64_t *out_offset
) {
    MbTypeLayout layout;
    size_t i;
    if (!mb_const_layout_of_type(env, ty, &layout)) {
        return false;
    }
    for (i = 0u; i < layout.field_count; i += 1u) {
        if (mb_str_eq(layout.fields[i].name, field_name)) {
            if (out_offset != NULL) {
                *out_offset = layout.fields[i].offset;
            }
            return true;
        }
    }
    ce_set_err_named(env, MB_CERR_UNKNOWN_FIELD, ty->span, "unknown field in offset_of: ", field_name);
    return false;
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

static bool eval_cast_prim(
    MbConstEnv *env,
    const MbConstVal *src,
    MbPrimKind dst,
    MbSpan span,
    MbConstVal *out
) {
    /* Rust `as` cast semantics: truncating / zero-extending / sign-extending */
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
            case MB_CVAL_ENUM: raw = (uint64_t)(int64_t)src->v.en.variant_idx; break;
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

static bool eval_int_binop(
    MbConstEnv *env,
    MbBinOp op,
    MbConstVal lhs,
    MbConstVal rhs,
    bool wrapping,
    MbSpan span,
    MbConstVal *out
) {
    /* Shift ops take any integer type as RHS */
    if (op == MB_BIN_SHL || op == MB_BIN_SHR) {
        unsigned bits;
        uint64_t shift_u = 0u;
        unsigned k;
        if (!cval_is_int(&lhs) || !cval_is_int(&rhs)) {
            ce_set_err(env, MB_CERR_TYPE_MISMATCH, span, "shift requires integer operands");
            return false;
        }
        bits = (lhs.kind == MB_CVAL_U128 || lhs.kind == MB_CVAL_I128)
                   ? 128u
                   : prim_bit_width(lhs.int_prim, env->ptr_size);
        if (!mb_cval_as_u64(&rhs, &shift_u)) {
            if (!wrapping) {
                ce_set_err(env, MB_CERR_SHIFT_OVERFLOW, span, "negative or huge shift count");
                return false;
            }
            {
                int64_t si = 0;
                if (mb_cval_as_i64(&rhs, &si)) {
                    shift_u = (uint64_t)si;
                } else {
                    shift_u = 0u;
                }
            }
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
                if (a == i64_min_for_bits(bits) && b == -1) {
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
                if (a == i64_min_for_bits(bits) && b == -1) {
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

static bool eval_prim_assoc_const(
    const MbConstEnv *env,
    MbStr type_name,
    MbStr const_name,
    MbConstVal *out
) {
    MbPrimKind pk = MB_PRIM_NONE;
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

static bool pat_bound_to_i64(uint64_t mag, bool is_neg, int64_t *out) {
    if (is_neg) {
        if (mag == ((uint64_t)INT64_MAX + 1u)) {
            *out = INT64_MIN;
            return true;
        }
        if (mag <= (uint64_t)INT64_MAX) {
            *out = -(int64_t)mag;
            return true;
        }
        return false;
    }
    if (mag <= (uint64_t)INT64_MAX) {
        *out = (int64_t)mag;
        return true;
    }
    return false;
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
            return val->kind == MB_CVAL_STR && mb_str_eq(val->v.str, pat->name);
        case MB_PAT_INT: {
            if (pat->is_neg) {
                int64_t sv = 0;
                int64_t expected;
                if (!mb_cval_as_i64(val, &sv)) {
                    return false;
                }
                if (pat->int_val == ((uint64_t)INT64_MAX + 1u)) {
                    expected = INT64_MIN;
                } else if (pat->int_val <= (uint64_t)INT64_MAX) {
                    expected = -(int64_t)pat->int_val;
                } else {
                    return false;
                }
                return sv == expected;
            }
            {
                uint64_t uv = 0u;
                return mb_cval_as_u64(val, &uv) && uv == pat->int_val;
            }
        }
        case MB_PAT_RANGE: {
            if (pat->range_is_char) {
                if (val->kind != MB_CVAL_CHAR) {
                    return false;
                }
                if (pat->range_inclusive) {
                    return (uint64_t)val->v.ch >= pat->int_val &&
                           (uint64_t)val->v.ch <= pat->range_end_val;
                }
                return (uint64_t)val->v.ch >= pat->int_val &&
                       (uint64_t)val->v.ch < pat->range_end_val;
            }
            if (pat->is_neg || pat->range_end_neg || val->kind == MB_CVAL_I64) {
                int64_t sv = 0;
                int64_t lo = 0;
                int64_t hi = 0;
                if (!mb_cval_as_i64(val, &sv) ||
                    !pat_bound_to_i64(pat->int_val, pat->is_neg, &lo) ||
                    !pat_bound_to_i64(pat->range_end_val, pat->range_end_neg, &hi)) {
                    return false;
                }
                return pat->range_inclusive ? (sv >= lo && sv <= hi) : (sv >= lo && sv < hi);
            }
            {
                uint64_t uv = 0u;
                if (!mb_cval_as_u64(val, &uv)) {
                    return false;
                }
                return pat->range_inclusive
                           ? (uv >= pat->int_val && uv <= pat->range_end_val)
                           : (uv >= pat->int_val && uv < pat->range_end_val);
            }
        }
        case MB_PAT_IDENT: {
            /* If it matches a known const (and not marked mut), compare as const pattern */
            if (!pat->is_mut) {
                MbConstVal cv;
                if (lookup_const_param(env, pat->name, &cv)) {
                    return mb_cval_eq(val, &cv);
                }
                if (find_const_rec(env, pat->name) != NULL) {
                    if (mb_const_eval_const(env, pat->name, &cv)) {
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
            if (val->kind != MB_CVAL_ARRAY) {
                return false;
            }
            if (!pat->has_rest && val->v.arr.len != pat->sub_pat_count) {
                return false;
            }
            if (pat->sub_pat_count > val->v.arr.len) {
                return false;
            }
            for (i = 0u; i < pat->sub_pat_count; i += 1u) {
                if (!match_pat_rec(env, pat->sub_pats[i], &val->v.arr.elems[i], bind_locals)) {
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
                MbStr ename = pat->path_segs[pat->path_seg_count - 2u];
                if (!mb_str_eq(val->v.en.enum_name, ename)) {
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

static unsigned leading_zeros_u64(uint64_t x, unsigned bits) {
    unsigned count = 0u;
    unsigned i;
    for (i = bits; i > 0u; i -= 1u) {
        if (((x >> (i - 1u)) & 1u) != 0u) {
            break;
        }
        count += 1u;
    }
    return count;
}

static unsigned trailing_zeros_u64(uint64_t x, unsigned bits) {
    unsigned count = 0u;
    unsigned i;
    for (i = 0u; i < bits; i += 1u) {
        if (((x >> i) & 1u) != 0u) {
            break;
        }
        count += 1u;
    }
    return count;
}

static bool eval_builtin_method(
    MbConstEnv *env,
    const MbConstVal *recv,
    MbStr method,
    const MbConstVal *args,
    size_t arg_count,
    MbSpan span,
    MbConstVal *out
) {
    if (recv->kind == MB_CVAL_ARRAY) {
        if (mb_str_eq_cstr(method, "len") && arg_count == 0u) {
            *out = mb_cval_u64((uint64_t)recv->v.arr.len, MB_PRIM_USIZE);
            return true;
        }
        if (mb_str_eq_cstr(method, "is_empty") && arg_count == 0u) {
            *out = mb_cval_bool(recv->v.arr.len == 0u);
            return true;
        }
        if (mb_str_eq_cstr(method, "split_at") && arg_count == 1u) {
            uint64_t mid = 0u;
            size_t m;
            MbConstVal pair[2];
            MbConstField *fields;
            if (!mb_cval_as_u64(&args[0], &mid) || mid > (uint64_t)recv->v.arr.len) {
                ce_set_err(env, MB_CERR_INDEX_OUT_OF_BOUNDS, span, "split_at index out of bounds");
                return false;
            }
            m = (size_t)mid;
            pair[0] = mb_cval_array(env->arena, recv->v.arr.elems, m);
            pair[1] = mb_cval_array(env->arena, (m < recv->v.arr.len) ? &recv->v.arr.elems[m] : NULL, recv->v.arr.len - m);
            fields = (MbConstField *)mb_arena_alloc_array(env->arena, 2u, sizeof(MbConstField), 8u);
            fields[0].name = mb_str_from_cstr("0");
            fields[0].val = (MbConstVal *)mb_arena_alloc(env->arena, sizeof(MbConstVal), 8u);
            *fields[0].val = pair[0];
            fields[1].name = mb_str_from_cstr("1");
            fields[1].val = (MbConstVal *)mb_arena_alloc(env->arena, sizeof(MbConstVal), 8u);
            *fields[1].val = pair[1];
            *out = mb_cval_struct(env->arena, mb_str_empty(), fields, 2u, true);
            return true;
        }
    }
    if (recv->kind == MB_CVAL_STR) {
        if (mb_str_eq_cstr(method, "len") && arg_count == 0u) {
            *out = mb_cval_u64((uint64_t)recv->v.str.len, MB_PRIM_USIZE);
            return true;
        }
        if (mb_str_eq_cstr(method, "is_empty") && arg_count == 0u) {
            *out = mb_cval_bool(recv->v.str.len == 0u);
            return true;
        }
        if (mb_str_eq_cstr(method, "as_bytes") && arg_count == 0u) {
            MbConstVal *elems = NULL;
            size_t bi;
            if (recv->v.str.len > 0u) {
                elems = (MbConstVal *)mb_arena_alloc_array(env->arena, recv->v.str.len, sizeof(MbConstVal), 8u);
                for (bi = 0u; bi < recv->v.str.len; bi += 1u) {
                    elems[bi] = mb_cval_u64((uint64_t)(uint8_t)recv->v.str.ptr[bi], MB_PRIM_U8);
                }
            }
            *out = mb_cval_array(env->arena, elems, recv->v.str.len);
            return true;
        }
    }
    if (cval_is_int(recv)) {
        if (mb_str_eq_cstr(method, "div_ceil") && arg_count == 1u && recv->kind == MB_CVAL_U64) {
            MbConstVal lhs = *recv;
            MbConstVal rhs = args[0];
            if (!unify_int_operands(env, &lhs, &rhs, span)) {
                return false;
            }
            if (rhs.v.u64 == 0u) {
                ce_set_err(env, MB_CERR_DIV_BY_ZERO, span, "div_ceil by zero");
                return false;
            }
            *out = mb_cval_u64((lhs.v.u64 / rhs.v.u64) + ((lhs.v.u64 % rhs.v.u64 != 0u) ? 1u : 0u), lhs.int_prim);
            return true;
        }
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
        if ((mb_str_eq_cstr(method, "saturating_add") ||
             mb_str_eq_cstr(method, "saturating_sub") ||
             mb_str_eq_cstr(method, "saturating_mul")) && arg_count == 1u && recv->kind == MB_CVAL_U64) {
            MbConstVal lhs = *recv;
            MbConstVal rhs = args[0];
            uint64_t a;
            uint64_t b;
            uint64_t mask;
            uint64_t res;
            if (!unify_int_operands(env, &lhs, &rhs, span)) {
                return false;
            }
            a = lhs.v.u64;
            b = rhs.v.u64;
            mask = (lhs.int_prim == MB_PRIM_U8) ? UINT8_MAX :
                   (lhs.int_prim == MB_PRIM_U16) ? UINT16_MAX :
                   (lhs.int_prim == MB_PRIM_U32) ? UINT32_MAX : UINT64_MAX;
            if (mb_str_eq_cstr(method, "saturating_add")) {
                res = (a > mask - b) ? mask : (a + b);
            } else if (mb_str_eq_cstr(method, "saturating_sub")) {
                res = (a < b) ? 0u : (a - b);
            } else {
                res = (b != 0u && a > mask / b) ? mask : (a * b);
            }
            *out = mb_cval_u64(res, lhs.int_prim);
            return true;
        }
        if ((mb_str_eq_cstr(method, "checked_add") ||
             mb_str_eq_cstr(method, "checked_sub") ||
             mb_str_eq_cstr(method, "checked_mul")) && arg_count == 1u) {
            MbBinOp bop = mb_str_eq_cstr(method, "checked_add")
                              ? MB_BIN_ADD
                              : (mb_str_eq_cstr(method, "checked_sub") ? MB_BIN_SUB : MB_BIN_MUL);
            MbConstDiag saved_err = env->last_err;
            FILE *saved_out = env->err_out;
            MbConstVal res;
            env->err_out = NULL;
            mb_const_env_clear_err(env);
            if (eval_int_binop(env, bop, *recv, args[0], false, span, &res)) {
                env->err_out = saved_out;
                env->last_err = saved_err;
                *out = mb_cval_enum_tuple(
                    env->arena, mb_str_from_cstr("Option"), mb_str_from_cstr("Some"), 1, &res, 1u
                );
                return true;
            }
            env->err_out = saved_out;
            env->last_err = saved_err;
            *out = mb_cval_enum_unit(mb_str_from_cstr("Option"), mb_str_from_cstr("None"), 0);
            return true;
        }
        if (mb_str_eq_cstr(method, "is_power_of_two") && arg_count == 0u &&
            recv->kind == MB_CVAL_U64) {
            uint64_t u = recv->v.u64;
            *out = mb_cval_bool(u != 0u && (u & (u - 1u)) == 0u);
            return true;
        }
        if (mb_str_eq_cstr(method, "count_ones") && arg_count == 0u) {
            if (recv->kind == MB_CVAL_U64 || recv->kind == MB_CVAL_I64) {
                unsigned bits = prim_bit_width(recv->int_prim, env->ptr_size);
                uint64_t raw = (recv->kind == MB_CVAL_U64) ? recv->v.u64 : (uint64_t)recv->v.i64;
                *out = mb_cval_u64((uint64_t)count_ones_u64(raw & u64_mask_bits(bits)), MB_PRIM_U32);
                return true;
            }
            if (recv->kind == MB_CVAL_U128 || recv->kind == MB_CVAL_I128) {
                uint64_t hi = (recv->kind == MB_CVAL_U128) ? recv->v.u128.hi : recv->v.i128.hi;
                uint64_t lo = (recv->kind == MB_CVAL_U128) ? recv->v.u128.lo : recv->v.i128.lo;
                *out = mb_cval_u64((uint64_t)(count_ones_u64(hi) + count_ones_u64(lo)), MB_PRIM_U32);
                return true;
            }
        }
        if (mb_str_eq_cstr(method, "leading_zeros") && arg_count == 0u &&
            (recv->kind == MB_CVAL_U64 || recv->kind == MB_CVAL_I64)) {
            unsigned bits = prim_bit_width(recv->int_prim, env->ptr_size);
            uint64_t raw = (recv->kind == MB_CVAL_U64) ? recv->v.u64 : (uint64_t)recv->v.i64;
            *out = mb_cval_u64((uint64_t)leading_zeros_u64(raw & u64_mask_bits(bits), bits), MB_PRIM_U32);
            return true;
        }
        if (mb_str_eq_cstr(method, "trailing_zeros") && arg_count == 0u &&
            (recv->kind == MB_CVAL_U64 || recv->kind == MB_CVAL_I64)) {
            unsigned bits = prim_bit_width(recv->int_prim, env->ptr_size);
            uint64_t raw = (recv->kind == MB_CVAL_U64) ? recv->v.u64 : (uint64_t)recv->v.i64;
            *out = mb_cval_u64((uint64_t)trailing_zeros_u64(raw & u64_mask_bits(bits), bits), MB_PRIM_U32);
            return true;
        }
        if (mb_str_eq_cstr(method, "div_ceil") && arg_count == 1u && recv->kind == MB_CVAL_U64) {
            MbConstVal rhs = args[0];
            MbConstVal lhs = *recv;
            uint64_t q;
            uint64_t r;
            if (!unify_int_operands(env, &lhs, &rhs, span)) {
                return false;
            }
            if (rhs.v.u64 == 0u) {
                ce_set_err(env, MB_CERR_DIV_BY_ZERO, span, "div_ceil by zero");
                return false;
            }
            q = lhs.v.u64 / rhs.v.u64;
            r = lhs.v.u64 % rhs.v.u64;
            *out = mb_cval_u64(q + ((r != 0u) ? 1u : 0u), lhs.int_prim);
            return true;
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

static bool eval_const_fn_item_ex(
    MbConstEnv *env,
    const MbItem *fn_item,
    const MbConstVal *args,
    size_t arg_count,
    MbSpan call_span,
    MbConstVal *out,
    MbConstVal *out_self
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

    if (out_self != NULL && has_self != 0u && saved_local_count < env->local_count) {
        *out_self = env->locals[saved_local_count].val;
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

static bool eval_const_fn_item(
    MbConstEnv *env,
    const MbItem *fn_item,
    const MbConstVal *args,
    size_t arg_count,
    MbSpan call_span,
    MbConstVal *out
) {
    return eval_const_fn_item_ex(env, fn_item, args, arg_count, call_span, out, NULL);
}

/* =========================================================================
 * Mutable place resolution for assignments (x = v, a[i] = v, s.f = v)
 * ========================================================================= */

static MbConstVal *resolve_mut_place(MbConstEnv *env, const MbExpr *lhs, MbSpan span) {
    if (lhs == NULL) {
        ce_set_err(env, MB_CERR_NON_CONST_EXPR, span, "null assignment target");
        return NULL;
    }
    if (lhs->kind == MB_EXPR_IDENT) {
        MbConstLocal *loc = lookup_local(env, lhs->name);
        if (loc == NULL) {
            ce_set_err_named(env, MB_CERR_UNKNOWN_IDENT, lhs->span, "unknown variable in assignment: ", lhs->name);
            return NULL;
        }
        if (!loc->is_mut && loc->is_init) {
            ce_set_err_named(env, MB_CERR_IMMUTABLE_ASSIGN, lhs->span, "cannot assign to immutable local: ", lhs->name);
            return NULL;
        }
        loc->is_init = true;
        return &loc->val;
    }
    if (lhs->kind == MB_EXPR_INDEX) {
        MbConstVal *base = resolve_mut_place(env, lhs->lhs, span);
        MbConstVal idx_v;
        MbFlow flow;
        uint64_t idx = 0u;
        if (base == NULL) {
            return NULL;
        }
        if (base->kind != MB_CVAL_ARRAY) {
            ce_set_err(env, MB_CERR_TYPE_MISMATCH, lhs->span, "cannot index-assign non-array");
            return NULL;
        }
        memset(&flow, 0, sizeof(flow));
        if (!eval_expr_flow(env, lhs->rhs, MB_PRIM_USIZE, &idx_v, &flow)) {
            return NULL;
        }
        if (!mb_cval_as_u64(&idx_v, &idx) || idx >= (uint64_t)base->v.arr.len) {
            ce_set_err(env, MB_CERR_INDEX_OUT_OF_BOUNDS, lhs->span, "const array index out of bounds");
            return NULL;
        }
        return &base->v.arr.elems[(size_t)idx];
    }
    if (lhs->kind == MB_EXPR_FIELD) {
        MbConstVal *base = resolve_mut_place(env, lhs->lhs, span);
        size_t i;
        if (base == NULL) {
            return NULL;
        }
        if (base->kind != MB_CVAL_STRUCT) {
            ce_set_err(env, MB_CERR_TYPE_MISMATCH, lhs->span, "cannot field-assign non-struct");
            return NULL;
        }
        for (i = 0u; i < base->v.st.field_count; i += 1u) {
            if (mb_str_eq(base->v.st.fields[i].name, lhs->name)) {
                return base->v.st.fields[i].val;
            }
        }
        ce_set_err_named(env, MB_CERR_UNKNOWN_FIELD, lhs->span, "unknown struct field in assignment: ", lhs->name);
        return NULL;
    }
    if (lhs->kind == MB_EXPR_TUPLE_INDEX) {
        MbConstVal *base = resolve_mut_place(env, lhs->lhs, span);
        if (base == NULL) {
            return NULL;
        }
        if (base->kind != MB_CVAL_STRUCT || (size_t)lhs->tuple_idx >= base->v.st.field_count) {
            ce_set_err(env, MB_CERR_INDEX_OUT_OF_BOUNDS, lhs->span, "tuple index out of bounds");
            return NULL;
        }
        return base->v.st.fields[lhs->tuple_idx].val;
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

static bool eval_stmt_flow(MbConstEnv *env, const MbStmt *st, MbFlow *flow) {
    MbConstVal init_v;
    MbPrimKind hint = MB_PRIM_NONE;
    if (st == NULL) {
        return true;
    }
    if (!ce_tick(env, st->span)) {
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
                if (!match_pat_rec(env, st->pat, &init_v, true)) {
                    env->local_count = saved;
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

static bool eval_layout_intrinsic_call(
    MbConstEnv *env,
    const MbExpr *expr,
    MbConstVal *out,
    bool *handled
) {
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
        field_name = expr->rt_field_name;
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

        case MB_EXPR_BYTE_STR: {
            size_t bi;
            MbConstVal *elems = (expr->str_val.len > 0u)
                                    ? (MbConstVal *)mb_arena_alloc_array(env->arena, expr->str_val.len, sizeof(MbConstVal), 8u)
                                    : NULL;
            for (bi = 0u; bi < expr->str_val.len; bi += 1u) {
                elems[bi] = mb_cval_u64((uint64_t)(uint8_t)expr->str_val.ptr[bi], MB_PRIM_U8);
            }
            *out = mb_cval_array(env->arena, elems, expr->str_val.len);
            return true;
        }

        case MB_EXPR_INT: {
            MbPrimKind pk = (expr->int_suffix != MB_PRIM_NONE) ? expr->int_suffix : expected_prim;
            MbConstVal raw = mb_cval_u64(expr->int_val, MB_PRIM_NONE);
            if (pk != MB_PRIM_NONE && (prim_is_signed_int(pk) || prim_is_unsigned_int(pk))) {
                return coerce_val_to_prim(env, &raw, pk, expr->span, out);
            }
            *out = raw;
            return true;
        }

        case MB_EXPR_IDENT: {
            MbConstLocal *loc = lookup_local(env, expr->name);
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
            if (expr->resolved_ident_c_name.len > 0u &&
                find_const_rec(env, expr->resolved_ident_c_name) != NULL) {
                return mb_const_eval_const(env, expr->resolved_ident_c_name, out);
            }
            if (find_const_rec(env, expr->name) != NULL) {
                return mb_const_eval_const(env, expr->name, out);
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
            if (expr->path_seg_count == 0u) {
                ce_set_err(env, MB_CERR_UNKNOWN_IDENT, expr->span, "empty path in const expression");
                return false;
            }
            if (expr->path_seg_count == 1u) {
                MbExpr id;
                memset(&id, 0, sizeof(id));
                id.kind = MB_EXPR_IDENT;
                id.span = expr->span;
                id.name = expr->path_segs[0];
                return eval_expr_flow(env, &id, expected_prim, out, flow);
            }
            {
                MbStr head = expr->path_segs[expr->path_seg_count - 2u];
                MbStr tail = expr->path_segs[expr->path_seg_count - 1u];
                MbStr joined = join_scoped_name(env->arena, head, tail);
                MbStr dunder;
                {
                    MbStrBuf dsb;
                    mb_strbuf_init(&dsb);
                    mb_strbuf_push_str(&dsb, head);
                    mb_strbuf_push_cstr(&dsb, "__");
                    mb_strbuf_push_str(&dsb, tail);
                    dunder = mb_arena_copy_str(env->arena, mb_strbuf_as_str(&dsb));
                    mb_strbuf_free(&dsb);
                }
                if (eval_prim_assoc_const(env, head, tail, out)) {
                    return true;
                }
                if (find_const_rec(env, joined) != NULL) {
                    return mb_const_eval_const(env, joined, out);
                }
                if (find_const_rec(env, dunder) != NULL) {
                    return mb_const_eval_const(env, dunder, out);
                }
                if (find_const_rec(env, tail) != NULL) {
                    return mb_const_eval_const(env, tail, out);
                }
                /* Unit enum variant Enum::Variant */
                {
                    const MbItem *td = find_type_def(env, head);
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
                ce_set_err_named(env, MB_CERR_UNKNOWN_IDENT, expr->span, "unknown const path: ", joined);
                return false;
            }
        }

        case MB_EXPR_UNARY: {
            if (expr->un_op == MB_UN_NEG) {
                /* Special-case literal negation so `-INT64_MIN` / `-42` work cleanly */
                if (expr->lhs != NULL && expr->lhs->kind == MB_EXPR_INT &&
                    expr->lhs->int_suffix == MB_PRIM_NONE) {
                    uint64_t mag = expr->lhs->int_val;
                    MbConstVal neg_v;
                    if (mag == ((uint64_t)INT64_MAX + 1u)) {
                        neg_v = mb_cval_i64(INT64_MIN, MB_PRIM_NONE);
                    } else if (mag <= (uint64_t)INT64_MAX) {
                        neg_v = mb_cval_i64(-(int64_t)mag, MB_PRIM_NONE);
                    } else {
                        ce_set_err(env, MB_CERR_OVERFLOW, expr->span, "negated integer literal overflow");
                        return false;
                    }
                    if (expected_prim != MB_PRIM_NONE) {
                        return coerce_val_to_prim(env, &neg_v, expected_prim, expr->span, out);
                    }
                    *out = neg_v;
                    return true;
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
                        if (v.v.i64 == i64_min_for_bits(bits)) {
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
            if (expr->un_op == MB_UN_REF || expr->un_op == MB_UN_REF_MUT || expr->un_op == MB_UN_DEREF) {
                return eval_expr_flow(env, expr->lhs, expected_prim, out, flow);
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
                    *place = cval_deep_clone(env->arena, &rhs_v);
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
            if (!eval_layout_intrinsic_call(env, expr, out, &handled)) {
                return false;
            }
            if (handled) {
                return true;
            }
            if (expr->callee == NULL) {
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
            /* Check free const fn by ident */
            if (expr->callee->kind == MB_EXPR_IDENT) {
                const MbConstFnRec *frec = find_fn_rec(env, mb_str_empty(), expr->callee->name);
                const MbItem *td;
                if (frec != NULL) {
                    MbStr saved_impl = env->cur_impl_type;
                    bool ok;
                    env->cur_impl_type = frec->owner_type;
                    ok = eval_const_fn_item(env, frec->fn_item, eval_args, expr->arg_count, expr->span, out);
                    env->cur_impl_type = saved_impl;
                    return ok;
                }
                /* Tuple struct constructor */
                td = find_type_def(env, expr->callee->name);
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
                    *out = mb_cval_struct(env->arena, expr->callee->name, fields, expr->arg_count, true);
                    return true;
                }
                if (mb_str_eq_cstr(expr->callee->name, "idx") && expr->arg_count == 1u) {
                    return eval_cast_prim(env, &eval_args[0], MB_PRIM_USIZE, expr->span, out);
                }
                /* Builtin Option::Some / Result::Ok / Result::Err */
                if (mb_str_eq_cstr(expr->callee->name, "Some") && expr->arg_count == 1u) {
                    *out = mb_cval_enum_tuple(
                        env->arena, mb_str_from_cstr("Option"), mb_str_from_cstr("Some"), 1, eval_args, 1u
                    );
                    return true;
                }
                if (mb_str_eq_cstr(expr->callee->name, "Ok") && expr->arg_count == 1u) {
                    *out = mb_cval_enum_tuple(
                        env->arena, mb_str_from_cstr("Result"), mb_str_from_cstr("Ok"), 0, eval_args, 1u
                    );
                    return true;
                }
                if (mb_str_eq_cstr(expr->callee->name, "Err") && expr->arg_count == 1u) {
                    *out = mb_cval_enum_tuple(
                        env->arena, mb_str_from_cstr("Result"), mb_str_from_cstr("Err"), 1, eval_args, 1u
                    );
                    return true;
                }
                ce_set_err_named(env, MB_CERR_UNKNOWN_FN, expr->span, "unknown const fn: ", expr->callee->name);
                return false;
            }
            /* Check path call: Type::const_fn(...) or Enum::Variant(...) */
            if (expr->callee->kind == MB_EXPR_PATH && expr->callee->path_seg_count >= 2u) {
                MbStr head = expr->callee->path_segs[expr->callee->path_seg_count - 2u];
                MbStr tail = expr->callee->path_segs[expr->callee->path_seg_count - 1u];
                const MbConstFnRec *frec;
                const MbItem *td;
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
                    return eval_cast_prim(env, &eval_args[0], dst_p, expr->span, out);
                }
                frec = find_fn_rec(env, head, tail);
                if (frec != NULL) {
                    MbStr saved_impl = env->cur_impl_type;
                    bool ok;
                    env->cur_impl_type = frec->owner_type;
                    ok = eval_const_fn_item(env, frec->fn_item, eval_args, expr->arg_count, expr->span, out);
                    env->cur_impl_type = saved_impl;
                    return ok;
                }
                frec = find_fn_rec(env, mb_str_empty(), tail);
                if (frec != NULL) {
                    MbStr saved_impl = env->cur_impl_type;
                    bool ok;
                    env->cur_impl_type = frec->owner_type;
                    ok = eval_const_fn_item(env, frec->fn_item, eval_args, expr->arg_count, expr->span, out);
                    env->cur_impl_type = saved_impl;
                    return ok;
                }
                td = find_type_def(env, head);
                if (td != NULL && td->kind == MB_ITEM_ENUM) {
                    for (i = 0u; i < td->variant_count; i += 1u) {
                        if (mb_str_eq(td->variants[i].name, tail)) {
                            *out = mb_cval_enum_tuple(env->arena, head, tail, (int32_t)i, eval_args, expr->arg_count);
                            return true;
                        }
                    }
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
                    return eval_cast_prim(env, &eval_args[0], dst_p, expr->span, out);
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
                    expr->arg_count == 1u && eval_args[0].kind == MB_CVAL_ARRAY) {
                    size_t n = eval_args[0].v.arr.len;
                    char *buf = (char *)mb_arena_alloc(env->arena, n + 1u, 1u);
                    size_t bi;
                    MbConstVal sv;
                    for (bi = 0u; bi < n; bi += 1u) {
                        uint64_t bv = 0u;
                        if (!mb_cval_as_u64(&eval_args[0].v.arr.elems[bi], &bv)) {
                            ce_set_err(env, MB_CERR_TYPE_MISMATCH, expr->span, "from_utf8 expects byte array");
                            return false;
                        }
                        buf[bi] = (char)(uint8_t)bv;
                    }
                    buf[n] = '\0';
                    sv = mb_cval_str((MbStr){ buf, n });
                    if (mb_str_eq_cstr(tail, "from_utf8_unchecked")) {
                        *out = sv;
                    } else {
                        *out = mb_cval_enum_tuple(env->arena, mb_str_from_cstr("Result"), mb_str_from_cstr("Ok"), 0, &sv, 1u);
                    }
                    return true;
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
            MbConstVal *eval_args = NULL;
            if (!eval_expr_flow(env, expr->lhs, MB_PRIM_NONE, &recv, flow)) {
                return false;
            }
            if (flow->kind != MB_FLOW_NONE) {
                return true;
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
            if (eval_builtin_method(env, &recv, expr->name, eval_args, expr->arg_count, expr->span, out)) {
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
                if (owner.len > 0u) {
                    const MbConstFnRec *mrec = find_fn_rec(env, owner, expr->name);
                    if (mrec != NULL) {
                        MbConstVal *full_args = (MbConstVal *)mb_arena_alloc_array(
                            env->arena, expr->arg_count + 1u, sizeof(MbConstVal), 8u
                        );
                        MbStr saved_impl = env->cur_impl_type;
                        bool ok;
                        MbConstVal updated_self;
                        bool want_wb = (mrec->fn_item->self_kind == MB_SELF_REF_MUT);
                        full_args[0] = recv;
                        for (i = 0u; i < expr->arg_count; i += 1u) {
                            full_args[i + 1u] = eval_args[i];
                        }
                        env->cur_impl_type = owner;
                        ok = eval_const_fn_item_ex(
                            env, mrec->fn_item, full_args, expr->arg_count + 1u, expr->span, out,
                            want_wb ? &updated_self : NULL
                        );
                        env->cur_impl_type = saved_impl;
                        if (ok && want_wb) {
                            MbConstVal *slot = resolve_mut_place(env, expr->lhs, expr->span);
                            if (slot != NULL) {
                                *slot = updated_self;
                            }
                        }
                        return ok;
                    }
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
            uint64_t idx = 0u;
            if (!eval_expr_flow(env, expr->lhs, MB_PRIM_NONE, &base, flow)) {
                return false;
            }
            if (flow->kind != MB_FLOW_NONE) {
                return true;
            }
            if (!eval_expr_flow(env, expr->rhs, MB_PRIM_USIZE, &idx_v, flow)) {
                return false;
            }
            if (flow->kind != MB_FLOW_NONE) {
                return true;
            }
            if (base.kind != MB_CVAL_ARRAY) {
                ce_set_err(env, MB_CERR_TYPE_MISMATCH, expr->span, "cannot index non-array in const eval");
                return false;
            }
            if (!mb_cval_as_u64(&idx_v, &idx) || idx >= (uint64_t)base.v.arr.len) {
                ce_set_err(env, MB_CERR_INDEX_OUT_OF_BOUNDS, expr->span, "const array index out of bounds");
                return false;
            }
            *out = cval_deep_clone(env->arena, &base.v.arr.elems[(size_t)idx]);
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
                const MbItem *td = find_type_def(env, head);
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
                matched = match_pat_rec(env, expr->let_pat, &scrut, true);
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
                    env->scope_depth = enter_depth;
                    if (!match_pat_rec(env, expr->let_pat, &scrut, true)) {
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
                        (void)match_pat_rec(env, expr->for_pat, &item_v, true);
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
                if (arr_v.kind != MB_CVAL_ARRAY) {
                    ce_set_err(env, MB_CERR_TYPE_MISMATCH, expr->span, "for loop requires range or array");
                    return false;
                }
                for (i = 0u; i < arr_v.v.arr.len; i += 1u) {
                    size_t enter_depth = env->scope_depth + 1u;
                    MbConstVal body_v;
                    if (!ce_tick(env, expr->span)) {
                        return false;
                    }
                    env->scope_depth = enter_depth;
                    if (expr->for_pat != NULL) {
                        (void)match_pat_rec(env, expr->for_pat, &arr_v.v.arr.elems[i], true);
                    } else if (expr->name.len > 0u) {
                        push_local(env, expr->name, arr_v.v.arr.elems[i], false, true);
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
                env->scope_depth = enter_depth;
                matched = match_pat_rec(env, arm->pat, &scrut, true);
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
                    matched = match_pat_rec(env, arm->guard_pat, &gs, true);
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

bool mb_const_eval_expr(MbConstEnv *env, const MbExpr *expr, MbConstVal *out) {
    MbFlow flow;
    if (env == NULL || expr == NULL || out == NULL) {
        return false;
    }
    memset(&flow, 0, sizeof(flow));
    if (!eval_expr_flow(env, expr, MB_PRIM_NONE, out, &flow)) {
        return false;
    }
    if (flow.kind != MB_FLOW_NONE) {
        ce_set_err(env, MB_CERR_INVALID_FLOW, expr->span, "break/continue/return outside enclosing loop or fn");
        return false;
    }
    return true;
}

bool mb_const_eval_const(MbConstEnv *env, MbStr name, MbConstVal *out) {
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
    if (!eval_expr_flow(env, rec->expr, hint, &val, &flow)) {
        rec->state = MB_CEVAL_UNVISITED;
        return false;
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

bool mb_const_eval_fn_call(
    MbConstEnv *env,
    MbStr fn_name,
    const MbConstVal *args,
    size_t arg_count,
    MbConstVal *out
) {
    const MbConstFnRec *rec;
    MbSpan zero_span;
    memset(&zero_span, 0, sizeof(zero_span));
    if (env == NULL || out == NULL) {
        return false;
    }
    rec = find_fn_rec(env, mb_str_empty(), fn_name);
    if (rec == NULL) {
        ce_set_err_named(env, MB_CERR_UNKNOWN_FN, zero_span, "unknown const fn: ", fn_name);
        return false;
    }
    return eval_const_fn_item(env, rec->fn_item, args, arg_count, rec->fn_item->span, out);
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
            mb_strbuf_push_cstr(sb, "carr");
            mb_strbuf_push_u64(sb, (uint64_t)val->v.arr.len);
            for (i = 0u; i < val->v.arr.len; i += 1u) {
                mb_strbuf_push_char(sb, '_');
                mb_const_mangle_val_into(sb, &val->v.arr.elems[i]);
            }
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
            mangle_ident_sanitized(sb, ty->name);
            for (i = 0u; i < ty->type_arg_count; i += 1u) {
                mb_strbuf_push_cstr(sb, "__");
                mb_const_mangle_type_into(env, sb, ty->type_args[i]);
            }
            return;
        }
        case MB_TY_REF:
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
            mb_strbuf_push_cstr(sb, ty->is_mut ? "mutslice_" : "slice_");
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
    if (env == NULL) {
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

    if (env == NULL || struct_tmpl == NULL || struct_tmpl->kind != MB_ITEM_STRUCT) {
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
        size_t next_cap = (env->mono_cap == 0u) ? 16u : (env->mono_cap * 2u);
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
