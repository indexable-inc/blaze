#include "wasm_run.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* =========================================================================
 * Constants & Internal Caps
 * ========================================================================= */

#define MB_WASM_PAGE_SIZE          65536ULL
#define MB_WASM_MAX_PAGES_32       65536ULL
#define MB_WASM_REF_NULL           0xFFFFFFFFu

#define MB_WASM_MAX_TYPES          65536u
#define MB_WASM_MAX_PARAMS         1024u
#define MB_WASM_MAX_RESULTS        1024u
#define MB_WASM_MAX_FUNCS          65536u
#define MB_WASM_MAX_IMPORTS        65536u
#define MB_WASM_MAX_EXPORTS        65536u
#define MB_WASM_MAX_GLOBALS        65536u
#define MB_WASM_MAX_TABLES         64u
#define MB_WASM_MAX_MEMORIES       64u
#define MB_WASM_MAX_ELEMS          65536u
#define MB_WASM_MAX_DATA_SEGS      65536u
#define MB_WASM_MAX_FUNC_LOCALS    65536u
#define MB_WASM_MAX_CTRL_DEPTH     4096u

#define MB_F32_CANON_NAN           0x7FC00000u
#define MB_F64_CANON_NAN           0x7FF8000000000000ULL

/* =========================================================================
 * Error String & Value Helpers
 * ========================================================================= */

const char *mb_wasm_err_str(MbWasmErr err) {
    switch (err) {
        case MB_WASM_OK:                    return "ok";
        case MB_WASM_EXIT:                  return "proc_exit";
        case MB_WASM_ERR_NULL_ARG:          return "null argument";
        case MB_WASM_ERR_BAD_MAGIC:         return "bad wasm magic";
        case MB_WASM_ERR_BAD_VERSION:       return "unsupported wasm version";
        case MB_WASM_ERR_TRUNCATED:         return "truncated wasm binary";
        case MB_WASM_ERR_LEB_OVERFLOW:      return "LEB128 integer overflow";
        case MB_WASM_ERR_BAD_SECTION_ID:    return "invalid section id";
        case MB_WASM_ERR_SECTION_ORDER:     return "sections out of order";
        case MB_WASM_ERR_SECTION_SIZE:      return "section size mismatch";
        case MB_WASM_ERR_BAD_VALTYPE:       return "invalid value type";
        case MB_WASM_ERR_BAD_LIMITS:        return "invalid limits";
        case MB_WASM_ERR_BAD_IMPORT:        return "invalid import descriptor";
        case MB_WASM_ERR_BAD_EXPORT:        return "invalid export descriptor";
        case MB_WASM_ERR_BAD_GLOBAL:        return "invalid global definition";
        case MB_WASM_ERR_BAD_TABLE:         return "invalid table definition";
        case MB_WASM_ERR_BAD_ELEM:          return "invalid element segment";
        case MB_WASM_ERR_BAD_DATA:          return "invalid data segment";
        case MB_WASM_ERR_BAD_CODE:          return "invalid code body";
        case MB_WASM_ERR_BAD_CONST_EXPR:    return "invalid constant expression";
        case MB_WASM_ERR_COUNT_MISMATCH:    return "section count mismatch";
        case MB_WASM_ERR_INDEX_OOB:         return "index out of bounds";
        case MB_WASM_ERR_LIMIT_EXCEEDED:    return "configured limit exceeded";
        case MB_WASM_ERR_OOM:               return "out of memory";
        case MB_WASM_ERR_UNSUPPORTED_OP:    return "unsupported opcode";
        case MB_WASM_ERR_MALFORMED_CTRL:    return "malformed control structure";
        case MB_WASM_ERR_UNRESOLVED_IMPORT: return "unresolved or forbidden import";
        case MB_WASM_ERR_EXPORT_NOT_FOUND:  return "export not found";
        case MB_WASM_ERR_TYPE_MISMATCH:     return "type mismatch";
        case MB_WASM_TRAP_UNREACHABLE:      return "trap: unreachable";
        case MB_WASM_TRAP_DIV_BY_ZERO:      return "trap: integer divide by zero";
        case MB_WASM_TRAP_INT_OVERFLOW:     return "trap: integer overflow";
        case MB_WASM_TRAP_MEM_OOB:          return "trap: out-of-bounds memory access";
        case MB_WASM_TRAP_TABLE_OOB:        return "trap: out-of-bounds table access";
        case MB_WASM_TRAP_UNINIT_ELEM:      return "trap: uninitialized table element";
        case MB_WASM_TRAP_INDIRECT_TYPE:    return "trap: indirect call type mismatch";
        case MB_WASM_TRAP_CALL_STACK:       return "trap: call stack exhausted";
        case MB_WASM_TRAP_VAL_STACK:        return "trap: value stack overflow/underflow";
        case MB_WASM_TRAP_OUT_OF_FUEL:      return "trap: out of instruction fuel";
        case MB_WASM_TRAP_HOST_ERROR:       return "trap: host callback error";
    }
    return "unknown wasm error";
}

MbWasmConfig mb_wasm_default_config(void) {
    MbWasmConfig c;
    c.max_call_depth    = 1024u;
    c.max_value_stack   = 65536u;
    c.max_locals_stack  = 131072u;
    c.max_control_depth = 2048u;
    c.max_memory_bytes  = 64ULL * 1024ULL * 1024ULL;
    c.max_table_elems   = 65536u;
    c.fuel_limit        = 0ULL;
    return c;
}

static uint32_t f32_to_bits(float f) {
    uint32_t u = 0u;
    memcpy(&u, &f, sizeof(u));
    return u;
}

static float f32_from_bits(uint32_t u) {
    float f = 0.0f;
    memcpy(&f, &u, sizeof(f));
    return f;
}

static uint64_t f64_to_bits(double d) {
    uint64_t u = 0ULL;
    memcpy(&u, &d, sizeof(u));
    return u;
}

static double f64_from_bits(uint64_t u) {
    double d = 0.0;
    memcpy(&d, &u, sizeof(d));
    return d;
}

static int32_t u32_to_i32(uint32_t u) {
    if (u <= 0x7FFFFFFFu) {
        return (int32_t)u;
    }
    return -(int32_t)(~u) - 1;
}

static int64_t u64_to_i64(uint64_t u) {
    if (u <= 0x7FFFFFFFFFFFFFFFULL) {
        return (int64_t)u;
    }
    return -(int64_t)(~u) - 1;
}

MbWasmVal mb_wasm_val_i32(int32_t v) {
    MbWasmVal r;
    r.type = MB_WASM_I32;
    r.raw = (uint64_t)(uint32_t)v;
    return r;
}

MbWasmVal mb_wasm_val_u32(uint32_t v) {
    MbWasmVal r;
    r.type = MB_WASM_I32;
    r.raw = (uint64_t)v;
    return r;
}

MbWasmVal mb_wasm_val_i64(int64_t v) {
    MbWasmVal r;
    r.type = MB_WASM_I64;
    r.raw = (uint64_t)v;
    return r;
}

MbWasmVal mb_wasm_val_u64(uint64_t v) {
    MbWasmVal r;
    r.type = MB_WASM_I64;
    r.raw = v;
    return r;
}

MbWasmVal mb_wasm_val_f32(float v) {
    MbWasmVal r;
    r.type = MB_WASM_F32;
    r.raw = (uint64_t)f32_to_bits(v);
    return r;
}

MbWasmVal mb_wasm_val_f64(double v) {
    MbWasmVal r;
    r.type = MB_WASM_F64;
    r.raw = f64_to_bits(v);
    return r;
}

int32_t  mb_wasm_as_i32(MbWasmVal v) { return u32_to_i32((uint32_t)(v.raw & 0xFFFFFFFFULL)); }
uint32_t mb_wasm_as_u32(MbWasmVal v) { return (uint32_t)(v.raw & 0xFFFFFFFFULL); }
int64_t  mb_wasm_as_i64(MbWasmVal v) { return u64_to_i64(v.raw); }
uint64_t mb_wasm_as_u64(MbWasmVal v) { return v.raw; }
float    mb_wasm_as_f32(MbWasmVal v) { return f32_from_bits((uint32_t)(v.raw & 0xFFFFFFFFULL)); }
double   mb_wasm_as_f64(MbWasmVal v) { return f64_from_bits(v.raw); }

/* =========================================================================
 * Portable Bit, Endian, & IEEE-754 Deterministic Helpers (Zero <math.h>)
 * ========================================================================= */

static uint16_t read_le16(const uint8_t *p) {
    return (uint16_t)((uint16_t)p[0] | ((uint16_t)p[1] << 8u));
}

static uint32_t read_le32(const uint8_t *p) {
    return (uint32_t)p[0]
         | ((uint32_t)p[1] << 8u)
         | ((uint32_t)p[2] << 16u)
         | ((uint32_t)p[3] << 24u);
}

static uint64_t read_le64(const uint8_t *p) {
    return (uint64_t)read_le32(p) | ((uint64_t)read_le32(p + 4) << 32u);
}

static void write_le16(uint8_t *p, uint16_t v) {
    p[0] = (uint8_t)(v & 0xFFu);
    p[1] = (uint8_t)((v >> 8u) & 0xFFu);
}

static void write_le32(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)(v & 0xFFu);
    p[1] = (uint8_t)((v >> 8u) & 0xFFu);
    p[2] = (uint8_t)((v >> 16u) & 0xFFu);
    p[3] = (uint8_t)((v >> 24u) & 0xFFu);
}

static void write_le64(uint8_t *p, uint64_t v) {
    write_le32(p, (uint32_t)(v & 0xFFFFFFFFULL));
    write_le32(p + 4, (uint32_t)(v >> 32u));
}

static uint32_t u32_clz(uint32_t x) {
    uint32_t n = 0u;
    if (x == 0u) return 32u;
    if ((x & 0xFFFF0000u) == 0u) { n += 16u; x <<= 16u; }
    if ((x & 0xFF000000u) == 0u) { n += 8u;  x <<= 8u;  }
    if ((x & 0xF0000000u) == 0u) { n += 4u;  x <<= 4u;  }
    if ((x & 0xC0000000u) == 0u) { n += 2u;  x <<= 2u;  }
    if ((x & 0x80000000u) == 0u) { n += 1u; }
    return n;
}

static uint32_t u32_ctz(uint32_t x) {
    uint32_t n = 0u;
    if (x == 0u) return 32u;
    if ((x & 0x0000FFFFu) == 0u) { n += 16u; x >>= 16u; }
    if ((x & 0x000000FFu) == 0u) { n += 8u;  x >>= 8u;  }
    if ((x & 0x0000000Fu) == 0u) { n += 4u;  x >>= 4u;  }
    if ((x & 0x00000003u) == 0u) { n += 2u;  x >>= 2u;  }
    if ((x & 0x00000001u) == 0u) { n += 1u; }
    return n;
}

static uint32_t u32_popcnt(uint32_t x) {
    x = x - ((x >> 1u) & 0x55555555u);
    x = (x & 0x33333333u) + ((x >> 2u) & 0x33333333u);
    return (((x + (x >> 4u)) & 0x0F0F0F0Fu) * 0x01010101u) >> 24u;
}

static uint64_t u64_clz(uint64_t x) {
    uint64_t n = 0ULL;
    if (x == 0ULL) return 64ULL;
    if ((x & 0xFFFFFFFF00000000ULL) == 0ULL) { n += 32ULL; x <<= 32u; }
    return n + (uint64_t)u32_clz((uint32_t)(x >> 32u));
}

static uint64_t u64_ctz(uint64_t x) {
    uint64_t n = 0ULL;
    if (x == 0ULL) return 64ULL;
    if ((x & 0x00000000FFFFFFFFULL) == 0ULL) { n += 32ULL; x >>= 32u; }
    return n + (uint64_t)u32_ctz((uint32_t)(x & 0xFFFFFFFFULL));
}

static uint64_t u64_popcnt(uint64_t x) {
    return (uint64_t)u32_popcnt((uint32_t)(x & 0xFFFFFFFFULL))
         + (uint64_t)u32_popcnt((uint32_t)(x >> 32u));
}

static uint32_t u32_shr_s(uint32_t a, uint32_t b) {
    uint32_t k = b & 31u;
    if (k == 0u) return a;
    if ((a & 0x80000000u) != 0u) {
        return (a >> k) | (~0u << (32u - k));
    }
    return a >> k;
}

static uint64_t u64_shr_s(uint64_t a, uint64_t b) {
    uint32_t k = (uint32_t)(b & 63ULL);
    if (k == 0u) return a;
    if ((a & 0x8000000000000000ULL) != 0ULL) {
        return (a >> k) | (~0ULL << (64u - k));
    }
    return a >> k;
}

static uint32_t u32_rotl(uint32_t a, uint32_t b) {
    uint32_t k = b & 31u;
    return (k == 0u) ? a : ((a << k) | (a >> (32u - k)));
}

static uint32_t u32_rotr(uint32_t a, uint32_t b) {
    uint32_t k = b & 31u;
    return (k == 0u) ? a : ((a >> k) | (a << (32u - k)));
}

static uint64_t u64_rotl(uint64_t a, uint64_t b) {
    uint32_t k = (uint32_t)(b & 63ULL);
    return (k == 0u) ? a : ((a << k) | (a >> (64u - k)));
}

static uint64_t u64_rotr(uint64_t a, uint64_t b) {
    uint32_t k = (uint32_t)(b & 63ULL);
    return (k == 0u) ? a : ((a >> k) | (a << (64u - k)));
}

static bool f32_is_nan(uint32_t b) {
    return (b & 0x7FFFFFFFu) > 0x7F800000u;
}

static bool f64_is_nan(uint64_t b) {
    return (b & 0x7FFFFFFFFFFFFFFFULL) > 0x7FF0000000000000ULL;
}

static uint32_t f32_canon(uint32_t b) {
    return f32_is_nan(b) ? MB_F32_CANON_NAN : b;
}

static uint64_t f64_canon(uint64_t b) {
    return f64_is_nan(b) ? MB_F64_CANON_NAN : b;
}

typedef enum MbRoundMode {
    MB_ROUND_TRUNC = 0,
    MB_ROUND_FLOOR,
    MB_ROUND_CEIL,
    MB_ROUND_NEAREST
} MbRoundMode;

static uint32_t f32_round(uint32_t bits, MbRoundMode mode) {
    uint32_t sign = bits & 0x80000000u;
    uint32_t abs_b = bits & 0x7FFFFFFFu;
    int exp;

    if (abs_b > 0x7F800000u) return MB_F32_CANON_NAN;
    if (abs_b == 0x7F800000u || abs_b == 0u) return bits;

    exp = (int)((abs_b >> 23u) & 0xFFu) - 127;
    if (exp >= 23) return bits;

    if (exp < 0) {
        switch (mode) {
            case MB_ROUND_TRUNC:
                return sign;
            case MB_ROUND_FLOOR:
                return (sign != 0u) ? 0xBF800000u : 0x00000000u;
            case MB_ROUND_CEIL:
                return (sign != 0u) ? 0x80000000u : 0x3F800000u;
            case MB_ROUND_NEAREST:
                if (exp < -1) return sign;
                if ((abs_b & 0x007FFFFFu) == 0u) return sign; /* |x| == 0.5 -> tie to 0 */
                return sign | 0x3F800000u;
        }
    }

    {
        uint32_t frac_bits = (uint32_t)(23 - exp);
        uint32_t mask = (1u << frac_bits) - 1u;
        uint32_t frac = bits & mask;
        uint32_t base = bits & ~mask;
        uint32_t inc = 1u << frac_bits;

        if (frac == 0u) return bits;
        switch (mode) {
            case MB_ROUND_TRUNC:
                return base;
            case MB_ROUND_FLOOR:
                return (sign != 0u) ? (base + inc) : base;
            case MB_ROUND_CEIL:
                return (sign != 0u) ? base : (base + inc);
            case MB_ROUND_NEAREST: {
                uint32_t half = 1u << (frac_bits - 1u);
                if (frac > half) return base + inc;
                if (frac < half) return base;
                return ((base & inc) != 0u) ? (base + inc) : base;
            }
        }
    }
    return bits;
}

static uint64_t f64_round(uint64_t bits, MbRoundMode mode) {
    uint64_t sign = bits & 0x8000000000000000ULL;
    uint64_t abs_b = bits & 0x7FFFFFFFFFFFFFFFULL;
    int exp;

    if (abs_b > 0x7FF0000000000000ULL) return MB_F64_CANON_NAN;
    if (abs_b == 0x7FF0000000000000ULL || abs_b == 0ULL) return bits;

    exp = (int)((abs_b >> 52u) & 0x7FFu) - 1023;
    if (exp >= 52) return bits;

    if (exp < 0) {
        switch (mode) {
            case MB_ROUND_TRUNC:
                return sign;
            case MB_ROUND_FLOOR:
                return (sign != 0ULL) ? 0xBFF0000000000000ULL : 0x0000000000000000ULL;
            case MB_ROUND_CEIL:
                return (sign != 0ULL) ? 0x8000000000000000ULL : 0x3FF0000000000000ULL;
            case MB_ROUND_NEAREST:
                if (exp < -1) return sign;
                if ((abs_b & 0x000FFFFFFFFFFFFFULL) == 0ULL) return sign;
                return sign | 0x3FF0000000000000ULL;
        }
    }

    {
        uint32_t frac_bits = (uint32_t)(52 - exp);
        uint64_t mask = (1ULL << frac_bits) - 1ULL;
        uint64_t frac = bits & mask;
        uint64_t base = bits & ~mask;
        uint64_t inc = 1ULL << frac_bits;

        if (frac == 0ULL) return bits;
        switch (mode) {
            case MB_ROUND_TRUNC:
                return base;
            case MB_ROUND_FLOOR:
                return (sign != 0ULL) ? (base + inc) : base;
            case MB_ROUND_CEIL:
                return (sign != 0ULL) ? base : (base + inc);
            case MB_ROUND_NEAREST: {
                uint64_t half = 1ULL << (frac_bits - 1u);
                if (frac > half) return base + inc;
                if (frac < half) return base;
                return ((base & inc) != 0ULL) ? (base + inc) : base;
            }
        }
    }
    return bits;
}

static uint32_t f32_sqrt_bits(uint32_t bits) {
    uint32_t abs_b = bits & 0x7FFFFFFFu;
    int exp;
    uint32_t m;
    uint64_t rad, q = 0ULL, rem = 0ULL;
    uint32_t sig, out_exp, idx;

    if (abs_b > 0x7F800000u) return MB_F32_CANON_NAN;
    if (abs_b == 0u) return bits; /* preserves -0.0 */
    if ((bits & 0x80000000u) != 0u) return MB_F32_CANON_NAN;
    if (abs_b == 0x7F800000u) return bits; /* +Inf */

    exp = (int)((bits >> 23u) & 0xFFu);
    m = bits & 0x007FFFFFu;
    if (exp == 0) {
        exp = -126;
        while ((m & 0x00800000u) == 0u) {
            m <<= 1u;
            exp--;
        }
    } else {
        exp -= 127;
        m |= 0x00800000u;
    }

    if ((exp & 1) != 0) {
        m <<= 1u;
        exp--;
    }

    rad = (uint64_t)m << 25u;
    for (idx = 0u; idx < 25u; idx++) {
        uint64_t pair = (rad >> (48u - 2u * idx)) & 3ULL;
        uint64_t trial;
        rem = (rem << 2u) | pair;
        trial = (q << 2u) | 1ULL;
        q <<= 1u;
        if (rem >= trial) {
            rem -= trial;
            q |= 1ULL;
        }
    }

    sig = (uint32_t)(q >> 1u);
    if ((q & 1ULL) != 0ULL && (rem != 0ULL || (sig & 1u) != 0u)) {
        sig++;
    }
    out_exp = (uint32_t)((exp / 2) + 127);
    if (sig >= 0x01000000u) {
        sig >>= 1u;
        out_exp++;
    }
    return (out_exp << 23u) | (sig & 0x007FFFFFu);
}

static uint64_t f64_sqrt_bits(uint64_t bits) {
    uint64_t abs_b = bits & 0x7FFFFFFFFFFFFFFFULL;
    int exp;
    uint64_t m, q = 0ULL, rem = 0ULL, sig, out_exp;
    uint32_t idx;

    if (abs_b > 0x7FF0000000000000ULL) return MB_F64_CANON_NAN;
    if (abs_b == 0ULL) return bits; /* preserves -0.0 */
    if ((bits & 0x8000000000000000ULL) != 0ULL) return MB_F64_CANON_NAN;
    if (abs_b == 0x7FF0000000000000ULL) return bits; /* +Inf */

    exp = (int)((bits >> 52u) & 0x7FFu);
    m = bits & 0x000FFFFFFFFFFFFFULL;
    if (exp == 0) {
        exp = -1022;
        while ((m & 0x0010000000000000ULL) == 0ULL) {
            m <<= 1u;
            exp--;
        }
    } else {
        exp -= 1023;
        m |= 0x0010000000000000ULL;
    }

    if ((exp & 1) != 0) {
        m <<= 1u;
        exp--;
    }

    for (idx = 0u; idx < 54u; idx++) {
        uint64_t pair = (idx < 27u) ? ((m >> (52u - 2u * idx)) & 3ULL) : 0ULL;
        uint64_t trial;
        rem = (rem << 2u) | pair;
        trial = (q << 2u) | 1ULL;
        q <<= 1u;
        if (rem >= trial) {
            rem -= trial;
            q |= 1ULL;
        }
    }

    sig = q >> 1u;
    if ((q & 1ULL) != 0ULL && (rem != 0ULL || (sig & 1ULL) != 0ULL)) {
        sig++;
    }
    out_exp = (uint64_t)((exp / 2) + 1023);
    if (sig >= 0x0020000000000000ULL) {
        sig >>= 1u;
        out_exp++;
    }
    return (out_exp << 52u) | (sig & 0x000FFFFFFFFFFFFFULL);
}

static uint32_t f32_min_bits(uint32_t a, uint32_t b) {
    if (f32_is_nan(a) || f32_is_nan(b)) return MB_F32_CANON_NAN;
    if (((a | b) & 0x7FFFFFFFu) == 0u) return a | b;
    return (f32_from_bits(a) < f32_from_bits(b)) ? a : b;
}

static uint32_t f32_max_bits(uint32_t a, uint32_t b) {
    if (f32_is_nan(a) || f32_is_nan(b)) return MB_F32_CANON_NAN;
    if (((a | b) & 0x7FFFFFFFu) == 0u) return a & b;
    return (f32_from_bits(a) > f32_from_bits(b)) ? a : b;
}

static uint64_t f64_min_bits(uint64_t a, uint64_t b) {
    if (f64_is_nan(a) || f64_is_nan(b)) return MB_F64_CANON_NAN;
    if (((a | b) & 0x7FFFFFFFFFFFFFFFULL) == 0ULL) return a | b;
    return (f64_from_bits(a) < f64_from_bits(b)) ? a : b;
}

static uint64_t f64_max_bits(uint64_t a, uint64_t b) {
    if (f64_is_nan(a) || f64_is_nan(b)) return MB_F64_CANON_NAN;
    if (((a | b) & 0x7FFFFFFFFFFFFFFFULL) == 0ULL) return a & b;
    return (f64_from_bits(a) > f64_from_bits(b)) ? a : b;
}

/* =========================================================================
 * Internal Decoded Module Data Structures
 * ========================================================================= */

typedef struct MbWasmFuncType {
    uint32_t num_params;
    uint32_t num_results;
    MbWasmValType *params;
    MbWasmValType *results;
} MbWasmFuncType;

typedef struct MbWasmLimits {
    uint64_t min;
    uint64_t max;
    bool has_max;
    bool is_64;
} MbWasmLimits;

typedef struct MbWasmImport {
    char *mod_name;
    char *field_name;
    uint8_t kind;      /* 0=func, 1=table, 2=mem, 3=global */
    uint32_t type_idx; /* for func */
    MbWasmValType val_type; /* for table reftype or global valtype */
    bool is_mut;       /* for global */
    MbWasmLimits limits; /* for table or memory */
} MbWasmImport;

typedef struct MbWasmGlobalDef {
    MbWasmValType val_type;
    bool is_mut;
    bool is_imported;
    uint32_t init_len;
    uint8_t *init_expr; /* raw const expr bytes including trailing 0x0B */
} MbWasmGlobalDef;

typedef struct MbWasmTableDef {
    MbWasmValType elem_type;
    MbWasmLimits limits;
    bool is_imported;
} MbWasmTableDef;

typedef struct MbWasmMemDef {
    MbWasmLimits limits;
    bool is_imported;
} MbWasmMemDef;

typedef struct MbWasmExport {
    char *name;
    MbWasmExportKind kind;
    uint32_t idx;
} MbWasmExport;

typedef struct MbWasmElemSeg {
    uint8_t mode; /* 0 = active, 1 = passive, 2 = declarative */
    uint32_t table_idx;
    uint32_t offset_len;
    uint8_t *offset_expr;
    uint32_t num_funcs;
    uint32_t *func_indices; /* MB_WASM_REF_NULL for ref.null */
} MbWasmElemSeg;

typedef struct MbWasmDataSeg {
    bool is_active;
    uint32_t mem_idx;
    uint32_t offset_len;
    uint8_t *offset_expr;
    uint32_t data_len;
    uint8_t *data;
} MbWasmDataSeg;

typedef struct MbWasmCtrlEntry {
    uint32_t op_pc;
    uint32_t next_pc;      /* pc immediately after blocktype */
    uint32_t else_pc;      /* 0 if no else */
    uint32_t end_pc;       /* pc of matching 0x0B */
    uint32_t param_arity;
    uint32_t result_arity;
    uint8_t kind;          /* 1=block, 2=loop, 3=if */
} MbWasmCtrlEntry;

typedef struct MbWasmFuncDef {
    uint32_t type_idx;
    bool is_imported;
    uint32_t import_idx;   /* index into mod->imports if is_imported */
    uint32_t num_locals_extra;
    MbWasmValType *local_types; /* length = num_locals_extra */
    uint32_t code_len;
    uint8_t *code;
    uint32_t num_ctrls;
    MbWasmCtrlEntry *ctrls;
} MbWasmFuncDef;

struct MbWasmModule {
    uint32_t num_types;
    MbWasmFuncType *types;

    uint32_t num_imports;
    MbWasmImport *imports;

    uint32_t num_import_funcs;
    uint32_t num_funcs;
    MbWasmFuncDef *funcs;

    uint32_t num_tables;
    MbWasmTableDef *tables;

    uint32_t num_memories;
    MbWasmMemDef *memories;

    uint32_t num_globals;
    MbWasmGlobalDef *globals;

    uint32_t num_exports;
    MbWasmExport *exports;

    bool has_start;
    uint32_t start_func;

    uint32_t num_elems;
    MbWasmElemSeg *elems;

    bool has_data_count;
    uint32_t declared_data_count;

    uint32_t num_data;
    MbWasmDataSeg *data_segs;
};

/* =========================================================================
 * Runtime Instance Data Structures
 * ========================================================================= */

typedef enum MbWasiBinding {
    MB_WASI_NONE = 0,
    MB_WASI_ARGS_SIZES_GET,
    MB_WASI_ARGS_GET,
    MB_WASI_FD_READ,
    MB_WASI_FD_WRITE,
    MB_WASI_PATH_OPEN,
    MB_WASI_FD_CLOSE,
    MB_WASI_PROC_EXIT,
    MB_WASI_CUSTOM_HOST
} MbWasiBinding;

typedef struct MbWasmImportBinding {
    MbWasiBinding kind;
    bool ptr64;
} MbWasmImportBinding;

typedef struct MbWasmMemory {
    uint8_t *data;
    uint64_t pages;
    size_t byte_len;
    uint64_t max_pages;
    bool has_max;
    bool is_64;
} MbWasmMemory;

typedef struct MbWasmTable {
    uint32_t *elems;
    uint32_t len;
    uint32_t max_len;
    bool has_max;
    bool is_64;
    MbWasmValType elem_type;
} MbWasmTable;

typedef struct MbWasmLabel {
    uint8_t kind;          /* 0=func, 1=block, 2=loop, 3=if */
    uint32_t arity;        /* values kept on branch */
    uint32_t end_arity;    /* values kept on falling off end */
    uint32_t stack_height; /* value stack base excluding params */
    uint32_t start_pc;
    uint32_t end_pc;
} MbWasmLabel;

typedef struct MbWasmCallFrame {
    uint32_t func_idx;
    uint32_t pc;
    uint32_t locals_base;
    uint32_t locals_count;
    uint32_t ctrl_base;
    uint32_t val_base;
    uint32_t result_arity;
} MbWasmCallFrame;

struct MbWasmInstance {
    const MbWasmModule *mod;
    MbWasmHost host;
    bool has_host;
    MbWasmConfig cfg;

    MbWasmMemory *memories;
    uint32_t num_memories;

    MbWasmTable *tables;
    uint32_t num_tables;

    uint64_t *globals;
    uint32_t num_globals;

    bool *data_dropped;
    bool *elem_dropped;

    MbWasmImportBinding *import_bindings;

    /* Execution stacks (explicit, zero C recursion) */
    uint64_t *vstack;
    uint32_t val_sp;

    uint64_t *locals;
    uint32_t locals_sp;

    MbWasmLabel *ctrl;
    uint32_t ctrl_sp;

    MbWasmCallFrame *frames;
    uint32_t call_sp;

    uint64_t fuel_used;
    bool has_exited;
    uint32_t exit_code;
};

/* =========================================================================
 * Binary Cursor & Strict LEB128 Decoders
 * ========================================================================= */

typedef struct MbReader {
    const uint8_t *buf;
    size_t len;
    size_t pos;
} MbReader;

static MbWasmErr r_byte(MbReader *r, uint8_t *out) {
    if (r->pos >= r->len) return MB_WASM_ERR_TRUNCATED;
    *out = r->buf[r->pos++];
    return MB_WASM_OK;
}

static MbWasmErr r_bytes(MbReader *r, size_t n, const uint8_t **out) {
    if (r->pos > r->len || n > r->len - r->pos) return MB_WASM_ERR_TRUNCATED;
    *out = r->buf + r->pos;
    r->pos += n;
    return MB_WASM_OK;
}

static MbWasmErr r_u32(MbReader *r, uint32_t *out) {
    uint32_t result = 0u;
    uint32_t shift = 0u;
    uint32_t count = 0u;
    for (;;) {
        uint8_t b = 0u;
        MbWasmErr err = r_byte(r, &b);
        if (err != MB_WASM_OK) return err;
        count++;
        if (count == 5u) {
            if ((b & 0xF0u) != 0u) return MB_WASM_ERR_LEB_OVERFLOW;
            result |= ((uint32_t)(b & 0x0Fu)) << 28u;
            *out = result;
            return MB_WASM_OK;
        }
        result |= ((uint32_t)(b & 0x7Fu)) << shift;
        if ((b & 0x80u) == 0u) {
            *out = result;
            return MB_WASM_OK;
        }
        shift += 7u;
    }
}

static MbWasmErr r_u64(MbReader *r, uint64_t *out) {
    uint64_t result = 0ULL;
    uint32_t shift = 0u;
    uint32_t count = 0u;
    for (;;) {
        uint8_t b = 0u;
        MbWasmErr err = r_byte(r, &b);
        if (err != MB_WASM_OK) return err;
        count++;
        if (count == 10u) {
            if ((b & 0xFEu) != 0u) return MB_WASM_ERR_LEB_OVERFLOW;
            result |= ((uint64_t)(b & 0x01u)) << 63u;
            *out = result;
            return MB_WASM_OK;
        }
        result |= ((uint64_t)(b & 0x7Fu)) << shift;
        if ((b & 0x80u) == 0u) {
            *out = result;
            return MB_WASM_OK;
        }
        shift += 7u;
    }
}

static MbWasmErr r_i32_bits(MbReader *r, uint32_t *out) {
    uint32_t result = 0u;
    uint32_t shift = 0u;
    uint32_t count = 0u;
    for (;;) {
        uint8_t b = 0u;
        MbWasmErr err = r_byte(r, &b);
        if (err != MB_WASM_OK) return err;
        count++;
        if (count == 5u) {
            uint8_t top = b & 0x78u;
            if ((b & 0x80u) != 0u || (top != 0x00u && top != 0x78u)) {
                return MB_WASM_ERR_LEB_OVERFLOW;
            }
            result |= ((uint32_t)(b & 0x0Fu)) << 28u;
            *out = result;
            return MB_WASM_OK;
        }
        result |= ((uint32_t)(b & 0x7Fu)) << shift;
        shift += 7u;
        if ((b & 0x80u) == 0u) {
            if ((b & 0x40u) != 0u && shift < 32u) {
                result |= (~0u) << shift;
            }
            *out = result;
            return MB_WASM_OK;
        }
    }
}

static MbWasmErr r_i64_bits(MbReader *r, uint64_t *out) {
    uint64_t result = 0ULL;
    uint32_t shift = 0u;
    uint32_t count = 0u;
    for (;;) {
        uint8_t b = 0u;
        MbWasmErr err = r_byte(r, &b);
        if (err != MB_WASM_OK) return err;
        count++;
        if (count == 10u) {
            uint8_t top = b & 0x7Fu;
            if ((b & 0x80u) != 0u || (top != 0x00u && top != 0x7Fu)) {
                return MB_WASM_ERR_LEB_OVERFLOW;
            }
            result |= ((uint64_t)(b & 0x01u)) << 63u;
            *out = result;
            return MB_WASM_OK;
        }
        result |= ((uint64_t)(b & 0x7Fu)) << shift;
        shift += 7u;
        if ((b & 0x80u) == 0u) {
            if ((b & 0x40u) != 0u && shift < 64u) {
                result |= (~0ULL) << shift;
            }
            *out = result;
            return MB_WASM_OK;
        }
    }
}

static MbWasmErr r_i33(MbReader *r, int64_t *out) {
    uint64_t result = 0ULL;
    uint32_t shift = 0u;
    uint32_t count = 0u;
    for (;;) {
        uint8_t b = 0u;
        MbWasmErr err = r_byte(r, &b);
        if (err != MB_WASM_OK) return err;
        count++;
        if (count == 5u) {
            uint8_t top = b & 0x70u;
            if ((b & 0x80u) != 0u || (top != 0x00u && top != 0x70u)) {
                return MB_WASM_ERR_LEB_OVERFLOW;
            }
            result |= ((uint64_t)(b & 0x1Fu)) << 28u;
            if ((b & 0x10u) != 0u) {
                result |= (~0ULL) << 33u;
            }
            *out = u64_to_i64(result);
            return MB_WASM_OK;
        }
        result |= ((uint64_t)(b & 0x7Fu)) << shift;
        shift += 7u;
        if ((b & 0x80u) == 0u) {
            if ((b & 0x40u) != 0u) {
                result |= (~0ULL) << shift;
            }
            *out = u64_to_i64(result);
            return MB_WASM_OK;
        }
    }
}

static bool is_valid_valtype(uint8_t b) {
    return b == MB_WASM_I32 || b == MB_WASM_I64
        || b == MB_WASM_F32 || b == MB_WASM_F64
        || b == MB_WASM_FUNCREF || b == MB_WASM_EXTERNREF;
}

static bool is_valid_reftype(uint8_t b) {
    return b == MB_WASM_FUNCREF || b == MB_WASM_EXTERNREF;
}

static MbWasmErr r_name(MbReader *r, char **out) {
    uint32_t n = 0u;
    const uint8_t *p = NULL;
    char *s = NULL;
    MbWasmErr err = r_u32(r, &n);
    if (err != MB_WASM_OK) return err;
    if (n > 1048576u) return MB_WASM_ERR_LIMIT_EXCEEDED;
    err = r_bytes(r, (size_t)n, &p);
    if (err != MB_WASM_OK) return err;
    s = (char *)malloc((size_t)n + 1u);
    if (!s) return MB_WASM_ERR_OOM;
    if (n > 0u) memcpy(s, p, (size_t)n);
    s[n] = '\0';
    *out = s;
    return MB_WASM_OK;
}

static MbWasmErr r_limits(MbReader *r, bool is_memory, MbWasmLimits *out) {
    uint8_t flags = 0u;
    MbWasmErr err = r_byte(r, &flags);
    if (err != MB_WASM_OK) return err;
    /* Flags: bit 0 = has_max, bit 2 = 64-bit index (memory64/table64). */
    if ((flags & (uint8_t)~0x05u) != 0u) {
        return MB_WASM_ERR_BAD_LIMITS;
    }
    out->has_max = (flags & 0x01u) != 0u;
    out->is_64   = (flags & 0x04u) != 0u;
    if (out->is_64) {
        err = r_u64(r, &out->min);
        if (err != MB_WASM_OK) return err;
        if (out->has_max) {
            err = r_u64(r, &out->max);
            if (err != MB_WASM_OK) return err;
        } else {
            out->max = 0ULL;
        }
    } else {
        uint32_t mn = 0u, mx = 0u;
        err = r_u32(r, &mn);
        if (err != MB_WASM_OK) return err;
        out->min = (uint64_t)mn;
        if (out->has_max) {
            err = r_u32(r, &mx);
            if (err != MB_WASM_OK) return err;
            out->max = (uint64_t)mx;
        } else {
            out->max = 0ULL;
        }
    }
    if (out->has_max && out->min > out->max) {
        return MB_WASM_ERR_BAD_LIMITS;
    }
    if (is_memory && !out->is_64) {
        if (out->min > MB_WASM_MAX_PAGES_32) return MB_WASM_ERR_BAD_LIMITS;
        if (out->has_max && out->max > MB_WASM_MAX_PAGES_32) return MB_WASM_ERR_BAD_LIMITS;
    }
    return MB_WASM_OK;
}

static MbWasmConfig normalize_config(const MbWasmConfig *cfg) {
    MbWasmConfig c = cfg ? *cfg : mb_wasm_default_config();
    if (c.max_call_depth == 0u)    c.max_call_depth = 1024u;
    if (c.max_value_stack == 0u)   c.max_value_stack = 65536u;
    if (c.max_locals_stack == 0u)  c.max_locals_stack = 131072u;
    if (c.max_control_depth == 0u) c.max_control_depth = 2048u;
    if (c.max_memory_bytes == 0u)  c.max_memory_bytes = 64ULL * 1024ULL * 1024ULL;
    if (c.max_table_elems == 0u)   c.max_table_elems = 65536u;
    return c;
}

/* Read a constant expression up to and including its terminating 0x0B. */
static MbWasmErr r_const_expr(MbReader *r, uint8_t **out_bytes, uint32_t *out_len) {
    size_t start = r->pos;
    bool got_end = false;
    uint32_t ops = 0u;

    while (!got_end) {
        uint8_t op = 0u;
        MbWasmErr err = r_byte(r, &op);
        if (err != MB_WASM_OK) return err;
        if (op == 0x0Bu) {
            got_end = true;
            break;
        }
        ops++;
        if (ops > 1u) return MB_WASM_ERR_BAD_CONST_EXPR;
        switch (op) {
            case 0x41u: { /* i32.const */
                uint32_t tmp = 0u;
                err = r_i32_bits(r, &tmp);
                break;
            }
            case 0x42u: { /* i64.const */
                uint64_t tmp = 0ULL;
                err = r_i64_bits(r, &tmp);
                break;
            }
            case 0x43u: { /* f32.const */
                const uint8_t *p = NULL;
                err = r_bytes(r, 4u, &p);
                break;
            }
            case 0x44u: { /* f64.const */
                const uint8_t *p = NULL;
                err = r_bytes(r, 8u, &p);
                break;
            }
            case 0x23u: { /* global.get */
                uint32_t gidx = 0u;
                err = r_u32(r, &gidx);
                break;
            }
            case 0xD0u: { /* ref.null */
                uint8_t rt = 0u;
                err = r_byte(r, &rt);
                if (err == MB_WASM_OK && !is_valid_reftype(rt)) {
                    err = MB_WASM_ERR_BAD_VALTYPE;
                }
                break;
            }
            case 0xD2u: { /* ref.func */
                uint32_t fidx = 0u;
                err = r_u32(r, &fidx);
                break;
            }
            default:
                return MB_WASM_ERR_BAD_CONST_EXPR;
        }
        if (err != MB_WASM_OK) return err;
    }

    if (ops == 0u) return MB_WASM_ERR_BAD_CONST_EXPR;
    {
        size_t clen = r->pos - start;
        uint8_t *copy = (uint8_t *)malloc(clen);
        if (!copy) return MB_WASM_ERR_OOM;
        memcpy(copy, r->buf + start, clen);
        *out_bytes = copy;
        *out_len = (uint32_t)clen;
    }
    return MB_WASM_OK;
}

/* =========================================================================
 * Bytecode Pre-Validation & Control-Flow Table Builder
 * ========================================================================= */

typedef struct MbCtrlStackItem {
    uint32_t entry_idx; /* index into func->ctrls; UINT32_MAX for function frame */
    uint8_t kind;       /* 0=func, 1=block, 2=loop, 3=if */
    bool seen_else;
} MbCtrlStackItem;

static MbWasmErr decode_memarg_validate(MbReader *r, const MbWasmModule *mod,
                                        uint32_t *out_mem_idx) {
    uint32_t align_raw = 0u;
    uint32_t mem_idx = 0u;
    MbWasmErr err = r_u32(r, &align_raw);
    if (err != MB_WASM_OK) return err;
    if ((align_raw & 0x40u) != 0u) {
        err = r_u32(r, &mem_idx);
        if (err != MB_WASM_OK) return err;
    }
    if (mem_idx >= mod->num_memories) return MB_WASM_ERR_INDEX_OOB;
    if (mod->memories[mem_idx].limits.is_64) {
        uint64_t off64 = 0ULL;
        err = r_u64(r, &off64);
    } else {
        uint32_t off32 = 0u;
        err = r_u32(r, &off32);
    }
    if (err != MB_WASM_OK) return err;
    if (out_mem_idx) *out_mem_idx = mem_idx;
    return MB_WASM_OK;
}

static MbWasmErr validate_and_index_code(const MbWasmModule *mod,
                                         MbWasmFuncDef *fn,
                                         uint32_t total_locals) {
    MbReader r;
    MbCtrlStackItem *cstack = NULL;
    uint32_t csp = 0u;
    uint32_t ctrl_cap = 16u;
    MbWasmCtrlEntry *ctrls = NULL;
    uint32_t num_ctrls = 0u;
    MbWasmErr err = MB_WASM_OK;

    if (fn->code_len == 0u) return MB_WASM_ERR_BAD_CODE;

    cstack = (MbCtrlStackItem *)malloc(sizeof(MbCtrlStackItem) * MB_WASM_MAX_CTRL_DEPTH);
    ctrls = (MbWasmCtrlEntry *)malloc(sizeof(MbWasmCtrlEntry) * ctrl_cap);
    if (!cstack || !ctrls) {
        free(cstack);
        free(ctrls);
        return MB_WASM_ERR_OOM;
    }

    r.buf = fn->code;
    r.len = (size_t)fn->code_len;
    r.pos = 0u;

    /* Push implicit function-level frame */
    cstack[csp].entry_idx = 0xFFFFFFFFu;
    cstack[csp].kind = 0u;
    cstack[csp].seen_else = false;
    csp = 1u;

    while (r.pos < r.len) {
        uint32_t op_pc = (uint32_t)r.pos;
        uint8_t op = 0u;
        err = r_byte(&r, &op);
        if (err != MB_WASM_OK) goto fail;

        switch (op) {
            case 0x00u: /* unreachable */
            case 0x01u: /* nop */
            case 0x0Fu: /* return */
            case 0x1Au: /* drop */
            case 0x1Bu: /* select */
            case 0xD1u: /* ref.is_null */
                break;

            case 0x02u: /* block */
            case 0x03u: /* loop */
            case 0x04u: /* if */ {
                uint32_t pa = 0u, ra = 0u;
                uint8_t peek = 0u;
                if (r.pos >= r.len) { err = MB_WASM_ERR_TRUNCATED; goto fail; }
                peek = r.buf[r.pos];
                if (peek == 0x40u) {
                    r.pos++;
                    pa = 0u;
                    ra = 0u;
                } else if (is_valid_valtype(peek)) {
                    r.pos++;
                    pa = 0u;
                    ra = 1u;
                } else {
                    int64_t tidx = 0;
                    err = r_i33(&r, &tidx);
                    if (err != MB_WASM_OK) goto fail;
                    if (tidx < 0 || (uint64_t)tidx >= (uint64_t)mod->num_types) {
                        err = MB_WASM_ERR_INDEX_OOB;
                        goto fail;
                    }
                    pa = mod->types[tidx].num_params;
                    ra = mod->types[tidx].num_results;
                }

                if (csp >= MB_WASM_MAX_CTRL_DEPTH) {
                    err = MB_WASM_ERR_LIMIT_EXCEEDED;
                    goto fail;
                }
                if (num_ctrls == ctrl_cap) {
                    uint32_t ncap;
                    if (ctrl_cap > UINT32_MAX / 2u
                        || (uint64_t)ctrl_cap * 2u > SIZE_MAX / sizeof(*ctrls)) {
                        err = MB_WASM_ERR_LIMIT_EXCEEDED;
                        goto fail;
                    }
                    ncap = ctrl_cap * 2u;
                    MbWasmCtrlEntry *nc = (MbWasmCtrlEntry *)realloc(
                        ctrls, sizeof(MbWasmCtrlEntry) * ncap);
                    if (!nc) { err = MB_WASM_ERR_OOM; goto fail; }
                    ctrls = nc;
                    ctrl_cap = ncap;
                }
                ctrls[num_ctrls].op_pc = op_pc;
                ctrls[num_ctrls].next_pc = (uint32_t)r.pos;
                ctrls[num_ctrls].else_pc = 0u;
                ctrls[num_ctrls].end_pc = 0u;
                ctrls[num_ctrls].param_arity = pa;
                ctrls[num_ctrls].result_arity = ra;
                ctrls[num_ctrls].kind = (op == 0x02u) ? 1u : ((op == 0x03u) ? 2u : 3u);

                cstack[csp].entry_idx = num_ctrls;
                cstack[csp].kind = ctrls[num_ctrls].kind;
                cstack[csp].seen_else = false;
                csp++;
                num_ctrls++;
                break;
            }

            case 0x05u: /* else */ {
                if (csp <= 1u || cstack[csp - 1u].kind != 3u || cstack[csp - 1u].seen_else) {
                    err = MB_WASM_ERR_MALFORMED_CTRL;
                    goto fail;
                }
                cstack[csp - 1u].seen_else = true;
                ctrls[cstack[csp - 1u].entry_idx].else_pc = op_pc;
                break;
            }

            case 0x0Bu: /* end */ {
                if (csp == 0u) {
                    err = MB_WASM_ERR_MALFORMED_CTRL;
                    goto fail;
                }
                csp--;
                if (cstack[csp].kind != 0u) {
                    MbWasmCtrlEntry *ce = &ctrls[cstack[csp].entry_idx];
                    if (cstack[csp].kind == 3u && !cstack[csp].seen_else
                        && ce->param_arity != ce->result_arity) {
                        err = MB_WASM_ERR_MALFORMED_CTRL;
                        goto fail;
                    }
                    ce->end_pc = op_pc;
                } else {
                    /* Function-level end must be the very last byte */
                    if (r.pos != r.len) {
                        err = MB_WASM_ERR_MALFORMED_CTRL;
                        goto fail;
                    }
                }
                break;
            }

            case 0x0Cu: /* br */
            case 0x0Du: /* br_if */ {
                uint32_t depth = 0u;
                err = r_u32(&r, &depth);
                if (err != MB_WASM_OK) goto fail;
                if (depth >= csp) { err = MB_WASM_ERR_MALFORMED_CTRL; goto fail; }
                break;
            }

            case 0x0Eu: /* br_table */ {
                uint32_t cnt = 0u, k = 0u, def = 0u;
                err = r_u32(&r, &cnt);
                if (err != MB_WASM_OK) goto fail;
                if (cnt > 65536u) { err = MB_WASM_ERR_LIMIT_EXCEEDED; goto fail; }
                for (k = 0u; k < cnt; k++) {
                    uint32_t d = 0u;
                    err = r_u32(&r, &d);
                    if (err != MB_WASM_OK) goto fail;
                    if (d >= csp) { err = MB_WASM_ERR_MALFORMED_CTRL; goto fail; }
                }
                err = r_u32(&r, &def);
                if (err != MB_WASM_OK) goto fail;
                if (def >= csp) { err = MB_WASM_ERR_MALFORMED_CTRL; goto fail; }
                break;
            }

            case 0x10u: /* call */ {
                uint32_t fidx = 0u;
                err = r_u32(&r, &fidx);
                if (err != MB_WASM_OK) goto fail;
                if (fidx >= mod->num_funcs) { err = MB_WASM_ERR_INDEX_OOB; goto fail; }
                break;
            }

            case 0x11u: /* call_indirect */ {
                uint32_t tidx = 0u, tbl = 0u;
                err = r_u32(&r, &tidx);
                if (err != MB_WASM_OK) goto fail;
                err = r_u32(&r, &tbl);
                if (err != MB_WASM_OK) goto fail;
                if (tidx >= mod->num_types || tbl >= mod->num_tables) {
                    err = MB_WASM_ERR_INDEX_OOB;
                    goto fail;
                }
                break;
            }

            case 0x1Cu: /* typed select */ {
                uint32_t n = 0u, k = 0u;
                err = r_u32(&r, &n);
                if (err != MB_WASM_OK) goto fail;
                if (n != 1u) { err = MB_WASM_ERR_BAD_CODE; goto fail; }
                for (k = 0u; k < n; k++) {
                    uint8_t vt = 0u;
                    err = r_byte(&r, &vt);
                    if (err != MB_WASM_OK) goto fail;
                    if (!is_valid_valtype(vt)) { err = MB_WASM_ERR_BAD_VALTYPE; goto fail; }
                }
                break;
            }

            case 0x20u: /* local.get */
            case 0x21u: /* local.set */
            case 0x22u: /* local.tee */ {
                uint32_t lidx = 0u;
                err = r_u32(&r, &lidx);
                if (err != MB_WASM_OK) goto fail;
                if (lidx >= total_locals) { err = MB_WASM_ERR_INDEX_OOB; goto fail; }
                break;
            }

            case 0x23u: /* global.get */
            case 0x24u: /* global.set */ {
                uint32_t gidx = 0u;
                err = r_u32(&r, &gidx);
                if (err != MB_WASM_OK) goto fail;
                if (gidx >= mod->num_globals) { err = MB_WASM_ERR_INDEX_OOB; goto fail; }
                if (op == 0x24u && !mod->globals[gidx].is_mut) {
                    err = MB_WASM_ERR_BAD_GLOBAL;
                    goto fail;
                }
                break;
            }

            case 0x25u: /* table.get */
            case 0x26u: /* table.set */ {
                uint32_t tbl = 0u;
                err = r_u32(&r, &tbl);
                if (err != MB_WASM_OK) goto fail;
                if (tbl >= mod->num_tables) { err = MB_WASM_ERR_INDEX_OOB; goto fail; }
                break;
            }

            /* All memory loads & stores: 0x28 .. 0x3E */
            case 0x28u: case 0x29u: case 0x2Au: case 0x2Bu:
            case 0x2Cu: case 0x2Du: case 0x2Eu: case 0x2Fu:
            case 0x30u: case 0x31u: case 0x32u: case 0x33u:
            case 0x34u: case 0x35u: case 0x36u: case 0x37u:
            case 0x38u: case 0x39u: case 0x3Au: case 0x3Bu:
            case 0x3Cu: case 0x3Du: case 0x3Eu: {
                err = decode_memarg_validate(&r, mod, NULL);
                if (err != MB_WASM_OK) goto fail;
                break;
            }

            case 0x3Fu: /* memory.size */
            case 0x40u: /* memory.grow */ {
                uint32_t midx = 0u;
                err = r_u32(&r, &midx);
                if (err != MB_WASM_OK) goto fail;
                if (midx >= mod->num_memories) { err = MB_WASM_ERR_INDEX_OOB; goto fail; }
                break;
            }

            case 0x41u: { /* i32.const */
                uint32_t tmp = 0u;
                err = r_i32_bits(&r, &tmp);
                if (err != MB_WASM_OK) goto fail;
                break;
            }
            case 0x42u: { /* i64.const */
                uint64_t tmp = 0ULL;
                err = r_i64_bits(&r, &tmp);
                if (err != MB_WASM_OK) goto fail;
                break;
            }
            case 0x43u: { /* f32.const */
                const uint8_t *p = NULL;
                err = r_bytes(&r, 4u, &p);
                if (err != MB_WASM_OK) goto fail;
                break;
            }
            case 0x44u: { /* f64.const */
                const uint8_t *p = NULL;
                err = r_bytes(&r, 8u, &p);
                if (err != MB_WASM_OK) goto fail;
                break;
            }

            case 0xD0u: { /* ref.null */
                uint8_t rt = 0u;
                err = r_byte(&r, &rt);
                if (err != MB_WASM_OK) goto fail;
                if (!is_valid_reftype(rt)) { err = MB_WASM_ERR_BAD_VALTYPE; goto fail; }
                break;
            }
            case 0xD2u: { /* ref.func */
                uint32_t fidx = 0u;
                err = r_u32(&r, &fidx);
                if (err != MB_WASM_OK) goto fail;
                if (fidx >= mod->num_funcs) { err = MB_WASM_ERR_INDEX_OOB; goto fail; }
                break;
            }

            case 0xFCu: { /* saturating trunc + bulk memory + table ops */
                uint32_t sub = 0u;
                err = r_u32(&r, &sub);
                if (err != MB_WASM_OK) goto fail;
                if (sub <= 7u) {
                    /* trunc_sat ops: no immediates */
                } else if (sub == 8u) { /* memory.init */
                    uint32_t didx = 0u, midx = 0u;
                    err = r_u32(&r, &didx);
                    if (err != MB_WASM_OK) goto fail;
                    err = r_u32(&r, &midx);
                    if (err != MB_WASM_OK) goto fail;
                    if (midx >= mod->num_memories) { err = MB_WASM_ERR_INDEX_OOB; goto fail; }
                    if (didx >= mod->num_data) { err = MB_WASM_ERR_INDEX_OOB; goto fail; }
                } else if (sub == 9u) { /* data.drop */
                    uint32_t didx = 0u;
                    err = r_u32(&r, &didx);
                    if (err != MB_WASM_OK) goto fail;
                    if (didx >= mod->num_data) { err = MB_WASM_ERR_INDEX_OOB; goto fail; }
                } else if (sub == 10u) { /* memory.copy */
                    uint32_t dst_m = 0u, src_m = 0u;
                    err = r_u32(&r, &dst_m);
                    if (err != MB_WASM_OK) goto fail;
                    err = r_u32(&r, &src_m);
                    if (err != MB_WASM_OK) goto fail;
                    if (dst_m >= mod->num_memories || src_m >= mod->num_memories) {
                        err = MB_WASM_ERR_INDEX_OOB;
                        goto fail;
                    }
                } else if (sub == 11u) { /* memory.fill */
                    uint32_t midx = 0u;
                    err = r_u32(&r, &midx);
                    if (err != MB_WASM_OK) goto fail;
                    if (midx >= mod->num_memories) { err = MB_WASM_ERR_INDEX_OOB; goto fail; }
                } else if (sub == 12u) { /* table.init */
                    uint32_t eidx = 0u, tidx = 0u;
                    err = r_u32(&r, &eidx);
                    if (err != MB_WASM_OK) goto fail;
                    err = r_u32(&r, &tidx);
                    if (err != MB_WASM_OK) goto fail;
                    if (eidx >= mod->num_elems || tidx >= mod->num_tables) {
                        err = MB_WASM_ERR_INDEX_OOB;
                        goto fail;
                    }
                } else if (sub == 13u) { /* elem.drop */
                    uint32_t eidx = 0u;
                    err = r_u32(&r, &eidx);
                    if (err != MB_WASM_OK) goto fail;
                    if (eidx >= mod->num_elems) { err = MB_WASM_ERR_INDEX_OOB; goto fail; }
                } else if (sub == 14u) { /* table.copy */
                    uint32_t dst_t = 0u, src_t = 0u;
                    err = r_u32(&r, &dst_t);
                    if (err != MB_WASM_OK) goto fail;
                    err = r_u32(&r, &src_t);
                    if (err != MB_WASM_OK) goto fail;
                    if (dst_t >= mod->num_tables || src_t >= mod->num_tables) {
                        err = MB_WASM_ERR_INDEX_OOB;
                        goto fail;
                    }
                } else if (sub >= 15u && sub <= 17u) { /* table.grow/size/fill */
                    uint32_t tidx = 0u;
                    err = r_u32(&r, &tidx);
                    if (err != MB_WASM_OK) goto fail;
                    if (tidx >= mod->num_tables) { err = MB_WASM_ERR_INDEX_OOB; goto fail; }
                } else {
                    err = MB_WASM_ERR_UNSUPPORTED_OP;
                    goto fail;
                }
                break;
            }

            default:
                /* Pure numeric/comparison/conversion/sign-ext opcodes: 0x45 .. 0xC4 */
                if (op >= 0x45u && op <= 0xC4u) {
                    break;
                }
                err = MB_WASM_ERR_UNSUPPORTED_OP;
                goto fail;
        }
    }

    if (csp != 0u) {
        err = MB_WASM_ERR_MALFORMED_CTRL;
        goto fail;
    }

    free(cstack);
    fn->ctrls = ctrls;
    fn->num_ctrls = num_ctrls;
    return MB_WASM_OK;

fail:
    free(cstack);
    free(ctrls);
    return err;
}

/* =========================================================================
 * Module Free & Binary Loader (`mb_wasm_load`)
 * ========================================================================= */

void mb_wasm_module_free(MbWasmModule *mod) {
    uint32_t i;
    if (!mod) return;
    if (mod->types) {
        for (i = 0u; i < mod->num_types; i++) {
            free(mod->types[i].params);
            free(mod->types[i].results);
        }
        free(mod->types);
    }
    if (mod->imports) {
        for (i = 0u; i < mod->num_imports; i++) {
            free(mod->imports[i].mod_name);
            free(mod->imports[i].field_name);
        }
        free(mod->imports);
    }
    if (mod->funcs) {
        for (i = 0u; i < mod->num_funcs; i++) {
            free(mod->funcs[i].local_types);
            free(mod->funcs[i].code);
            free(mod->funcs[i].ctrls);
        }
        free(mod->funcs);
    }
    free(mod->tables);
    free(mod->memories);
    if (mod->globals) {
        for (i = 0u; i < mod->num_globals; i++) {
            free(mod->globals[i].init_expr);
        }
        free(mod->globals);
    }
    if (mod->exports) {
        for (i = 0u; i < mod->num_exports; i++) {
            free(mod->exports[i].name);
        }
        free(mod->exports);
    }
    if (mod->elems) {
        for (i = 0u; i < mod->num_elems; i++) {
            free(mod->elems[i].offset_expr);
            free(mod->elems[i].func_indices);
        }
        free(mod->elems);
    }
    if (mod->data_segs) {
        for (i = 0u; i < mod->num_data; i++) {
            free(mod->data_segs[i].offset_expr);
            free(mod->data_segs[i].data);
        }
        free(mod->data_segs);
    }
    free(mod);
}

static uint32_t section_order(uint8_t sec_id) {
    switch (sec_id) {
        case 1u:  return 1u;  /* Type */
        case 2u:  return 2u;  /* Import */
        case 3u:  return 3u;  /* Function */
        case 4u:  return 4u;  /* Table */
        case 5u:  return 5u;  /* Memory */
        case 6u:  return 6u;  /* Global */
        case 7u:  return 7u;  /* Export */
        case 8u:  return 8u;  /* Start */
        case 9u:  return 9u;  /* Element */
        case 12u: return 10u; /* DataCount (WASM 2.0 bulk-memory) */
        case 10u: return 11u; /* Code */
        case 11u: return 12u; /* Data */
        default:  return 0u;
    }
}

static MbWasmErr parse_type_section(MbReader *r, MbWasmModule *mod) {
    uint32_t count = 0u, i = 0u;
    MbWasmErr err = r_u32(r, &count);
    if (err != MB_WASM_OK) return err;
    if (count > MB_WASM_MAX_TYPES) return MB_WASM_ERR_LIMIT_EXCEEDED;
    if (count == 0u) return MB_WASM_OK;

    mod->types = (MbWasmFuncType *)calloc((size_t)count, sizeof(MbWasmFuncType));
    if (!mod->types) return MB_WASM_ERR_OOM;
    mod->num_types = count;

    for (i = 0u; i < count; i++) {
        uint8_t tag = 0u;
        uint32_t np = 0u, nr = 0u, k = 0u;
        err = r_byte(r, &tag);
        if (err != MB_WASM_OK) return err;
        if (tag != 0x60u) return MB_WASM_ERR_BAD_VALTYPE;

        err = r_u32(r, &np);
        if (err != MB_WASM_OK) return err;
        if (np > MB_WASM_MAX_PARAMS) return MB_WASM_ERR_LIMIT_EXCEEDED;
        if (np > 0u) {
            mod->types[i].params = (MbWasmValType *)malloc(sizeof(MbWasmValType) * np);
            if (!mod->types[i].params) return MB_WASM_ERR_OOM;
            mod->types[i].num_params = np;
            for (k = 0u; k < np; k++) {
                uint8_t vt = 0u;
                err = r_byte(r, &vt);
                if (err != MB_WASM_OK) return err;
                if (!is_valid_valtype(vt)) return MB_WASM_ERR_BAD_VALTYPE;
                mod->types[i].params[k] = (MbWasmValType)vt;
            }
        }

        err = r_u32(r, &nr);
        if (err != MB_WASM_OK) return err;
        if (nr > MB_WASM_MAX_RESULTS) return MB_WASM_ERR_LIMIT_EXCEEDED;
        if (nr > 0u) {
            mod->types[i].results = (MbWasmValType *)malloc(sizeof(MbWasmValType) * nr);
            if (!mod->types[i].results) return MB_WASM_ERR_OOM;
            mod->types[i].num_results = nr;
            for (k = 0u; k < nr; k++) {
                uint8_t vt = 0u;
                err = r_byte(r, &vt);
                if (err != MB_WASM_OK) return err;
                if (!is_valid_valtype(vt)) return MB_WASM_ERR_BAD_VALTYPE;
                mod->types[i].results[k] = (MbWasmValType)vt;
            }
        }
    }
    return MB_WASM_OK;
}

static MbWasmErr parse_import_section(MbReader *r, MbWasmModule *mod) {
    uint32_t count = 0u, i = 0u;
    MbWasmErr err = r_u32(r, &count);
    if (err != MB_WASM_OK) return err;
    if (count > MB_WASM_MAX_IMPORTS) return MB_WASM_ERR_LIMIT_EXCEEDED;
    if (count == 0u) return MB_WASM_OK;

    mod->imports = (MbWasmImport *)calloc((size_t)count, sizeof(MbWasmImport));
    if (!mod->imports) return MB_WASM_ERR_OOM;
    mod->num_imports = count;

    for (i = 0u; i < count; i++) {
        MbWasmImport *imp = &mod->imports[i];
        err = r_name(r, &imp->mod_name);
        if (err != MB_WASM_OK) return err;
        err = r_name(r, &imp->field_name);
        if (err != MB_WASM_OK) return err;
        err = r_byte(r, &imp->kind);
        if (err != MB_WASM_OK) return err;

        switch (imp->kind) {
            case 0x00u: { /* func */
                MbWasmFuncDef *nf = NULL;
                err = r_u32(r, &imp->type_idx);
                if (err != MB_WASM_OK) return err;
                if (imp->type_idx >= mod->num_types) return MB_WASM_ERR_INDEX_OOB;
                if (mod->num_funcs >= MB_WASM_MAX_FUNCS) return MB_WASM_ERR_LIMIT_EXCEEDED;
                nf = (MbWasmFuncDef *)realloc(
                    mod->funcs, sizeof(MbWasmFuncDef) * ((size_t)mod->num_funcs + 1u));
                if (!nf) return MB_WASM_ERR_OOM;
                mod->funcs = nf;
                memset(&mod->funcs[mod->num_funcs], 0, sizeof(MbWasmFuncDef));
                mod->funcs[mod->num_funcs].type_idx = imp->type_idx;
                mod->funcs[mod->num_funcs].is_imported = true;
                mod->funcs[mod->num_funcs].import_idx = i;
                mod->num_funcs++;
                mod->num_import_funcs++;
                break;
            }
            case 0x01u: { /* table */
                uint8_t rt = 0u;
                MbWasmTableDef *nt = NULL;
                err = r_byte(r, &rt);
                if (err != MB_WASM_OK) return err;
                if (!is_valid_reftype(rt)) return MB_WASM_ERR_BAD_TABLE;
                imp->val_type = (MbWasmValType)rt;
                err = r_limits(r, false, &imp->limits);
                if (err != MB_WASM_OK) return err;
                if (mod->num_tables >= MB_WASM_MAX_TABLES) return MB_WASM_ERR_LIMIT_EXCEEDED;
                nt = (MbWasmTableDef *)realloc(
                    mod->tables, sizeof(MbWasmTableDef) * ((size_t)mod->num_tables + 1u));
                if (!nt) return MB_WASM_ERR_OOM;
                mod->tables = nt;
                mod->tables[mod->num_tables].elem_type = imp->val_type;
                mod->tables[mod->num_tables].limits = imp->limits;
                mod->tables[mod->num_tables].is_imported = true;
                mod->num_tables++;
                break;
            }
            case 0x02u: { /* memory */
                MbWasmMemDef *nm = NULL;
                err = r_limits(r, true, &imp->limits);
                if (err != MB_WASM_OK) return err;
                if (mod->num_memories >= MB_WASM_MAX_MEMORIES) return MB_WASM_ERR_LIMIT_EXCEEDED;
                nm = (MbWasmMemDef *)realloc(
                    mod->memories, sizeof(MbWasmMemDef) * ((size_t)mod->num_memories + 1u));
                if (!nm) return MB_WASM_ERR_OOM;
                mod->memories = nm;
                mod->memories[mod->num_memories].limits = imp->limits;
                mod->memories[mod->num_memories].is_imported = true;
                mod->num_memories++;
                break;
            }
            case 0x03u: { /* global */
                uint8_t vt = 0u, mutb = 0u;
                MbWasmGlobalDef *ng = NULL;
                err = r_byte(r, &vt);
                if (err != MB_WASM_OK) return err;
                if (!is_valid_valtype(vt)) return MB_WASM_ERR_BAD_VALTYPE;
                err = r_byte(r, &mutb);
                if (err != MB_WASM_OK) return err;
                if (mutb > 1u) return MB_WASM_ERR_BAD_GLOBAL;
                imp->val_type = (MbWasmValType)vt;
                imp->is_mut = (mutb != 0u);
                if (mod->num_globals >= MB_WASM_MAX_GLOBALS) return MB_WASM_ERR_LIMIT_EXCEEDED;
                ng = (MbWasmGlobalDef *)realloc(
                    mod->globals, sizeof(MbWasmGlobalDef) * ((size_t)mod->num_globals + 1u));
                if (!ng) return MB_WASM_ERR_OOM;
                mod->globals = ng;
                memset(&mod->globals[mod->num_globals], 0, sizeof(MbWasmGlobalDef));
                mod->globals[mod->num_globals].val_type = imp->val_type;
                mod->globals[mod->num_globals].is_mut = imp->is_mut;
                mod->globals[mod->num_globals].is_imported = true;
                mod->num_globals++;
                break;
            }
            default:
                return MB_WASM_ERR_BAD_IMPORT;
        }
    }
    return MB_WASM_OK;
}

static MbWasmErr parse_function_section(MbReader *r, MbWasmModule *mod) {
    uint32_t count = 0u, i = 0u;
    MbWasmFuncDef *nf = NULL;
    MbWasmErr err = r_u32(r, &count);
    if (err != MB_WASM_OK) return err;
    if (count > MB_WASM_MAX_FUNCS || mod->num_funcs > MB_WASM_MAX_FUNCS - count) {
        return MB_WASM_ERR_LIMIT_EXCEEDED;
    }
    if (count == 0u) return MB_WASM_OK;

    nf = (MbWasmFuncDef *)realloc(
        mod->funcs, sizeof(MbWasmFuncDef) * ((size_t)mod->num_funcs + (size_t)count));
    if (!nf) return MB_WASM_ERR_OOM;
    mod->funcs = nf;
    memset(&mod->funcs[mod->num_funcs], 0, sizeof(MbWasmFuncDef) * count);

    for (i = 0u; i < count; i++) {
        uint32_t tidx = 0u;
        err = r_u32(r, &tidx);
        if (err != MB_WASM_OK) return err;
        if (tidx >= mod->num_types) return MB_WASM_ERR_INDEX_OOB;
        mod->funcs[mod->num_funcs + i].type_idx = tidx;
        mod->funcs[mod->num_funcs + i].is_imported = false;
    }
    mod->num_funcs += count;
    return MB_WASM_OK;
}

static MbWasmErr parse_table_section(MbReader *r, MbWasmModule *mod) {
    uint32_t count = 0u, i = 0u;
    MbWasmTableDef *nt = NULL;
    MbWasmErr err = r_u32(r, &count);
    if (err != MB_WASM_OK) return err;
    if (count > MB_WASM_MAX_TABLES || mod->num_tables > MB_WASM_MAX_TABLES - count) {
        return MB_WASM_ERR_LIMIT_EXCEEDED;
    }
    if (count == 0u) return MB_WASM_OK;

    nt = (MbWasmTableDef *)realloc(
        mod->tables, sizeof(MbWasmTableDef) * ((size_t)mod->num_tables + (size_t)count));
    if (!nt) return MB_WASM_ERR_OOM;
    mod->tables = nt;

    for (i = 0u; i < count; i++) {
        uint8_t rt = 0u;
        MbWasmLimits lim;
        err = r_byte(r, &rt);
        if (err != MB_WASM_OK) return err;
        if (!is_valid_reftype(rt)) return MB_WASM_ERR_BAD_TABLE;
        err = r_limits(r, false, &lim);
        if (err != MB_WASM_OK) return err;
        mod->tables[mod->num_tables + i].elem_type = (MbWasmValType)rt;
        mod->tables[mod->num_tables + i].limits = lim;
        mod->tables[mod->num_tables + i].is_imported = false;
    }
    mod->num_tables += count;
    return MB_WASM_OK;
}

static MbWasmErr parse_memory_section(MbReader *r, MbWasmModule *mod) {
    uint32_t count = 0u, i = 0u;
    MbWasmMemDef *nm = NULL;
    MbWasmErr err = r_u32(r, &count);
    if (err != MB_WASM_OK) return err;
    if (count > MB_WASM_MAX_MEMORIES || mod->num_memories > MB_WASM_MAX_MEMORIES - count) {
        return MB_WASM_ERR_LIMIT_EXCEEDED;
    }
    if (count == 0u) return MB_WASM_OK;

    nm = (MbWasmMemDef *)realloc(
        mod->memories, sizeof(MbWasmMemDef) * ((size_t)mod->num_memories + (size_t)count));
    if (!nm) return MB_WASM_ERR_OOM;
    mod->memories = nm;

    for (i = 0u; i < count; i++) {
        MbWasmLimits lim;
        err = r_limits(r, true, &lim);
        if (err != MB_WASM_OK) return err;
        mod->memories[mod->num_memories + i].limits = lim;
        mod->memories[mod->num_memories + i].is_imported = false;
    }
    mod->num_memories += count;
    return MB_WASM_OK;
}

static MbWasmErr parse_global_section(MbReader *r, MbWasmModule *mod) {
    uint32_t count = 0u, i = 0u;
    MbWasmGlobalDef *ng = NULL;
    MbWasmErr err = r_u32(r, &count);
    if (err != MB_WASM_OK) return err;
    if (count > MB_WASM_MAX_GLOBALS || mod->num_globals > MB_WASM_MAX_GLOBALS - count) {
        return MB_WASM_ERR_LIMIT_EXCEEDED;
    }
    if (count == 0u) return MB_WASM_OK;

    ng = (MbWasmGlobalDef *)realloc(
        mod->globals, sizeof(MbWasmGlobalDef) * ((size_t)mod->num_globals + (size_t)count));
    if (!ng) return MB_WASM_ERR_OOM;
    mod->globals = ng;
    memset(&mod->globals[mod->num_globals], 0, sizeof(MbWasmGlobalDef) * count);

    for (i = 0u; i < count; i++) {
        uint8_t vt = 0u, mutb = 0u;
        MbWasmGlobalDef *gd = &mod->globals[mod->num_globals];
        err = r_byte(r, &vt);
        if (err != MB_WASM_OK) return err;
        if (!is_valid_valtype(vt)) return MB_WASM_ERR_BAD_VALTYPE;
        err = r_byte(r, &mutb);
        if (err != MB_WASM_OK) return err;
        if (mutb > 1u) return MB_WASM_ERR_BAD_GLOBAL;
        gd->val_type = (MbWasmValType)vt;
        gd->is_mut = (mutb != 0u);
        gd->is_imported = false;
        /* Include this initializer in cleanup even if a later header fails. */
        mod->num_globals++;
        err = r_const_expr(r, &gd->init_expr, &gd->init_len);
        if (err != MB_WASM_OK) return err;
    }
    return MB_WASM_OK;
}

static MbWasmErr parse_export_section(MbReader *r, MbWasmModule *mod) {
    uint32_t count = 0u, i = 0u;
    MbWasmErr err = r_u32(r, &count);
    if (err != MB_WASM_OK) return err;
    if (count > MB_WASM_MAX_EXPORTS) return MB_WASM_ERR_LIMIT_EXCEEDED;
    if (count == 0u) return MB_WASM_OK;

    mod->exports = (MbWasmExport *)calloc((size_t)count, sizeof(MbWasmExport));
    if (!mod->exports) return MB_WASM_ERR_OOM;
    mod->num_exports = count;

    for (i = 0u; i < count; i++) {
        uint8_t kind = 0u;
        uint32_t j = 0u;
        err = r_name(r, &mod->exports[i].name);
        if (err != MB_WASM_OK) return err;
        for (j = 0u; j < i; j++) {
            if (strcmp(mod->exports[j].name, mod->exports[i].name) == 0) {
                return MB_WASM_ERR_BAD_EXPORT;
            }
        }
        err = r_byte(r, &kind);
        if (err != MB_WASM_OK) return err;
        if (kind > 3u) return MB_WASM_ERR_BAD_EXPORT;
        mod->exports[i].kind = (MbWasmExportKind)kind;
        err = r_u32(r, &mod->exports[i].idx);
        if (err != MB_WASM_OK) return err;
    }
    return MB_WASM_OK;
}

static MbWasmErr parse_elem_section(MbReader *r, MbWasmModule *mod) {
    uint32_t count = 0u, i = 0u;
    MbWasmErr err = r_u32(r, &count);
    if (err != MB_WASM_OK) return err;
    if (count > MB_WASM_MAX_ELEMS) return MB_WASM_ERR_LIMIT_EXCEEDED;
    if (count == 0u) return MB_WASM_OK;

    mod->elems = (MbWasmElemSeg *)calloc((size_t)count, sizeof(MbWasmElemSeg));
    if (!mod->elems) return MB_WASM_ERR_OOM;
    mod->num_elems = count;

    for (i = 0u; i < count; i++) {
        uint32_t flags = 0u;
        MbWasmElemSeg *seg = &mod->elems[i];
        err = r_u32(r, &flags);
        if (err != MB_WASM_OK) return err;
        if (flags > 7u) return MB_WASM_ERR_BAD_ELEM;

        if ((flags & 1u) == 0u) {
            /* Active segment */
            seg->mode = 0u;
            if ((flags & 2u) != 0u) {
                err = r_u32(r, &seg->table_idx);
                if (err != MB_WASM_OK) return err;
            } else {
                seg->table_idx = 0u;
            }
            err = r_const_expr(r, &seg->offset_expr, &seg->offset_len);
            if (err != MB_WASM_OK) return err;
        } else {
            /* Passive (flags bit 1 == 0) or Declarative (bit 1 == 1) */
            seg->mode = ((flags & 2u) != 0u) ? 2u : 1u;
        }

        if ((flags & 4u) == 0u) {
            /* Func indices vector (with optional elemkind 0x00 if flags != 0) */
            uint32_t n = 0u, k = 0u;
            if (flags != 0u) {
                uint8_t ek = 0u;
                err = r_byte(r, &ek);
                if (err != MB_WASM_OK) return err;
                if (ek != 0x00u) return MB_WASM_ERR_BAD_ELEM;
            }
            err = r_u32(r, &n);
            if (err != MB_WASM_OK) return err;
            if (n > 65536u) return MB_WASM_ERR_LIMIT_EXCEEDED;
            if (n > 0u) {
                seg->func_indices = (uint32_t *)malloc(sizeof(uint32_t) * n);
                if (!seg->func_indices) return MB_WASM_ERR_OOM;
                seg->num_funcs = n;
                for (k = 0u; k < n; k++) {
                    err = r_u32(r, &seg->func_indices[k]);
                    if (err != MB_WASM_OK) return err;
                }
            }
        } else {
            /* Expressions vector (ref.func / ref.null) */
            uint32_t n = 0u, k = 0u;
            if (flags != 4u) {
                uint8_t rt = 0u;
                err = r_byte(r, &rt);
                if (err != MB_WASM_OK) return err;
                if (!is_valid_reftype(rt)) return MB_WASM_ERR_BAD_ELEM;
            }
            err = r_u32(r, &n);
            if (err != MB_WASM_OK) return err;
            if (n > 65536u) return MB_WASM_ERR_LIMIT_EXCEEDED;
            if (n > 0u) {
                seg->func_indices = (uint32_t *)malloc(sizeof(uint32_t) * n);
                if (!seg->func_indices) return MB_WASM_ERR_OOM;
                seg->num_funcs = n;
                for (k = 0u; k < n; k++) {
                    uint8_t op = 0u, endb = 0u;
                    err = r_byte(r, &op);
                    if (err != MB_WASM_OK) return err;
                    if (op == 0xD0u) {
                        uint8_t rt = 0u;
                        err = r_byte(r, &rt);
                        if (err != MB_WASM_OK) return err;
                        if (!is_valid_reftype(rt)) return MB_WASM_ERR_BAD_ELEM;
                        seg->func_indices[k] = MB_WASM_REF_NULL;
                    } else if (op == 0xD2u) {
                        err = r_u32(r, &seg->func_indices[k]);
                        if (err != MB_WASM_OK) return err;
                    } else {
                        return MB_WASM_ERR_BAD_ELEM;
                    }
                    err = r_byte(r, &endb);
                    if (err != MB_WASM_OK) return err;
                    if (endb != 0x0Bu) return MB_WASM_ERR_BAD_ELEM;
                }
            }
        }
    }
    return MB_WASM_OK;
}

static MbWasmErr parse_code_section(MbReader *r, MbWasmModule *mod) {
    uint32_t count = 0u, i = 0u;
    uint32_t expected = mod->num_funcs - mod->num_import_funcs;
    MbWasmErr err = r_u32(r, &count);
    if (err != MB_WASM_OK) return err;
    if (count != expected) return MB_WASM_ERR_COUNT_MISMATCH;

    for (i = 0u; i < count; i++) {
        uint32_t body_size = 0u, local_groups = 0u, g = 0u;
        const uint8_t *body_ptr = NULL;
        MbReader br;
        MbWasmFuncDef *fn = &mod->funcs[mod->num_import_funcs + i];
        uint32_t total_extra = 0u;
        size_t code_rem = 0u;

        err = r_u32(r, &body_size);
        if (err != MB_WASM_OK) return err;
        err = r_bytes(r, (size_t)body_size, &body_ptr);
        if (err != MB_WASM_OK) return err;

        br.buf = body_ptr;
        br.len = (size_t)body_size;
        br.pos = 0u;

        err = r_u32(&br, &local_groups);
        if (err != MB_WASM_OK) return err;
        if (local_groups > MB_WASM_MAX_FUNC_LOCALS) return MB_WASM_ERR_LIMIT_EXCEEDED;

        for (g = 0u; g < local_groups; g++) {
            uint32_t lcnt = 0u, k = 0u;
            uint8_t vt = 0u;
            MbWasmValType *nl = NULL;
            err = r_u32(&br, &lcnt);
            if (err != MB_WASM_OK) return err;
            err = r_byte(&br, &vt);
            if (err != MB_WASM_OK) return err;
            if (!is_valid_valtype(vt)) return MB_WASM_ERR_BAD_VALTYPE;
            if (lcnt > MB_WASM_MAX_FUNC_LOCALS - total_extra) {
                return MB_WASM_ERR_LIMIT_EXCEEDED;
            }
            if (lcnt > 0u) {
                nl = (MbWasmValType *)realloc(
                    fn->local_types, sizeof(MbWasmValType) * ((size_t)total_extra + (size_t)lcnt));
                if (!nl) return MB_WASM_ERR_OOM;
                fn->local_types = nl;
                for (k = 0u; k < lcnt; k++) {
                    fn->local_types[total_extra + k] = (MbWasmValType)vt;
                }
                total_extra += lcnt;
            }
        }
        fn->num_locals_extra = total_extra;

        code_rem = br.len - br.pos;
        if (code_rem == 0u) return MB_WASM_ERR_BAD_CODE;
        fn->code = (uint8_t *)malloc(code_rem);
        if (!fn->code) return MB_WASM_ERR_OOM;
        memcpy(fn->code, br.buf + br.pos, code_rem);
        fn->code_len = (uint32_t)code_rem;
    }
    return MB_WASM_OK;
}

static MbWasmErr parse_data_section(MbReader *r, MbWasmModule *mod) {
    uint32_t count = 0u, i = 0u;
    MbWasmErr err = r_u32(r, &count);
    if (err != MB_WASM_OK) return err;
    if (count > MB_WASM_MAX_DATA_SEGS) return MB_WASM_ERR_LIMIT_EXCEEDED;
    if (mod->has_data_count && count != mod->declared_data_count) {
        return MB_WASM_ERR_COUNT_MISMATCH;
    }
    if (count == 0u) return MB_WASM_OK;

    mod->data_segs = (MbWasmDataSeg *)calloc((size_t)count, sizeof(MbWasmDataSeg));
    if (!mod->data_segs) return MB_WASM_ERR_OOM;
    mod->num_data = count;

    for (i = 0u; i < count; i++) {
        uint32_t flags = 0u, dlen = 0u;
        const uint8_t *dptr = NULL;
        MbWasmDataSeg *ds = &mod->data_segs[i];

        err = r_u32(r, &flags);
        if (err != MB_WASM_OK) return err;
        if (flags == 0u) {
            ds->is_active = true;
            ds->mem_idx = 0u;
            err = r_const_expr(r, &ds->offset_expr, &ds->offset_len);
            if (err != MB_WASM_OK) return err;
        } else if (flags == 1u) {
            ds->is_active = false;
        } else if (flags == 2u) {
            ds->is_active = true;
            err = r_u32(r, &ds->mem_idx);
            if (err != MB_WASM_OK) return err;
            err = r_const_expr(r, &ds->offset_expr, &ds->offset_len);
            if (err != MB_WASM_OK) return err;
        } else {
            return MB_WASM_ERR_BAD_DATA;
        }

        err = r_u32(r, &dlen);
        if (err != MB_WASM_OK) return err;
        err = r_bytes(r, (size_t)dlen, &dptr);
        if (err != MB_WASM_OK) return err;
        if (dlen > 0u) {
            ds->data = (uint8_t *)malloc((size_t)dlen);
            if (!ds->data) return MB_WASM_ERR_OOM;
            memcpy(ds->data, dptr, (size_t)dlen);
        }
        ds->data_len = dlen;
    }
    return MB_WASM_OK;
}

MbWasmErr mb_wasm_load(const uint8_t *bytes, size_t len,
                       const MbWasmConfig *cfg, MbWasmModule **out_mod) {
    MbReader r;
    MbWasmModule *mod = NULL;
    const uint8_t *hdr = NULL;
    uint32_t last_ord = 0u;
    bool seen_code = false;
    uint32_t i = 0u;
    MbWasmConfig effective_cfg;
    MbWasmErr err = MB_WASM_OK;

    if (!bytes || !out_mod) return MB_WASM_ERR_NULL_ARG;
    *out_mod = NULL;
    effective_cfg = normalize_config(cfg);

    r.buf = bytes;
    r.len = len;
    r.pos = 0u;

    err = r_bytes(&r, 8u, &hdr);
    if (err != MB_WASM_OK) return MB_WASM_ERR_TRUNCATED;
    if (hdr[0] != 0x00u || hdr[1] != 0x61u || hdr[2] != 0x73u || hdr[3] != 0x6Du) {
        return MB_WASM_ERR_BAD_MAGIC;
    }
    if (hdr[4] != 0x01u || hdr[5] != 0x00u || hdr[6] != 0x00u || hdr[7] != 0x00u) {
        return MB_WASM_ERR_BAD_VERSION;
    }

    mod = (MbWasmModule *)calloc(1u, sizeof(MbWasmModule));
    if (!mod) return MB_WASM_ERR_OOM;

    while (r.pos < r.len) {
        uint8_t sec_id = 0u;
        uint32_t sec_size = 0u;
        const uint8_t *sec_ptr = NULL;
        MbReader sr;

        err = r_byte(&r, &sec_id);
        if (err != MB_WASM_OK) goto fail;
        err = r_u32(&r, &sec_size);
        if (err != MB_WASM_OK) goto fail;
        err = r_bytes(&r, (size_t)sec_size, &sec_ptr);
        if (err != MB_WASM_OK) goto fail;

        sr.buf = sec_ptr;
        sr.len = (size_t)sec_size;
        sr.pos = 0u;

        if (sec_id == 0u) {
            /* Custom section: validate name length fits inside section, then skip */
            uint32_t nlen = 0u;
            const uint8_t *np = NULL;
            err = r_u32(&sr, &nlen);
            if (err != MB_WASM_OK) goto fail;
            err = r_bytes(&sr, (size_t)nlen, &np);
            if (err != MB_WASM_OK) goto fail;
            continue;
        }

        {
            uint32_t ord = section_order(sec_id);
            if (ord == 0u) { err = MB_WASM_ERR_BAD_SECTION_ID; goto fail; }
            if (ord <= last_ord) { err = MB_WASM_ERR_SECTION_ORDER; goto fail; }
            last_ord = ord;
        }

        switch (sec_id) {
            case 1u: err = parse_type_section(&sr, mod); break;
            case 2u: err = parse_import_section(&sr, mod); break;
            case 3u: err = parse_function_section(&sr, mod); break;
            case 4u: err = parse_table_section(&sr, mod); break;
            case 5u: err = parse_memory_section(&sr, mod); break;
            case 6u: err = parse_global_section(&sr, mod); break;
            case 7u: err = parse_export_section(&sr, mod); break;
            case 8u:
                err = r_u32(&sr, &mod->start_func);
                mod->has_start = (err == MB_WASM_OK);
                break;
            case 9u: err = parse_elem_section(&sr, mod); break;
            case 12u:
                err = r_u32(&sr, &mod->declared_data_count);
                mod->has_data_count = (err == MB_WASM_OK);
                break;
            case 10u:
                seen_code = true;
                err = parse_code_section(&sr, mod);
                break;
            case 11u: err = parse_data_section(&sr, mod); break;
            default:  err = MB_WASM_ERR_BAD_SECTION_ID; break;
        }
        if (err != MB_WASM_OK) goto fail;
        if (sr.pos != sr.len) {
            err = MB_WASM_ERR_SECTION_SIZE;
            goto fail;
        }
    }

    /* Post-parse cross-section validation */
    if (!seen_code && (mod->num_funcs > mod->num_import_funcs)) {
        err = MB_WASM_ERR_COUNT_MISMATCH;
        goto fail;
    }
    if (mod->has_data_count && mod->num_data != mod->declared_data_count) {
        err = MB_WASM_ERR_COUNT_MISMATCH;
        goto fail;
    }

    /* Check configured memory & table caps early on static declarations */
    for (i = 0u; i < mod->num_memories; i++) {
        uint64_t min_pages = mod->memories[i].limits.min;
        if (min_pages > effective_cfg.max_memory_bytes / MB_WASM_PAGE_SIZE) {
            err = MB_WASM_ERR_LIMIT_EXCEEDED;
            goto fail;
        }
    }
    for (i = 0u; i < mod->num_tables; i++) {
        if (mod->tables[i].limits.min > (uint64_t)effective_cfg.max_table_elems) {
            err = MB_WASM_ERR_LIMIT_EXCEEDED;
            goto fail;
        }
    }

    /* Validate exports */
    for (i = 0u; i < mod->num_exports; i++) {
        switch (mod->exports[i].kind) {
            case MB_WASM_EXPORT_FUNC:
                if (mod->exports[i].idx >= mod->num_funcs) { err = MB_WASM_ERR_INDEX_OOB; goto fail; }
                break;
            case MB_WASM_EXPORT_TABLE:
                if (mod->exports[i].idx >= mod->num_tables) { err = MB_WASM_ERR_INDEX_OOB; goto fail; }
                break;
            case MB_WASM_EXPORT_MEMORY:
                if (mod->exports[i].idx >= mod->num_memories) { err = MB_WASM_ERR_INDEX_OOB; goto fail; }
                break;
            case MB_WASM_EXPORT_GLOBAL:
                if (mod->exports[i].idx >= mod->num_globals) { err = MB_WASM_ERR_INDEX_OOB; goto fail; }
                break;
        }
    }

    /* Validate start function */
    if (mod->has_start) {
        if (mod->start_func >= mod->num_funcs) { err = MB_WASM_ERR_INDEX_OOB; goto fail; }
        {
            const MbWasmFuncType *st = &mod->types[mod->funcs[mod->start_func].type_idx];
            if (st->num_params != 0u || st->num_results != 0u) {
                err = MB_WASM_ERR_TYPE_MISMATCH;
                goto fail;
            }
        }
    }

    /* Validate element segments */
    for (i = 0u; i < mod->num_elems; i++) {
        uint32_t k = 0u;
        if (mod->elems[i].mode == 0u && mod->elems[i].table_idx >= mod->num_tables) {
            err = MB_WASM_ERR_INDEX_OOB;
            goto fail;
        }
        for (k = 0u; k < mod->elems[i].num_funcs; k++) {
            uint32_t fi = mod->elems[i].func_indices[k];
            if (fi != MB_WASM_REF_NULL && fi >= mod->num_funcs) {
                err = MB_WASM_ERR_INDEX_OOB;
                goto fail;
            }
        }
    }

    /* Validate data segments */
    for (i = 0u; i < mod->num_data; i++) {
        if (mod->data_segs[i].is_active && mod->data_segs[i].mem_idx >= mod->num_memories) {
            err = MB_WASM_ERR_INDEX_OOB;
            goto fail;
        }
    }

    /* Validate all defined function bodies & build control-flow tables */
    for (i = mod->num_import_funcs; i < mod->num_funcs; i++) {
        MbWasmFuncDef *fn = &mod->funcs[i];
        uint32_t nparams = mod->types[fn->type_idx].num_params;
        if (fn->num_locals_extra > MB_WASM_MAX_FUNC_LOCALS - nparams) {
            err = MB_WASM_ERR_LIMIT_EXCEEDED;
            goto fail;
        }
        err = validate_and_index_code(mod, fn, nparams + fn->num_locals_extra);
        if (err != MB_WASM_OK) goto fail;
    }

    *out_mod = mod;
    return MB_WASM_OK;

fail:
    mb_wasm_module_free(mod);
    return err;
}

/* =========================================================================
 * Const-Expr Evaluation, Import Binding, & Instantiation
 * ========================================================================= */

static MbWasmErr eval_const_expr(const MbWasmInstance *inst,
                                 const uint8_t *expr, uint32_t len,
                                 uint32_t max_global_idx,
                                 uint64_t *out_raw,
                                 MbWasmValType *out_type) {
    MbReader r;
    uint8_t op = 0u, endb = 0u;
    MbWasmErr err = MB_WASM_OK;

    r.buf = expr;
    r.len = (size_t)len;
    r.pos = 0u;

    err = r_byte(&r, &op);
    if (err != MB_WASM_OK) return err;

    switch (op) {
        case 0x41u: { /* i32.const */
            uint32_t v = 0u;
            err = r_i32_bits(&r, &v);
            if (err != MB_WASM_OK) return err;
            *out_raw = (uint64_t)v;
            if (out_type) *out_type = MB_WASM_I32;
            break;
        }
        case 0x42u: { /* i64.const */
            uint64_t v = 0ULL;
            err = r_i64_bits(&r, &v);
            if (err != MB_WASM_OK) return err;
            *out_raw = v;
            if (out_type) *out_type = MB_WASM_I64;
            break;
        }
        case 0x43u: { /* f32.const */
            const uint8_t *p = NULL;
            err = r_bytes(&r, 4u, &p);
            if (err != MB_WASM_OK) return err;
            *out_raw = (uint64_t)read_le32(p);
            if (out_type) *out_type = MB_WASM_F32;
            break;
        }
        case 0x44u: { /* f64.const */
            const uint8_t *p = NULL;
            err = r_bytes(&r, 8u, &p);
            if (err != MB_WASM_OK) return err;
            *out_raw = read_le64(p);
            if (out_type) *out_type = MB_WASM_F64;
            break;
        }
        case 0x23u: { /* global.get */
            uint32_t gidx = 0u;
            err = r_u32(&r, &gidx);
            if (err != MB_WASM_OK) return err;
            if (gidx >= max_global_idx || gidx >= inst->num_globals) {
                return MB_WASM_ERR_INDEX_OOB;
            }
            if (inst->mod->globals[gidx].is_mut) {
                return MB_WASM_ERR_BAD_CONST_EXPR;
            }
            *out_raw = inst->globals[gidx];
            if (out_type) *out_type = inst->mod->globals[gidx].val_type;
            break;
        }
        case 0xD0u: { /* ref.null */
            uint8_t rt = 0u;
            err = r_byte(&r, &rt);
            if (err != MB_WASM_OK) return err;
            *out_raw = (uint64_t)MB_WASM_REF_NULL;
            if (out_type) *out_type = (MbWasmValType)rt;
            break;
        }
        case 0xD2u: { /* ref.func */
            uint32_t fidx = 0u;
            err = r_u32(&r, &fidx);
            if (err != MB_WASM_OK) return err;
            if (fidx >= inst->mod->num_funcs) return MB_WASM_ERR_INDEX_OOB;
            *out_raw = (uint64_t)fidx;
            if (out_type) *out_type = MB_WASM_FUNCREF;
            break;
        }
        default:
            return MB_WASM_ERR_BAD_CONST_EXPR;
    }

    err = r_byte(&r, &endb);
    if (err != MB_WASM_OK) return err;
    if (endb != 0x0Bu || r.pos != r.len) return MB_WASM_ERR_BAD_CONST_EXPR;
    return MB_WASM_OK;
}

static bool is_wasi_module_name(const char *s) {
    return strcmp(s, "wasi_snapshot_preview1") == 0
        || strcmp(s, "wasi_unstable") == 0;
}

static bool is_forbidden_ambient_wasi(const char *field) {
    return strcmp(field, "clock_time_get") == 0
        || strcmp(field, "clock_res_get") == 0
        || strcmp(field, "random_get") == 0
        || strcmp(field, "environ_get") == 0
        || strcmp(field, "environ_sizes_get") == 0;
}

static bool match_wasi_sig(const MbWasmFuncType *ft, MbWasiBinding kind, bool *out_ptr64) {
    MbWasmValType pt = MB_WASM_I32;
    switch (kind) {
        case MB_WASI_ARGS_SIZES_GET:
        case MB_WASI_ARGS_GET:
            if (ft->num_params != 2u || ft->num_results != 1u) return false;
            if (ft->results[0] != MB_WASM_I32) return false;
            pt = ft->params[0];
            if ((pt != MB_WASM_I32 && pt != MB_WASM_I64) || ft->params[1] != pt) return false;
            *out_ptr64 = (pt == MB_WASM_I64);
            return true;

        case MB_WASI_FD_READ:
        case MB_WASI_FD_WRITE:
            if (ft->num_params != 4u || ft->num_results != 1u) return false;
            if (ft->params[0] != MB_WASM_I32 || ft->results[0] != MB_WASM_I32) return false;
            pt = ft->params[1];
            if ((pt != MB_WASM_I32 && pt != MB_WASM_I64)
                || ft->params[2] != pt || ft->params[3] != pt) {
                return false;
            }
            *out_ptr64 = (pt == MB_WASM_I64);
            return true;

        case MB_WASI_PATH_OPEN:
            if (ft->num_params != 9u || ft->num_results != 1u) return false;
            if (ft->results[0] != MB_WASM_I32) return false;
            pt = ft->params[2];
            if (pt != MB_WASM_I32 && pt != MB_WASM_I64) return false;
            if (ft->params[0] != MB_WASM_I32 || ft->params[1] != MB_WASM_I32
                || ft->params[3] != pt || ft->params[4] != MB_WASM_I32
                || ft->params[5] != MB_WASM_I64 || ft->params[6] != MB_WASM_I64
                || ft->params[7] != MB_WASM_I32 || ft->params[8] != pt) {
                return false;
            }
            *out_ptr64 = (pt == MB_WASM_I64);
            return true;

        case MB_WASI_FD_CLOSE:
            if (ft->num_params != 1u || ft->num_results != 1u) return false;
            if (ft->params[0] != MB_WASM_I32 || ft->results[0] != MB_WASM_I32) return false;
            *out_ptr64 = false;
            return true;

        case MB_WASI_PROC_EXIT:
            if (ft->num_params != 1u || ft->num_results != 0u) return false;
            if (ft->params[0] != MB_WASM_I32) return false;
            *out_ptr64 = false;
            return true;

        default:
            return false;
    }
}

static MbWasmErr bind_imports(MbWasmInstance *inst) {
    const MbWasmModule *mod = inst->mod;
    uint32_t i;

    if (mod->num_import_funcs == 0u) return MB_WASM_OK;
    inst->import_bindings = (MbWasmImportBinding *)calloc(
        (size_t)mod->num_import_funcs, sizeof(MbWasmImportBinding));
    if (!inst->import_bindings) return MB_WASM_ERR_OOM;

    for (i = 0u; i < mod->num_import_funcs; i++) {
        const MbWasmFuncDef *fn = &mod->funcs[i];
        const MbWasmImport *imp = &mod->imports[fn->import_idx];
        const MbWasmFuncType *ft = &mod->types[fn->type_idx];

        if (is_wasi_module_name(imp->mod_name)) {
            MbWasiBinding kind = MB_WASI_NONE;
            bool p64 = false;
            if (is_forbidden_ambient_wasi(imp->field_name)) {
                return MB_WASM_ERR_UNRESOLVED_IMPORT;
            }
            if (strcmp(imp->field_name, "args_sizes_get") == 0)      kind = MB_WASI_ARGS_SIZES_GET;
            else if (strcmp(imp->field_name, "args_get") == 0)       kind = MB_WASI_ARGS_GET;
            else if (strcmp(imp->field_name, "fd_read") == 0)        kind = MB_WASI_FD_READ;
            else if (strcmp(imp->field_name, "fd_write") == 0)       kind = MB_WASI_FD_WRITE;
            else if (strcmp(imp->field_name, "path_open") == 0)      kind = MB_WASI_PATH_OPEN;
            else if (strcmp(imp->field_name, "fd_close") == 0)       kind = MB_WASI_FD_CLOSE;
            else if (strcmp(imp->field_name, "proc_exit") == 0)      kind = MB_WASI_PROC_EXIT;
            else {
                if (inst->has_host && inst->host.call_import) {
                    inst->import_bindings[i].kind = MB_WASI_CUSTOM_HOST;
                    continue;
                }
                return MB_WASM_ERR_UNRESOLVED_IMPORT;
            }
            if (!match_wasi_sig(ft, kind, &p64)) {
                return MB_WASM_ERR_TYPE_MISMATCH;
            }
            inst->import_bindings[i].kind = kind;
            inst->import_bindings[i].ptr64 = p64;
        } else {
            if (inst->has_host && inst->host.call_import) {
                inst->import_bindings[i].kind = MB_WASI_CUSTOM_HOST;
            } else {
                return MB_WASM_ERR_UNRESOLVED_IMPORT;
            }
        }
    }
    return MB_WASM_OK;
}

static MbWasmErr exec_func_idx(MbWasmInstance *inst, uint32_t func_idx,
                               const uint64_t *args, uint32_t nargs,
                               uint64_t *results, uint32_t nresults);

void mb_wasm_instance_free(MbWasmInstance *inst) {
    uint32_t i;
    if (!inst) return;
    if (inst->memories) {
        for (i = 0u; i < inst->num_memories; i++) {
            free(inst->memories[i].data);
        }
        free(inst->memories);
    }
    if (inst->tables) {
        for (i = 0u; i < inst->num_tables; i++) {
            free(inst->tables[i].elems);
        }
        free(inst->tables);
    }
    free(inst->globals);
    free(inst->data_dropped);
    free(inst->elem_dropped);
    free(inst->import_bindings);
    free(inst->vstack);
    free(inst->locals);
    free(inst->ctrl);
    free(inst->frames);
    free(inst);
}

MbWasmErr mb_wasm_instantiate(const MbWasmModule *mod, const MbWasmHost *host,
                              const MbWasmConfig *cfg,
                              MbWasmInstance **out_inst) {
    MbWasmInstance *inst = NULL;
    MbWasmErr err = MB_WASM_OK;
    uint32_t i;

    if (!mod || !out_inst) return MB_WASM_ERR_NULL_ARG;
    *out_inst = NULL;

    inst = (MbWasmInstance *)calloc(1u, sizeof(MbWasmInstance));
    if (!inst) return MB_WASM_ERR_OOM;

    inst->mod = mod;
    inst->cfg = normalize_config(cfg);

    if (host) {
        inst->host = *host;
        inst->has_host = true;
    }

    /* Allocate execution stacks */
    inst->vstack = (uint64_t *)calloc((size_t)inst->cfg.max_value_stack, sizeof(uint64_t));
    inst->locals = (uint64_t *)calloc((size_t)inst->cfg.max_locals_stack, sizeof(uint64_t));
    inst->ctrl   = (MbWasmLabel *)calloc((size_t)inst->cfg.max_control_depth, sizeof(MbWasmLabel));
    inst->frames = (MbWasmCallFrame *)calloc((size_t)inst->cfg.max_call_depth, sizeof(MbWasmCallFrame));
    if (!inst->vstack || !inst->locals || !inst->ctrl || !inst->frames) {
        err = MB_WASM_ERR_OOM;
        goto fail;
    }

    /* Bind function imports */
    err = bind_imports(inst);
    if (err != MB_WASM_OK) goto fail;

    /* Allocate linear memories */
    if (mod->num_memories > 0u) {
        inst->memories = (MbWasmMemory *)calloc((size_t)mod->num_memories, sizeof(MbWasmMemory));
        if (!inst->memories) { err = MB_WASM_ERR_OOM; goto fail; }
        inst->num_memories = mod->num_memories;
        for (i = 0u; i < mod->num_memories; i++) {
            const MbWasmLimits *lim = &mod->memories[i].limits;
            uint64_t bytes64;
            if (lim->min > inst->cfg.max_memory_bytes / MB_WASM_PAGE_SIZE) {
                err = MB_WASM_ERR_LIMIT_EXCEEDED;
                goto fail;
            }
            bytes64 = lim->min * MB_WASM_PAGE_SIZE;
            if (bytes64 > (uint64_t)((size_t)-1)) {
                err = MB_WASM_ERR_LIMIT_EXCEEDED;
                goto fail;
            }
            inst->memories[i].pages = lim->min;
            inst->memories[i].byte_len = (size_t)bytes64;
            inst->memories[i].max_pages = lim->max;
            inst->memories[i].has_max = lim->has_max;
            inst->memories[i].is_64 = lim->is_64;
            if (bytes64 > 0ULL) {
                inst->memories[i].data = (uint8_t *)calloc(1u, (size_t)bytes64);
                if (!inst->memories[i].data) { err = MB_WASM_ERR_OOM; goto fail; }
            }
        }
    }

    /* Allocate tables */
    if (mod->num_tables > 0u) {
        inst->tables = (MbWasmTable *)calloc((size_t)mod->num_tables, sizeof(MbWasmTable));
        if (!inst->tables) { err = MB_WASM_ERR_OOM; goto fail; }
        inst->num_tables = mod->num_tables;
        for (i = 0u; i < mod->num_tables; i++) {
            const MbWasmLimits *lim = &mod->tables[i].limits;
            uint32_t k;
            if (lim->min > (uint64_t)inst->cfg.max_table_elems
                || lim->min > SIZE_MAX / sizeof(uint32_t)) {
                err = MB_WASM_ERR_LIMIT_EXCEEDED;
                goto fail;
            }
            inst->tables[i].len = (uint32_t)lim->min;
            inst->tables[i].max_len = (lim->has_max && lim->max < 0xFFFFFFFFULL)
                                        ? (uint32_t)lim->max : 0xFFFFFFFFu;
            inst->tables[i].has_max = lim->has_max;
            inst->tables[i].is_64 = lim->is_64;
            inst->tables[i].elem_type = mod->tables[i].elem_type;
            if (inst->tables[i].len > 0u) {
                inst->tables[i].elems = (uint32_t *)malloc(
                    sizeof(uint32_t) * (size_t)inst->tables[i].len);
                if (!inst->tables[i].elems) { err = MB_WASM_ERR_OOM; goto fail; }
                for (k = 0u; k < inst->tables[i].len; k++) {
                    inst->tables[i].elems[k] = MB_WASM_REF_NULL;
                }
            }
        }
    }

    /* Initialize globals */
    if (mod->num_globals > 0u) {
        inst->globals = (uint64_t *)calloc((size_t)mod->num_globals, sizeof(uint64_t));
        if (!inst->globals) { err = MB_WASM_ERR_OOM; goto fail; }
        inst->num_globals = mod->num_globals;
        for (i = 0u; i < mod->num_globals; i++) {
            if (!mod->globals[i].is_imported) {
                MbWasmValType gt = MB_WASM_I32;
                err = eval_const_expr(inst, mod->globals[i].init_expr,
                                      mod->globals[i].init_len, i,
                                      &inst->globals[i], &gt);
                if (err != MB_WASM_OK) goto fail;
                if (gt != mod->globals[i].val_type) {
                    err = MB_WASM_ERR_TYPE_MISMATCH;
                    goto fail;
                }
            }
        }
    }

    /* Track dropped segments */
    if (mod->num_data > 0u) {
        inst->data_dropped = (bool *)calloc((size_t)mod->num_data, sizeof(bool));
        if (!inst->data_dropped) { err = MB_WASM_ERR_OOM; goto fail; }
    }
    if (mod->num_elems > 0u) {
        inst->elem_dropped = (bool *)calloc((size_t)mod->num_elems, sizeof(bool));
        if (!inst->elem_dropped) { err = MB_WASM_ERR_OOM; goto fail; }
    }

    /* Apply active element segments */
    for (i = 0u; i < mod->num_elems; i++) {
        const MbWasmElemSeg *es = &mod->elems[i];
        if (es->mode == 0u) {
            MbWasmTable *tbl = &inst->tables[es->table_idx];
            uint64_t off = 0ULL;
            MbWasmValType ot = MB_WASM_I32;
            uint32_t k;
            err = eval_const_expr(inst, es->offset_expr, es->offset_len,
                                  inst->num_globals, &off, &ot);
            if (err != MB_WASM_OK) goto fail;
            if ((!tbl->is_64 && ot != MB_WASM_I32) || (tbl->is_64 && ot != MB_WASM_I64)) {
                err = MB_WASM_ERR_TYPE_MISMATCH;
                goto fail;
            }
            if (!tbl->is_64) off &= 0xFFFFFFFFULL;
            if (off > (uint64_t)tbl->len || (uint64_t)es->num_funcs > (uint64_t)tbl->len - off) {
                err = MB_WASM_TRAP_TABLE_OOB;
                goto fail;
            }
            for (k = 0u; k < es->num_funcs; k++) {
                tbl->elems[(uint32_t)off + k] = es->func_indices[k];
            }
            inst->elem_dropped[i] = true;
        } else if (es->mode == 2u) {
            inst->elem_dropped[i] = true;
        }
    }

    /* Apply active data segments */
    for (i = 0u; i < mod->num_data; i++) {
        const MbWasmDataSeg *ds = &mod->data_segs[i];
        if (ds->is_active) {
            MbWasmMemory *mem = &inst->memories[ds->mem_idx];
            uint64_t off = 0ULL;
            MbWasmValType ot = MB_WASM_I32;
            err = eval_const_expr(inst, ds->offset_expr, ds->offset_len,
                                  inst->num_globals, &off, &ot);
            if (err != MB_WASM_OK) goto fail;
            if ((!mem->is_64 && ot != MB_WASM_I32) || (mem->is_64 && ot != MB_WASM_I64)) {
                err = MB_WASM_ERR_TYPE_MISMATCH;
                goto fail;
            }
            if (!mem->is_64) off &= 0xFFFFFFFFULL;
            if (off > (uint64_t)mem->byte_len
                || (uint64_t)ds->data_len > (uint64_t)mem->byte_len - off) {
                err = MB_WASM_TRAP_MEM_OOB;
                goto fail;
            }
            if (ds->data_len > 0u) {
                memcpy(mem->data + (size_t)off, ds->data, (size_t)ds->data_len);
            }
            inst->data_dropped[i] = true;
        }
    }

    /* Run start function if present */
    if (mod->has_start) {
        err = exec_func_idx(inst, mod->start_func, NULL, 0u, NULL, 0u);
        if (err != MB_WASM_OK && err != MB_WASM_EXIT) {
            goto fail;
        }
    }

    *out_inst = inst;
    return err;

fail:
    mb_wasm_instance_free(inst);
    return err;
}

/* =========================================================================
 * Linear Memory Bounds-Checked Access & Grow Helpers
 * ========================================================================= */

static MbWasmErr mem_check_range(const MbWasmMemory *mem, uint64_t addr,
                                 uint64_t offset, uint64_t width,
                                 size_t *out_ea) {
    uint64_t ea = addr + offset;
    if (ea < addr) return MB_WASM_TRAP_MEM_OOB; /* uint64 addition overflow */
    if (width > (uint64_t)mem->byte_len || ea > (uint64_t)mem->byte_len - width) {
        return MB_WASM_TRAP_MEM_OOB;
    }
    *out_ea = (size_t)ea;
    return MB_WASM_OK;
}

static uint64_t mem_grow(MbWasmInstance *inst, uint32_t mem_idx, uint64_t delta) {
    MbWasmMemory *mem = &inst->memories[mem_idx];
    uint64_t fail_val = mem->is_64 ? 0xFFFFFFFFFFFFFFFFULL : 0xFFFFFFFFULL;
    uint64_t old_pages = mem->pages;
    uint64_t new_pages;
    uint64_t max_allowed_pages;
    uint64_t new_bytes;
    uint8_t *nbuf = NULL;

    if (delta == 0ULL) return old_pages;
    if (delta > 0xFFFFFFFFFFFFFFFFULL - old_pages) return fail_val;
    new_pages = old_pages + delta;

    max_allowed_pages = inst->cfg.max_memory_bytes / MB_WASM_PAGE_SIZE;
    if (!mem->is_64 && max_allowed_pages > MB_WASM_MAX_PAGES_32) {
        max_allowed_pages = MB_WASM_MAX_PAGES_32;
    }
    if (mem->has_max && mem->max_pages < max_allowed_pages) {
        max_allowed_pages = mem->max_pages;
    }
    if (new_pages > max_allowed_pages) return fail_val;

    new_bytes = new_pages * MB_WASM_PAGE_SIZE;
    if (new_bytes > (uint64_t)((size_t)-1)) return fail_val;

    nbuf = (uint8_t *)realloc(mem->data, (size_t)new_bytes);
    if (!nbuf) return fail_val;
    memset(nbuf + mem->byte_len, 0, (size_t)new_bytes - mem->byte_len);
    mem->data = nbuf;
    mem->pages = new_pages;
    mem->byte_len = (size_t)new_bytes;
    return old_pages;
}

/* =========================================================================
 * Sans-IO Deterministic WASI Seed Host Shims
 * ========================================================================= */

static MbWasmErr wasi_write_ptr(MbWasmMemory *mem, bool ptr64, uint64_t addr, uint64_t val) {
    size_t ea = 0u;
    uint64_t width = ptr64 ? 8ULL : 4ULL;
    MbWasmErr err = mem_check_range(mem, addr, 0ULL, width, &ea);
    if (err != MB_WASM_OK) return err;
    if (!ptr64 && val > UINT32_MAX) return MB_WASM_ERR_LIMIT_EXCEEDED;
    if (ptr64) write_le64(mem->data + ea, val);
    else       write_le32(mem->data + ea, (uint32_t)val);
    return MB_WASM_OK;
}

static MbWasmErr wasi_read_ptr(const MbWasmMemory *mem, bool ptr64, uint64_t addr, uint64_t *out) {
    size_t ea = 0u;
    uint64_t width = ptr64 ? 8ULL : 4ULL;
    MbWasmErr err = mem_check_range(mem, addr, 0ULL, width, &ea);
    if (err != MB_WASM_OK) return err;
    *out = ptr64 ? read_le64(mem->data + ea) : (uint64_t)read_le32(mem->data + ea);
    return MB_WASM_OK;
}

static uint64_t wasi_arg_ptr(uint64_t raw, bool ptr64) {
    return ptr64 ? raw : (raw & 0xFFFFFFFFULL);
}

static MbWasmErr invoke_host_import(MbWasmInstance *inst, uint32_t func_idx,
                                    const uint64_t *args, uint32_t nargs,
                                    uint64_t *results, uint32_t nresults) {
    const MbWasmFuncDef *fn = &inst->mod->funcs[func_idx];
    const MbWasmImport *imp = &inst->mod->imports[fn->import_idx];
    const MbWasmFuncType *ft = &inst->mod->types[fn->type_idx];
    const MbWasmImportBinding *bind = &inst->import_bindings[func_idx];
    bool p64 = bind->ptr64;
    uint64_t psz = p64 ? 8ULL : 4ULL;

    if (bind->kind == MB_WASI_CUSTOM_HOST) {
        MbWasmVal *vargs = NULL;
        MbWasmVal *vress = NULL;
        uint32_t k;
        MbWasmErr err;

        if (!inst->has_host || !inst->host.call_import) {
            return MB_WASM_ERR_UNRESOLVED_IMPORT;
        }
        if (nargs > 0u) {
            vargs = (MbWasmVal *)malloc(sizeof(MbWasmVal) * nargs);
            if (!vargs) return MB_WASM_ERR_OOM;
            for (k = 0u; k < nargs; k++) {
                vargs[k].type = ft->params[k];
                vargs[k].raw = args[k];
            }
        }
        if (nresults > 0u) {
            vress = (MbWasmVal *)calloc((size_t)nresults, sizeof(MbWasmVal));
            if (!vress) { free(vargs); return MB_WASM_ERR_OOM; }
            for (k = 0u; k < nresults; k++) {
                vress[k].type = ft->results[k];
            }
        }
        err = inst->host.call_import(inst->host.ctx, inst, imp->mod_name, imp->field_name,
                                     vargs, nargs, vress, nresults);
        if (err == MB_WASM_OK) {
            for (k = 0u; k < nresults; k++) {
                results[k] = vress[k].raw;
            }
        }
        free(vargs);
        free(vress);
        return err;
    }

    if (bind->kind == MB_WASI_PROC_EXIT) {
        uint32_t code = (uint32_t)(args[0] & 0xFFFFFFFFULL);
        inst->has_exited = true;
        inst->exit_code = code;
        if (inst->has_host && inst->host.proc_exit) {
            inst->host.proc_exit(inst->host.ctx, code);
        }
        return MB_WASM_EXIT;
    }

    if (bind->kind == MB_WASI_FD_CLOSE) {
        MbWasmErrno eno = MB_WASM_ENOSYS;
        if (inst->has_host && inst->host.fd_close) {
            eno = inst->host.fd_close(inst->host.ctx, (uint32_t)(args[0] & 0xFFFFFFFFULL));
        }
        results[0] = (uint64_t)eno;
        return MB_WASM_OK;
    }

    /* Remaining WASI functions require linear memory 0 */
    if (inst->num_memories == 0u) return MB_WASM_TRAP_MEM_OOB;
    {
        MbWasmMemory *mem = &inst->memories[0];
        switch (bind->kind) {
            case MB_WASI_ARGS_SIZES_GET: {
                uint64_t argc_ptr = wasi_arg_ptr(args[0], p64);
                uint64_t bufsz_ptr = wasi_arg_ptr(args[1], p64);
                uint32_t argc = 0u, k;
                const char *const *argv = NULL;
                uint64_t total = 0ULL;
                MbWasmErrno eno;
                MbWasmErr err;

                if (!inst->has_host || !inst->host.args_get) {
                    results[0] = (uint64_t)MB_WASM_ENOSYS;
                    return MB_WASM_OK;
                }
                eno = inst->host.args_get(inst->host.ctx, &argc, &argv);
                if (eno != MB_WASM_ESUCCESS) {
                    results[0] = (uint64_t)eno;
                    return MB_WASM_OK;
                }
                for (k = 0u; k < argc; k++) {
                    const char *s = (argv && argv[k]) ? argv[k] : "";
                    size_t len = strlen(s);
                    if (len >= UINT64_MAX - total) return MB_WASM_ERR_LIMIT_EXCEEDED;
                    total += (uint64_t)len + 1ULL;
                }
                err = wasi_write_ptr(mem, p64, argc_ptr, (uint64_t)argc);
                if (err != MB_WASM_OK) return err;
                err = wasi_write_ptr(mem, p64, bufsz_ptr, total);
                if (err != MB_WASM_OK) return err;
                results[0] = (uint64_t)MB_WASM_ESUCCESS;
                return MB_WASM_OK;
            }

            case MB_WASI_ARGS_GET: {
                uint64_t argv_ptr = wasi_arg_ptr(args[0], p64);
                uint64_t buf_ptr = wasi_arg_ptr(args[1], p64);
                uint32_t argc = 0u, k;
                const char *const *argv = NULL;
                uint64_t cur = buf_ptr;
                MbWasmErrno eno;
                MbWasmErr err;

                if (!inst->has_host || !inst->host.args_get) {
                    results[0] = (uint64_t)MB_WASM_ENOSYS;
                    return MB_WASM_OK;
                }
                eno = inst->host.args_get(inst->host.ctx, &argc, &argv);
                if (eno != MB_WASM_ESUCCESS) {
                    results[0] = (uint64_t)eno;
                    return MB_WASM_OK;
                }
                for (k = 0u; k < argc; k++) {
                    const char *s = (argv && argv[k]) ? argv[k] : "";
                    size_t slen = strlen(s) + 1u;
                    size_t ea = 0u;
                    err = wasi_write_ptr(mem, p64, argv_ptr + (uint64_t)k * psz, cur);
                    if (err != MB_WASM_OK) return err;
                    err = mem_check_range(mem, cur, 0ULL, (uint64_t)slen, &ea);
                    if (err != MB_WASM_OK) return err;
                    memmove(mem->data + ea, s, slen);
                    cur += (uint64_t)slen;
                }
                results[0] = (uint64_t)MB_WASM_ESUCCESS;
                return MB_WASM_OK;
            }

            case MB_WASI_FD_WRITE:
            case MB_WASI_FD_READ: {
                uint32_t fd = (uint32_t)(args[0] & 0xFFFFFFFFULL);
                uint64_t iovs_ptr = wasi_arg_ptr(args[1], p64);
                uint64_t iovs_len = wasi_arg_ptr(args[2], p64);
                uint64_t out_ptr = wasi_arg_ptr(args[3], p64);
                uint64_t total = 0ULL, k;
                const uint64_t max_total = p64 ? UINT64_MAX : UINT32_MAX;
                size_t iovs_ea = 0u, out_ea = 0u;
                MbWasmErrno eno = MB_WASM_ESUCCESS;
                MbWasmErr err;
                bool is_write = (bind->kind == MB_WASI_FD_WRITE);

                if (!inst->has_host
                    || (is_write && !inst->host.fd_write)
                    || (!is_write && !inst->host.fd_read)) {
                    results[0] = (uint64_t)MB_WASM_ENOSYS;
                    return MB_WASM_OK;
                }

                /* Validate entire iovec array up front in O(1) to prevent DoS/overflow */
                if (iovs_len > (uint64_t)mem->byte_len / (2ULL * psz)) {
                    return MB_WASM_TRAP_MEM_OOB;
                }
                err = mem_check_range(mem, iovs_ptr, 0ULL, iovs_len * (2ULL * psz), &iovs_ea);
                if (err != MB_WASM_OK) return err;
                err = mem_check_range(mem, out_ptr, 0ULL, psz, &out_ea);
                if (err != MB_WASM_OK) return err;

                for (k = 0ULL; k < iovs_len && total < max_total; k++) {
                    uint64_t entry = iovs_ea + k * (2ULL * psz);
                    uint64_t remaining = max_total - total;
                    uint64_t buf_addr = 0ULL, buf_len = 0ULL;
                    size_t req_len;
                    size_t ea = 0u;
                    size_t done = 0u;

                    err = wasi_read_ptr(mem, p64, entry, &buf_addr);
                    if (err != MB_WASM_OK) return err;
                    err = wasi_read_ptr(mem, p64, entry + psz, &buf_len);
                    if (err != MB_WASM_OK) return err;
                    err = mem_check_range(mem, buf_addr, 0ULL, buf_len, &ea);
                    if (err != MB_WASM_OK) return err;

                    if (buf_len == 0ULL) continue;
                    req_len = (size_t)(buf_len < remaining ? buf_len : remaining);
                    if (is_write) {
                        eno = inst->host.fd_write(inst->host.ctx, fd,
                                                  mem->data + ea, req_len, &done);
                    } else {
                        eno = inst->host.fd_read(inst->host.ctx, fd,
                                                 mem->data + ea, req_len, &done);
                    }
                    if (eno != MB_WASM_ESUCCESS) {
                        results[0] = (uint64_t)eno;
                        return MB_WASM_OK;
                    }
                    if (done > req_len) return MB_WASM_TRAP_HOST_ERROR;
                    total += (uint64_t)done;
                    if (done < req_len) break;
                }

                if (p64) write_le64(mem->data + out_ea, total);
                else     write_le32(mem->data + out_ea, (uint32_t)total);
                results[0] = (uint64_t)MB_WASM_ESUCCESS;
                return MB_WASM_OK;
            }

            case MB_WASI_PATH_OPEN: {
                uint32_t dirfd    = (uint32_t)(args[0] & 0xFFFFFFFFULL);
                uint32_t dirflags = (uint32_t)(args[1] & 0xFFFFFFFFULL);
                uint64_t path_ptr = wasi_arg_ptr(args[2], p64);
                uint64_t path_len = wasi_arg_ptr(args[3], p64);
                uint32_t oflags   = (uint32_t)(args[4] & 0xFFFFFFFFULL);
                uint64_t rbase    = args[5];
                uint64_t rinh     = args[6];
                uint32_t fdflags  = (uint32_t)(args[7] & 0xFFFFFFFFULL);
                uint64_t out_ptr  = wasi_arg_ptr(args[8], p64);
                size_t ea = 0u, fd_ea = 0u;
                uint32_t opened_fd = 0u;
                const char *path_cptr;
                MbWasmErrno eno;
                MbWasmErr err;

                if (!inst->has_host || !inst->host.path_open) {
                    results[0] = (uint64_t)MB_WASM_ENOSYS;
                    return MB_WASM_OK;
                }
                err = mem_check_range(mem, path_ptr, 0ULL, path_len, &ea);
                if (err != MB_WASM_OK) return err;
                err = mem_check_range(mem, out_ptr, 0ULL, 4ULL, &fd_ea);
                if (err != MB_WASM_OK) return err;

                path_cptr = (path_len > 0ULL) ? (const char *)(mem->data + ea) : "";
                eno = inst->host.path_open(inst->host.ctx, dirfd, dirflags,
                                           path_cptr, (size_t)path_len,
                                           oflags, rbase, rinh, fdflags, &opened_fd);
                if (eno == MB_WASM_ESUCCESS) {
                    write_le32(mem->data + fd_ea, opened_fd);
                }
                results[0] = (uint64_t)eno;
                return MB_WASM_OK;
            }

            default:
                return MB_WASM_ERR_UNRESOLVED_IMPORT;
        }
    }
}

/* =========================================================================
 * Interpreter Execution Helpers
 * ========================================================================= */

static const MbWasmCtrlEntry *find_ctrl_entry(const MbWasmFuncDef *fn, uint32_t op_pc) {
    uint32_t lo = 0u, hi = fn->num_ctrls;
    while (lo < hi) {
        uint32_t mid = lo + (hi - lo) / 2u;
        if (fn->ctrls[mid].op_pc == op_pc) return &fn->ctrls[mid];
        if (fn->ctrls[mid].op_pc < op_pc) lo = mid + 1u;
        else hi = mid;
    }
    return NULL;
}

static bool func_type_eq(const MbWasmFuncType *a, const MbWasmFuncType *b) {
    uint32_t i;
    if (a->num_params != b->num_params || a->num_results != b->num_results) return false;
    for (i = 0u; i < a->num_params; i++) {
        if (a->params[i] != b->params[i]) return false;
    }
    for (i = 0u; i < a->num_results; i++) {
        if (a->results[i] != b->results[i]) return false;
    }
    return true;
}

/* Fast inline LEB readers for pre-validated bytecode */
static uint32_t code_u32(const uint8_t *code, uint32_t *pc) {
    uint32_t res = 0u, shift = 0u;
    for (;;) {
        uint8_t b = code[(*pc)++];
        res |= ((uint32_t)(b & 0x7Fu)) << shift;
        if ((b & 0x80u) == 0u) return res;
        shift += 7u;
    }
}

static uint64_t code_u64(const uint8_t *code, uint32_t *pc) {
    uint64_t res = 0ULL;
    uint32_t shift = 0u;
    for (;;) {
        uint8_t b = code[(*pc)++];
        res |= ((uint64_t)(b & 0x7Fu)) << shift;
        if ((b & 0x80u) == 0u) return res;
        shift += 7u;
    }
}

static uint32_t code_i32_bits(const uint8_t *code, uint32_t *pc) {
    uint32_t res = 0u, shift = 0u;
    for (;;) {
        uint8_t b = code[(*pc)++];
        res |= ((uint32_t)(b & 0x7Fu)) << shift;
        shift += 7u;
        if ((b & 0x80u) == 0u) {
            if ((b & 0x40u) != 0u && shift < 32u) res |= (~0u) << shift;
            return res;
        }
    }
}

static uint64_t code_i64_bits(const uint8_t *code, uint32_t *pc) {
    uint64_t res = 0ULL;
    uint32_t shift = 0u;
    for (;;) {
        uint8_t b = code[(*pc)++];
        res |= ((uint64_t)(b & 0x7Fu)) << shift;
        shift += 7u;
        if ((b & 0x80u) == 0u) {
            if ((b & 0x40u) != 0u && shift < 64u) res |= (~0ULL) << shift;
            return res;
        }
    }
}

static void code_memarg(const uint8_t *code, uint32_t *pc, const MbWasmInstance *inst,
                        uint32_t *out_mem_idx, uint64_t *out_offset) {
    uint32_t align_raw = code_u32(code, pc);
    uint32_t midx = 0u;
    if ((align_raw & 0x40u) != 0u) {
        midx = code_u32(code, pc);
    }
    *out_mem_idx = midx;
    if (inst->memories[midx].is_64) {
        *out_offset = code_u64(code, pc);
    } else {
        *out_offset = (uint64_t)code_u32(code, pc);
    }
}

/* =========================================================================
 * Core Iterative Stack-Machine Interpreter (`exec_func_idx`)
 * ========================================================================= */

#define PUSH(val) do { \
    if (inst->val_sp >= inst->cfg.max_value_stack) { err = MB_WASM_TRAP_VAL_STACK; goto unwind; } \
    inst->vstack[inst->val_sp++] = (val); \
} while (0)

#define POP(dst) do { \
    if (inst->val_sp <= operand_floor) { err = MB_WASM_TRAP_VAL_STACK; goto unwind; } \
    (dst) = inst->vstack[--inst->val_sp]; \
} while (0)

static bool stack_has_values(const MbWasmInstance *inst, uint32_t base, uint32_t count) {
    return base <= inst->val_sp && count <= inst->val_sp - base;
}

static MbWasmErr push_wasm_frame(MbWasmInstance *inst, uint32_t func_idx, uint32_t base) {
    const MbWasmFuncDef *fn = &inst->mod->funcs[func_idx];
    const MbWasmFuncType *ft = &inst->mod->types[fn->type_idx];
    uint32_t nparams = ft->num_params;
    uint32_t nlocals = nparams + fn->num_locals_extra;
    MbWasmCallFrame *f;
    MbWasmLabel *lbl;

    if (inst->call_sp >= inst->cfg.max_call_depth) return MB_WASM_TRAP_CALL_STACK;
    if (inst->ctrl_sp >= inst->cfg.max_control_depth) return MB_WASM_TRAP_CALL_STACK;
    if (!stack_has_values(inst, base, nparams)) return MB_WASM_TRAP_VAL_STACK;
    if (nlocals > inst->cfg.max_locals_stack - inst->locals_sp) return MB_WASM_TRAP_CALL_STACK;

    if (nparams > 0u) {
        memcpy(inst->locals + inst->locals_sp,
               inst->vstack + (inst->val_sp - nparams),
               sizeof(uint64_t) * nparams);
        inst->val_sp -= nparams;
    }
    for (uint32_t i = 0u; i < fn->num_locals_extra; ++i) {
        inst->locals[inst->locals_sp + nparams + i] =
            is_valid_reftype((uint8_t)fn->local_types[i]) ? (uint64_t)MB_WASM_REF_NULL : 0u;
    }

    f = &inst->frames[inst->call_sp++];
    f->func_idx = func_idx;
    f->pc = 0u;
    f->locals_base = inst->locals_sp;
    f->locals_count = nlocals;
    f->ctrl_base = inst->ctrl_sp;
    f->val_base = inst->val_sp;
    f->result_arity = ft->num_results;
    inst->locals_sp += nlocals;

    lbl = &inst->ctrl[inst->ctrl_sp++];
    lbl->kind = 0u;
    lbl->arity = ft->num_results;
    lbl->end_arity = ft->num_results;
    lbl->stack_height = inst->val_sp;
    lbl->start_pc = 0u;
    lbl->end_pc = fn->code_len - 1u;
    return MB_WASM_OK;
}

static MbWasmErr do_branch(MbWasmInstance *inst, uint32_t depth, uint32_t entry_call_sp,
                           bool *out_done) {
    MbWasmCallFrame *frame = &inst->frames[inst->call_sp - 1u];
    uint32_t rel_depth = inst->ctrl_sp - frame->ctrl_base;
    uint32_t target_idx;
    MbWasmLabel target;

    if (depth >= rel_depth) return MB_WASM_ERR_MALFORMED_CTRL;
    target_idx = inst->ctrl_sp - 1u - depth;
    target = inst->ctrl[target_idx];

    /* Branch values come from the active label, even for an outer target. */
    if (!stack_has_values(inst, inst->ctrl[inst->ctrl_sp - 1u].stack_height, target.arity)
        || !stack_has_values(inst, target.stack_height, target.arity)) {
        return MB_WASM_TRAP_VAL_STACK;
    }
    if (target.arity > 0u && inst->val_sp != target.stack_height + target.arity) {
        memmove(inst->vstack + target.stack_height,
                inst->vstack + (inst->val_sp - target.arity),
                sizeof(uint64_t) * target.arity);
    }
    inst->val_sp = target.stack_height + target.arity;

    if (target.kind == 2u) { /* loop: jump to start, keep loop label */
        inst->ctrl_sp = target_idx + 1u;
        frame->pc = target.start_pc;
    } else if (target.kind == 0u) { /* func: return from call frame */
        inst->locals_sp = frame->locals_base;
        inst->ctrl_sp = frame->ctrl_base;
        inst->call_sp--;
        if (inst->call_sp == entry_call_sp) {
            *out_done = true;
        }
    } else { /* block / if: pop label and jump past end */
        inst->ctrl_sp = target_idx;
        frame->pc = target.end_pc + 1u;
    }
    return MB_WASM_OK;
}

static MbWasmErr exec_func_idx(MbWasmInstance *inst, uint32_t func_idx,
                               const uint64_t *args, uint32_t nargs,
                               uint64_t *results, uint32_t nresults) {
    uint32_t entry_call_sp   = inst->call_sp;
    uint32_t entry_ctrl_sp   = inst->ctrl_sp;
    uint32_t entry_val_sp    = inst->val_sp;
    uint32_t entry_locals_sp = inst->locals_sp;
    const MbWasmFuncDef *entry_fn = &inst->mod->funcs[func_idx];
    MbWasmErr err = MB_WASM_OK;
    uint32_t k;

    /* Direct host-import call */
    if (entry_fn->is_imported) {
        return invoke_host_import(inst, func_idx, args, nargs, results, nresults);
    }

    if (nargs > inst->cfg.max_value_stack - inst->val_sp) {
        return MB_WASM_TRAP_VAL_STACK;
    }
    for (k = 0u; k < nargs; k++) {
        inst->vstack[inst->val_sp++] = args[k];
    }

    err = push_wasm_frame(inst, func_idx, entry_val_sp);
    if (err != MB_WASM_OK) goto unwind;

    for (;;) {
        MbWasmCallFrame *frame = &inst->frames[inst->call_sp - 1u];
        /* Each label excludes its parameters from the saved stack height. */
        const uint32_t operand_floor = inst->ctrl_sp > 0u
            ? inst->ctrl[inst->ctrl_sp - 1u].stack_height : frame->val_base;
        const MbWasmFuncDef *fn = &inst->mod->funcs[frame->func_idx];
        const uint8_t *code = fn->code;
        uint32_t op_pc = frame->pc;
        uint8_t op;

        if (inst->cfg.fuel_limit > 0ULL) {
            if (inst->fuel_used >= inst->cfg.fuel_limit) {
                err = MB_WASM_TRAP_OUT_OF_FUEL;
                goto unwind;
            }
        }
        inst->fuel_used++;

        op = code[frame->pc++];

        switch (op) {
            /* ---- Control ---- */
            case 0x00u: /* unreachable */
                err = MB_WASM_TRAP_UNREACHABLE;
                goto unwind;

            case 0x01u: /* nop */
                break;

            case 0x02u: /* block */
            case 0x03u: /* loop */ {
                const MbWasmCtrlEntry *ce = find_ctrl_entry(fn, op_pc);
                MbWasmLabel *lbl;
                if (!ce) { err = MB_WASM_ERR_MALFORMED_CTRL; goto unwind; }
                if (inst->ctrl_sp >= inst->cfg.max_control_depth) {
                    err = MB_WASM_TRAP_CALL_STACK;
                    goto unwind;
                }
                if (!stack_has_values(inst, operand_floor, ce->param_arity)) {
                    err = MB_WASM_TRAP_VAL_STACK;
                    goto unwind;
                }
                lbl = &inst->ctrl[inst->ctrl_sp++];
                lbl->kind = ce->kind;
                lbl->arity = (ce->kind == 2u) ? ce->param_arity : ce->result_arity;
                lbl->end_arity = ce->result_arity;
                lbl->stack_height = inst->val_sp - ce->param_arity;
                lbl->start_pc = ce->next_pc;
                lbl->end_pc = ce->end_pc;
                frame->pc = ce->next_pc;
                break;
            }

            case 0x04u: /* if */ {
                const MbWasmCtrlEntry *ce = find_ctrl_entry(fn, op_pc);
                uint64_t cond = 0ULL;
                if (!ce) { err = MB_WASM_ERR_MALFORMED_CTRL; goto unwind; }
                POP(cond);
                if (!stack_has_values(inst, operand_floor, ce->param_arity)) {
                    err = MB_WASM_TRAP_VAL_STACK;
                    goto unwind;
                }
                if ((cond & 0xFFFFFFFFULL) != 0ULL) {
                    MbWasmLabel *lbl;
                    if (inst->ctrl_sp >= inst->cfg.max_control_depth) {
                        err = MB_WASM_TRAP_CALL_STACK;
                        goto unwind;
                    }
                    lbl = &inst->ctrl[inst->ctrl_sp++];
                    lbl->kind = 3u;
                    lbl->arity = ce->result_arity;
                    lbl->end_arity = ce->result_arity;
                    lbl->stack_height = inst->val_sp - ce->param_arity;
                    lbl->start_pc = ce->next_pc;
                    lbl->end_pc = ce->end_pc;
                    frame->pc = ce->next_pc;
                } else if (ce->else_pc != 0u) {
                    MbWasmLabel *lbl;
                    if (inst->ctrl_sp >= inst->cfg.max_control_depth) {
                        err = MB_WASM_TRAP_CALL_STACK;
                        goto unwind;
                    }
                    lbl = &inst->ctrl[inst->ctrl_sp++];
                    lbl->kind = 3u;
                    lbl->arity = ce->result_arity;
                    lbl->end_arity = ce->result_arity;
                    lbl->stack_height = inst->val_sp - ce->param_arity;
                    lbl->start_pc = ce->else_pc + 1u;
                    lbl->end_pc = ce->end_pc;
                    frame->pc = ce->else_pc + 1u;
                } else {
                    frame->pc = ce->end_pc + 1u;
                }
                break;
            }

            case 0x05u: /* else (end of then-branch) */ {
                MbWasmLabel lbl = inst->ctrl[--inst->ctrl_sp];
                if (inst->val_sp < lbl.stack_height
                    || inst->val_sp - lbl.stack_height < lbl.end_arity) {
                    err = MB_WASM_TRAP_VAL_STACK;
                    goto unwind;
                }
                if (lbl.end_arity > 0u && inst->val_sp != lbl.stack_height + lbl.end_arity) {
                    memmove(inst->vstack + lbl.stack_height,
                            inst->vstack + (inst->val_sp - lbl.end_arity),
                            sizeof(uint64_t) * lbl.end_arity);
                }
                inst->val_sp = lbl.stack_height + lbl.end_arity;
                frame->pc = lbl.end_pc + 1u;
                break;
            }

            case 0x0Bu: /* end */ {
                MbWasmLabel lbl = inst->ctrl[--inst->ctrl_sp];
                if (inst->val_sp < lbl.stack_height
                    || inst->val_sp - lbl.stack_height < lbl.end_arity) {
                    err = MB_WASM_TRAP_VAL_STACK;
                    goto unwind;
                }
                if (lbl.end_arity > 0u && inst->val_sp != lbl.stack_height + lbl.end_arity) {
                    memmove(inst->vstack + lbl.stack_height,
                            inst->vstack + (inst->val_sp - lbl.end_arity),
                            sizeof(uint64_t) * lbl.end_arity);
                }
                inst->val_sp = lbl.stack_height + lbl.end_arity;
                if (lbl.kind == 0u) {
                    inst->locals_sp = frame->locals_base;
                    inst->ctrl_sp = frame->ctrl_base;
                    inst->call_sp--;
                    if (inst->call_sp == entry_call_sp) goto done;
                }
                break;
            }

            case 0x0Cu: /* br */ {
                uint32_t depth = code_u32(code, &frame->pc);
                bool finished = false;
                err = do_branch(inst, depth, entry_call_sp, &finished);
                if (err != MB_WASM_OK) goto unwind;
                if (finished) goto done;
                break;
            }

            case 0x0Du: /* br_if */ {
                uint32_t depth = code_u32(code, &frame->pc);
                uint64_t cond = 0ULL;
                POP(cond);
                if ((cond & 0xFFFFFFFFULL) != 0ULL) {
                    bool finished = false;
                    err = do_branch(inst, depth, entry_call_sp, &finished);
                    if (err != MB_WASM_OK) goto unwind;
                    if (finished) goto done;
                }
                break;
            }

            case 0x0Eu: /* br_table */ {
                uint32_t cnt = code_u32(code, &frame->pc);
                uint64_t idx64 = 0ULL;
                uint32_t idx, chosen = 0u, j;
                bool finished = false;
                POP(idx64);
                idx = (uint32_t)(idx64 & 0xFFFFFFFFULL);
                if (idx > cnt) idx = cnt;
                for (j = 0u; j <= cnt; j++) {
                    uint32_t d = code_u32(code, &frame->pc);
                    if (j == idx) chosen = d;
                }
                err = do_branch(inst, chosen, entry_call_sp, &finished);
                if (err != MB_WASM_OK) goto unwind;
                if (finished) goto done;
                break;
            }

            case 0x0Fu: /* return */ {
                uint32_t fdepth = (inst->ctrl_sp - frame->ctrl_base) - 1u;
                bool finished = false;
                err = do_branch(inst, fdepth, entry_call_sp, &finished);
                if (err != MB_WASM_OK) goto unwind;
                if (finished) goto done;
                break;
            }

            case 0x10u: /* call */ {
                uint32_t callee_idx = code_u32(code, &frame->pc);
                const MbWasmFuncDef *callee = &inst->mod->funcs[callee_idx];
                if (callee->is_imported) {
                    const MbWasmFuncType *cft = &inst->mod->types[callee->type_idx];
                    uint32_t np = cft->num_params;
                    uint32_t nr = cft->num_results;
                    uint64_t iargs[32];
                    uint64_t iress[32];
                    uint64_t *ap = iargs;
                    uint64_t *rp = iress;
                    if (!stack_has_values(inst, operand_floor, np)) {
                        err = MB_WASM_TRAP_VAL_STACK;
                        goto unwind;
                    }
                    if (np > 32u) {
                        ap = (uint64_t *)malloc(sizeof(uint64_t) * np);
                        if (!ap) { err = MB_WASM_ERR_OOM; goto unwind; }
                    }
                    if (nr > 32u) {
                        rp = (uint64_t *)malloc(sizeof(uint64_t) * nr);
                        if (!rp) { if (ap != iargs) free(ap); err = MB_WASM_ERR_OOM; goto unwind; }
                    }
                    if (np > 0u) {
                        memcpy(ap, inst->vstack + (inst->val_sp - np), sizeof(uint64_t) * np);
                        inst->val_sp -= np;
                    }
                    err = invoke_host_import(inst, callee_idx, ap, np, rp, nr);
                    if (ap != iargs) free(ap);
                    if (err != MB_WASM_OK) {
                        if (rp != iress) free(rp);
                        goto unwind;
                    }
                    if (nr > inst->cfg.max_value_stack - inst->val_sp) {
                        if (rp != iress) free(rp);
                        err = MB_WASM_TRAP_VAL_STACK;
                        goto unwind;
                    }
                    if (nr > 0u) {
                        memcpy(inst->vstack + inst->val_sp, rp, sizeof(uint64_t) * nr);
                        inst->val_sp += nr;
                    }
                    if (rp != iress) free(rp);
                } else {
                    err = push_wasm_frame(inst, callee_idx, operand_floor);
                    if (err != MB_WASM_OK) goto unwind;
                }
                break;
            }

            case 0x11u: /* call_indirect */ {
                uint32_t expected_tidx = code_u32(code, &frame->pc);
                uint32_t table_idx = code_u32(code, &frame->pc);
                MbWasmTable *tbl = &inst->tables[table_idx];
                uint64_t eidx64 = 0ULL;
                uint32_t callee_idx;
                const MbWasmFuncDef *callee;
                POP(eidx64);
                if (!tbl->is_64) eidx64 &= 0xFFFFFFFFULL;
                if (eidx64 >= (uint64_t)tbl->len) {
                    err = MB_WASM_TRAP_TABLE_OOB;
                    goto unwind;
                }
                callee_idx = tbl->elems[(uint32_t)eidx64];
                if (callee_idx == MB_WASM_REF_NULL) {
                    err = MB_WASM_TRAP_UNINIT_ELEM;
                    goto unwind;
                }
                if (callee_idx >= inst->mod->num_funcs) {
                    err = MB_WASM_TRAP_INDIRECT_TYPE;
                    goto unwind;
                }
                callee = &inst->mod->funcs[callee_idx];
                if (!func_type_eq(&inst->mod->types[callee->type_idx],
                                  &inst->mod->types[expected_tidx])) {
                    err = MB_WASM_TRAP_INDIRECT_TYPE;
                    goto unwind;
                }
                if (callee->is_imported) {
                    const MbWasmFuncType *cft = &inst->mod->types[callee->type_idx];
                    uint32_t np = cft->num_params;
                    uint32_t nr = cft->num_results;
                    uint64_t iargs[32];
                    uint64_t iress[32];
                    uint64_t *ap = iargs;
                    uint64_t *rp = iress;
                    if (!stack_has_values(inst, operand_floor, np)) {
                        err = MB_WASM_TRAP_VAL_STACK;
                        goto unwind;
                    }
                    if (np > 32u) {
                        ap = (uint64_t *)malloc(sizeof(uint64_t) * np);
                        if (!ap) { err = MB_WASM_ERR_OOM; goto unwind; }
                    }
                    if (nr > 32u) {
                        rp = (uint64_t *)malloc(sizeof(uint64_t) * nr);
                        if (!rp) { if (ap != iargs) free(ap); err = MB_WASM_ERR_OOM; goto unwind; }
                    }
                    if (np > 0u) {
                        memcpy(ap, inst->vstack + (inst->val_sp - np), sizeof(uint64_t) * np);
                        inst->val_sp -= np;
                    }
                    err = invoke_host_import(inst, callee_idx, ap, np, rp, nr);
                    if (ap != iargs) free(ap);
                    if (err != MB_WASM_OK) {
                        if (rp != iress) free(rp);
                        goto unwind;
                    }
                    if (nr > inst->cfg.max_value_stack - inst->val_sp) {
                        if (rp != iress) free(rp);
                        err = MB_WASM_TRAP_VAL_STACK;
                        goto unwind;
                    }
                    if (nr > 0u) {
                        memcpy(inst->vstack + inst->val_sp, rp, sizeof(uint64_t) * nr);
                        inst->val_sp += nr;
                    }
                    if (rp != iress) free(rp);
                } else {
                    err = push_wasm_frame(inst, callee_idx, operand_floor);
                    if (err != MB_WASM_OK) goto unwind;
                }
                break;
            }

            /* ---- Parametric ---- */
            case 0x1Au: { /* drop */
                uint64_t tmp = 0ULL;
                POP(tmp);
                (void)tmp;
                break;
            }
            case 0x1Bu: /* select */
            case 0x1Cu: /* typed select */ {
                uint64_t c = 0ULL, v2 = 0ULL, v1 = 0ULL;
                if (op == 0x1Cu) {
                    uint32_t n = code_u32(code, &frame->pc);
                    frame->pc += n;
                }
                POP(c);
                POP(v2);
                POP(v1);
                PUSH(((c & 0xFFFFFFFFULL) != 0ULL) ? v1 : v2);
                break;
            }

            /* ---- Variables ---- */
            case 0x20u: { /* local.get */
                uint32_t lidx = code_u32(code, &frame->pc);
                PUSH(inst->locals[frame->locals_base + lidx]);
                break;
            }
            case 0x21u: { /* local.set */
                uint32_t lidx = code_u32(code, &frame->pc);
                uint64_t v = 0ULL;
                POP(v);
                inst->locals[frame->locals_base + lidx] = v;
                break;
            }
            case 0x22u: { /* local.tee */
                uint32_t lidx = code_u32(code, &frame->pc);
                if (inst->val_sp <= operand_floor) { err = MB_WASM_TRAP_VAL_STACK; goto unwind; }
                inst->locals[frame->locals_base + lidx] = inst->vstack[inst->val_sp - 1u];
                break;
            }
            case 0x23u: { /* global.get */
                uint32_t gidx = code_u32(code, &frame->pc);
                PUSH(inst->globals[gidx]);
                break;
            }
            case 0x24u: { /* global.set */
                uint32_t gidx = code_u32(code, &frame->pc);
                uint64_t v = 0ULL;
                POP(v);
                inst->globals[gidx] = v;
                break;
            }

            /* ---- Table get/set ---- */
            case 0x25u: { /* table.get */
                uint32_t tidx = code_u32(code, &frame->pc);
                MbWasmTable *tbl = &inst->tables[tidx];
                uint64_t idx = 0ULL;
                POP(idx);
                if (!tbl->is_64) idx &= 0xFFFFFFFFULL;
                if (idx >= (uint64_t)tbl->len) { err = MB_WASM_TRAP_TABLE_OOB; goto unwind; }
                PUSH((uint64_t)tbl->elems[(uint32_t)idx]);
                break;
            }
            case 0x26u: { /* table.set */
                uint32_t tidx = code_u32(code, &frame->pc);
                MbWasmTable *tbl = &inst->tables[tidx];
                uint64_t val = 0ULL, idx = 0ULL;
                POP(val);
                POP(idx);
                if (!tbl->is_64) idx &= 0xFFFFFFFFULL;
                if (idx >= (uint64_t)tbl->len) { err = MB_WASM_TRAP_TABLE_OOB; goto unwind; }
                tbl->elems[(uint32_t)idx] = (uint32_t)(val & 0xFFFFFFFFULL);
                break;
            }

            /* ---- Memory Loads (0x28 .. 0x35) ---- */
            case 0x28u: case 0x29u: case 0x2Au: case 0x2Bu:
            case 0x2Cu: case 0x2Du: case 0x2Eu: case 0x2Fu:
            case 0x30u: case 0x31u: case 0x32u: case 0x33u:
            case 0x34u: case 0x35u: {
                uint32_t midx = 0u;
                uint64_t offset = 0ULL, addr = 0ULL;
                MbWasmMemory *mem;
                size_t ea = 0u;
                uint64_t width = 4ULL;

                code_memarg(code, &frame->pc, inst, &midx, &offset);
                mem = &inst->memories[midx];
                POP(addr);
                if (!mem->is_64) addr &= 0xFFFFFFFFULL;

                if (op == 0x29u || op == 0x2Bu) width = 8ULL;
                else if (op == 0x2Cu || op == 0x2Du || op == 0x30u || op == 0x31u) width = 1ULL;
                else if (op == 0x2Eu || op == 0x2Fu || op == 0x32u || op == 0x33u) width = 2ULL;
                else width = 4ULL;

                err = mem_check_range(mem, addr, offset, width, &ea);
                if (err != MB_WASM_OK) goto unwind;

                switch (op) {
                    case 0x28u: /* i32.load */
                    case 0x2Au: /* f32.load */
                        PUSH((uint64_t)read_le32(mem->data + ea));
                        break;
                    case 0x29u: /* i64.load */
                    case 0x2Bu: /* f64.load */
                        PUSH(read_le64(mem->data + ea));
                        break;
                    case 0x2Cu: { /* i32.load8_s */
                        uint32_t b = (uint32_t)mem->data[ea];
                        PUSH((uint64_t)((b & 0x80u) ? (b | 0xFFFFFF00u) : b));
                        break;
                    }
                    case 0x2Du: /* i32.load8_u */
                        PUSH((uint64_t)mem->data[ea]);
                        break;
                    case 0x2Eu: { /* i32.load16_s */
                        uint32_t h = (uint32_t)read_le16(mem->data + ea);
                        PUSH((uint64_t)((h & 0x8000u) ? (h | 0xFFFF0000u) : h));
                        break;
                    }
                    case 0x2Fu: /* i32.load16_u */
                        PUSH((uint64_t)read_le16(mem->data + ea));
                        break;
                    case 0x30u: { /* i64.load8_s */
                        uint64_t b = (uint64_t)mem->data[ea];
                        PUSH((b & 0x80ULL) ? (b | 0xFFFFFFFFFFFFFF00ULL) : b);
                        break;
                    }
                    case 0x31u: /* i64.load8_u */
                        PUSH((uint64_t)mem->data[ea]);
                        break;
                    case 0x32u: { /* i64.load16_s */
                        uint64_t h = (uint64_t)read_le16(mem->data + ea);
                        PUSH((h & 0x8000ULL) ? (h | 0xFFFFFFFFFFFF0000ULL) : h);
                        break;
                    }
                    case 0x33u: /* i64.load16_u */
                        PUSH((uint64_t)read_le16(mem->data + ea));
                        break;
                    case 0x34u: { /* i64.load32_s */
                        uint64_t w = (uint64_t)read_le32(mem->data + ea);
                        PUSH((w & 0x80000000ULL) ? (w | 0xFFFFFFFF00000000ULL) : w);
                        break;
                    }
                    case 0x35u: /* i64.load32_u */
                        PUSH((uint64_t)read_le32(mem->data + ea));
                        break;
                    default:
                        break;
                }
                break;
            }

            /* ---- Memory Stores (0x36 .. 0x3E) ---- */
            case 0x36u: case 0x37u: case 0x38u: case 0x39u:
            case 0x3Au: case 0x3Bu: case 0x3Cu: case 0x3Du: case 0x3Eu: {
                uint32_t midx = 0u;
                uint64_t offset = 0ULL, val = 0ULL, addr = 0ULL;
                MbWasmMemory *mem;
                size_t ea = 0u;
                uint64_t width = 4ULL;

                code_memarg(code, &frame->pc, inst, &midx, &offset);
                mem = &inst->memories[midx];
                POP(val);
                POP(addr);
                if (!mem->is_64) addr &= 0xFFFFFFFFULL;

                if (op == 0x37u || op == 0x39u) width = 8ULL;
                else if (op == 0x3Au || op == 0x3Cu) width = 1ULL;
                else if (op == 0x3Bu || op == 0x3Du) width = 2ULL;
                else width = 4ULL;

                err = mem_check_range(mem, addr, offset, width, &ea);
                if (err != MB_WASM_OK) goto unwind;

                if (width == 1ULL)      mem->data[ea] = (uint8_t)(val & 0xFFULL);
                else if (width == 2ULL) write_le16(mem->data + ea, (uint16_t)(val & 0xFFFFULL));
                else if (width == 4ULL) write_le32(mem->data + ea, (uint32_t)(val & 0xFFFFFFFFULL));
                else                    write_le64(mem->data + ea, val);
                break;
            }

            case 0x3Fu: { /* memory.size */
                uint32_t midx = code_u32(code, &frame->pc);
                PUSH(inst->memories[midx].pages);
                break;
            }
            case 0x40u: { /* memory.grow */
                uint32_t midx = code_u32(code, &frame->pc);
                uint64_t delta = 0ULL;
                POP(delta);
                if (!inst->memories[midx].is_64) delta &= 0xFFFFFFFFULL;
                PUSH(mem_grow(inst, midx, delta));
                break;
            }

            /* ---- Constants ---- */
            case 0x41u: /* i32.const */
                PUSH((uint64_t)code_i32_bits(code, &frame->pc));
                break;
            case 0x42u: /* i64.const */
                PUSH(code_i64_bits(code, &frame->pc));
                break;
            case 0x43u: { /* f32.const */
                uint32_t bits = read_le32(code + frame->pc);
                frame->pc += 4u;
                PUSH((uint64_t)bits);
                break;
            }
            case 0x44u: { /* f64.const */
                uint64_t bits = read_le64(code + frame->pc);
                frame->pc += 8u;
                PUSH(bits);
                break;
            }

            /* ---- i32 Comparisons ---- */
            case 0x45u: { uint64_t a = 0ULL; POP(a); PUSH(((uint32_t)a == 0u) ? 1ULL : 0ULL); break; }
            case 0x46u: { uint64_t b = 0ULL, a = 0ULL; POP(b); POP(a); PUSH(((uint32_t)a == (uint32_t)b) ? 1ULL : 0ULL); break; }
            case 0x47u: { uint64_t b = 0ULL, a = 0ULL; POP(b); POP(a); PUSH(((uint32_t)a != (uint32_t)b) ? 1ULL : 0ULL); break; }
            case 0x48u: { uint64_t b = 0ULL, a = 0ULL; POP(b); POP(a); PUSH((u32_to_i32((uint32_t)a) <  u32_to_i32((uint32_t)b)) ? 1ULL : 0ULL); break; }
            case 0x49u: { uint64_t b = 0ULL, a = 0ULL; POP(b); POP(a); PUSH(((uint32_t)a <  (uint32_t)b) ? 1ULL : 0ULL); break; }
            case 0x4Au: { uint64_t b = 0ULL, a = 0ULL; POP(b); POP(a); PUSH((u32_to_i32((uint32_t)a) >  u32_to_i32((uint32_t)b)) ? 1ULL : 0ULL); break; }
            case 0x4Bu: { uint64_t b = 0ULL, a = 0ULL; POP(b); POP(a); PUSH(((uint32_t)a >  (uint32_t)b) ? 1ULL : 0ULL); break; }
            case 0x4Cu: { uint64_t b = 0ULL, a = 0ULL; POP(b); POP(a); PUSH((u32_to_i32((uint32_t)a) <= u32_to_i32((uint32_t)b)) ? 1ULL : 0ULL); break; }
            case 0x4Du: { uint64_t b = 0ULL, a = 0ULL; POP(b); POP(a); PUSH(((uint32_t)a <= (uint32_t)b) ? 1ULL : 0ULL); break; }
            case 0x4Eu: { uint64_t b = 0ULL, a = 0ULL; POP(b); POP(a); PUSH((u32_to_i32((uint32_t)a) >= u32_to_i32((uint32_t)b)) ? 1ULL : 0ULL); break; }
            case 0x4Fu: { uint64_t b = 0ULL, a = 0ULL; POP(b); POP(a); PUSH(((uint32_t)a >= (uint32_t)b) ? 1ULL : 0ULL); break; }

            /* ---- i64 Comparisons ---- */
            case 0x50u: { uint64_t a = 0ULL; POP(a); PUSH((a == 0ULL) ? 1ULL : 0ULL); break; }
            case 0x51u: { uint64_t b = 0ULL, a = 0ULL; POP(b); POP(a); PUSH((a == b) ? 1ULL : 0ULL); break; }
            case 0x52u: { uint64_t b = 0ULL, a = 0ULL; POP(b); POP(a); PUSH((a != b) ? 1ULL : 0ULL); break; }
            case 0x53u: { uint64_t b = 0ULL, a = 0ULL; POP(b); POP(a); PUSH((u64_to_i64(a) <  u64_to_i64(b)) ? 1ULL : 0ULL); break; }
            case 0x54u: { uint64_t b = 0ULL, a = 0ULL; POP(b); POP(a); PUSH((a <  b) ? 1ULL : 0ULL); break; }
            case 0x55u: { uint64_t b = 0ULL, a = 0ULL; POP(b); POP(a); PUSH((u64_to_i64(a) >  u64_to_i64(b)) ? 1ULL : 0ULL); break; }
            case 0x56u: { uint64_t b = 0ULL, a = 0ULL; POP(b); POP(a); PUSH((a >  b) ? 1ULL : 0ULL); break; }
            case 0x57u: { uint64_t b = 0ULL, a = 0ULL; POP(b); POP(a); PUSH((u64_to_i64(a) <= u64_to_i64(b)) ? 1ULL : 0ULL); break; }
            case 0x58u: { uint64_t b = 0ULL, a = 0ULL; POP(b); POP(a); PUSH((a <= b) ? 1ULL : 0ULL); break; }
            case 0x59u: { uint64_t b = 0ULL, a = 0ULL; POP(b); POP(a); PUSH((u64_to_i64(a) >= u64_to_i64(b)) ? 1ULL : 0ULL); break; }
            case 0x5Au: { uint64_t b = 0ULL, a = 0ULL; POP(b); POP(a); PUSH((a >= b) ? 1ULL : 0ULL); break; }

            /* ---- f32 Comparisons ---- */
            case 0x5Bu: case 0x5Cu: case 0x5Du: case 0x5Eu: case 0x5Fu: case 0x60u: {
                uint64_t b64 = 0ULL, a64 = 0ULL;
                uint32_t ab, bb;
                bool res = false;
                POP(b64); POP(a64);
                ab = (uint32_t)a64; bb = (uint32_t)b64;
                if (f32_is_nan(ab) || f32_is_nan(bb)) {
                    res = (op == 0x5Cu);
                } else {
                    float fa = f32_from_bits(ab), fb = f32_from_bits(bb);
                    if (op == 0x5Bu)      res = (fa == fb);
                    else if (op == 0x5Cu) res = (fa != fb);
                    else if (op == 0x5Du) res = (fa <  fb);
                    else if (op == 0x5Eu) res = (fa >  fb);
                    else if (op == 0x5Fu) res = (fa <= fb);
                    else                  res = (fa >= fb);
                }
                PUSH(res ? 1ULL : 0ULL);
                break;
            }

            /* ---- f64 Comparisons ---- */
            case 0x61u: case 0x62u: case 0x63u: case 0x64u: case 0x65u: case 0x66u: {
                uint64_t b64 = 0ULL, a64 = 0ULL;
                bool res = false;
                POP(b64); POP(a64);
                if (f64_is_nan(a64) || f64_is_nan(b64)) {
                    res = (op == 0x62u);
                } else {
                    double da = f64_from_bits(a64), db = f64_from_bits(b64);
                    if (op == 0x61u)      res = (da == db);
                    else if (op == 0x62u) res = (da != db);
                    else if (op == 0x63u) res = (da <  db);
                    else if (op == 0x64u) res = (da >  db);
                    else if (op == 0x65u) res = (da <= db);
                    else                  res = (da >= db);
                }
                PUSH(res ? 1ULL : 0ULL);
                break;
            }

            /* ---- i32 Numeric ---- */
            case 0x67u: { uint64_t a = 0ULL; POP(a); PUSH((uint64_t)u32_clz((uint32_t)a)); break; }
            case 0x68u: { uint64_t a = 0ULL; POP(a); PUSH((uint64_t)u32_ctz((uint32_t)a)); break; }
            case 0x69u: { uint64_t a = 0ULL; POP(a); PUSH((uint64_t)u32_popcnt((uint32_t)a)); break; }
            case 0x6Au: { uint64_t b = 0ULL, a = 0ULL; POP(b); POP(a); PUSH((uint64_t)((uint32_t)a + (uint32_t)b)); break; }
            case 0x6Bu: { uint64_t b = 0ULL, a = 0ULL; POP(b); POP(a); PUSH((uint64_t)((uint32_t)a - (uint32_t)b)); break; }
            case 0x6Cu: { uint64_t b = 0ULL, a = 0ULL; POP(b); POP(a); PUSH((uint64_t)((uint32_t)a * (uint32_t)b)); break; }
            case 0x6Du: { /* i32.div_s */
                uint64_t b64 = 0ULL, a64 = 0ULL;
                uint32_t a, b;
                POP(b64); POP(a64);
                a = (uint32_t)a64; b = (uint32_t)b64;
                if (b == 0u) { err = MB_WASM_TRAP_DIV_BY_ZERO; goto unwind; }
                if (a == 0x80000000u && b == 0xFFFFFFFFu) { err = MB_WASM_TRAP_INT_OVERFLOW; goto unwind; }
                PUSH((uint64_t)(uint32_t)(u32_to_i32(a) / u32_to_i32(b)));
                break;
            }
            case 0x6Eu: { /* i32.div_u */
                uint64_t b64 = 0ULL, a64 = 0ULL;
                uint32_t a, b;
                POP(b64); POP(a64);
                a = (uint32_t)a64; b = (uint32_t)b64;
                if (b == 0u) { err = MB_WASM_TRAP_DIV_BY_ZERO; goto unwind; }
                PUSH((uint64_t)(a / b));
                break;
            }
            case 0x6Fu: { /* i32.rem_s */
                uint64_t b64 = 0ULL, a64 = 0ULL;
                uint32_t a, b;
                POP(b64); POP(a64);
                a = (uint32_t)a64; b = (uint32_t)b64;
                if (b == 0u) { err = MB_WASM_TRAP_DIV_BY_ZERO; goto unwind; }
                if (a == 0x80000000u && b == 0xFFFFFFFFu) { PUSH(0ULL); break; }
                PUSH((uint64_t)(uint32_t)(u32_to_i32(a) % u32_to_i32(b)));
                break;
            }
            case 0x70u: { /* i32.rem_u */
                uint64_t b64 = 0ULL, a64 = 0ULL;
                uint32_t a, b;
                POP(b64); POP(a64);
                a = (uint32_t)a64; b = (uint32_t)b64;
                if (b == 0u) { err = MB_WASM_TRAP_DIV_BY_ZERO; goto unwind; }
                PUSH((uint64_t)(a % b));
                break;
            }
            case 0x71u: { uint64_t b = 0ULL, a = 0ULL; POP(b); POP(a); PUSH((uint64_t)((uint32_t)a & (uint32_t)b)); break; }
            case 0x72u: { uint64_t b = 0ULL, a = 0ULL; POP(b); POP(a); PUSH((uint64_t)((uint32_t)a | (uint32_t)b)); break; }
            case 0x73u: { uint64_t b = 0ULL, a = 0ULL; POP(b); POP(a); PUSH((uint64_t)((uint32_t)a ^ (uint32_t)b)); break; }
            case 0x74u: { uint64_t b = 0ULL, a = 0ULL; POP(b); POP(a); PUSH((uint64_t)((uint32_t)a << ((uint32_t)b & 31u))); break; }
            case 0x75u: { uint64_t b = 0ULL, a = 0ULL; POP(b); POP(a); PUSH((uint64_t)u32_shr_s((uint32_t)a, (uint32_t)b)); break; }
            case 0x76u: { uint64_t b = 0ULL, a = 0ULL; POP(b); POP(a); PUSH((uint64_t)((uint32_t)a >> ((uint32_t)b & 31u))); break; }
            case 0x77u: { uint64_t b = 0ULL, a = 0ULL; POP(b); POP(a); PUSH((uint64_t)u32_rotl((uint32_t)a, (uint32_t)b)); break; }
            case 0x78u: { uint64_t b = 0ULL, a = 0ULL; POP(b); POP(a); PUSH((uint64_t)u32_rotr((uint32_t)a, (uint32_t)b)); break; }

            /* ---- i64 Numeric ---- */
            case 0x79u: { uint64_t a = 0ULL; POP(a); PUSH(u64_clz(a)); break; }
            case 0x7Au: { uint64_t a = 0ULL; POP(a); PUSH(u64_ctz(a)); break; }
            case 0x7Bu: { uint64_t a = 0ULL; POP(a); PUSH(u64_popcnt(a)); break; }
            case 0x7Cu: { uint64_t b = 0ULL, a = 0ULL; POP(b); POP(a); PUSH(a + b); break; }
            case 0x7Du: { uint64_t b = 0ULL, a = 0ULL; POP(b); POP(a); PUSH(a - b); break; }
            case 0x7Eu: { uint64_t b = 0ULL, a = 0ULL; POP(b); POP(a); PUSH(a * b); break; }
            case 0x7Fu: { /* i64.div_s */
                uint64_t b = 0ULL, a = 0ULL;
                POP(b); POP(a);
                if (b == 0ULL) { err = MB_WASM_TRAP_DIV_BY_ZERO; goto unwind; }
                if (a == 0x8000000000000000ULL && b == 0xFFFFFFFFFFFFFFFFULL) {
                    err = MB_WASM_TRAP_INT_OVERFLOW;
                    goto unwind;
                }
                PUSH((uint64_t)(u64_to_i64(a) / u64_to_i64(b)));
                break;
            }
            case 0x80u: { /* i64.div_u */
                uint64_t b = 0ULL, a = 0ULL;
                POP(b); POP(a);
                if (b == 0ULL) { err = MB_WASM_TRAP_DIV_BY_ZERO; goto unwind; }
                PUSH(a / b);
                break;
            }
            case 0x81u: { /* i64.rem_s */
                uint64_t b = 0ULL, a = 0ULL;
                POP(b); POP(a);
                if (b == 0ULL) { err = MB_WASM_TRAP_DIV_BY_ZERO; goto unwind; }
                if (a == 0x8000000000000000ULL && b == 0xFFFFFFFFFFFFFFFFULL) {
                    PUSH(0ULL);
                    break;
                }
                PUSH((uint64_t)(u64_to_i64(a) % u64_to_i64(b)));
                break;
            }
            case 0x82u: { /* i64.rem_u */
                uint64_t b = 0ULL, a = 0ULL;
                POP(b); POP(a);
                if (b == 0ULL) { err = MB_WASM_TRAP_DIV_BY_ZERO; goto unwind; }
                PUSH(a % b);
                break;
            }
            case 0x83u: { uint64_t b = 0ULL, a = 0ULL; POP(b); POP(a); PUSH(a & b); break; }
            case 0x84u: { uint64_t b = 0ULL, a = 0ULL; POP(b); POP(a); PUSH(a | b); break; }
            case 0x85u: { uint64_t b = 0ULL, a = 0ULL; POP(b); POP(a); PUSH(a ^ b); break; }
            case 0x86u: { uint64_t b = 0ULL, a = 0ULL; POP(b); POP(a); PUSH(a << (b & 63ULL)); break; }
            case 0x87u: { uint64_t b = 0ULL, a = 0ULL; POP(b); POP(a); PUSH(u64_shr_s(a, b)); break; }
            case 0x88u: { uint64_t b = 0ULL, a = 0ULL; POP(b); POP(a); PUSH(a >> (b & 63ULL)); break; }
            case 0x89u: { uint64_t b = 0ULL, a = 0ULL; POP(b); POP(a); PUSH(u64_rotl(a, b)); break; }
            case 0x8Au: { uint64_t b = 0ULL, a = 0ULL; POP(b); POP(a); PUSH(u64_rotr(a, b)); break; }

            /* ---- f32 Numeric (with canonical NaN normalization) ---- */
            case 0x8Bu: { uint64_t a = 0ULL; POP(a); PUSH((uint64_t)((uint32_t)a & 0x7FFFFFFFu)); break; }
            case 0x8Cu: { uint64_t a = 0ULL; POP(a); PUSH((uint64_t)((uint32_t)a ^ 0x80000000u)); break; }
            case 0x8Du: { uint64_t a = 0ULL; POP(a); PUSH((uint64_t)f32_round((uint32_t)a, MB_ROUND_CEIL)); break; }
            case 0x8Eu: { uint64_t a = 0ULL; POP(a); PUSH((uint64_t)f32_round((uint32_t)a, MB_ROUND_FLOOR)); break; }
            case 0x8Fu: { uint64_t a = 0ULL; POP(a); PUSH((uint64_t)f32_round((uint32_t)a, MB_ROUND_TRUNC)); break; }
            case 0x90u: { uint64_t a = 0ULL; POP(a); PUSH((uint64_t)f32_round((uint32_t)a, MB_ROUND_NEAREST)); break; }
            case 0x91u: { uint64_t a = 0ULL; POP(a); PUSH((uint64_t)f32_sqrt_bits((uint32_t)a)); break; }
            case 0x92u: { uint64_t b = 0ULL, a = 0ULL; POP(b); POP(a); PUSH((uint64_t)f32_canon(f32_to_bits(f32_from_bits((uint32_t)a) + f32_from_bits((uint32_t)b)))); break; }
            case 0x93u: { uint64_t b = 0ULL, a = 0ULL; POP(b); POP(a); PUSH((uint64_t)f32_canon(f32_to_bits(f32_from_bits((uint32_t)a) - f32_from_bits((uint32_t)b)))); break; }
            case 0x94u: { uint64_t b = 0ULL, a = 0ULL; POP(b); POP(a); PUSH((uint64_t)f32_canon(f32_to_bits(f32_from_bits((uint32_t)a) * f32_from_bits((uint32_t)b)))); break; }
            case 0x95u: { /* f32.div */
                uint64_t b = 0ULL, a = 0ULL;
                uint32_t x, y;
                POP(b); POP(a);
                x = (uint32_t)a;
                y = (uint32_t)b;
                /* C99 without Annex F does not define division by signed zero. */
                if (f32_is_nan(x) || f32_is_nan(y)
                    || ((x & 0x7FFFFFFFu) == 0x7F800000u && (y & 0x7FFFFFFFu) == 0x7F800000u)) {
                    PUSH(MB_F32_CANON_NAN);
                } else if ((y & 0x7FFFFFFFu) == 0u) {
                    PUSH((x & 0x7FFFFFFFu) == 0u ? MB_F32_CANON_NAN
                         : ((x ^ y) & 0x80000000u) | 0x7F800000u);
                } else {
                    PUSH(f32_canon(f32_to_bits(f32_from_bits(x) / f32_from_bits(y))));
                }
                break;
            }
            case 0x96u: { uint64_t b = 0ULL, a = 0ULL; POP(b); POP(a); PUSH((uint64_t)f32_min_bits((uint32_t)a, (uint32_t)b)); break; }
            case 0x97u: { uint64_t b = 0ULL, a = 0ULL; POP(b); POP(a); PUSH((uint64_t)f32_max_bits((uint32_t)a, (uint32_t)b)); break; }
            case 0x98u: { uint64_t b = 0ULL, a = 0ULL; POP(b); POP(a); PUSH((uint64_t)(((uint32_t)a & 0x7FFFFFFFu) | ((uint32_t)b & 0x80000000u))); break; }

            /* ---- f64 Numeric (with canonical NaN normalization) ---- */
            case 0x99u: { uint64_t a = 0ULL; POP(a); PUSH(a & 0x7FFFFFFFFFFFFFFFULL); break; }
            case 0x9Au: { uint64_t a = 0ULL; POP(a); PUSH(a ^ 0x8000000000000000ULL); break; }
            case 0x9Bu: { uint64_t a = 0ULL; POP(a); PUSH(f64_round(a, MB_ROUND_CEIL)); break; }
            case 0x9Cu: { uint64_t a = 0ULL; POP(a); PUSH(f64_round(a, MB_ROUND_FLOOR)); break; }
            case 0x9Du: { uint64_t a = 0ULL; POP(a); PUSH(f64_round(a, MB_ROUND_TRUNC)); break; }
            case 0x9Eu: { uint64_t a = 0ULL; POP(a); PUSH(f64_round(a, MB_ROUND_NEAREST)); break; }
            case 0x9Fu: { uint64_t a = 0ULL; POP(a); PUSH(f64_sqrt_bits(a)); break; }
            case 0xA0u: { uint64_t b = 0ULL, a = 0ULL; POP(b); POP(a); PUSH(f64_canon(f64_to_bits(f64_from_bits(a) + f64_from_bits(b)))); break; }
            case 0xA1u: { uint64_t b = 0ULL, a = 0ULL; POP(b); POP(a); PUSH(f64_canon(f64_to_bits(f64_from_bits(a) - f64_from_bits(b)))); break; }
            case 0xA2u: { uint64_t b = 0ULL, a = 0ULL; POP(b); POP(a); PUSH(f64_canon(f64_to_bits(f64_from_bits(a) * f64_from_bits(b)))); break; }
            case 0xA3u: { /* f64.div */
                uint64_t b = 0ULL, a = 0ULL;
                POP(b); POP(a);
                if (f64_is_nan(a) || f64_is_nan(b)
                    || ((a & 0x7FFFFFFFFFFFFFFFULL) == 0x7FF0000000000000ULL
                        && (b & 0x7FFFFFFFFFFFFFFFULL) == 0x7FF0000000000000ULL)) {
                    PUSH(MB_F64_CANON_NAN);
                } else if ((b & 0x7FFFFFFFFFFFFFFFULL) == 0ULL) {
                    PUSH((a & 0x7FFFFFFFFFFFFFFFULL) == 0ULL ? MB_F64_CANON_NAN
                         : ((a ^ b) & 0x8000000000000000ULL) | 0x7FF0000000000000ULL);
                } else {
                    PUSH(f64_canon(f64_to_bits(f64_from_bits(a) / f64_from_bits(b))));
                }
                break;
            }
            case 0xA4u: { uint64_t b = 0ULL, a = 0ULL; POP(b); POP(a); PUSH(f64_min_bits(a, b)); break; }
            case 0xA5u: { uint64_t b = 0ULL, a = 0ULL; POP(b); POP(a); PUSH(f64_max_bits(a, b)); break; }
            case 0xA6u: { uint64_t b = 0ULL, a = 0ULL; POP(b); POP(a); PUSH((a & 0x7FFFFFFFFFFFFFFFULL) | (b & 0x8000000000000000ULL)); break; }

            /* ---- Conversions ---- */
            case 0xA7u: { uint64_t a = 0ULL; POP(a); PUSH(a & 0xFFFFFFFFULL); break; }
            case 0xA8u: { /* i32.trunc_f32_s */
                uint64_t a = 0ULL;
                float f;
                POP(a);
                if (f32_is_nan((uint32_t)a)) { err = MB_WASM_TRAP_INT_OVERFLOW; goto unwind; }
                f = f32_from_bits((uint32_t)a);
                if (f < -2147483648.0f || f >= 2147483648.0f) { err = MB_WASM_TRAP_INT_OVERFLOW; goto unwind; }
                PUSH((uint64_t)(uint32_t)(int32_t)f);
                break;
            }
            case 0xA9u: { /* i32.trunc_f32_u */
                uint64_t a = 0ULL;
                float f;
                POP(a);
                if (f32_is_nan((uint32_t)a)) { err = MB_WASM_TRAP_INT_OVERFLOW; goto unwind; }
                f = f32_from_bits((uint32_t)a);
                if (f <= -1.0f || f >= 4294967296.0f) { err = MB_WASM_TRAP_INT_OVERFLOW; goto unwind; }
                PUSH((f < 0.0f) ? 0ULL : (uint64_t)(uint32_t)f);
                break;
            }
            case 0xAAu: { /* i32.trunc_f64_s */
                uint64_t a = 0ULL;
                double d;
                POP(a);
                if (f64_is_nan(a)) { err = MB_WASM_TRAP_INT_OVERFLOW; goto unwind; }
                d = f64_from_bits(a);
                if (d <= -2147483649.0 || d >= 2147483648.0) { err = MB_WASM_TRAP_INT_OVERFLOW; goto unwind; }
                PUSH((uint64_t)(uint32_t)(int32_t)d);
                break;
            }
            case 0xABu: { /* i32.trunc_f64_u */
                uint64_t a = 0ULL;
                double d;
                POP(a);
                if (f64_is_nan(a)) { err = MB_WASM_TRAP_INT_OVERFLOW; goto unwind; }
                d = f64_from_bits(a);
                if (d <= -1.0 || d >= 4294967296.0) { err = MB_WASM_TRAP_INT_OVERFLOW; goto unwind; }
                PUSH((d < 0.0) ? 0ULL : (uint64_t)(uint32_t)d);
                break;
            }
            case 0xACu: { /* i64.extend_i32_s */
                uint64_t a = 0ULL, w;
                POP(a);
                w = a & 0xFFFFFFFFULL;
                PUSH((w & 0x80000000ULL) ? (w | 0xFFFFFFFF00000000ULL) : w);
                break;
            }
            case 0xADu: { /* i64.extend_i32_u */
                uint64_t a = 0ULL;
                POP(a);
                PUSH(a & 0xFFFFFFFFULL);
                break;
            }
            case 0xAEu: { /* i64.trunc_f32_s */
                uint64_t a = 0ULL;
                float f;
                POP(a);
                if (f32_is_nan((uint32_t)a)) { err = MB_WASM_TRAP_INT_OVERFLOW; goto unwind; }
                f = f32_from_bits((uint32_t)a);
                if (f < -9223372036854775808.0f || f >= 9223372036854775808.0f) {
                    err = MB_WASM_TRAP_INT_OVERFLOW;
                    goto unwind;
                }
                PUSH((f == -9223372036854775808.0f) ? 0x8000000000000000ULL : (uint64_t)(int64_t)f);
                break;
            }
            case 0xAFu: { /* i64.trunc_f32_u */
                uint64_t a = 0ULL;
                float f;
                POP(a);
                if (f32_is_nan((uint32_t)a)) { err = MB_WASM_TRAP_INT_OVERFLOW; goto unwind; }
                f = f32_from_bits((uint32_t)a);
                if (f <= -1.0f || f >= 18446744073709551616.0f) {
                    err = MB_WASM_TRAP_INT_OVERFLOW;
                    goto unwind;
                }
                PUSH((f < 0.0f) ? 0ULL : (uint64_t)f);
                break;
            }
            case 0xB0u: { /* i64.trunc_f64_s */
                uint64_t a = 0ULL;
                double d;
                POP(a);
                if (f64_is_nan(a)) { err = MB_WASM_TRAP_INT_OVERFLOW; goto unwind; }
                d = f64_from_bits(a);
                if (d < -9223372036854775808.0 || d >= 9223372036854775808.0) {
                    err = MB_WASM_TRAP_INT_OVERFLOW;
                    goto unwind;
                }
                PUSH((d == -9223372036854775808.0) ? 0x8000000000000000ULL : (uint64_t)(int64_t)d);
                break;
            }
            case 0xB1u: { /* i64.trunc_f64_u */
                uint64_t a = 0ULL;
                double d;
                POP(a);
                if (f64_is_nan(a)) { err = MB_WASM_TRAP_INT_OVERFLOW; goto unwind; }
                d = f64_from_bits(a);
                if (d <= -1.0 || d >= 18446744073709551616.0) {
                    err = MB_WASM_TRAP_INT_OVERFLOW;
                    goto unwind;
                }
                PUSH((d < 0.0) ? 0ULL : (uint64_t)d);
                break;
            }
            case 0xB2u: { uint64_t a = 0ULL; POP(a); PUSH((uint64_t)f32_to_bits((float)u32_to_i32((uint32_t)a))); break; }
            case 0xB3u: { uint64_t a = 0ULL; POP(a); PUSH((uint64_t)f32_to_bits((float)(uint32_t)a)); break; }
            case 0xB4u: { uint64_t a = 0ULL; POP(a); PUSH((uint64_t)f32_to_bits((float)u64_to_i64(a))); break; }
            case 0xB5u: { uint64_t a = 0ULL; POP(a); PUSH((uint64_t)f32_to_bits((float)a)); break; }
            case 0xB6u: { /* f32.demote_f64 */
                uint64_t a = 0ULL, magnitude;
                POP(a);
                magnitude = a & 0x7FFFFFFFFFFFFFFFULL;
                if (f64_is_nan(a)) {
                    PUSH(MB_F32_CANON_NAN);
                } else if (magnitude > 0x47EFFFFFE0000000ULL) {
                    /* Above FLT_MAX, round at the midpoint to 2^128 without
                     * an out-of-range C conversion. The tie rounds to infinity. */
                    uint32_t sign = (uint32_t)(a >> 32u) & 0x80000000u;
                    PUSH(sign | (magnitude >= 0x47EFFFFFF0000000ULL
                                 ? 0x7F800000u : 0x7F7FFFFFu));
                } else {
                    PUSH(f32_to_bits((float)f64_from_bits(a)));
                }
                break;
            }
            case 0xB7u: { uint64_t a = 0ULL; POP(a); PUSH(f64_to_bits((double)u32_to_i32((uint32_t)a))); break; }
            case 0xB8u: { uint64_t a = 0ULL; POP(a); PUSH(f64_to_bits((double)(uint32_t)a)); break; }
            case 0xB9u: { uint64_t a = 0ULL; POP(a); PUSH(f64_to_bits((double)u64_to_i64(a))); break; }
            case 0xBAu: { uint64_t a = 0ULL; POP(a); PUSH(f64_to_bits((double)a)); break; }
            case 0xBBu: { uint64_t a = 0ULL; POP(a); PUSH(f64_canon(f64_to_bits((double)f32_from_bits((uint32_t)a)))); break; }
            case 0xBCu: { uint64_t a = 0ULL; POP(a); PUSH(a & 0xFFFFFFFFULL); break; }
            case 0xBDu: { uint64_t a = 0ULL; POP(a); PUSH(a); break; }
            case 0xBEu: { uint64_t a = 0ULL; POP(a); PUSH(a & 0xFFFFFFFFULL); break; }
            case 0xBFu: { uint64_t a = 0ULL; POP(a); PUSH(a); break; }

            /* ---- Sign Extension ---- */
            case 0xC0u: { uint64_t a = 0ULL; POP(a); { uint32_t b = (uint32_t)a & 0xFFu; PUSH((uint64_t)((b & 0x80u) ? (b | 0xFFFFFF00u) : b)); } break; }
            case 0xC1u: { uint64_t a = 0ULL; POP(a); { uint32_t h = (uint32_t)a & 0xFFFFu; PUSH((uint64_t)((h & 0x8000u) ? (h | 0xFFFF0000u) : h)); } break; }
            case 0xC2u: { uint64_t a = 0ULL; POP(a); { uint64_t b = a & 0xFFULL; PUSH((b & 0x80ULL) ? (b | 0xFFFFFFFFFFFFFF00ULL) : b); } break; }
            case 0xC3u: { uint64_t a = 0ULL; POP(a); { uint64_t h = a & 0xFFFFULL; PUSH((h & 0x8000ULL) ? (h | 0xFFFFFFFFFFFF0000ULL) : h); } break; }
            case 0xC4u: { uint64_t a = 0ULL; POP(a); { uint64_t w = a & 0xFFFFFFFFULL; PUSH((w & 0x80000000ULL) ? (w | 0xFFFFFFFF00000000ULL) : w); } break; }

            /* ---- Reference Ops ---- */
            case 0xD0u: /* ref.null */
                frame->pc++;
                PUSH((uint64_t)MB_WASM_REF_NULL);
                break;
            case 0xD1u: { /* ref.is_null */
                uint64_t r = 0ULL;
                POP(r);
                PUSH(((uint32_t)r == MB_WASM_REF_NULL) ? 1ULL : 0ULL);
                break;
            }
            case 0xD2u: { /* ref.func */
                uint32_t fidx = code_u32(code, &frame->pc);
                PUSH((uint64_t)fidx);
                break;
            }

            /* ---- 0xFC Prefix: Saturating Trunc + Bulk Memory + Table Ops ---- */
            case 0xFCu: {
                uint32_t sub = code_u32(code, &frame->pc);
                switch (sub) {
                    case 0u: { /* i32.trunc_sat_f32_s */
                        uint64_t a = 0ULL; float f; POP(a);
                        if (f32_is_nan((uint32_t)a)) { PUSH(0ULL); break; }
                        f = f32_from_bits((uint32_t)a);
                        if (f <= -2147483648.0f) PUSH(0x80000000ULL);
                        else if (f >= 2147483648.0f) PUSH(0x7FFFFFFFULL);
                        else PUSH((uint64_t)(uint32_t)(int32_t)f);
                        break;
                    }
                    case 1u: { /* i32.trunc_sat_f32_u */
                        uint64_t a = 0ULL; float f; POP(a);
                        if (f32_is_nan((uint32_t)a)) { PUSH(0ULL); break; }
                        f = f32_from_bits((uint32_t)a);
                        if (f <= 0.0f) PUSH(0ULL);
                        else if (f >= 4294967296.0f) PUSH(0xFFFFFFFFULL);
                        else PUSH((uint64_t)(uint32_t)f);
                        break;
                    }
                    case 2u: { /* i32.trunc_sat_f64_s */
                        uint64_t a = 0ULL; double d; POP(a);
                        if (f64_is_nan(a)) { PUSH(0ULL); break; }
                        d = f64_from_bits(a);
                        if (d <= -2147483648.0) PUSH(0x80000000ULL);
                        else if (d >= 2147483648.0) PUSH(0x7FFFFFFFULL);
                        else PUSH((uint64_t)(uint32_t)(int32_t)d);
                        break;
                    }
                    case 3u: { /* i32.trunc_sat_f64_u */
                        uint64_t a = 0ULL; double d; POP(a);
                        if (f64_is_nan(a)) { PUSH(0ULL); break; }
                        d = f64_from_bits(a);
                        if (d <= 0.0) PUSH(0ULL);
                        else if (d >= 4294967296.0) PUSH(0xFFFFFFFFULL);
                        else PUSH((uint64_t)(uint32_t)d);
                        break;
                    }
                    case 4u: { /* i64.trunc_sat_f32_s */
                        uint64_t a = 0ULL; float f; POP(a);
                        if (f32_is_nan((uint32_t)a)) { PUSH(0ULL); break; }
                        f = f32_from_bits((uint32_t)a);
                        if (f <= -9223372036854775808.0f) PUSH(0x8000000000000000ULL);
                        else if (f >= 9223372036854775808.0f) PUSH(0x7FFFFFFFFFFFFFFFULL);
                        else PUSH((uint64_t)(int64_t)f);
                        break;
                    }
                    case 5u: { /* i64.trunc_sat_f32_u */
                        uint64_t a = 0ULL; float f; POP(a);
                        if (f32_is_nan((uint32_t)a)) { PUSH(0ULL); break; }
                        f = f32_from_bits((uint32_t)a);
                        if (f <= 0.0f) PUSH(0ULL);
                        else if (f >= 18446744073709551616.0f) PUSH(0xFFFFFFFFFFFFFFFFULL);
                        else PUSH((uint64_t)f);
                        break;
                    }
                    case 6u: { /* i64.trunc_sat_f64_s */
                        uint64_t a = 0ULL; double d; POP(a);
                        if (f64_is_nan(a)) { PUSH(0ULL); break; }
                        d = f64_from_bits(a);
                        if (d <= -9223372036854775808.0) PUSH(0x8000000000000000ULL);
                        else if (d >= 9223372036854775808.0) PUSH(0x7FFFFFFFFFFFFFFFULL);
                        else PUSH((uint64_t)(int64_t)d);
                        break;
                    }
                    case 7u: { /* i64.trunc_sat_f64_u */
                        uint64_t a = 0ULL; double d; POP(a);
                        if (f64_is_nan(a)) { PUSH(0ULL); break; }
                        d = f64_from_bits(a);
                        if (d <= 0.0) PUSH(0ULL);
                        else if (d >= 18446744073709551616.0) PUSH(0xFFFFFFFFFFFFFFFFULL);
                        else PUSH((uint64_t)d);
                        break;
                    }
                    case 8u: { /* memory.init */
                        uint32_t didx = code_u32(code, &frame->pc);
                        uint32_t midx = code_u32(code, &frame->pc);
                        MbWasmMemory *mem = &inst->memories[midx];
                        const MbWasmDataSeg *ds = &inst->mod->data_segs[didx];
                        uint64_t n = 0ULL, s = 0ULL, d = 0ULL;
                        uint32_t slen = inst->data_dropped[didx] ? 0u : ds->data_len;
                        size_t dst_ea = 0u;
                        POP(n); POP(s); POP(d);
                        n &= 0xFFFFFFFFULL; s &= 0xFFFFFFFFULL;
                        if (!mem->is_64) d &= 0xFFFFFFFFULL;
                        if (s > (uint64_t)slen || n > (uint64_t)slen - s) {
                            err = MB_WASM_TRAP_MEM_OOB;
                            goto unwind;
                        }
                        err = mem_check_range(mem, d, 0ULL, n, &dst_ea);
                        if (err != MB_WASM_OK) goto unwind;
                        if (n > 0ULL) memcpy(mem->data + dst_ea, ds->data + (size_t)s, (size_t)n);
                        break;
                    }
                    case 9u: { /* data.drop */
                        uint32_t didx = code_u32(code, &frame->pc);
                        inst->data_dropped[didx] = true;
                        break;
                    }
                    case 10u: { /* memory.copy */
                        uint32_t dst_m = code_u32(code, &frame->pc);
                        uint32_t src_m = code_u32(code, &frame->pc);
                        MbWasmMemory *dm = &inst->memories[dst_m];
                        MbWasmMemory *sm = &inst->memories[src_m];
                        uint64_t n = 0ULL, s = 0ULL, d = 0ULL;
                        size_t dst_ea = 0u, src_ea = 0u;
                        POP(n); POP(s); POP(d);
                        if (!dm->is_64 && !sm->is_64) n &= 0xFFFFFFFFULL;
                        if (!sm->is_64) s &= 0xFFFFFFFFULL;
                        if (!dm->is_64) d &= 0xFFFFFFFFULL;
                        err = mem_check_range(dm, d, 0ULL, n, &dst_ea);
                        if (err != MB_WASM_OK) goto unwind;
                        err = mem_check_range(sm, s, 0ULL, n, &src_ea);
                        if (err != MB_WASM_OK) goto unwind;
                        if (n > 0ULL) memmove(dm->data + dst_ea, sm->data + src_ea, (size_t)n);
                        break;
                    }
                    case 11u: { /* memory.fill */
                        uint32_t midx = code_u32(code, &frame->pc);
                        MbWasmMemory *mem = &inst->memories[midx];
                        uint64_t n = 0ULL, v = 0ULL, d = 0ULL;
                        size_t dst_ea = 0u;
                        POP(n); POP(v); POP(d);
                        if (!mem->is_64) { n &= 0xFFFFFFFFULL; d &= 0xFFFFFFFFULL; }
                        err = mem_check_range(mem, d, 0ULL, n, &dst_ea);
                        if (err != MB_WASM_OK) goto unwind;
                        if (n > 0ULL) memset(mem->data + dst_ea, (int)(v & 0xFFULL), (size_t)n);
                        break;
                    }
                    case 12u: { /* table.init */
                        uint32_t eidx = code_u32(code, &frame->pc);
                        uint32_t tidx = code_u32(code, &frame->pc);
                        MbWasmTable *tbl = &inst->tables[tidx];
                        const MbWasmElemSeg *es = &inst->mod->elems[eidx];
                        uint64_t n = 0ULL, s = 0ULL, d = 0ULL;
                        uint32_t slen = inst->elem_dropped[eidx] ? 0u : es->num_funcs;
                        uint32_t j;
                        POP(n); POP(s); POP(d);
                        n &= 0xFFFFFFFFULL; s &= 0xFFFFFFFFULL;
                        if (!tbl->is_64) d &= 0xFFFFFFFFULL;
                        if (s > (uint64_t)slen || n > (uint64_t)slen - s
                            || d > (uint64_t)tbl->len || n > (uint64_t)tbl->len - d) {
                            err = MB_WASM_TRAP_TABLE_OOB;
                            goto unwind;
                        }
                        for (j = 0u; j < (uint32_t)n; j++) {
                            tbl->elems[(uint32_t)d + j] = es->func_indices[(uint32_t)s + j];
                        }
                        break;
                    }
                    case 13u: { /* elem.drop */
                        uint32_t eidx = code_u32(code, &frame->pc);
                        inst->elem_dropped[eidx] = true;
                        break;
                    }
                    case 14u: { /* table.copy */
                        uint32_t dst_t = code_u32(code, &frame->pc);
                        uint32_t src_t = code_u32(code, &frame->pc);
                        MbWasmTable *dt = &inst->tables[dst_t];
                        MbWasmTable *st = &inst->tables[src_t];
                        uint64_t n = 0ULL, s = 0ULL, d = 0ULL;
                        POP(n); POP(s); POP(d);
                        if (!dt->is_64 && !st->is_64) n &= 0xFFFFFFFFULL;
                        if (!st->is_64) s &= 0xFFFFFFFFULL;
                        if (!dt->is_64) d &= 0xFFFFFFFFULL;
                        if (s > (uint64_t)st->len || n > (uint64_t)st->len - s
                            || d > (uint64_t)dt->len || n > (uint64_t)dt->len - d) {
                            err = MB_WASM_TRAP_TABLE_OOB;
                            goto unwind;
                        }
                        if (n > 0ULL) {
                            memmove(dt->elems + (uint32_t)d,
                                    st->elems + (uint32_t)s,
                                    sizeof(uint32_t) * (size_t)n);
                        }
                        break;
                    }
                    case 15u: { /* table.grow */
                        uint32_t tidx = code_u32(code, &frame->pc);
                        MbWasmTable *tbl = &inst->tables[tidx];
                        uint64_t delta = 0ULL, initv = 0ULL;
                        uint32_t old_len = tbl->len;
                        uint32_t max_lim = inst->cfg.max_table_elems;
                        POP(delta); POP(initv);
                        if (!tbl->is_64) delta &= 0xFFFFFFFFULL;
                        if (delta == 0ULL) {
                            PUSH((uint64_t)old_len);
                            break;
                        }
                        if (tbl->has_max && tbl->max_len < max_lim) max_lim = tbl->max_len;
                        if (old_len > max_lim || delta > (uint64_t)(max_lim - old_len)
                            || old_len + delta > SIZE_MAX / sizeof(uint32_t)) {
                            PUSH(tbl->is_64 ? 0xFFFFFFFFFFFFFFFFULL : 0xFFFFFFFFULL);
                        } else {
                            uint32_t nlen = old_len + (uint32_t)delta;
                            uint32_t *ne = (uint32_t *)realloc(tbl->elems, sizeof(uint32_t) * (size_t)nlen);
                            if (!ne) {
                                PUSH(tbl->is_64 ? 0xFFFFFFFFFFFFFFFFULL : 0xFFFFFFFFULL);
                            } else {
                                uint32_t j;
                                tbl->elems = ne;
                                for (j = old_len; j < nlen; j++) {
                                    tbl->elems[j] = (uint32_t)(initv & 0xFFFFFFFFULL);
                                }
                                tbl->len = nlen;
                                PUSH((uint64_t)old_len);
                            }
                        }
                        break;
                    }
                    case 16u: { /* table.size */
                        uint32_t tidx = code_u32(code, &frame->pc);
                        PUSH((uint64_t)inst->tables[tidx].len);
                        break;
                    }
                    case 17u: { /* table.fill */
                        uint32_t tidx = code_u32(code, &frame->pc);
                        MbWasmTable *tbl = &inst->tables[tidx];
                        uint64_t n = 0ULL, val = 0ULL, d = 0ULL;
                        uint32_t j;
                        POP(n); POP(val); POP(d);
                        if (!tbl->is_64) { n &= 0xFFFFFFFFULL; d &= 0xFFFFFFFFULL; }
                        if (d > (uint64_t)tbl->len || n > (uint64_t)tbl->len - d) {
                            err = MB_WASM_TRAP_TABLE_OOB;
                            goto unwind;
                        }
                        for (j = 0u; j < (uint32_t)n; j++) {
                            tbl->elems[(uint32_t)d + j] = (uint32_t)(val & 0xFFFFFFFFULL);
                        }
                        break;
                    }
                    default:
                        err = MB_WASM_ERR_UNSUPPORTED_OP;
                        goto unwind;
                }
                break;
            }

            default:
                err = MB_WASM_ERR_UNSUPPORTED_OP;
                goto unwind;
        }
    }

done:
    if (!stack_has_values(inst, entry_val_sp, nresults)) {
        err = MB_WASM_TRAP_VAL_STACK;
        goto unwind;
    }
    for (k = 0u; k < nresults; k++) {
        results[k] = inst->vstack[entry_val_sp + k];
    }
    inst->val_sp = entry_val_sp;
    inst->ctrl_sp = entry_ctrl_sp;
    inst->locals_sp = entry_locals_sp;
    inst->call_sp = entry_call_sp;
    return MB_WASM_OK;

unwind:
    inst->call_sp = entry_call_sp;
    inst->ctrl_sp = entry_ctrl_sp;
    inst->val_sp = entry_val_sp;
    inst->locals_sp = entry_locals_sp;
    return err;
}

#undef PUSH
#undef POP

/* =========================================================================
 * Public Call & Inspection API
 * ========================================================================= */

MbWasmErr mb_wasm_find_export(const MbWasmModule *mod, const char *name,
                              MbWasmExportKind *out_kind, uint32_t *out_idx) {
    uint32_t i;
    if (!mod || !name) return MB_WASM_ERR_NULL_ARG;
    for (i = 0u; i < mod->num_exports; i++) {
        if (strcmp(mod->exports[i].name, name) == 0) {
            if (out_kind) *out_kind = mod->exports[i].kind;
            if (out_idx)  *out_idx  = mod->exports[i].idx;
            return MB_WASM_OK;
        }
    }
    return MB_WASM_ERR_EXPORT_NOT_FOUND;
}

MbWasmErr mb_wasm_call(MbWasmInstance *inst, const char *export_name,
                       const MbWasmVal *args, uint32_t nargs,
                       MbWasmVal *results, uint32_t nresults) {
    MbWasmExportKind kind = MB_WASM_EXPORT_FUNC;
    uint32_t fidx = 0u;
    const MbWasmFuncType *ft;
    uint64_t sargs[32];
    uint64_t sress[32];
    uint64_t *ap = sargs;
    uint64_t *rp = sress;
    uint32_t k;
    MbWasmErr err;

    if (!inst || !export_name) return MB_WASM_ERR_NULL_ARG;
    if (nargs > 0u && !args) return MB_WASM_ERR_NULL_ARG;
    if (nresults > 0u && !results) return MB_WASM_ERR_NULL_ARG;

    err = mb_wasm_find_export(inst->mod, export_name, &kind, &fidx);
    if (err != MB_WASM_OK) return err;
    if (kind != MB_WASM_EXPORT_FUNC) return MB_WASM_ERR_TYPE_MISMATCH;

    ft = &inst->mod->types[inst->mod->funcs[fidx].type_idx];
    if (nargs != ft->num_params || nresults != ft->num_results) {
        return MB_WASM_ERR_TYPE_MISMATCH;
    }
    for (k = 0u; k < nargs; k++) {
        if (args[k].type != ft->params[k]) return MB_WASM_ERR_TYPE_MISMATCH;
    }

    if (nargs > 32u) {
        ap = (uint64_t *)malloc(sizeof(uint64_t) * nargs);
        if (!ap) return MB_WASM_ERR_OOM;
    }
    if (nresults > 32u) {
        rp = (uint64_t *)calloc((size_t)nresults, sizeof(uint64_t));
        if (!rp) { if (ap != sargs) free(ap); return MB_WASM_ERR_OOM; }
    }

    for (k = 0u; k < nargs; k++) ap[k] = args[k].raw;

    err = exec_func_idx(inst, fidx, ap, nargs, rp, nresults);
    if (err == MB_WASM_OK) {
        for (k = 0u; k < nresults; k++) {
            results[k].type = ft->results[k];
            results[k].raw = rp[k];
        }
    }

    if (ap != sargs) free(ap);
    if (rp != sress) free(rp);
    return err;
}

uint8_t *mb_wasm_memory_data(MbWasmInstance *inst, uint32_t mem_idx, size_t *out_len) {
    if (!inst || mem_idx >= inst->num_memories) {
        if (out_len) *out_len = 0u;
        return NULL;
    }
    if (out_len) *out_len = inst->memories[mem_idx].byte_len;
    return inst->memories[mem_idx].data;
}

bool mb_wasm_memory_is64(const MbWasmInstance *inst, uint32_t mem_idx) {
    if (!inst || mem_idx >= inst->num_memories) return false;
    return inst->memories[mem_idx].is_64;
}

MbWasmErr mb_wasm_memory_read(const MbWasmInstance *inst, uint32_t mem_idx,
                              uint64_t addr, void *dst, size_t len) {
    size_t ea = 0u;
    MbWasmErr err;
    if (!inst || (!dst && len > 0u)) return MB_WASM_ERR_NULL_ARG;
    if (mem_idx >= inst->num_memories) return MB_WASM_ERR_INDEX_OOB;
    err = mem_check_range(&inst->memories[mem_idx], addr, 0ULL, (uint64_t)len, &ea);
    if (err != MB_WASM_OK) return err;
    if (len > 0u) memmove(dst, inst->memories[mem_idx].data + ea, len);
    return MB_WASM_OK;
}

MbWasmErr mb_wasm_memory_write(MbWasmInstance *inst, uint32_t mem_idx,
                               uint64_t addr, const void *src, size_t len) {
    size_t ea = 0u;
    MbWasmErr err;
    if (!inst || (!src && len > 0u)) return MB_WASM_ERR_NULL_ARG;
    if (mem_idx >= inst->num_memories) return MB_WASM_ERR_INDEX_OOB;
    err = mem_check_range(&inst->memories[mem_idx], addr, 0ULL, (uint64_t)len, &ea);
    if (err != MB_WASM_OK) return err;
    if (len > 0u) memmove(inst->memories[mem_idx].data + ea, src, len);
    return MB_WASM_OK;
}

MbWasmErr mb_wasm_global_get(const MbWasmInstance *inst,
                             const char *export_name, MbWasmVal *out_val) {
    MbWasmExportKind kind = MB_WASM_EXPORT_GLOBAL;
    uint32_t gidx = 0u;
    MbWasmErr err;
    if (!inst || !export_name || !out_val) return MB_WASM_ERR_NULL_ARG;
    err = mb_wasm_find_export(inst->mod, export_name, &kind, &gidx);
    if (err != MB_WASM_OK) return err;
    if (kind != MB_WASM_EXPORT_GLOBAL) return MB_WASM_ERR_TYPE_MISMATCH;
    out_val->type = inst->mod->globals[gidx].val_type;
    out_val->raw = inst->globals[gidx];
    return MB_WASM_OK;
}

uint32_t mb_wasm_exit_code(const MbWasmInstance *inst) {
    return inst ? inst->exit_code : 0u;
}

uint64_t mb_wasm_fuel_used(const MbWasmInstance *inst) {
    return inst ? inst->fuel_used : 0ULL;
}

void mb_wasm_reset_fuel(MbWasmInstance *inst, uint64_t new_limit) {
    if (!inst) return;
    inst->fuel_used = 0ULL;
    inst->cfg.fuel_limit = new_limit;
}
