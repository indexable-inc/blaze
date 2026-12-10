#include "wasm_run.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* =========================================================================
 * Minimal Test Assertion Harness
 * ========================================================================= */

static int g_pass = 0;
static int g_fail = 0;

#define CHECK(cond) do { \
    if (cond) { \
        g_pass++; \
    } else { \
        g_fail++; \
        fprintf(stderr, "FAIL %s:%d: %s\n", __FILE__, __LINE__, #cond); \
    } \
} while (0)

#define CHECK_EQ_U64(got, exp) do { \
    uint64_t _g = (uint64_t)(got); \
    uint64_t _e = (uint64_t)(exp); \
    if (_g == _e) { \
        g_pass++; \
    } else { \
        g_fail++; \
        fprintf(stderr, "FAIL %s:%d: %s == 0x%llx (expected 0x%llx)\n", \
                __FILE__, __LINE__, #got, \
                (unsigned long long)_g, (unsigned long long)_e); \
    } \
} while (0)

#define CHECK_EQ_I32(got, exp) do { \
    int32_t _g = (int32_t)(got); \
    int32_t _e = (int32_t)(exp); \
    if (_g == _e) { \
        g_pass++; \
    } else { \
        g_fail++; \
        fprintf(stderr, "FAIL %s:%d: %s == %d (expected %d)\n", \
                __FILE__, __LINE__, #got, (int)_g, (int)_e); \
    } \
} while (0)

#define CHECK_EQ_I64(got, exp) do { \
    int64_t _g = (int64_t)(got); \
    int64_t _e = (int64_t)(exp); \
    if (_g == _e) { \
        g_pass++; \
    } else { \
        g_fail++; \
        fprintf(stderr, "FAIL %s:%d: %s == %lld (expected %lld)\n", \
                __FILE__, __LINE__, #got, \
                (long long)_g, (long long)_e); \
    } \
} while (0)

#define CHECK_ERR(got, exp) do { \
    MbWasmErr _g = (got); \
    MbWasmErr _e = (exp); \
    if (_g == _e) { \
        g_pass++; \
    } else { \
        g_fail++; \
        fprintf(stderr, "FAIL %s:%d: %s == %s (%d), expected %s (%d)\n", \
                __FILE__, __LINE__, #got, mb_wasm_err_str(_g), (int)_g, \
                mb_wasm_err_str(_e), (int)_e); \
    } \
} while (0)

/* =========================================================================
 * Binary WASM Builder Helpers
 * ========================================================================= */

typedef struct Wb {
    uint8_t *data;
    size_t len;
    size_t cap;
} Wb;

static void wb_init(Wb *b) {
    b->data = NULL;
    b->len = 0u;
    b->cap = 0u;
}

static void wb_free(Wb *b) {
    free(b->data);
    b->data = NULL;
    b->len = 0u;
    b->cap = 0u;
}

static void wb_reserve(Wb *b, size_t extra) {
    if (b->len + extra <= b->cap) return;
    {
        size_t ncap = b->cap ? b->cap * 2u : 256u;
        while (ncap < b->len + extra) ncap *= 2u;
        b->data = (uint8_t *)realloc(b->data, ncap);
        if (!b->data) abort();
        b->cap = ncap;
    }
}

static void wb_u8(Wb *b, uint8_t v) {
    wb_reserve(b, 1u);
    b->data[b->len++] = v;
}

static void wb_bytes(Wb *b, const void *p, size_t n) {
    if (n == 0u) return;
    wb_reserve(b, n);
    memcpy(b->data + b->len, p, n);
    b->len += n;
}

static void wb_u32_leb(Wb *b, uint32_t v) {
    do {
        uint8_t byte = (uint8_t)(v & 0x7Fu);
        v >>= 7u;
        if (v != 0u) byte |= 0x80u;
        wb_u8(b, byte);
    } while (v != 0u);
}

static void wb_u64_leb(Wb *b, uint64_t v) {
    do {
        uint8_t byte = (uint8_t)(v & 0x7Fu);
        v >>= 7u;
        if (v != 0ULL) byte |= 0x80u;
        wb_u8(b, byte);
    } while (v != 0ULL);
}

static void wb_i32_leb(Wb *b, int32_t v) {
    /* Portable signed LEB128 without relying on signed right shift */
    uint32_t u = (uint32_t)v;
    bool neg = (v < 0);
    for (;;) {
        uint8_t byte = (uint8_t)(u & 0x7Fu);
        u >>= 7u;
        if (neg) u |= 0xFE000000u;
        if ((!neg && u == 0u && (byte & 0x40u) == 0u)
            || (neg && u == 0xFFFFFFFFu && (byte & 0x40u) != 0u)) {
            wb_u8(b, byte);
            break;
        }
        wb_u8(b, (uint8_t)(byte | 0x80u));
    }
}

static void wb_i64_leb(Wb *b, int64_t v) {
    uint64_t u = (uint64_t)v;
    bool neg = (v < 0);
    for (;;) {
        uint8_t byte = (uint8_t)(u & 0x7Fu);
        u >>= 7u;
        if (neg) u |= 0xFE00000000000000ULL;
        if ((!neg && u == 0ULL && (byte & 0x40u) == 0u)
            || (neg && u == 0xFFFFFFFFFFFFFFFFULL && (byte & 0x40u) != 0u)) {
            wb_u8(b, byte);
            break;
        }
        wb_u8(b, (uint8_t)(byte | 0x80u));
    }
}

static void wb_le32(Wb *b, uint32_t v) {
    uint8_t buf[4];
    buf[0] = (uint8_t)(v & 0xFFu);
    buf[1] = (uint8_t)((v >> 8u) & 0xFFu);
    buf[2] = (uint8_t)((v >> 16u) & 0xFFu);
    buf[3] = (uint8_t)((v >> 24u) & 0xFFu);
    wb_bytes(b, buf, 4u);
}

static void wb_le64(Wb *b, uint64_t v) {
    wb_le32(b, (uint32_t)(v & 0xFFFFFFFFULL));
    wb_le32(b, (uint32_t)(v >> 32u));
}

static void wb_str(Wb *b, const char *s) {
    size_t n = strlen(s);
    wb_u32_leb(b, (uint32_t)n);
    wb_bytes(b, s, n);
}

static void wb_header(Wb *b) {
    static const uint8_t hdr[8] = {0x00u, 0x61u, 0x73u, 0x6Du, 0x01u, 0x00u, 0x00u, 0x00u};
    wb_bytes(b, hdr, 8u);
}

static void wb_section(Wb *mod, uint8_t id, const Wb *sec) {
    wb_u8(mod, id);
    wb_u32_leb(mod, (uint32_t)sec->len);
    wb_bytes(mod, sec->data, sec->len);
}

static void wb_body_append(Wb *code_sec, const Wb *body) {
    wb_u32_leb(code_sec, (uint32_t)body->len);
    wb_bytes(code_sec, body->data, body->len);
}

static void wb_f32_const(Wb *b, uint32_t bits) {
    wb_u8(b, 0x43u);
    wb_le32(b, bits);
}

static void wb_f64_const(Wb *b, uint64_t bits) {
    wb_u8(b, 0x44u);
    wb_le64(b, bits);
}

/* =========================================================================
 * Test 1: Recursion (Factorial + Fibonacci) & Call-Stack Overflow Trap
 * ========================================================================= */

static void test_recursion_and_call_stack(void) {
    Wb mod, sec, body;
    MbWasmModule *m = NULL;
    MbWasmInstance *inst = NULL;
    MbWasmVal arg, res;
    MbWasmConfig cfg = mb_wasm_default_config();

    wb_init(&mod);
    wb_header(&mod);

    /* Type section: type 0 = (i32) -> (i32) */
    wb_init(&sec);
    wb_u32_leb(&sec, 1u);
    wb_u8(&sec, 0x60u);
    wb_u32_leb(&sec, 1u); wb_u8(&sec, MB_WASM_I32);
    wb_u32_leb(&sec, 1u); wb_u8(&sec, MB_WASM_I32);
    wb_section(&mod, 1u, &sec);
    wb_free(&sec);

    /* Function section: 3 funcs (fact, fib, inf_rec), all type 0 */
    wb_init(&sec);
    wb_u32_leb(&sec, 3u);
    wb_u32_leb(&sec, 0u);
    wb_u32_leb(&sec, 0u);
    wb_u32_leb(&sec, 0u);
    wb_section(&mod, 3u, &sec);
    wb_free(&sec);

    /* Export section */
    wb_init(&sec);
    wb_u32_leb(&sec, 3u);
    wb_str(&sec, "fact");    wb_u8(&sec, 0u); wb_u32_leb(&sec, 0u);
    wb_str(&sec, "fib");     wb_u8(&sec, 0u); wb_u32_leb(&sec, 1u);
    wb_str(&sec, "inf_rec"); wb_u8(&sec, 0u); wb_u32_leb(&sec, 2u);
    wb_section(&mod, 7u, &sec);
    wb_free(&sec);

    /* Code section */
    wb_init(&sec);
    wb_u32_leb(&sec, 3u);

    /* func 0: fact(n) = if n <= 1 then 1 else n * fact(n - 1) */
    wb_init(&body);
    wb_u32_leb(&body, 0u); /* 0 local groups */
    wb_u8(&body, 0x20u); wb_u32_leb(&body, 0u);       /* local.get 0 */
    wb_u8(&body, 0x41u); wb_i32_leb(&body, 1);        /* i32.const 1 */
    wb_u8(&body, 0x4Cu);                              /* i32.le_s */
    wb_u8(&body, 0x04u); wb_u8(&body, MB_WASM_I32);   /* if (result i32) */
    wb_u8(&body, 0x41u); wb_i32_leb(&body, 1);        /*   i32.const 1 */
    wb_u8(&body, 0x05u);                              /* else */
    wb_u8(&body, 0x20u); wb_u32_leb(&body, 0u);       /*   local.get 0 */
    wb_u8(&body, 0x20u); wb_u32_leb(&body, 0u);       /*   local.get 0 */
    wb_u8(&body, 0x41u); wb_i32_leb(&body, 1);        /*   i32.const 1 */
    wb_u8(&body, 0x6Bu);                              /*   i32.sub */
    wb_u8(&body, 0x10u); wb_u32_leb(&body, 0u);       /*   call fact */
    wb_u8(&body, 0x6Cu);                              /*   i32.mul */
    wb_u8(&body, 0x0Bu);                              /* end if */
    wb_u8(&body, 0x0Bu);                              /* end func */
    wb_body_append(&sec, &body);
    wb_free(&body);

    /* func 1: fib(n) = if n < 2 then return n; fib(n-1) + fib(n-2) */
    wb_init(&body);
    wb_u32_leb(&body, 0u);
    wb_u8(&body, 0x20u); wb_u32_leb(&body, 0u);
    wb_u8(&body, 0x41u); wb_i32_leb(&body, 2);
    wb_u8(&body, 0x48u);                              /* i32.lt_s */
    wb_u8(&body, 0x04u); wb_u8(&body, 0x40u);         /* if () */
    wb_u8(&body, 0x20u); wb_u32_leb(&body, 0u);
    wb_u8(&body, 0x0Fu);                              /*   return */
    wb_u8(&body, 0x0Bu);                              /* end if */
    wb_u8(&body, 0x20u); wb_u32_leb(&body, 0u);
    wb_u8(&body, 0x41u); wb_i32_leb(&body, 1);
    wb_u8(&body, 0x6Bu);
    wb_u8(&body, 0x10u); wb_u32_leb(&body, 1u);       /* call fib(n-1) */
    wb_u8(&body, 0x20u); wb_u32_leb(&body, 0u);
    wb_u8(&body, 0x41u); wb_i32_leb(&body, 2);
    wb_u8(&body, 0x6Bu);
    wb_u8(&body, 0x10u); wb_u32_leb(&body, 1u);       /* call fib(n-2) */
    wb_u8(&body, 0x6Au);                              /* i32.add */
    wb_u8(&body, 0x0Bu);
    wb_body_append(&sec, &body);
    wb_free(&body);

    /* func 2: inf_rec(n) = inf_rec(n + 1) */
    wb_init(&body);
    wb_u32_leb(&body, 0u);
    wb_u8(&body, 0x20u); wb_u32_leb(&body, 0u);
    wb_u8(&body, 0x41u); wb_i32_leb(&body, 1);
    wb_u8(&body, 0x6Au);
    wb_u8(&body, 0x10u); wb_u32_leb(&body, 2u);
    wb_u8(&body, 0x0Bu);
    wb_body_append(&sec, &body);
    wb_free(&body);

    wb_section(&mod, 10u, &sec);
    wb_free(&sec);

    cfg.max_call_depth = 64u;
    CHECK_ERR(mb_wasm_load(mod.data, mod.len, &cfg, &m), MB_WASM_OK);
    CHECK_ERR(mb_wasm_instantiate(m, NULL, &cfg, &inst), MB_WASM_OK);

    arg = mb_wasm_val_i32(10);
    CHECK_ERR(mb_wasm_call(inst, "fact", &arg, 1u, &res, 1u), MB_WASM_OK);
    CHECK_EQ_I32(mb_wasm_as_i32(res), 3628800);

    arg = mb_wasm_val_i32(15);
    CHECK_ERR(mb_wasm_call(inst, "fib", &arg, 1u, &res, 1u), MB_WASM_OK);
    CHECK_EQ_I32(mb_wasm_as_i32(res), 610);

    /* Infinite recursion traps cleanly without overflowing C stack */
    arg = mb_wasm_val_i32(0);
    CHECK_ERR(mb_wasm_call(inst, "inf_rec", &arg, 1u, &res, 1u), MB_WASM_TRAP_CALL_STACK);

    /* Instance stays usable after unwinding a trap */
    arg = mb_wasm_val_i32(6);
    CHECK_ERR(mb_wasm_call(inst, "fact", &arg, 1u, &res, 1u), MB_WASM_OK);
    CHECK_EQ_I32(mb_wasm_as_i32(res), 720);

    mb_wasm_instance_free(inst);
    mb_wasm_module_free(m);
    wb_free(&mod);
}

/* =========================================================================
 * Test 2: loop / block / br / br_if / br_table / select / fuel limit
 * ========================================================================= */

static void test_control_flow_and_fuel(void) {
    Wb mod, sec, body;
    MbWasmModule *m = NULL;
    MbWasmInstance *inst = NULL;
    MbWasmVal arg, res;
    MbWasmConfig cfg = mb_wasm_default_config();

    wb_init(&mod);
    wb_header(&mod);

    /* Type 0: (i32) -> (i32) */
    wb_init(&sec);
    wb_u32_leb(&sec, 1u);
    wb_u8(&sec, 0x60u);
    wb_u32_leb(&sec, 1u); wb_u8(&sec, MB_WASM_I32);
    wb_u32_leb(&sec, 1u); wb_u8(&sec, MB_WASM_I32);
    wb_section(&mod, 1u, &sec);
    wb_free(&sec);

    /* 3 functions: sum_to, switch_case, inf_loop */
    wb_init(&sec);
    wb_u32_leb(&sec, 3u);
    wb_u32_leb(&sec, 0u);
    wb_u32_leb(&sec, 0u);
    wb_u32_leb(&sec, 0u);
    wb_section(&mod, 3u, &sec);
    wb_free(&sec);

    wb_init(&sec);
    wb_u32_leb(&sec, 3u);
    wb_str(&sec, "sum_to");      wb_u8(&sec, 0u); wb_u32_leb(&sec, 0u);
    wb_str(&sec, "switch_case"); wb_u8(&sec, 0u); wb_u32_leb(&sec, 1u);
    wb_str(&sec, "inf_loop");    wb_u8(&sec, 0u); wb_u32_leb(&sec, 2u);
    wb_section(&mod, 7u, &sec);
    wb_free(&sec);

    wb_init(&sec);
    wb_u32_leb(&sec, 3u);

    /* func 0: sum_to(n): local 1 = acc, local 2 = i; loop while i <= n { acc += i; i++; } */
    wb_init(&body);
    wb_u32_leb(&body, 1u); wb_u32_leb(&body, 2u); wb_u8(&body, MB_WASM_I32);
    wb_u8(&body, 0x02u); wb_u8(&body, 0x40u);         /* block $break */
    wb_u8(&body, 0x03u); wb_u8(&body, 0x40u);         /*   loop $cont */
    wb_u8(&body, 0x20u); wb_u32_leb(&body, 2u);       /*     i */
    wb_u8(&body, 0x20u); wb_u32_leb(&body, 0u);       /*     n */
    wb_u8(&body, 0x4Au);                              /*     i > n */
    wb_u8(&body, 0x0Du); wb_u32_leb(&body, 1u);       /*     br_if $break */
    wb_u8(&body, 0x20u); wb_u32_leb(&body, 1u);       /*     acc */
    wb_u8(&body, 0x20u); wb_u32_leb(&body, 2u);       /*     i */
    wb_u8(&body, 0x6Au);                              /*     acc + i */
    wb_u8(&body, 0x21u); wb_u32_leb(&body, 1u);       /*     local.set acc */
    wb_u8(&body, 0x20u); wb_u32_leb(&body, 2u);       /*     i */
    wb_u8(&body, 0x41u); wb_i32_leb(&body, 1);        /*     1 */
    wb_u8(&body, 0x6Au);                              /*     i + 1 */
    wb_u8(&body, 0x22u); wb_u32_leb(&body, 2u);       /*     local.tee i */
    wb_u8(&body, 0x1Au);                              /*     drop */
    wb_u8(&body, 0x0Cu); wb_u32_leb(&body, 0u);       /*     br $cont */
    wb_u8(&body, 0x0Bu);                              /*   end loop */
    wb_u8(&body, 0x0Bu);                              /* end block */
    wb_u8(&body, 0x20u); wb_u32_leb(&body, 1u);       /* return acc */
    wb_u8(&body, 0x0Bu);
    wb_body_append(&sec, &body);
    wb_free(&body);

    /* func 1: switch_case(x) using nested blocks + br_table:
     *   0 -> 100, 1 -> 200, 2 -> 300, default -> 999 */
    wb_init(&body);
    wb_u32_leb(&body, 0u);
    wb_u8(&body, 0x02u); wb_u8(&body, MB_WASM_I32);   /* block $res (result i32) */
    wb_u8(&body, 0x02u); wb_u8(&body, 0x40u);         /*   block $def */
    wb_u8(&body, 0x02u); wb_u8(&body, 0x40u);         /*     block $c2 */
    wb_u8(&body, 0x02u); wb_u8(&body, 0x40u);         /*       block $c1 */
    wb_u8(&body, 0x02u); wb_u8(&body, 0x40u);         /*         block $c0 */
    wb_u8(&body, 0x20u); wb_u32_leb(&body, 0u);       /*           local.get 0 */
    wb_u8(&body, 0x0Eu);                              /*           br_table [0,1,2] default 3 */
    wb_u32_leb(&body, 3u);
    wb_u32_leb(&body, 0u);
    wb_u32_leb(&body, 1u);
    wb_u32_leb(&body, 2u);
    wb_u32_leb(&body, 3u);
    wb_u8(&body, 0x0Bu);                              /*         end $c0 */
    wb_u8(&body, 0x41u); wb_i32_leb(&body, 100);
    wb_u8(&body, 0x0Cu); wb_u32_leb(&body, 3u);       /*         br $res */
    wb_u8(&body, 0x0Bu);                              /*       end $c1 */
    wb_u8(&body, 0x41u); wb_i32_leb(&body, 200);
    wb_u8(&body, 0x0Cu); wb_u32_leb(&body, 2u);       /*       br $res */
    wb_u8(&body, 0x0Bu);                              /*     end $c2 */
    wb_u8(&body, 0x41u); wb_i32_leb(&body, 300);
    wb_u8(&body, 0x0Cu); wb_u32_leb(&body, 1u);       /*     br $res */
    wb_u8(&body, 0x0Bu);                              /*   end $def */
    wb_u8(&body, 0x41u); wb_i32_leb(&body, 999);
    wb_u8(&body, 0x0Bu);                              /* end $res */
    wb_u8(&body, 0x0Bu);
    wb_body_append(&sec, &body);
    wb_free(&body);

    /* func 2: inf_loop */
    wb_init(&body);
    wb_u32_leb(&body, 0u);
    wb_u8(&body, 0x03u); wb_u8(&body, 0x40u);
    wb_u8(&body, 0x0Cu); wb_u32_leb(&body, 0u);
    wb_u8(&body, 0x0Bu);
    wb_u8(&body, 0x41u); wb_i32_leb(&body, 0);
    wb_u8(&body, 0x0Bu);
    wb_body_append(&sec, &body);
    wb_free(&body);

    wb_section(&mod, 10u, &sec);
    wb_free(&sec);

    /* Also append a Custom section (0) to verify skipping */
    wb_init(&sec);
    wb_str(&sec, "name");
    wb_u8(&sec, 0xAAu); wb_u8(&sec, 0xBBu);
    wb_section(&mod, 0u, &sec);
    wb_free(&sec);

    CHECK_ERR(mb_wasm_load(mod.data, mod.len, &cfg, &m), MB_WASM_OK);
    CHECK_ERR(mb_wasm_instantiate(m, NULL, &cfg, &inst), MB_WASM_OK);

    arg = mb_wasm_val_i32(100);
    CHECK_ERR(mb_wasm_call(inst, "sum_to", &arg, 1u, &res, 1u), MB_WASM_OK);
    CHECK_EQ_I32(mb_wasm_as_i32(res), 5050);

    arg = mb_wasm_val_i32(0);
    CHECK_ERR(mb_wasm_call(inst, "switch_case", &arg, 1u, &res, 1u), MB_WASM_OK);
    CHECK_EQ_I32(mb_wasm_as_i32(res), 100);
    arg = mb_wasm_val_i32(1);
    CHECK_ERR(mb_wasm_call(inst, "switch_case", &arg, 1u, &res, 1u), MB_WASM_OK);
    CHECK_EQ_I32(mb_wasm_as_i32(res), 200);
    arg = mb_wasm_val_i32(2);
    CHECK_ERR(mb_wasm_call(inst, "switch_case", &arg, 1u, &res, 1u), MB_WASM_OK);
    CHECK_EQ_I32(mb_wasm_as_i32(res), 300);
    arg = mb_wasm_val_i32(42);
    CHECK_ERR(mb_wasm_call(inst, "switch_case", &arg, 1u, &res, 1u), MB_WASM_OK);
    CHECK_EQ_I32(mb_wasm_as_i32(res), 999);
    arg = mb_wasm_val_i32(-1);
    CHECK_ERR(mb_wasm_call(inst, "switch_case", &arg, 1u, &res, 1u), MB_WASM_OK);
    CHECK_EQ_I32(mb_wasm_as_i32(res), 999);

    /* Fuel limit stops infinite loop cleanly */
    mb_wasm_reset_fuel(inst, 500ULL);
    arg = mb_wasm_val_i32(0);
    CHECK_ERR(mb_wasm_call(inst, "inf_loop", &arg, 1u, &res, 1u), MB_WASM_TRAP_OUT_OF_FUEL);
    CHECK_EQ_U64(mb_wasm_fuel_used(inst), 500ULL);

    mb_wasm_instance_free(inst);
    mb_wasm_module_free(m);
    wb_free(&mod);
}

/* =========================================================================
 * Test 3: Linear Memory (load/store/grow/copy/fill/data/globals/start/OOB)
 * ========================================================================= */

static void test_linear_memory_and_globals(void) {
    Wb mod, sec, body;
    MbWasmModule *m = NULL;
    MbWasmInstance *inst = NULL;
    MbWasmVal args[3], res, gval;
    uint8_t buf[16];

    wb_init(&mod);
    wb_header(&mod);

    /* Types:
     * 0: () -> ()
     * 1: (i32) -> (i32)
     * 2: (i32, i32, i32) -> ()
     * 3: (i32) -> (i64)
     */
    wb_init(&sec);
    wb_u32_leb(&sec, 4u);
    wb_u8(&sec, 0x60u); wb_u32_leb(&sec, 0u); wb_u32_leb(&sec, 0u);
    wb_u8(&sec, 0x60u); wb_u32_leb(&sec, 1u); wb_u8(&sec, MB_WASM_I32); wb_u32_leb(&sec, 1u); wb_u8(&sec, MB_WASM_I32);
    wb_u8(&sec, 0x60u); wb_u32_leb(&sec, 3u); wb_u8(&sec, MB_WASM_I32); wb_u8(&sec, MB_WASM_I32); wb_u8(&sec, MB_WASM_I32); wb_u32_leb(&sec, 0u);
    wb_u8(&sec, 0x60u); wb_u32_leb(&sec, 1u); wb_u8(&sec, MB_WASM_I32); wb_u32_leb(&sec, 1u); wb_u8(&sec, MB_WASM_I64);
    wb_section(&mod, 1u, &sec);
    wb_free(&sec);

    /* Funcs:
     * 0: start_fn () -> ()
     * 1: grow_mem (delta) -> old_pages
     * 2: do_fill (dst, val, len) -> ()
     * 3: do_copy (dst, src, len) -> ()
     * 4: load_u32 (addr) -> i32
     * 5: load_i64_unaligned (addr) -> i64
     * 6: load_oob_overflow (addr) -> i32 (uses memarg offset 16)
     */
    wb_init(&sec);
    wb_u32_leb(&sec, 7u);
    wb_u32_leb(&sec, 0u);
    wb_u32_leb(&sec, 1u);
    wb_u32_leb(&sec, 2u);
    wb_u32_leb(&sec, 2u);
    wb_u32_leb(&sec, 1u);
    wb_u32_leb(&sec, 3u);
    wb_u32_leb(&sec, 1u);
    wb_section(&mod, 3u, &sec);
    wb_free(&sec);

    /* Memory: min 1 page, max 2 pages */
    wb_init(&sec);
    wb_u32_leb(&sec, 1u);
    wb_u8(&sec, 0x01u); wb_u32_leb(&sec, 1u); wb_u32_leb(&sec, 2u);
    wb_section(&mod, 5u, &sec);
    wb_free(&sec);

    /* Global 0: mut i32 = 10 */
    wb_init(&sec);
    wb_u32_leb(&sec, 1u);
    wb_u8(&sec, MB_WASM_I32); wb_u8(&sec, 1u);
    wb_u8(&sec, 0x41u); wb_i32_leb(&sec, 10); wb_u8(&sec, 0x0Bu);
    wb_section(&mod, 6u, &sec);
    wb_free(&sec);

    /* Exports */
    wb_init(&sec);
    wb_u32_leb(&sec, 7u);
    wb_str(&sec, "grow_mem");  wb_u8(&sec, 0u); wb_u32_leb(&sec, 1u);
    wb_str(&sec, "do_fill");   wb_u8(&sec, 0u); wb_u32_leb(&sec, 2u);
    wb_str(&sec, "do_copy");   wb_u8(&sec, 0u); wb_u32_leb(&sec, 3u);
    wb_str(&sec, "load_u32");  wb_u8(&sec, 0u); wb_u32_leb(&sec, 4u);
    wb_str(&sec, "load_i64");  wb_u8(&sec, 0u); wb_u32_leb(&sec, 5u);
    wb_str(&sec, "load_off");  wb_u8(&sec, 0u); wb_u32_leb(&sec, 6u);
    wb_str(&sec, "g0");        wb_u8(&sec, 3u); wb_u32_leb(&sec, 0u);
    wb_section(&mod, 7u, &sec);
    wb_free(&sec);

    /* Start section: func 0 */
    wb_init(&sec);
    wb_u32_leb(&sec, 0u);
    wb_section(&mod, 8u, &sec);
    wb_free(&sec);

    /* Code section */
    wb_init(&sec);
    wb_u32_leb(&sec, 7u);

    /* 0: start_fn: g0 = g0 + 32; store 0x1122334455667788 at addr 3 (unaligned) */
    wb_init(&body);
    wb_u32_leb(&body, 0u);
    wb_u8(&body, 0x23u); wb_u32_leb(&body, 0u);
    wb_u8(&body, 0x41u); wb_i32_leb(&body, 32);
    wb_u8(&body, 0x6Au);
    wb_u8(&body, 0x24u); wb_u32_leb(&body, 0u);
    wb_u8(&body, 0x41u); wb_i32_leb(&body, 3);
    wb_u8(&body, 0x42u); wb_i64_leb(&body, (int64_t)0x1122334455667788ULL);
    wb_u8(&body, 0x37u); wb_u32_leb(&body, 0u); wb_u32_leb(&body, 0u); /* i64.store align=0 off=0 */
    wb_u8(&body, 0x0Bu);
    wb_body_append(&sec, &body);
    wb_free(&body);

    /* 1: grow_mem */
    wb_init(&body);
    wb_u32_leb(&body, 0u);
    wb_u8(&body, 0x20u); wb_u32_leb(&body, 0u);
    wb_u8(&body, 0x40u); wb_u32_leb(&body, 0u);
    wb_u8(&body, 0x0Bu);
    wb_body_append(&sec, &body);
    wb_free(&body);

    /* 2: do_fill */
    wb_init(&body);
    wb_u32_leb(&body, 0u);
    wb_u8(&body, 0x20u); wb_u32_leb(&body, 0u);
    wb_u8(&body, 0x20u); wb_u32_leb(&body, 1u);
    wb_u8(&body, 0x20u); wb_u32_leb(&body, 2u);
    wb_u8(&body, 0xFCu); wb_u32_leb(&body, 11u); wb_u32_leb(&body, 0u);
    wb_u8(&body, 0x0Bu);
    wb_body_append(&sec, &body);
    wb_free(&body);

    /* 3: do_copy */
    wb_init(&body);
    wb_u32_leb(&body, 0u);
    wb_u8(&body, 0x20u); wb_u32_leb(&body, 0u);
    wb_u8(&body, 0x20u); wb_u32_leb(&body, 1u);
    wb_u8(&body, 0x20u); wb_u32_leb(&body, 2u);
    wb_u8(&body, 0xFCu); wb_u32_leb(&body, 10u); wb_u32_leb(&body, 0u); wb_u32_leb(&body, 0u);
    wb_u8(&body, 0x0Bu);
    wb_body_append(&sec, &body);
    wb_free(&body);

    /* 4: load_u32 */
    wb_init(&body);
    wb_u32_leb(&body, 0u);
    wb_u8(&body, 0x20u); wb_u32_leb(&body, 0u);
    wb_u8(&body, 0x28u); wb_u32_leb(&body, 2u); wb_u32_leb(&body, 0u);
    wb_u8(&body, 0x0Bu);
    wb_body_append(&sec, &body);
    wb_free(&body);

    /* 5: load_i64 */
    wb_init(&body);
    wb_u32_leb(&body, 0u);
    wb_u8(&body, 0x20u); wb_u32_leb(&body, 0u);
    wb_u8(&body, 0x29u); wb_u32_leb(&body, 0u); wb_u32_leb(&body, 0u);
    wb_u8(&body, 0x0Bu);
    wb_body_append(&sec, &body);
    wb_free(&body);

    /* 6: load_off (offset = 16) */
    wb_init(&body);
    wb_u32_leb(&body, 0u);
    wb_u8(&body, 0x20u); wb_u32_leb(&body, 0u);
    wb_u8(&body, 0x28u); wb_u32_leb(&body, 2u); wb_u32_leb(&body, 16u);
    wb_u8(&body, 0x0Bu);
    wb_body_append(&sec, &body);
    wb_free(&body);

    wb_section(&mod, 10u, &sec);
    wb_free(&sec);

    /* Active data segment at offset 100: "BLAZE!" */
    wb_init(&sec);
    wb_u32_leb(&sec, 1u);
    wb_u32_leb(&sec, 0u);
    wb_u8(&sec, 0x41u); wb_i32_leb(&sec, 100); wb_u8(&sec, 0x0Bu);
    wb_str(&sec, "BLAZE!");
    wb_section(&mod, 11u, &sec);
    wb_free(&sec);

    CHECK_ERR(mb_wasm_load(mod.data, mod.len, NULL, &m), MB_WASM_OK);
    CHECK_ERR(mb_wasm_instantiate(m, NULL, NULL, &inst), MB_WASM_OK);

    /* Start function mutated global g0 from 10 to 42 */
    CHECK_ERR(mb_wasm_global_get(inst, "g0", &gval), MB_WASM_OK);
    CHECK_EQ_I32(mb_wasm_as_i32(gval), 42);

    /* Unaligned little-endian i64 roundtrip */
    args[0] = mb_wasm_val_i32(3);
    CHECK_ERR(mb_wasm_call(inst, "load_i64", args, 1u, &res, 1u), MB_WASM_OK);
    CHECK_EQ_U64(mb_wasm_as_u64(res), 0x1122334455667788ULL);

    /* Verify exact little-endian byte order in memory */
    CHECK_ERR(mb_wasm_memory_read(inst, 0u, 3ULL, buf, 8u), MB_WASM_OK);
    CHECK(buf[0] == 0x88u && buf[1] == 0x77u && buf[7] == 0x11u);

    /* Active data segment present */
    CHECK_ERR(mb_wasm_memory_read(inst, 0u, 100ULL, buf, 6u), MB_WASM_OK);
    CHECK(memcmp(buf, "BLAZE!", 6u) == 0);

    /* Overlapping memory.copy (memmove semantics) */
    args[0] = mb_wasm_val_i32(102);
    args[1] = mb_wasm_val_i32(100);
    args[2] = mb_wasm_val_i32(6);
    CHECK_ERR(mb_wasm_call(inst, "do_copy", args, 3u, NULL, 0u), MB_WASM_OK);
    CHECK_ERR(mb_wasm_memory_read(inst, 0u, 100ULL, buf, 8u), MB_WASM_OK);
    CHECK(memcmp(buf, "BLBLAZE!", 8u) == 0);

    /* memory.fill */
    args[0] = mb_wasm_val_i32(200);
    args[1] = mb_wasm_val_i32(0x5A);
    args[2] = mb_wasm_val_i32(8);
    CHECK_ERR(mb_wasm_call(inst, "do_fill", args, 3u, NULL, 0u), MB_WASM_OK);
    CHECK_ERR(mb_wasm_memory_read(inst, 0u, 200ULL, buf, 8u), MB_WASM_OK);
    CHECK(buf[0] == 0x5Au && buf[7] == 0x5Au);

    /* OOB load before grow */
    args[0] = mb_wasm_val_i32(65534);
    CHECK_ERR(mb_wasm_call(inst, "load_u32", args, 1u, &res, 1u), MB_WASM_TRAP_MEM_OOB);

    /* Addr + offset wraparound traps cleanly */
    args[0] = mb_wasm_val_u32(0xFFFFFFF8u);
    CHECK_ERR(mb_wasm_call(inst, "load_off", args, 1u, &res, 1u), MB_WASM_TRAP_MEM_OOB);

    /* memory.grow from 1 -> 2 succeeds and returns 1 */
    args[0] = mb_wasm_val_i32(1);
    CHECK_ERR(mb_wasm_call(inst, "grow_mem", args, 1u, &res, 1u), MB_WASM_OK);
    CHECK_EQ_I32(mb_wasm_as_i32(res), 1);

    /* Now address 65534 is in bounds and zero-initialized */
    args[0] = mb_wasm_val_i32(65534);
    CHECK_ERR(mb_wasm_call(inst, "load_u32", args, 1u, &res, 1u), MB_WASM_OK);
    CHECK_EQ_I32(mb_wasm_as_i32(res), 0);

    /* Growing past max=2 returns -1 (does not trap) */
    args[0] = mb_wasm_val_i32(1);
    CHECK_ERR(mb_wasm_call(inst, "grow_mem", args, 1u, &res, 1u), MB_WASM_OK);
    CHECK_EQ_I32(mb_wasm_as_i32(res), -1);

    mb_wasm_instance_free(inst);
    mb_wasm_module_free(m);
    wb_free(&mod);
}

/* =========================================================================
 * Test 4: call_indirect & Structural Type Checking & Table Traps
 * ========================================================================= */

static void test_call_indirect(void) {
    Wb mod, sec, body;
    MbWasmModule *m = NULL;
    MbWasmInstance *inst = NULL;
    MbWasmVal args[3], res;

    wb_init(&mod);
    wb_header(&mod);

    /* Types:
     * 0: (i32, i32) -> (i32)
     * 1: (i32, i32) -> (i32)  (duplicate signature -> tests structural equality!)
     * 2: (i32) -> (i32)       (incompatible signature)
     * 3: (i32, i32, i32) -> (i32)  (dispatch(slot, a, b))
     */
    wb_init(&sec);
    wb_u32_leb(&sec, 4u);
    wb_u8(&sec, 0x60u); wb_u32_leb(&sec, 2u); wb_u8(&sec, MB_WASM_I32); wb_u8(&sec, MB_WASM_I32); wb_u32_leb(&sec, 1u); wb_u8(&sec, MB_WASM_I32);
    wb_u8(&sec, 0x60u); wb_u32_leb(&sec, 2u); wb_u8(&sec, MB_WASM_I32); wb_u8(&sec, MB_WASM_I32); wb_u32_leb(&sec, 1u); wb_u8(&sec, MB_WASM_I32);
    wb_u8(&sec, 0x60u); wb_u32_leb(&sec, 1u); wb_u8(&sec, MB_WASM_I32); wb_u32_leb(&sec, 1u); wb_u8(&sec, MB_WASM_I32);
    wb_u8(&sec, 0x60u); wb_u32_leb(&sec, 3u); wb_u8(&sec, MB_WASM_I32); wb_u8(&sec, MB_WASM_I32); wb_u8(&sec, MB_WASM_I32); wb_u32_leb(&sec, 1u); wb_u8(&sec, MB_WASM_I32);
    wb_section(&mod, 1u, &sec);
    wb_free(&sec);

    /* Funcs: 0=add(type 0), 1=mul(type 1), 2=neg(type 2), 3=dispatch(type 3) */
    wb_init(&sec);
    wb_u32_leb(&sec, 4u);
    wb_u32_leb(&sec, 0u);
    wb_u32_leb(&sec, 1u);
    wb_u32_leb(&sec, 2u);
    wb_u32_leb(&sec, 3u);
    wb_section(&mod, 3u, &sec);
    wb_free(&sec);

    /* Table 0: funcref, min=4, max=4 */
    wb_init(&sec);
    wb_u32_leb(&sec, 1u);
    wb_u8(&sec, MB_WASM_FUNCREF);
    wb_u8(&sec, 0x01u); wb_u32_leb(&sec, 4u); wb_u32_leb(&sec, 4u);
    wb_section(&mod, 4u, &sec);
    wb_free(&sec);

    /* Export dispatch */
    wb_init(&sec);
    wb_u32_leb(&sec, 1u);
    wb_str(&sec, "dispatch"); wb_u8(&sec, 0u); wb_u32_leb(&sec, 3u);
    wb_section(&mod, 7u, &sec);
    wb_free(&sec);

    /* Element section: slots 0=add(0), 1=mul(1), 2=neg(2); slot 3 left null */
    wb_init(&sec);
    wb_u32_leb(&sec, 1u);
    wb_u32_leb(&sec, 0u); /* active table 0 */
    wb_u8(&sec, 0x41u); wb_i32_leb(&sec, 0); wb_u8(&sec, 0x0Bu);
    wb_u32_leb(&sec, 3u);
    wb_u32_leb(&sec, 0u);
    wb_u32_leb(&sec, 1u);
    wb_u32_leb(&sec, 2u);
    wb_section(&mod, 9u, &sec);
    wb_free(&sec);

    /* Code */
    wb_init(&sec);
    wb_u32_leb(&sec, 4u);

    /* 0: add */
    wb_init(&body); wb_u32_leb(&body, 0u);
    wb_u8(&body, 0x20u); wb_u32_leb(&body, 0u);
    wb_u8(&body, 0x20u); wb_u32_leb(&body, 1u);
    wb_u8(&body, 0x6Au); wb_u8(&body, 0x0Bu);
    wb_body_append(&sec, &body); wb_free(&body);

    /* 1: mul */
    wb_init(&body); wb_u32_leb(&body, 0u);
    wb_u8(&body, 0x20u); wb_u32_leb(&body, 0u);
    wb_u8(&body, 0x20u); wb_u32_leb(&body, 1u);
    wb_u8(&body, 0x6Cu); wb_u8(&body, 0x0Bu);
    wb_body_append(&sec, &body); wb_free(&body);

    /* 2: neg */
    wb_init(&body); wb_u32_leb(&body, 0u);
    wb_u8(&body, 0x41u); wb_i32_leb(&body, 0);
    wb_u8(&body, 0x20u); wb_u32_leb(&body, 0u);
    wb_u8(&body, 0x6Bu); wb_u8(&body, 0x0Bu);
    wb_body_append(&sec, &body); wb_free(&body);

    /* 3: dispatch(slot, a, b) -> call_indirect type 0 table 0 (a, b, slot) */
    wb_init(&body); wb_u32_leb(&body, 0u);
    wb_u8(&body, 0x20u); wb_u32_leb(&body, 1u);
    wb_u8(&body, 0x20u); wb_u32_leb(&body, 2u);
    wb_u8(&body, 0x20u); wb_u32_leb(&body, 0u);
    wb_u8(&body, 0x11u); wb_u32_leb(&body, 0u); wb_u32_leb(&body, 0u);
    wb_u8(&body, 0x0Bu);
    wb_body_append(&sec, &body); wb_free(&body);

    wb_section(&mod, 10u, &sec);
    wb_free(&sec);

    CHECK_ERR(mb_wasm_load(mod.data, mod.len, NULL, &m), MB_WASM_OK);
    CHECK_ERR(mb_wasm_instantiate(m, NULL, NULL, &inst), MB_WASM_OK);

    /* slot 0 -> add(7, 6) = 13 */
    args[0] = mb_wasm_val_i32(0); args[1] = mb_wasm_val_i32(7); args[2] = mb_wasm_val_i32(6);
    CHECK_ERR(mb_wasm_call(inst, "dispatch", args, 3u, &res, 1u), MB_WASM_OK);
    CHECK_EQ_I32(mb_wasm_as_i32(res), 13);

    /* slot 1 -> mul(7, 6) = 42 (distinct type idx 1 matches type idx 0 structurally!) */
    args[0] = mb_wasm_val_i32(1);
    CHECK_ERR(mb_wasm_call(inst, "dispatch", args, 3u, &res, 1u), MB_WASM_OK);
    CHECK_EQ_I32(mb_wasm_as_i32(res), 42);

    /* slot 2 -> wrong signature traps */
    args[0] = mb_wasm_val_i32(2);
    CHECK_ERR(mb_wasm_call(inst, "dispatch", args, 3u, &res, 1u), MB_WASM_TRAP_INDIRECT_TYPE);

    /* slot 3 -> uninitialized null slot traps */
    args[0] = mb_wasm_val_i32(3);
    CHECK_ERR(mb_wasm_call(inst, "dispatch", args, 3u, &res, 1u), MB_WASM_TRAP_UNINIT_ELEM);

    /* slot 9 -> OOB traps */
    args[0] = mb_wasm_val_i32(9);
    CHECK_ERR(mb_wasm_call(inst, "dispatch", args, 3u, &res, 1u), MB_WASM_TRAP_TABLE_OOB);

    mb_wasm_instance_free(inst);
    mb_wasm_module_free(m);
    wb_free(&mod);
}

/* =========================================================================
 * Test 5: i32/i64 Edge Cases (INT_MIN/-1, div0, shifts, clz/ctz/popcnt, sext)
 * ========================================================================= */

static void test_i32_i64_edge_cases(void) {
    Wb mod, sec, body;
    MbWasmModule *m = NULL;
    MbWasmInstance *inst = NULL;
    MbWasmVal a[2], res;

    wb_init(&mod);
    wb_header(&mod);

    /* Types:
     * 0: (i32, i32) -> (i32)
     * 1: (i32) -> (i32)
     * 2: (i64, i64) -> (i64)
     * 3: (i64) -> (i64)
     */
    wb_init(&sec);
    wb_u32_leb(&sec, 4u);
    wb_u8(&sec, 0x60u); wb_u32_leb(&sec, 2u); wb_u8(&sec, MB_WASM_I32); wb_u8(&sec, MB_WASM_I32); wb_u32_leb(&sec, 1u); wb_u8(&sec, MB_WASM_I32);
    wb_u8(&sec, 0x60u); wb_u32_leb(&sec, 1u); wb_u8(&sec, MB_WASM_I32); wb_u32_leb(&sec, 1u); wb_u8(&sec, MB_WASM_I32);
    wb_u8(&sec, 0x60u); wb_u32_leb(&sec, 2u); wb_u8(&sec, MB_WASM_I64); wb_u8(&sec, MB_WASM_I64); wb_u32_leb(&sec, 1u); wb_u8(&sec, MB_WASM_I64);
    wb_u8(&sec, 0x60u); wb_u32_leb(&sec, 1u); wb_u8(&sec, MB_WASM_I64); wb_u32_leb(&sec, 1u); wb_u8(&sec, MB_WASM_I64);
    wb_section(&mod, 1u, &sec);
    wb_free(&sec);

    /* 16 functions covering edge ops */
    {
        static const uint32_t ftypes[16] = {
            0u, 0u, 0u, 0u, 0u, 0u, 1u, 1u,
            1u, 1u, 2u, 2u, 2u, 2u, 3u, 3u
        };
        static const char *const fnames[16] = {
            "i32_div_s", "i32_rem_s", "i32_shl", "i32_shr_s",
            "i32_rotl", "i32_rotr", "i32_clz", "i32_ctz",
            "i32_popcnt", "i32_ext8", "i64_div_s", "i64_rem_s",
            "i64_shr_s", "i64_rotl", "i64_clz", "i64_ext32"
        };
        static const uint8_t fops[16] = {
            0x6Du, 0x6Fu, 0x74u, 0x75u,
            0x77u, 0x78u, 0x67u, 0x68u,
            0x69u, 0xC0u, 0x7Fu, 0x81u,
            0x87u, 0x89u, 0x79u, 0xC4u
        };
        uint32_t i;

        wb_init(&sec);
        wb_u32_leb(&sec, 16u);
        for (i = 0u; i < 16u; i++) wb_u32_leb(&sec, ftypes[i]);
        wb_section(&mod, 3u, &sec);
        wb_free(&sec);

        wb_init(&sec);
        wb_u32_leb(&sec, 16u);
        for (i = 0u; i < 16u; i++) {
            wb_str(&sec, fnames[i]); wb_u8(&sec, 0u); wb_u32_leb(&sec, i);
        }
        wb_section(&mod, 7u, &sec);
        wb_free(&sec);

        wb_init(&sec);
        wb_u32_leb(&sec, 16u);
        for (i = 0u; i < 16u; i++) {
            wb_init(&body);
            wb_u32_leb(&body, 0u);
            wb_u8(&body, 0x20u); wb_u32_leb(&body, 0u);
            if (ftypes[i] == 0u || ftypes[i] == 2u) {
                wb_u8(&body, 0x20u); wb_u32_leb(&body, 1u);
            }
            wb_u8(&body, fops[i]);
            wb_u8(&body, 0x0Bu);
            wb_body_append(&sec, &body);
            wb_free(&body);
        }
        wb_section(&mod, 10u, &sec);
        wb_free(&sec);
    }

    CHECK_ERR(mb_wasm_load(mod.data, mod.len, NULL, &m), MB_WASM_OK);
    CHECK_ERR(mb_wasm_instantiate(m, NULL, NULL, &inst), MB_WASM_OK);

    /* i32 INT_MIN / -1 traps; INT_MIN % -1 == 0; div by 0 traps */
    a[0] = mb_wasm_val_u32(0x80000000u); a[1] = mb_wasm_val_i32(-1);
    CHECK_ERR(mb_wasm_call(inst, "i32_div_s", a, 2u, &res, 1u), MB_WASM_TRAP_INT_OVERFLOW);
    CHECK_ERR(mb_wasm_call(inst, "i32_rem_s", a, 2u, &res, 1u), MB_WASM_OK);
    CHECK_EQ_I32(mb_wasm_as_i32(res), 0);
    a[1] = mb_wasm_val_i32(0);
    CHECK_ERR(mb_wasm_call(inst, "i32_div_s", a, 2u, &res, 1u), MB_WASM_TRAP_DIV_BY_ZERO);
    CHECK_ERR(mb_wasm_call(inst, "i32_rem_s", a, 2u, &res, 1u), MB_WASM_TRAP_DIV_BY_ZERO);

    /* i64 INT64_MIN / -1 traps; INT64_MIN % -1 == 0; div by 0 traps */
    a[0] = mb_wasm_val_u64(0x8000000000000000ULL); a[1] = mb_wasm_val_i64(-1);
    CHECK_ERR(mb_wasm_call(inst, "i64_div_s", a, 2u, &res, 1u), MB_WASM_TRAP_INT_OVERFLOW);
    CHECK_ERR(mb_wasm_call(inst, "i64_rem_s", a, 2u, &res, 1u), MB_WASM_OK);
    CHECK_EQ_I64(mb_wasm_as_i64(res), 0);
    a[1] = mb_wasm_val_i64(0);
    CHECK_ERR(mb_wasm_call(inst, "i64_div_s", a, 2u, &res, 1u), MB_WASM_TRAP_DIV_BY_ZERO);

    /* Shifts masked mod 32 / 64 & arithmetic right shift on negative values */
    a[0] = mb_wasm_val_u32(1u); a[1] = mb_wasm_val_u32(33u);
    CHECK_ERR(mb_wasm_call(inst, "i32_shl", a, 2u, &res, 1u), MB_WASM_OK);
    CHECK_EQ_U64(mb_wasm_as_u32(res), 2u);

    a[0] = mb_wasm_val_i32(-16); a[1] = mb_wasm_val_u32(34u); /* 34 mod 32 = 2 */
    CHECK_ERR(mb_wasm_call(inst, "i32_shr_s", a, 2u, &res, 1u), MB_WASM_OK);
    CHECK_EQ_I32(mb_wasm_as_i32(res), -4);

    a[0] = mb_wasm_val_u32(0x12345678u); a[1] = mb_wasm_val_u32(0u);
    CHECK_ERR(mb_wasm_call(inst, "i32_rotl", a, 2u, &res, 1u), MB_WASM_OK);
    CHECK_EQ_U64(mb_wasm_as_u32(res), 0x12345678u);

    a[1] = mb_wasm_val_u32(8u);
    CHECK_ERR(mb_wasm_call(inst, "i32_rotl", a, 2u, &res, 1u), MB_WASM_OK);
    CHECK_EQ_U64(mb_wasm_as_u32(res), 0x34567812u);
    CHECK_ERR(mb_wasm_call(inst, "i32_rotr", a, 2u, &res, 1u), MB_WASM_OK);
    CHECK_EQ_U64(mb_wasm_as_u32(res), 0x78123456u);

    a[0] = mb_wasm_val_i64(-1024); a[1] = mb_wasm_val_u64(67ULL); /* 67 mod 64 = 3 */
    CHECK_ERR(mb_wasm_call(inst, "i64_shr_s", a, 2u, &res, 1u), MB_WASM_OK);
    CHECK_EQ_I64(mb_wasm_as_i64(res), -128);

    a[0] = mb_wasm_val_u64(0x0123456789ABCDEFULL); a[1] = mb_wasm_val_u64(64ULL);
    CHECK_ERR(mb_wasm_call(inst, "i64_rotl", a, 2u, &res, 1u), MB_WASM_OK);
    CHECK_EQ_U64(mb_wasm_as_u64(res), 0x0123456789ABCDEFULL);

    /* clz / ctz / popcnt */
    a[0] = mb_wasm_val_u32(0u);
    CHECK_ERR(mb_wasm_call(inst, "i32_clz", a, 1u, &res, 1u), MB_WASM_OK);
    CHECK_EQ_U64(mb_wasm_as_u32(res), 32u);
    CHECK_ERR(mb_wasm_call(inst, "i32_ctz", a, 1u, &res, 1u), MB_WASM_OK);
    CHECK_EQ_U64(mb_wasm_as_u32(res), 32u);

    a[0] = mb_wasm_val_u32(0x00108000u);
    CHECK_ERR(mb_wasm_call(inst, "i32_clz", a, 1u, &res, 1u), MB_WASM_OK);
    CHECK_EQ_U64(mb_wasm_as_u32(res), 11u);
    CHECK_ERR(mb_wasm_call(inst, "i32_ctz", a, 1u, &res, 1u), MB_WASM_OK);
    CHECK_EQ_U64(mb_wasm_as_u32(res), 15u);
    CHECK_ERR(mb_wasm_call(inst, "i32_popcnt", a, 1u, &res, 1u), MB_WASM_OK);
    CHECK_EQ_U64(mb_wasm_as_u32(res), 2u);

    a[0] = mb_wasm_val_u64(0x0000000100000000ULL);
    CHECK_ERR(mb_wasm_call(inst, "i64_clz", a, 1u, &res, 1u), MB_WASM_OK);
    CHECK_EQ_U64(mb_wasm_as_u64(res), 31ULL);

    /* Sign extension */
    a[0] = mb_wasm_val_u32(0x00000080u);
    CHECK_ERR(mb_wasm_call(inst, "i32_ext8", a, 1u, &res, 1u), MB_WASM_OK);
    CHECK_EQ_I32(mb_wasm_as_i32(res), -128);

    a[0] = mb_wasm_val_u64(0x0000000080000001ULL);
    CHECK_ERR(mb_wasm_call(inst, "i64_ext32", a, 1u, &res, 1u), MB_WASM_OK);
    CHECK_EQ_U64(mb_wasm_as_u64(res), 0xFFFFFFFF80000001ULL);

    mb_wasm_instance_free(inst);
    mb_wasm_module_free(m);
    wb_free(&mod);
}

/* =========================================================================
 * Test 6: Deterministic f32/f64 Ops & Canonical NaN Normalization
 * ========================================================================= */

static void test_float_determinism_and_canon_nan(void) {
    Wb mod, sec, body;
    MbWasmModule *m = NULL;
    MbWasmInstance *inst = NULL;
    MbWasmVal a[2], res;

    wb_init(&mod);
    wb_header(&mod);

    /* Types: 0=(f32,f32)->f32, 1=(f64)->f64, 2=(f64)->i32, 3=()->f32, 4=()->f64 */
    wb_init(&sec);
    wb_u32_leb(&sec, 5u);
    wb_u8(&sec, 0x60u); wb_u32_leb(&sec, 2u); wb_u8(&sec, MB_WASM_F32); wb_u8(&sec, MB_WASM_F32); wb_u32_leb(&sec, 1u); wb_u8(&sec, MB_WASM_F32);
    wb_u8(&sec, 0x60u); wb_u32_leb(&sec, 1u); wb_u8(&sec, MB_WASM_F64); wb_u32_leb(&sec, 1u); wb_u8(&sec, MB_WASM_F64);
    wb_u8(&sec, 0x60u); wb_u32_leb(&sec, 1u); wb_u8(&sec, MB_WASM_F64); wb_u32_leb(&sec, 1u); wb_u8(&sec, MB_WASM_I32);
    wb_u8(&sec, 0x60u); wb_u32_leb(&sec, 0u); wb_u32_leb(&sec, 1u); wb_u8(&sec, MB_WASM_F32);
    wb_u8(&sec, 0x60u); wb_u32_leb(&sec, 0u); wb_u32_leb(&sec, 1u); wb_u8(&sec, MB_WASM_F64);
    wb_section(&mod, 1u, &sec);
    wb_free(&sec);

    /* 7 funcs: f32_add, f64_sqrt, f64_nearest, f64_trunc_u, f64_trunc_sat_u, f32_const_sqrt, f64_const_min */
    wb_init(&sec);
    wb_u32_leb(&sec, 7u);
    wb_u32_leb(&sec, 0u);
    wb_u32_leb(&sec, 1u);
    wb_u32_leb(&sec, 1u);
    wb_u32_leb(&sec, 2u);
    wb_u32_leb(&sec, 2u);
    wb_u32_leb(&sec, 3u);
    wb_u32_leb(&sec, 4u);
    wb_section(&mod, 3u, &sec);
    wb_free(&sec);

    wb_init(&sec);
    wb_u32_leb(&sec, 7u);
    wb_str(&sec, "f32_add");         wb_u8(&sec, 0u); wb_u32_leb(&sec, 0u);
    wb_str(&sec, "f64_sqrt");        wb_u8(&sec, 0u); wb_u32_leb(&sec, 1u);
    wb_str(&sec, "f64_nearest");     wb_u8(&sec, 0u); wb_u32_leb(&sec, 2u);
    wb_str(&sec, "f64_trunc_u");     wb_u8(&sec, 0u); wb_u32_leb(&sec, 3u);
    wb_str(&sec, "f64_trunc_sat_u"); wb_u8(&sec, 0u); wb_u32_leb(&sec, 4u);
    wb_str(&sec, "f32_const_sqrt");  wb_u8(&sec, 0u); wb_u32_leb(&sec, 5u);
    wb_str(&sec, "f64_const_min");   wb_u8(&sec, 0u); wb_u32_leb(&sec, 6u);
    wb_section(&mod, 7u, &sec);
    wb_free(&sec);

    wb_init(&sec);
    wb_u32_leb(&sec, 7u);

    wb_init(&body); wb_u32_leb(&body, 0u);
    wb_u8(&body, 0x20u); wb_u32_leb(&body, 0u);
    wb_u8(&body, 0x20u); wb_u32_leb(&body, 1u);
    wb_u8(&body, 0x92u); wb_u8(&body, 0x0Bu);
    wb_body_append(&sec, &body); wb_free(&body);

    wb_init(&body); wb_u32_leb(&body, 0u);
    wb_u8(&body, 0x20u); wb_u32_leb(&body, 0u);
    wb_u8(&body, 0x9Fu); wb_u8(&body, 0x0Bu);
    wb_body_append(&sec, &body); wb_free(&body);

    wb_init(&body); wb_u32_leb(&body, 0u);
    wb_u8(&body, 0x20u); wb_u32_leb(&body, 0u);
    wb_u8(&body, 0x9Eu); wb_u8(&body, 0x0Bu);
    wb_body_append(&sec, &body); wb_free(&body);

    wb_init(&body); wb_u32_leb(&body, 0u);
    wb_u8(&body, 0x20u); wb_u32_leb(&body, 0u);
    wb_u8(&body, 0xABu); wb_u8(&body, 0x0Bu);
    wb_body_append(&sec, &body); wb_free(&body);

    wb_init(&body); wb_u32_leb(&body, 0u);
    wb_u8(&body, 0x20u); wb_u32_leb(&body, 0u);
    wb_u8(&body, 0xFCu); wb_u32_leb(&body, 3u); wb_u8(&body, 0x0Bu);
    wb_body_append(&sec, &body); wb_free(&body);

    /* f32.const 9.0f (0x41100000); f32.sqrt -> 3.0f (0x40400000) */
    wb_init(&body); wb_u32_leb(&body, 0u);
    wb_f32_const(&body, 0x41100000u);
    wb_u8(&body, 0x91u); wb_u8(&body, 0x0Bu);
    wb_body_append(&sec, &body); wb_free(&body);

    /* f64.const +0.0; f64.const -0.0; f64.min -> -0.0 */
    wb_init(&body); wb_u32_leb(&body, 0u);
    wb_f64_const(&body, 0x0000000000000000ULL);
    wb_f64_const(&body, 0x8000000000000000ULL);
    wb_u8(&body, 0xA4u); wb_u8(&body, 0x0Bu);
    wb_body_append(&sec, &body); wb_free(&body);

    wb_section(&mod, 10u, &sec);
    wb_free(&sec);

    CHECK_ERR(mb_wasm_load(mod.data, mod.len, NULL, &m), MB_WASM_OK);
    CHECK_ERR(mb_wasm_instantiate(m, NULL, NULL, &inst), MB_WASM_OK);

    /* Non-canonical negative NaN payload normalizes to canonical 0x7FC00000 */
    a[0].type = MB_WASM_F32; a[0].raw = 0xFFC12345ULL;
    a[1] = mb_wasm_val_f32(1.0f);
    CHECK_ERR(mb_wasm_call(inst, "f32_add", a, 2u, &res, 1u), MB_WASM_OK);
    CHECK_EQ_U64(res.raw, 0x7FC00000ULL);

    /* Exact IEEE-754 bit-for-bit f64.sqrt(2.0) == 0x3FF6A09E667F3BCD */
    a[0] = mb_wasm_val_f64(2.0);
    CHECK_ERR(mb_wasm_call(inst, "f64_sqrt", a, 1u, &res, 1u), MB_WASM_OK);
    CHECK_EQ_U64(res.raw, 0x3FF6A09E667F3BCDULL);

    /* sqrt(-0.0) == -0.0; sqrt(-1.0) == canonical f64 NaN */
    a[0].type = MB_WASM_F64; a[0].raw = 0x8000000000000000ULL;
    CHECK_ERR(mb_wasm_call(inst, "f64_sqrt", a, 1u, &res, 1u), MB_WASM_OK);
    CHECK_EQ_U64(res.raw, 0x8000000000000000ULL);

    a[0] = mb_wasm_val_f64(-1.0);
    CHECK_ERR(mb_wasm_call(inst, "f64_sqrt", a, 1u, &res, 1u), MB_WASM_OK);
    CHECK_EQ_U64(res.raw, 0x7FF8000000000000ULL);

    /* nearest ties-to-even: 2.5 -> 2.0, 3.5 -> 4.0 */
    a[0] = mb_wasm_val_f64(2.5);
    CHECK_ERR(mb_wasm_call(inst, "f64_nearest", a, 1u, &res, 1u), MB_WASM_OK);
    CHECK(mb_wasm_as_f64(res) == 2.0);
    a[0] = mb_wasm_val_f64(3.5);
    CHECK_ERR(mb_wasm_call(inst, "f64_nearest", a, 1u, &res, 1u), MB_WASM_OK);
    CHECK(mb_wasm_as_f64(res) == 4.0);

    /* trunc_u(-0.5) == 0; trunc_u(-1.0) traps; trunc_sat_u(NaN) == 0 */
    a[0] = mb_wasm_val_f64(-0.5);
    CHECK_ERR(mb_wasm_call(inst, "f64_trunc_u", a, 1u, &res, 1u), MB_WASM_OK);
    CHECK_EQ_U64(mb_wasm_as_u32(res), 0u);
    a[0] = mb_wasm_val_f64(-1.0);
    CHECK_ERR(mb_wasm_call(inst, "f64_trunc_u", a, 1u, &res, 1u), MB_WASM_TRAP_INT_OVERFLOW);
    a[0].type = MB_WASM_F64; a[0].raw = 0x7FF8000000000001ULL;
    CHECK_ERR(mb_wasm_call(inst, "f64_trunc_sat_u", a, 1u, &res, 1u), MB_WASM_OK);
    CHECK_EQ_U64(mb_wasm_as_u32(res), 0u);

    /* f32.const + f32.sqrt(9.0f) == 3.0f (0x40400000) */
    CHECK_ERR(mb_wasm_call(inst, "f32_const_sqrt", NULL, 0u, &res, 1u), MB_WASM_OK);
    CHECK_EQ_U64(res.raw, 0x40400000ULL);

    /* f64.min(+0.0, -0.0) == -0.0 (0x8000000000000000) */
    CHECK_ERR(mb_wasm_call(inst, "f64_const_min", NULL, 0u, &res, 1u), MB_WASM_OK);
    CHECK_EQ_U64(res.raw, 0x8000000000000000ULL);

    mb_wasm_instance_free(inst);
    mb_wasm_module_free(m);
    wb_free(&mod);
}

/* =========================================================================
 * Test 7: Sans-IO Deterministic Host (WASI fd_write, args, path_open, proc_exit)
 *         + Ambient WASI Rejection (clock_time_get / random_get)
 * ========================================================================= */

typedef struct FakeHostCtx {
    char stdout_buf[256];
    size_t stdout_len;
    const char *stdin_data;
    size_t stdin_pos;
    size_t stdin_len;
    const char *const *argv;
    uint32_t argc;
    char opened_path[64];
    uint32_t exit_code;
    bool exited;
} FakeHostCtx;

static MbWasmErrno fake_args_get(void *ctx, uint32_t *out_argc, const char *const **out_argv) {
    FakeHostCtx *h = (FakeHostCtx *)ctx;
    *out_argc = h->argc;
    *out_argv = h->argv;
    return MB_WASM_ESUCCESS;
}

static MbWasmErrno fake_fd_write(void *ctx, uint32_t fd, const uint8_t *buf,
                                 size_t len, size_t *out_nwritten) {
    FakeHostCtx *h = (FakeHostCtx *)ctx;
    if (fd != 1u) return MB_WASM_EBADF;
    if (h->stdout_len + len > sizeof(h->stdout_buf)) return MB_WASM_EIO;
    memcpy(h->stdout_buf + h->stdout_len, buf, len);
    h->stdout_len += len;
    *out_nwritten = len;
    return MB_WASM_ESUCCESS;
}

static MbWasmErrno fake_fd_read(void *ctx, uint32_t fd, uint8_t *buf,
                                size_t len, size_t *out_nread) {
    FakeHostCtx *h = (FakeHostCtx *)ctx;
    size_t rem, take;
    if (fd != 0u) return MB_WASM_EBADF;
    rem = h->stdin_len - h->stdin_pos;
    take = (len < rem) ? len : rem;
    if (take > 0u) {
        memcpy(buf, h->stdin_data + h->stdin_pos, take);
        h->stdin_pos += take;
    }
    *out_nread = take;
    return MB_WASM_ESUCCESS;
}

static MbWasmErrno fake_path_open(void *ctx, uint32_t dirfd, uint32_t dirflags,
                                  const char *path, size_t path_len,
                                  uint32_t oflags, uint64_t rbase, uint64_t rinh,
                                  uint32_t fdflags, uint32_t *out_fd) {
    FakeHostCtx *h = (FakeHostCtx *)ctx;
    (void)dirfd; (void)dirflags; (void)oflags; (void)rbase; (void)rinh; (void)fdflags;
    if (path_len >= sizeof(h->opened_path)) return MB_WASM_EINVAL;
    memcpy(h->opened_path, path, path_len);
    h->opened_path[path_len] = '\0';
    *out_fd = 7u;
    return MB_WASM_ESUCCESS;
}

static void fake_proc_exit(void *ctx, uint32_t code) {
    FakeHostCtx *h = (FakeHostCtx *)ctx;
    h->exited = true;
    h->exit_code = code;
}

static MbWasmErr fake_custom_import(void *ctx, MbWasmInstance *inst,
                                    const char *mod_name, const char *field_name,
                                    const MbWasmVal *args, uint32_t nargs,
                                    MbWasmVal *results, uint32_t nresults) {
    (void)ctx; (void)inst;
    if (strcmp(mod_name, "seed") == 0 && strcmp(field_name, "add_magic") == 0
        && nargs == 1u && nresults == 1u) {
        results[0] = mb_wasm_val_i32(mb_wasm_as_i32(args[0]) + 1000);
        return MB_WASM_OK;
    }
    return MB_WASM_TRAP_HOST_ERROR;
}

static void test_sansio_wasi_host(void) {
    Wb mod, sec, body;
    MbWasmModule *m = NULL;
    MbWasmInstance *inst = NULL;
    FakeHostCtx hctx;
    MbWasmHost host;
    static const char *const k_argv[2] = {"blaze-seed", "--check"};
    uint8_t mem_check[64];

    memset(&hctx, 0, sizeof(hctx));
    hctx.stdin_data = "SEED-IN";
    hctx.stdin_len = 7u;
    hctx.argv = k_argv;
    hctx.argc = 2u;

    memset(&host, 0, sizeof(host));
    host.ctx = &hctx;
    host.args_get = fake_args_get;
    host.fd_write = fake_fd_write;
    host.fd_read = fake_fd_read;
    host.path_open = fake_path_open;
    host.proc_exit = fake_proc_exit;

    wb_init(&mod);
    wb_header(&mod);

    /* Types:
     * 0: (i32, i32, i32, i32) -> (i32)    [fd_write, fd_read]
     * 1: (i32, i32) -> (i32)              [args_sizes_get, args_get]
     * 2: (i32, i32, i32, i32, i32, i64, i64, i32, i32) -> (i32) [path_open]
     * 3: (i32) -> ()                      [proc_exit]
     * 4: () -> ()                         [_start]
     */
    wb_init(&sec);
    wb_u32_leb(&sec, 5u);
    wb_u8(&sec, 0x60u); wb_u32_leb(&sec, 4u);
    wb_u8(&sec, MB_WASM_I32); wb_u8(&sec, MB_WASM_I32); wb_u8(&sec, MB_WASM_I32); wb_u8(&sec, MB_WASM_I32);
    wb_u32_leb(&sec, 1u); wb_u8(&sec, MB_WASM_I32);

    wb_u8(&sec, 0x60u); wb_u32_leb(&sec, 2u);
    wb_u8(&sec, MB_WASM_I32); wb_u8(&sec, MB_WASM_I32);
    wb_u32_leb(&sec, 1u); wb_u8(&sec, MB_WASM_I32);

    wb_u8(&sec, 0x60u); wb_u32_leb(&sec, 9u);
    wb_u8(&sec, MB_WASM_I32); wb_u8(&sec, MB_WASM_I32); wb_u8(&sec, MB_WASM_I32);
    wb_u8(&sec, MB_WASM_I32); wb_u8(&sec, MB_WASM_I32); wb_u8(&sec, MB_WASM_I64);
    wb_u8(&sec, MB_WASM_I64); wb_u8(&sec, MB_WASM_I32); wb_u8(&sec, MB_WASM_I32);
    wb_u32_leb(&sec, 1u); wb_u8(&sec, MB_WASM_I32);

    wb_u8(&sec, 0x60u); wb_u32_leb(&sec, 1u); wb_u8(&sec, MB_WASM_I32); wb_u32_leb(&sec, 0u);
    wb_u8(&sec, 0x60u); wb_u32_leb(&sec, 0u); wb_u32_leb(&sec, 0u);
    wb_section(&mod, 1u, &sec);
    wb_free(&sec);

    /* Imports (func indices 0..5) */
    wb_init(&sec);
    wb_u32_leb(&sec, 6u);
    wb_str(&sec, "wasi_snapshot_preview1"); wb_str(&sec, "fd_write");       wb_u8(&sec, 0u); wb_u32_leb(&sec, 0u);
    wb_str(&sec, "wasi_snapshot_preview1"); wb_str(&sec, "fd_read");        wb_u8(&sec, 0u); wb_u32_leb(&sec, 0u);
    wb_str(&sec, "wasi_snapshot_preview1"); wb_str(&sec, "args_sizes_get"); wb_u8(&sec, 0u); wb_u32_leb(&sec, 1u);
    wb_str(&sec, "wasi_snapshot_preview1"); wb_str(&sec, "args_get");       wb_u8(&sec, 0u); wb_u32_leb(&sec, 1u);
    wb_str(&sec, "wasi_snapshot_preview1"); wb_str(&sec, "path_open");      wb_u8(&sec, 0u); wb_u32_leb(&sec, 2u);
    wb_str(&sec, "wasi_snapshot_preview1"); wb_str(&sec, "proc_exit");      wb_u8(&sec, 0u); wb_u32_leb(&sec, 3u);
    wb_section(&mod, 2u, &sec);
    wb_free(&sec);

    /* Defined func 6: _start (type 4) */
    wb_init(&sec);
    wb_u32_leb(&sec, 1u);
    wb_u32_leb(&sec, 4u);
    wb_section(&mod, 3u, &sec);
    wb_free(&sec);

    /* Memory 0: 1 page */
    wb_init(&sec);
    wb_u32_leb(&sec, 1u);
    wb_u8(&sec, 0x00u); wb_u32_leb(&sec, 1u);
    wb_section(&mod, 5u, &sec);
    wb_free(&sec);

    /* Export _start */
    wb_init(&sec);
    wb_u32_leb(&sec, 1u);
    wb_str(&sec, "_start"); wb_u8(&sec, 0u); wb_u32_leb(&sec, 6u);
    wb_section(&mod, 7u, &sec);
    wb_free(&sec);

    /* Code for _start:
     * Memory layout:
     *   0..15:   2 iovecs for fd_write: [100, 6] ("hello ") and [106, 5] ("seed\n")
     *   16..19:  nwritten
     *   24..31:  1 iovec for fd_read: [200, 16]
     *   32..35:  nread
     *   40..43:  argc, 44..47: argv_buf_size
     *   64..71:  argv ptrs, 300..363: argv buf
     *   120..128: "main.rs"
     *   400..403: opened_fd
     */
    wb_init(&sec);
    wb_u32_leb(&sec, 1u);

    wb_init(&body);
    wb_u32_leb(&body, 0u);

    /* fd_write(1, 0, 2, 16) */
    wb_u8(&body, 0x41u); wb_i32_leb(&body, 1);
    wb_u8(&body, 0x41u); wb_i32_leb(&body, 0);
    wb_u8(&body, 0x41u); wb_i32_leb(&body, 2);
    wb_u8(&body, 0x41u); wb_i32_leb(&body, 16);
    wb_u8(&body, 0x10u); wb_u32_leb(&body, 0u);
    wb_u8(&body, 0x1Au); /* drop errno */

    /* fd_read(0, 24, 1, 32) */
    wb_u8(&body, 0x41u); wb_i32_leb(&body, 0);
    wb_u8(&body, 0x41u); wb_i32_leb(&body, 24);
    wb_u8(&body, 0x41u); wb_i32_leb(&body, 1);
    wb_u8(&body, 0x41u); wb_i32_leb(&body, 32);
    wb_u8(&body, 0x10u); wb_u32_leb(&body, 1u);
    wb_u8(&body, 0x1Au);

    /* args_sizes_get(40, 44) & args_get(64, 300) */
    wb_u8(&body, 0x41u); wb_i32_leb(&body, 40);
    wb_u8(&body, 0x41u); wb_i32_leb(&body, 44);
    wb_u8(&body, 0x10u); wb_u32_leb(&body, 2u);
    wb_u8(&body, 0x1Au);

    wb_u8(&body, 0x41u); wb_i32_leb(&body, 64);
    wb_u8(&body, 0x41u); wb_i32_leb(&body, 300);
    wb_u8(&body, 0x10u); wb_u32_leb(&body, 3u);
    wb_u8(&body, 0x1Au);

    /* path_open(3, 0, 120, 7, 0, 0, 0, 0, 400) */
    wb_u8(&body, 0x41u); wb_i32_leb(&body, 3);
    wb_u8(&body, 0x41u); wb_i32_leb(&body, 0);
    wb_u8(&body, 0x41u); wb_i32_leb(&body, 120);
    wb_u8(&body, 0x41u); wb_i32_leb(&body, 7);
    wb_u8(&body, 0x41u); wb_i32_leb(&body, 0);
    wb_u8(&body, 0x42u); wb_i64_leb(&body, 0);
    wb_u8(&body, 0x42u); wb_i64_leb(&body, 0);
    wb_u8(&body, 0x41u); wb_i32_leb(&body, 0);
    wb_u8(&body, 0x41u); wb_i32_leb(&body, 400);
    wb_u8(&body, 0x10u); wb_u32_leb(&body, 4u);
    wb_u8(&body, 0x1Au);

    /* proc_exit(0) */
    wb_u8(&body, 0x41u); wb_i32_leb(&body, 0);
    wb_u8(&body, 0x10u); wb_u32_leb(&body, 5u);
    wb_u8(&body, 0x00u); /* unreachable after proc_exit — must never execute! */
    wb_u8(&body, 0x0Bu);
    wb_body_append(&sec, &body);
    wb_free(&body);

    wb_section(&mod, 10u, &sec);
    wb_free(&sec);

    /* Data segments setting up iovecs and strings */
    wb_init(&sec);
    wb_u32_leb(&sec, 4u);

    /* seg 0: write iovecs at 0: {100,6}, {106,5} */
    {
        Wb iv;
        wb_init(&iv);
        wb_le32(&iv, 100u); wb_le32(&iv, 6u);
        wb_le32(&iv, 106u); wb_le32(&iv, 5u);
        wb_u32_leb(&sec, 0u);
        wb_u8(&sec, 0x41u); wb_i32_leb(&sec, 0); wb_u8(&sec, 0x0Bu);
        wb_u32_leb(&sec, (uint32_t)iv.len);
        wb_bytes(&sec, iv.data, iv.len);
        wb_free(&iv);
    }
    /* seg 1: read iovec at 24: {200,16} */
    {
        Wb iv;
        wb_init(&iv);
        wb_le32(&iv, 200u); wb_le32(&iv, 16u);
        wb_u32_leb(&sec, 0u);
        wb_u8(&sec, 0x41u); wb_i32_leb(&sec, 24); wb_u8(&sec, 0x0Bu);
        wb_u32_leb(&sec, (uint32_t)iv.len);
        wb_bytes(&sec, iv.data, iv.len);
        wb_free(&iv);
    }
    /* seg 2: "hello seed\n" at 100 */
    wb_u32_leb(&sec, 0u);
    wb_u8(&sec, 0x41u); wb_i32_leb(&sec, 100); wb_u8(&sec, 0x0Bu);
    wb_str(&sec, "hello seed\n");
    /* seg 3: "main.rs" at 120 */
    wb_u32_leb(&sec, 0u);
    wb_u8(&sec, 0x41u); wb_i32_leb(&sec, 120); wb_u8(&sec, 0x0Bu);
    wb_str(&sec, "main.rs");

    wb_section(&mod, 11u, &sec);
    wb_free(&sec);

    CHECK_ERR(mb_wasm_load(mod.data, mod.len, NULL, &m), MB_WASM_OK);
    CHECK_ERR(mb_wasm_instantiate(m, &host, NULL, &inst), MB_WASM_OK);

    CHECK_ERR(mb_wasm_call(inst, "_start", NULL, 0u, NULL, 0u), MB_WASM_EXIT);
    CHECK(hctx.exited && hctx.exit_code == 0u && mb_wasm_exit_code(inst) == 0u);
    CHECK(hctx.stdout_len == 11u && memcmp(hctx.stdout_buf, "hello seed\n", 11u) == 0);
    CHECK(strcmp(hctx.opened_path, "main.rs") == 0);

    /* Verify fd_read wrote "SEED-IN" into linear memory at 200 */
    CHECK_ERR(mb_wasm_memory_read(inst, 0u, 200ULL, mem_check, 7u), MB_WASM_OK);
    CHECK(memcmp(mem_check, "SEED-IN", 7u) == 0);

    /* Verify args_get wrote "blaze-seed\0--check\0" at 300 */
    CHECK_ERR(mb_wasm_memory_read(inst, 0u, 300ULL, mem_check, 19u), MB_WASM_OK);
    CHECK(memcmp(mem_check, "blaze-seed\0--check\0", 19u) == 0);

    /* Verify path_open wrote opened_fd = 7 at 400 */
    CHECK_ERR(mb_wasm_memory_read(inst, 0u, 400ULL, mem_check, 4u), MB_WASM_OK);
    CHECK(mem_check[0] == 7u && mem_check[1] == 0u && mem_check[2] == 0u && mem_check[3] == 0u);

    mb_wasm_instance_free(inst);
    mb_wasm_module_free(m);
    wb_free(&mod);

    /* Reject ambient non-deterministic WASI import (clock_time_get) */
    wb_init(&mod);
    wb_header(&mod);
    wb_init(&sec);
    wb_u32_leb(&sec, 1u);
    wb_u8(&sec, 0x60u); wb_u32_leb(&sec, 3u);
    wb_u8(&sec, MB_WASM_I32); wb_u8(&sec, MB_WASM_I64); wb_u8(&sec, MB_WASM_I32);
    wb_u32_leb(&sec, 1u); wb_u8(&sec, MB_WASM_I32);
    wb_section(&mod, 1u, &sec);
    wb_free(&sec);

    wb_init(&sec);
    wb_u32_leb(&sec, 1u);
    wb_str(&sec, "wasi_snapshot_preview1"); wb_str(&sec, "clock_time_get");
    wb_u8(&sec, 0u); wb_u32_leb(&sec, 0u);
    wb_section(&mod, 2u, &sec);
    wb_free(&sec);

    CHECK_ERR(mb_wasm_load(mod.data, mod.len, NULL, &m), MB_WASM_OK);
    CHECK_ERR(mb_wasm_instantiate(m, &host, NULL, &inst), MB_WASM_ERR_UNRESOLVED_IMPORT);
    mb_wasm_module_free(m);
    wb_free(&mod);

    /* Hostile fd_write with huge iovs_len traps cleanly in O(1) */
    wb_init(&mod);
    wb_header(&mod);
    wb_init(&sec);
    wb_u32_leb(&sec, 2u);
    wb_u8(&sec, 0x60u); wb_u32_leb(&sec, 4u);
    wb_u8(&sec, MB_WASM_I32); wb_u8(&sec, MB_WASM_I32); wb_u8(&sec, MB_WASM_I32); wb_u8(&sec, MB_WASM_I32);
    wb_u32_leb(&sec, 1u); wb_u8(&sec, MB_WASM_I32);
    wb_u8(&sec, 0x60u); wb_u32_leb(&sec, 0u); wb_u32_leb(&sec, 1u); wb_u8(&sec, MB_WASM_I32);
    wb_section(&mod, 1u, &sec); wb_free(&sec);
    wb_init(&sec);
    wb_u32_leb(&sec, 1u);
    wb_str(&sec, "wasi_snapshot_preview1"); wb_str(&sec, "fd_write"); wb_u8(&sec, 0u); wb_u32_leb(&sec, 0u);
    wb_section(&mod, 2u, &sec); wb_free(&sec);
    wb_init(&sec); wb_u32_leb(&sec, 1u); wb_u32_leb(&sec, 1u);
    wb_section(&mod, 3u, &sec); wb_free(&sec);
    wb_init(&sec); wb_u32_leb(&sec, 1u); wb_u8(&sec, 0x00u); wb_u32_leb(&sec, 1u);
    wb_section(&mod, 5u, &sec); wb_free(&sec);
    wb_init(&sec); wb_u32_leb(&sec, 1u); wb_str(&sec, "boom"); wb_u8(&sec, 0u); wb_u32_leb(&sec, 1u);
    wb_section(&mod, 7u, &sec); wb_free(&sec);
    wb_init(&sec); wb_u32_leb(&sec, 1u);
    wb_init(&body); wb_u32_leb(&body, 0u);
    wb_u8(&body, 0x41u); wb_i32_leb(&body, 1);
    wb_u8(&body, 0x41u); wb_i32_leb(&body, 0);
    wb_u8(&body, 0x41u); wb_i32_leb(&body, -1); /* 0xFFFFFFFF iovecs */
    wb_u8(&body, 0x41u); wb_i32_leb(&body, 0);
    wb_u8(&body, 0x10u); wb_u32_leb(&body, 0u);
    wb_u8(&body, 0x0Bu);
    wb_body_append(&sec, &body); wb_free(&body);
    wb_section(&mod, 10u, &sec); wb_free(&sec);
    CHECK_ERR(mb_wasm_load(mod.data, mod.len, NULL, &m), MB_WASM_OK);
    CHECK_ERR(mb_wasm_instantiate(m, &host, NULL, &inst), MB_WASM_OK);
    {
        MbWasmVal out;
        CHECK_ERR(mb_wasm_call(inst, "boom", NULL, 0u, &out, 1u), MB_WASM_TRAP_MEM_OOB);
    }
    mb_wasm_instance_free(inst);
    mb_wasm_module_free(m);
    wb_free(&mod);

    /* Custom host import via host.call_import */
    host.call_import = fake_custom_import;
    wb_init(&mod);
    wb_header(&mod);
    wb_init(&sec);
    wb_u32_leb(&sec, 1u);
    wb_u8(&sec, 0x60u); wb_u32_leb(&sec, 1u); wb_u8(&sec, MB_WASM_I32); wb_u32_leb(&sec, 1u); wb_u8(&sec, MB_WASM_I32);
    wb_section(&mod, 1u, &sec); wb_free(&sec);
    wb_init(&sec);
    wb_u32_leb(&sec, 1u);
    wb_str(&sec, "seed"); wb_str(&sec, "add_magic"); wb_u8(&sec, 0u); wb_u32_leb(&sec, 0u);
    wb_section(&mod, 2u, &sec); wb_free(&sec);
    wb_init(&sec); wb_u32_leb(&sec, 1u); wb_u32_leb(&sec, 0u);
    wb_section(&mod, 3u, &sec); wb_free(&sec);
    wb_init(&sec); wb_u32_leb(&sec, 1u); wb_str(&sec, "call_it"); wb_u8(&sec, 0u); wb_u32_leb(&sec, 1u);
    wb_section(&mod, 7u, &sec); wb_free(&sec);
    wb_init(&sec); wb_u32_leb(&sec, 1u);
    wb_init(&body); wb_u32_leb(&body, 0u);
    wb_u8(&body, 0x20u); wb_u32_leb(&body, 0u);
    wb_u8(&body, 0x10u); wb_u32_leb(&body, 0u);
    wb_u8(&body, 0x0Bu);
    wb_body_append(&sec, &body); wb_free(&body);
    wb_section(&mod, 10u, &sec); wb_free(&sec);
    CHECK_ERR(mb_wasm_load(mod.data, mod.len, NULL, &m), MB_WASM_OK);
    CHECK_ERR(mb_wasm_instantiate(m, &host, NULL, &inst), MB_WASM_OK);
    {
        MbWasmVal in = mb_wasm_val_i32(23), out;
        CHECK_ERR(mb_wasm_call(inst, "call_it", &in, 1u, &out, 1u), MB_WASM_OK);
        CHECK_EQ_I32(mb_wasm_as_i32(out), 1023);
    }
    mb_wasm_instance_free(inst);
    mb_wasm_module_free(m);
    wb_free(&mod);
}

/* =========================================================================
 * Test 8: WASM64 (`memory64` flag 0x04 / 0x05) Load, Store, Grow, Copy, WASI
 * ========================================================================= */

static void test_wasm64_memory64(void) {
    Wb mod, sec, body;
    MbWasmModule *m = NULL;
    MbWasmInstance *inst = NULL;
    MbWasmVal a[3], res;
    FakeHostCtx hctx;
    MbWasmHost host;

    memset(&hctx, 0, sizeof(hctx));
    memset(&host, 0, sizeof(host));
    host.ctx = &hctx;
    host.fd_write = fake_fd_write;

    wb_init(&mod);
    wb_header(&mod);

    /* Types:
     * 0: (i32, i64, i64, i64) -> (i32)  [WASM64 fd_write]
     * 1: () -> (i64)                    [mem_size]
     * 2: (i64) -> (i64)                 [mem_grow / load64]
     * 3: (i64, i64) -> ()               [store64]
     * 4: () -> (i32)                    [write_w64]
     */
    wb_init(&sec);
    wb_u32_leb(&sec, 5u);
    wb_u8(&sec, 0x60u); wb_u32_leb(&sec, 4u);
    wb_u8(&sec, MB_WASM_I32); wb_u8(&sec, MB_WASM_I64); wb_u8(&sec, MB_WASM_I64); wb_u8(&sec, MB_WASM_I64);
    wb_u32_leb(&sec, 1u); wb_u8(&sec, MB_WASM_I32);

    wb_u8(&sec, 0x60u); wb_u32_leb(&sec, 0u); wb_u32_leb(&sec, 1u); wb_u8(&sec, MB_WASM_I64);
    wb_u8(&sec, 0x60u); wb_u32_leb(&sec, 1u); wb_u8(&sec, MB_WASM_I64); wb_u32_leb(&sec, 1u); wb_u8(&sec, MB_WASM_I64);
    wb_u8(&sec, 0x60u); wb_u32_leb(&sec, 2u); wb_u8(&sec, MB_WASM_I64); wb_u8(&sec, MB_WASM_I64); wb_u32_leb(&sec, 0u);
    wb_u8(&sec, 0x60u); wb_u32_leb(&sec, 0u); wb_u32_leb(&sec, 1u); wb_u8(&sec, MB_WASM_I32);
    wb_section(&mod, 1u, &sec);
    wb_free(&sec);

    /* Import 0: WASM64 fd_write */
    wb_init(&sec);
    wb_u32_leb(&sec, 1u);
    wb_str(&sec, "wasi_snapshot_preview1"); wb_str(&sec, "fd_write"); wb_u8(&sec, 0u); wb_u32_leb(&sec, 0u);
    wb_section(&mod, 2u, &sec);
    wb_free(&sec);

    /* Defined funcs 1..5 */
    wb_init(&sec);
    wb_u32_leb(&sec, 5u);
    wb_u32_leb(&sec, 1u); /* 1: mem_size */
    wb_u32_leb(&sec, 2u); /* 2: mem_grow */
    wb_u32_leb(&sec, 2u); /* 3: load64 */
    wb_u32_leb(&sec, 3u); /* 4: store64 */
    wb_u32_leb(&sec, 4u); /* 5: write_w64 */
    wb_section(&mod, 3u, &sec);
    wb_free(&sec);

    /* Memory 0: WASM64 flag 0x05 (is_64 | has_max), min=1, max=3 */
    wb_init(&sec);
    wb_u32_leb(&sec, 1u);
    wb_u8(&sec, 0x05u);
    wb_u64_leb(&sec, 1ULL);
    wb_u64_leb(&sec, 3ULL);
    wb_section(&mod, 5u, &sec);
    wb_free(&sec);

    /* Exports */
    wb_init(&sec);
    wb_u32_leb(&sec, 5u);
    wb_str(&sec, "mem_size");  wb_u8(&sec, 0u); wb_u32_leb(&sec, 1u);
    wb_str(&sec, "mem_grow");  wb_u8(&sec, 0u); wb_u32_leb(&sec, 2u);
    wb_str(&sec, "load64");    wb_u8(&sec, 0u); wb_u32_leb(&sec, 3u);
    wb_str(&sec, "store64");   wb_u8(&sec, 0u); wb_u32_leb(&sec, 4u);
    wb_str(&sec, "write_w64"); wb_u8(&sec, 0u); wb_u32_leb(&sec, 5u);
    wb_section(&mod, 7u, &sec);
    wb_free(&sec);

    /* Code */
    wb_init(&sec);
    wb_u32_leb(&sec, 5u);

    /* 1: mem_size */
    wb_init(&body); wb_u32_leb(&body, 0u);
    wb_u8(&body, 0x3Fu); wb_u32_leb(&body, 0u); wb_u8(&body, 0x0Bu);
    wb_body_append(&sec, &body); wb_free(&body);

    /* 2: mem_grow */
    wb_init(&body); wb_u32_leb(&body, 0u);
    wb_u8(&body, 0x20u); wb_u32_leb(&body, 0u);
    wb_u8(&body, 0x40u); wb_u32_leb(&body, 0u); wb_u8(&body, 0x0Bu);
    wb_body_append(&sec, &body); wb_free(&body);

    /* 3: load64 (with u64 memarg offset = 8) */
    wb_init(&body); wb_u32_leb(&body, 0u);
    wb_u8(&body, 0x20u); wb_u32_leb(&body, 0u);
    wb_u8(&body, 0x29u); wb_u32_leb(&body, 3u); wb_u64_leb(&body, 8ULL);
    wb_u8(&body, 0x0Bu);
    wb_body_append(&sec, &body); wb_free(&body);

    /* 4: store64 (with u64 memarg offset = 8) */
    wb_init(&body); wb_u32_leb(&body, 0u);
    wb_u8(&body, 0x20u); wb_u32_leb(&body, 0u);
    wb_u8(&body, 0x20u); wb_u32_leb(&body, 1u);
    wb_u8(&body, 0x37u); wb_u32_leb(&body, 3u); wb_u64_leb(&body, 8ULL);
    wb_u8(&body, 0x0Bu);
    wb_body_append(&sec, &body); wb_free(&body);

    /* 5: write_w64: calls fd_write(1, 0LL, 1LL, 32LL) */
    wb_init(&body); wb_u32_leb(&body, 0u);
    wb_u8(&body, 0x41u); wb_i32_leb(&body, 1);
    wb_u8(&body, 0x42u); wb_i64_leb(&body, 0);
    wb_u8(&body, 0x42u); wb_i64_leb(&body, 1);
    wb_u8(&body, 0x42u); wb_i64_leb(&body, 32);
    wb_u8(&body, 0x10u); wb_u32_leb(&body, 0u);
    wb_u8(&body, 0x0Bu);
    wb_body_append(&sec, &body); wb_free(&body);

    wb_section(&mod, 10u, &sec);
    wb_free(&sec);

    /* Active data segments with i64.const offsets (memory64!) */
    wb_init(&sec);
    wb_u32_leb(&sec, 2u);
    /* 16-byte WASM64 iovec at 0: {64ULL, 6ULL} */
    {
        Wb iv;
        wb_init(&iv);
        wb_le64(&iv, 64ULL); wb_le64(&iv, 6ULL);
        wb_u32_leb(&sec, 0u);
        wb_u8(&sec, 0x42u); wb_i64_leb(&sec, 0); wb_u8(&sec, 0x0Bu);
        wb_u32_leb(&sec, (uint32_t)iv.len);
        wb_bytes(&sec, iv.data, iv.len);
        wb_free(&iv);
    }
    /* "WASM64" at 64 */
    wb_u32_leb(&sec, 0u);
    wb_u8(&sec, 0x42u); wb_i64_leb(&sec, 64); wb_u8(&sec, 0x0Bu);
    wb_str(&sec, "WASM64");
    wb_section(&mod, 11u, &sec);
    wb_free(&sec);

    CHECK_ERR(mb_wasm_load(mod.data, mod.len, NULL, &m), MB_WASM_OK);
    CHECK_ERR(mb_wasm_instantiate(m, &host, NULL, &inst), MB_WASM_OK);
    CHECK(mb_wasm_memory_is64(inst, 0u));

    CHECK_ERR(mb_wasm_call(inst, "mem_size", NULL, 0u, &res, 1u), MB_WASM_OK);
    CHECK_EQ_U64(mb_wasm_as_u64(res), 1ULL);

    a[0] = mb_wasm_val_u64(128ULL);
    a[1] = mb_wasm_val_u64(0xCAFEBABEDEADBEEFULL);
    CHECK_ERR(mb_wasm_call(inst, "store64", a, 2u, NULL, 0u), MB_WASM_OK);
    CHECK_ERR(mb_wasm_call(inst, "load64", a, 1u, &res, 1u), MB_WASM_OK);
    CHECK_EQ_U64(mb_wasm_as_u64(res), 0xCAFEBABEDEADBEEFULL);

    /* High 64-bit address traps cleanly with MEM_OOB */
    a[0] = mb_wasm_val_u64(0x0000000100000000ULL);
    CHECK_ERR(mb_wasm_call(inst, "load64", a, 1u, &res, 1u), MB_WASM_TRAP_MEM_OOB);

    /* Grow from 1 -> 3 succeeds; grow past 3 returns -1LL */
    a[0] = mb_wasm_val_u64(2ULL);
    CHECK_ERR(mb_wasm_call(inst, "mem_grow", a, 1u, &res, 1u), MB_WASM_OK);
    CHECK_EQ_U64(mb_wasm_as_u64(res), 1ULL);

    a[0] = mb_wasm_val_u64(1ULL);
    CHECK_ERR(mb_wasm_call(inst, "mem_grow", a, 1u, &res, 1u), MB_WASM_OK);
    CHECK_EQ_U64(mb_wasm_as_u64(res), 0xFFFFFFFFFFFFFFFFULL);

    /* WASM64 WASI fd_write */
    CHECK_ERR(mb_wasm_call(inst, "write_w64", NULL, 0u, &res, 1u), MB_WASM_OK);
    CHECK_EQ_I32(mb_wasm_as_i32(res), 0);
    CHECK(hctx.stdout_len == 6u && memcmp(hctx.stdout_buf, "WASM64", 6u) == 0);

    mb_wasm_instance_free(inst);
    mb_wasm_module_free(m);
    wb_free(&mod);
}

/* =========================================================================
 * Test 9: Malformed Module Rejection & Deterministic Mutation Fuzzing
 * ========================================================================= */

static uint32_t xorshift32(uint32_t *state) {
    uint32_t x = *state;
    x ^= x << 13u;
    x ^= x >> 17u;
    x ^= x << 5u;
    *state = x;
    return x;
}

static void test_malformed_and_fuzz(void) {
    MbWasmModule *m = NULL;
    MbWasmConfig cfg = mb_wasm_default_config();

    /* 1. Null args & truncated header */
    CHECK_ERR(mb_wasm_load(NULL, 0u, NULL, &m), MB_WASM_ERR_NULL_ARG);
    {
        static const uint8_t tiny[4] = {0x00u, 0x61u, 0x73u, 0x6Du};
        CHECK_ERR(mb_wasm_load(tiny, sizeof(tiny), NULL, &m), MB_WASM_ERR_TRUNCATED);
    }

    /* 2. Bad magic */
    {
        static const uint8_t bad[8] = {'B', 'A', 'D', '!', 1u, 0u, 0u, 0u};
        CHECK_ERR(mb_wasm_load(bad, sizeof(bad), NULL, &m), MB_WASM_ERR_BAD_MAGIC);
    }

    /* 3. Bad version */
    {
        static const uint8_t badv[8] = {0x00u, 0x61u, 0x73u, 0x6Du, 2u, 0u, 0u, 0u};
        CHECK_ERR(mb_wasm_load(badv, sizeof(badv), NULL, &m), MB_WASM_ERR_BAD_VERSION);
    }

    /* 4. Bad section ID */
    {
        static const uint8_t bads[10] = {0x00u, 0x61u, 0x73u, 0x6Du, 1u, 0u, 0u, 0u, 99u, 0u};
        CHECK_ERR(mb_wasm_load(bads, sizeof(bads), NULL, &m), MB_WASM_ERR_BAD_SECTION_ID);
    }

    /* 5. Out-of-order sections (Memory 5 before Type 1) */
    {
        static const uint8_t ooo[16] = {
            0x00u, 0x61u, 0x73u, 0x6Du, 1u, 0u, 0u, 0u,
            5u, 3u, 1u, 0u, 1u,
            1u, 1u, 0u
        };
        CHECK_ERR(mb_wasm_load(ooo, sizeof(ooo), NULL, &m), MB_WASM_ERR_SECTION_ORDER);
    }

    /* 6. LEB128 overflow in section size (5th byte has upper bits set) */
    {
        static const uint8_t leb[14] = {
            0x00u, 0x61u, 0x73u, 0x6Du, 1u, 0u, 0u, 0u,
            1u, 0x80u, 0x80u, 0x80u, 0x80u, 0x10u
        };
        CHECK_ERR(mb_wasm_load(leb, sizeof(leb), NULL, &m), MB_WASM_ERR_LEB_OVERFLOW);
    }

    /* 7. Oversized memory rejected by config limit */
    {
        Wb mod, sec;
        wb_init(&mod);
        wb_header(&mod);
        wb_init(&sec);
        wb_u32_leb(&sec, 1u);
        wb_u8(&sec, 0x00u); wb_u32_leb(&sec, 2000u); /* 2000 pages = 128 MiB > 64 MiB default */
        wb_section(&mod, 5u, &sec);
        wb_free(&sec);
        CHECK_ERR(mb_wasm_load(mod.data, mod.len, &cfg, &m), MB_WASM_ERR_LIMIT_EXCEEDED);
        wb_free(&mod);
    }

    /* 8. Malformed control flow (missing end) & unsupported opcode (0xFE) */
    {
        Wb mod, sec, body;
        wb_init(&mod);
        wb_header(&mod);
        wb_init(&sec);
        wb_u32_leb(&sec, 1u); wb_u8(&sec, 0x60u); wb_u32_leb(&sec, 0u); wb_u32_leb(&sec, 0u);
        wb_section(&mod, 1u, &sec); wb_free(&sec);
        wb_init(&sec); wb_u32_leb(&sec, 1u); wb_u32_leb(&sec, 0u);
        wb_section(&mod, 3u, &sec); wb_free(&sec);

        wb_init(&sec); wb_u32_leb(&sec, 1u);
        wb_init(&body); wb_u32_leb(&body, 0u);
        wb_u8(&body, 0x02u); wb_u8(&body, 0x40u); /* block without end */
        wb_u8(&body, 0x0Bu);
        wb_body_append(&sec, &body); wb_free(&body);
        wb_section(&mod, 10u, &sec); wb_free(&sec);

        CHECK_ERR(mb_wasm_load(mod.data, mod.len, NULL, &m), MB_WASM_ERR_MALFORMED_CTRL);
        wb_free(&mod);
    }
    {
        Wb mod, sec, body;
        wb_init(&mod);
        wb_header(&mod);
        wb_init(&sec);
        wb_u32_leb(&sec, 1u); wb_u8(&sec, 0x60u); wb_u32_leb(&sec, 0u); wb_u32_leb(&sec, 0u);
        wb_section(&mod, 1u, &sec); wb_free(&sec);
        wb_init(&sec); wb_u32_leb(&sec, 1u); wb_u32_leb(&sec, 0u);
        wb_section(&mod, 3u, &sec); wb_free(&sec);

        wb_init(&sec); wb_u32_leb(&sec, 1u);
        wb_init(&body); wb_u32_leb(&body, 0u);
        wb_u8(&body, 0xFEu); wb_u8(&body, 0x0Bu);
        wb_body_append(&sec, &body); wb_free(&body);
        wb_section(&mod, 10u, &sec); wb_free(&sec);

        CHECK_ERR(mb_wasm_load(mod.data, mod.len, NULL, &m), MB_WASM_ERR_UNSUPPORTED_OP);
        wb_free(&mod);
    }
    /* if (result i32) without else must be rejected */
    {
        Wb mod, sec, body;
        wb_init(&mod);
        wb_header(&mod);
        wb_init(&sec);
        wb_u32_leb(&sec, 1u); wb_u8(&sec, 0x60u); wb_u32_leb(&sec, 0u); wb_u32_leb(&sec, 1u); wb_u8(&sec, MB_WASM_I32);
        wb_section(&mod, 1u, &sec); wb_free(&sec);
        wb_init(&sec); wb_u32_leb(&sec, 1u); wb_u32_leb(&sec, 0u);
        wb_section(&mod, 3u, &sec); wb_free(&sec);
        wb_init(&sec); wb_u32_leb(&sec, 1u);
        wb_init(&body); wb_u32_leb(&body, 0u);
        wb_u8(&body, 0x41u); wb_i32_leb(&body, 1);
        wb_u8(&body, 0x04u); wb_u8(&body, MB_WASM_I32);
        wb_u8(&body, 0x41u); wb_i32_leb(&body, 9);
        wb_u8(&body, 0x0Bu);
        wb_u8(&body, 0x0Bu);
        wb_body_append(&sec, &body); wb_free(&body);
        wb_section(&mod, 10u, &sec); wb_free(&sec);

        CHECK_ERR(mb_wasm_load(mod.data, mod.len, NULL, &m), MB_WASM_ERR_MALFORMED_CTRL);
        wb_free(&mod);
    }

    /* 9. Deterministic mutation fuzzer: 500 mutated modules must never crash/UB/leak */
    {
        Wb base, sec, body;
        uint32_t rng = 0xB1A2E5EDu;
        uint32_t iter;
        MbWasmConfig fcfg = mb_wasm_default_config();
        fcfg.max_memory_bytes = 256ULL * 1024ULL;
        fcfg.max_table_elems = 128u;
        fcfg.fuel_limit = 200ULL;

        wb_init(&base);
        wb_header(&base);
        wb_init(&sec);
        wb_u32_leb(&sec, 1u); wb_u8(&sec, 0x60u); wb_u32_leb(&sec, 0u); wb_u32_leb(&sec, 1u); wb_u8(&sec, MB_WASM_I32);
        wb_section(&base, 1u, &sec); wb_free(&sec);
        wb_init(&sec); wb_u32_leb(&sec, 1u); wb_u32_leb(&sec, 0u);
        wb_section(&base, 3u, &sec); wb_free(&sec);
        wb_init(&sec); wb_u32_leb(&sec, 1u); wb_u8(&sec, 0x00u); wb_u32_leb(&sec, 1u);
        wb_section(&base, 5u, &sec); wb_free(&sec);
        wb_init(&sec); wb_u32_leb(&sec, 1u); wb_str(&sec, "f"); wb_u8(&sec, 0u); wb_u32_leb(&sec, 0u);
        wb_section(&base, 7u, &sec); wb_free(&sec);
        wb_init(&sec); wb_u32_leb(&sec, 1u);
        wb_init(&body); wb_u32_leb(&body, 0u);
        wb_u8(&body, 0x41u); wb_i32_leb(&body, 0);
        wb_u8(&body, 0x28u); wb_u32_leb(&body, 2u); wb_u32_leb(&body, 0u);
        wb_u8(&body, 0x41u); wb_i32_leb(&body, 7);
        wb_u8(&body, 0x6Au);
        wb_u8(&body, 0x0Bu);
        wb_body_append(&sec, &body); wb_free(&body);
        wb_section(&base, 10u, &sec); wb_free(&sec);

        for (iter = 0u; iter < 500u; iter++) {
            uint8_t *mut = (uint8_t *)malloc(base.len);
            size_t mlen = base.len;
            uint32_t kind = xorshift32(&rng) % 4u;
            MbWasmModule *fm = NULL;
            MbWasmInstance *fi = NULL;

            memcpy(mut, base.data, base.len);
            if (kind == 0u) {
                mlen = xorshift32(&rng) % base.len;
            } else if (kind == 1u) {
                size_t pos = xorshift32(&rng) % base.len;
                mut[pos] ^= (uint8_t)(1u << (xorshift32(&rng) & 7u));
            } else if (kind == 2u) {
                size_t pos = xorshift32(&rng) % base.len;
                mut[pos] = (uint8_t)(xorshift32(&rng) & 0xFFu);
            } else {
                uint32_t k;
                for (k = 0u; k < 3u; k++) {
                    size_t pos = 8u + (xorshift32(&rng) % (base.len - 8u));
                    mut[pos] = (uint8_t)(xorshift32(&rng) & 0xFFu);
                }
            }

            if (mb_wasm_load(mut, mlen, &fcfg, &fm) == MB_WASM_OK) {
                if (mb_wasm_instantiate(fm, NULL, &fcfg, &fi) == MB_WASM_OK) {
                    MbWasmVal out;
                    (void)mb_wasm_call(fi, "f", NULL, 0u, &out, 1u);
                    mb_wasm_instance_free(fi);
                }
                mb_wasm_module_free(fm);
            }
            free(mut);
        }
        g_pass++; /* survived 500 mutations with zero crash/UB/leak */
        wb_free(&base);
    }
}

int main(void) {
    test_recursion_and_call_stack();
    test_control_flow_and_fuel();
    test_linear_memory_and_globals();
    test_call_indirect();
    test_i32_i64_edge_cases();
    test_float_determinism_and_canon_nan();
    test_sansio_wasi_host();
    test_wasm64_memory64();
    test_malformed_and_fuzz();

    printf("test_wasm_run: %d passed, %d failed\n", g_pass, g_fail);
    return (g_fail == 0) ? 0 : 1;
}
