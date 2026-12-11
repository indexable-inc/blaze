/*
 * test_proof_kernel.c — Exhaustive strict ISO C99 + ASan/UBSan test suite for
 * tools/mblaze/src/proof_kernel.{h,c} (`BZPK01` equational proof kernel).
 *
 * Cross-verifies the exact 15-step Blaze optimizer rewrite certificate from
 * `lean/BlazeVerifiedBootstrap/ProofKernel.lean` plus adversarial forgeries
 * and wire-format fuzzing.
 */
#include "proof_kernel.h"

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int g_checks = 0;

#define CHECK(cond)                                                              \
    do {                                                                         \
        g_checks += 1;                                                           \
        if (!(cond)) {                                                           \
            fprintf(stderr, "FAIL %s:%d: %s\n", __FILE__, __LINE__, #cond);      \
            exit(1);                                                             \
        }                                                                        \
    } while (0)

/* Exact symbol IDs from `lean/BlazeVerifiedBootstrap/ProofKernel.lean`. */
enum {
    SYM_ZERO = 0u,
    SYM_ONE = 1u,
    SYM_TWO = 2u,
    SYM_FOUR = 3u,
    SYM_ADD = 4u,
    SYM_MUL = 5u,
    SYM_SHL = 6u,
    SYM_XOR = 7u
};

static MbPkTermId mk_var(MbPkArena *a, MbPkVarId v) {
    MbPkTermId id = 0u;
    CHECK(mb_pk_mk_var(a, v, &id) == MB_PK_OK);
    return id;
}

static MbPkTermId mk_const(MbPkArena *a, MbPkSymId s) {
    MbPkTermId id = 0u;
    CHECK(mb_pk_mk_const(a, s, &id) == MB_PK_OK);
    return id;
}

static MbPkTermId mk_bin(MbPkArena *a, MbPkSymId s, MbPkTermId x, MbPkTermId y) {
    MbPkTermId args[2];
    MbPkTermId id = 0u;
    args[0] = x;
    args[1] = y;
    CHECK(mb_pk_mk_app(a, s, args, 2u, &id) == MB_PK_OK);
    return id;
}

static MbPkStep step_refl(MbPkTermId t) {
    MbPkStep s;
    s.kind = MB_PK_STEP_REFL;
    s.a = t;
    s.b = 0u;
    s.count = 0u;
    return s;
}

static MbPkStep step_symm(uint32_t idx) {
    MbPkStep s;
    s.kind = MB_PK_STEP_SYMM;
    s.a = idx;
    s.b = 0u;
    s.count = 0u;
    return s;
}

static MbPkStep step_trans(uint32_t i1, uint32_t i2) {
    MbPkStep s;
    s.kind = MB_PK_STEP_TRANS;
    s.a = i1;
    s.b = i2;
    s.count = 0u;
    return s;
}

static MbPkStep step_cong(MbPkArena *a, MbPkSymId sym, const uint32_t *idxs, uint32_t count) {
    MbPkStep s;
    uint32_t off = 0u;
    CHECK(mb_pk_add_step_args(a, idxs, count, &off) == MB_PK_OK);
    s.kind = MB_PK_STEP_CONG;
    s.a = sym;
    s.b = off;
    s.count = count;
    return s;
}

static MbPkStep step_subst(
    MbPkArena *a,
    uint32_t idx,
    const MbPkSubstEntry *entries,
    uint32_t count
) {
    MbPkStep s;
    uint32_t off = 0u;
    CHECK(mb_pk_add_subst(a, entries, count, &off) == MB_PK_OK);
    s.kind = MB_PK_STEP_SUBST;
    s.a = idx;
    s.b = off;
    s.count = count;
    return s;
}

static MbPkStep step_ax(uint32_t ax_idx) {
    MbPkStep s;
    s.kind = MB_PK_STEP_AX;
    s.a = ax_idx;
    s.b = 0u;
    s.count = 0u;
    return s;
}

/* Independent untrusted BZPK01 producer/encoder used to feed the trusted decoder. */
typedef struct TestBuf {
    uint8_t *data;
    size_t cap;
    size_t pos;
} TestBuf;

static void tb_u8(TestBuf *b, uint8_t v) {
    CHECK(b->pos < b->cap);
    b->data[b->pos++] = v;
}

static void tb_u16(TestBuf *b, uint16_t v) {
    tb_u8(b, (uint8_t)(v & 0xffu));
    tb_u8(b, (uint8_t)((v >> 8u) & 0xffu));
}

static void tb_u32(TestBuf *b, uint32_t v) {
    tb_u8(b, (uint8_t)(v & 0xffu));
    tb_u8(b, (uint8_t)((v >> 8u) & 0xffu));
    tb_u8(b, (uint8_t)((v >> 16u) & 0xffu));
    tb_u8(b, (uint8_t)((v >> 24u) & 0xffu));
}

static void tb_term(TestBuf *b, const MbPkArena *a, MbPkTermId id) {
    const MbPkTerm *t = &a->terms[id];
    uint32_t i;
    if (t->kind == MB_PK_TERM_VAR) {
        tb_u8(b, 0u);
        tb_u32(b, t->id);
    } else if (t->kind == MB_PK_TERM_CONST || t->arg_count == 0u) {
        tb_u8(b, 1u);
        tb_u32(b, t->id);
    } else {
        tb_u8(b, 2u);
        tb_u32(b, t->id);
        tb_u16(b, (uint16_t)t->arg_count);
        for (i = 0u; i < t->arg_count; i += 1u) {
            tb_term(b, a, a->args[t->arg_offset + i]);
        }
    }
}

static size_t test_encode_bzpk01(const MbPkArena *a, const MbPkBundle *bundle,
                               uint8_t *out, size_t cap) {
    TestBuf tb;
    uint32_t i;
    uint32_t j;
    tb.data = out;
    tb.cap = cap;
    tb.pos = 0u;
    CHECK(cap >= MB_PK_HEADER_LEN);
    memcpy(tb.data, "BZPK01", 6u);
    tb.pos = 6u;
    tb_u16(&tb, (uint16_t)MB_PK_WIRE_VERSION);
    tb_u16(&tb, 0u);
    tb_u16(&tb, 0u);
    tb_u32(&tb, bundle->axiom_count);
    for (i = 0u; i < bundle->axiom_count; i += 1u) {
        tb_term(&tb, a, bundle->axioms[i].lhs);
        tb_term(&tb, a, bundle->axioms[i].rhs);
    }
    tb_term(&tb, a, bundle->goal.lhs);
    tb_term(&tb, a, bundle->goal.rhs);
    tb_u32(&tb, bundle->cert.step_count);
    for (i = 0u; i < bundle->cert.step_count; i += 1u) {
        const MbPkStep *s = &bundle->cert.steps[i];
        tb_u8(&tb, (uint8_t)s->kind);
        switch (s->kind) {
        case MB_PK_STEP_REFL:
            tb_term(&tb, a, s->a);
            break;
        case MB_PK_STEP_SYMM:
        case MB_PK_STEP_AX:
            tb_u32(&tb, s->a);
            break;
        case MB_PK_STEP_TRANS:
            tb_u32(&tb, s->a);
            tb_u32(&tb, s->b);
            break;
        case MB_PK_STEP_CONG:
            tb_u32(&tb, s->a);
            tb_u16(&tb, (uint16_t)s->count);
            for (j = 0u; j < s->count; j += 1u) {
                tb_u32(&tb, a->step_args[s->b + j]);
            }
            break;
        case MB_PK_STEP_SUBST:
            tb_u32(&tb, s->a);
            tb_u16(&tb, (uint16_t)s->count);
            for (j = 0u; j < s->count; j += 1u) {
                tb_u32(&tb, a->substs[s->b + j].var_id);
                tb_term(&tb, a, a->substs[s->b + j].replacement);
            }
            break;
        }
    }
    return tb.pos;
}

/*
 * Builds the EXACT 5 axioms, target goal, and 15-step certificate from
 * `lean/BlazeVerifiedBootstrap/ProofKernel.lean` (`blazeOptAxioms`,
 * `blazeOptGoal`, `blazeOptCert`):
 *   add(0, mul(v0, 4)) = shl(v0, 2)
 */
static void build_lean_blaze_opt_bundle(MbPkArena *a, MbPkBundle *b) {
    MbPkTermId v0;
    MbPkTermId v1;
    MbPkTermId c0;
    MbPkTermId c1;
    MbPkTermId c2;
    MbPkTermId c4;
    MbPkTermId mul_v0_4;
    MbPkTermId mul_v0_2;
    MbPkTermId shl_v0_1;
    MbPkSubstEntry sub1[2];
    MbPkSubstEntry sub3[1];
    MbPkSubstEntry sub9[1];
    uint32_t cong8[2];

    mb_pk_arena_init(a);
    memset(b, 0, sizeof(*b));

    v0 = mk_var(a, 0u);
    v1 = mk_var(a, 1u);
    c0 = mk_const(a, SYM_ZERO);
    c1 = mk_const(a, SYM_ONE);
    c2 = mk_const(a, SYM_TWO);
    c4 = mk_const(a, SYM_FOUR);
    mul_v0_4 = mk_bin(a, SYM_MUL, v0, c4);
    mul_v0_2 = mk_bin(a, SYM_MUL, v0, c2);
    shl_v0_1 = mk_bin(a, SYM_SHL, v0, c1);

    /* Ax 0: add(x, 0) = x */
    b->axioms[0].lhs = mk_bin(a, SYM_ADD, v0, c0);
    b->axioms[0].rhs = v0;
    /* Ax 1: add(x, y) = add(y, x) */
    b->axioms[1].lhs = mk_bin(a, SYM_ADD, v0, v1);
    b->axioms[1].rhs = mk_bin(a, SYM_ADD, v1, v0);
    /* Ax 2: mul(x, 4) = mul(mul(x, 2), 2) */
    b->axioms[2].lhs = mul_v0_4;
    b->axioms[2].rhs = mk_bin(a, SYM_MUL, mul_v0_2, c2);
    /* Ax 3: mul(x, 2) = shl(x, 1) */
    b->axioms[3].lhs = mul_v0_2;
    b->axioms[3].rhs = shl_v0_1;
    /* Ax 4: shl(shl(x, 1), 1) = shl(x, 2) */
    b->axioms[4].lhs = mk_bin(a, SYM_SHL, shl_v0_1, c1);
    b->axioms[4].rhs = mk_bin(a, SYM_SHL, v0, c2);
    b->axiom_count = 5u;

    /* Goal: add(0, mul(v0, 4)) = shl(v0, 2) */
    b->goal.lhs = mk_bin(a, SYM_ADD, c0, mul_v0_4);
    b->goal.rhs = mk_bin(a, SYM_SHL, v0, c2);

    /* Exact 15-step certificate (indices 0..14) matching ProofKernel.lean */
    sub1[0].var_id = 0u;
    sub1[0].replacement = c0;
    sub1[1].var_id = 1u;
    sub1[1].replacement = mul_v0_4;
    sub3[0].var_id = 0u;
    sub3[0].replacement = mul_v0_4;
    sub9[0].var_id = 0u;
    sub9[0].replacement = shl_v0_1;
    cong8[0] = 6u;
    cong8[1] = 7u;

    b->cert.steps[0] = step_ax(1u);
    b->cert.steps[1] = step_subst(a, 0u, sub1, 2u);
    b->cert.steps[2] = step_ax(0u);
    b->cert.steps[3] = step_subst(a, 2u, sub3, 1u);
    b->cert.steps[4] = step_trans(1u, 3u);
    b->cert.steps[5] = step_ax(2u);
    b->cert.steps[6] = step_ax(3u);
    b->cert.steps[7] = step_refl(c2);
    b->cert.steps[8] = step_cong(a, SYM_MUL, cong8, 2u);
    b->cert.steps[9] = step_subst(a, 6u, sub9, 1u);
    b->cert.steps[10] = step_ax(4u);
    b->cert.steps[11] = step_trans(5u, 8u);
    b->cert.steps[12] = step_trans(11u, 9u);
    b->cert.steps[13] = step_trans(12u, 10u);
    b->cert.steps[14] = step_trans(4u, 13u);
    b->cert.step_count = 15u;
}

static void test_lean_15_step_cert_and_wire_roundtrip(void) {
    static MbPkArena a;
    static MbPkBundle b;
    static MbPkArena a_dec;
    static MbPkBundle b_dec;
    uint8_t wire[4096];
    uint8_t wire2[4096];
    size_t wire_len = 0u;
    size_t wire_len2 = 0u;
    uint32_t failed = 999u;

    build_lean_blaze_opt_bundle(&a, &b);
    CHECK(mb_pk_check_cert(&a, b.axioms, b.axiom_count, &b.goal, &b.cert, &failed) == MB_PK_OK);
    CHECK(failed == 0u);

    /* Encode canonical BZPK01 wire bytes */
    wire_len = test_encode_bzpk01(&a, &b, wire, sizeof(wire));
    CHECK(wire_len > MB_PK_HEADER_LEN);
    CHECK(memcmp(wire, "BZPK01", 6u) == 0);
    CHECK(wire[6] == 1u && wire[7] == 0u);
    CHECK(wire[8] == 0u && wire[9] == 0u && wire[10] == 0u && wire[11] == 0u);

    /* Decode + verify in one shot into a fresh arena */
    CHECK(mb_pk_verify_wire(wire, wire_len, &a_dec, &b_dec, &failed) == MB_PK_OK);
    CHECK(b_dec.axiom_count == 5u);
    CHECK(b_dec.cert.step_count == 15u);

    /* Canonical determinism: re-encoding decoded bundle yields exact same bytes */
    wire_len2 = test_encode_bzpk01(&a_dec, &b_dec, wire2, sizeof(wire2));
    CHECK(wire_len2 == wire_len);
    CHECK(memcmp(wire, wire2, wire_len) == 0);
}

/*
 * Exercises ALL 6 Birkhoff rules including Symm, 0-ary Cong (Const == App(f,[])),
 * and simultaneous substitution swap: proves `((x + 0) * 2) ^ (x << 1) = 0`
 * and its symmetric flip `0 = ((x + 0) * 2) ^ (x << 1)`.
 */
static void test_xor_cancel_with_symm_zero_cong_and_simultaneous_subst(void) {
    static MbPkArena a;
    static MbPkBundle b;
    static MbPkArena a_dec;
    static MbPkBundle b_dec;
    uint8_t wire[4096];
    size_t wire_len = 0u;
    MbPkTermId v0;
    MbPkTermId v1;
    MbPkTermId c0;
    MbPkTermId c1;
    MbPkTermId c2;
    MbPkTermId shl_v0_1;
    MbPkTermId lhs_expr;
    uint32_t cong_mul[2];
    uint32_t cong_xor[2];
    MbPkSubstEntry sub_xor[1];
    MbPkSubstEntry swap_sub[2];

    mb_pk_arena_init(&a);
    memset(&b, 0, sizeof(b));
    v0 = mk_var(&a, 0u);
    v1 = mk_var(&a, 1u);
    c0 = mk_const(&a, SYM_ZERO);
    c1 = mk_const(&a, SYM_ONE);
    c2 = mk_const(&a, SYM_TWO);
    shl_v0_1 = mk_bin(&a, SYM_SHL, v0, c1);
    lhs_expr = mk_bin(&a, SYM_XOR, mk_bin(&a, SYM_MUL, mk_bin(&a, SYM_ADD, v0, c0), c2), shl_v0_1);

    /* Ax 0: add(x, 0) = x */
    b.axioms[0].lhs = mk_bin(&a, SYM_ADD, v0, c0);
    b.axioms[0].rhs = v0;
    /* Ax 1: mul(x, 2) = shl(x, 1) */
    b.axioms[1].lhs = mk_bin(&a, SYM_MUL, v0, c2);
    b.axioms[1].rhs = shl_v0_1;
    /* Ax 2: xor(x, x) = 0 */
    b.axioms[2].lhs = mk_bin(&a, SYM_XOR, v0, v0);
    b.axioms[2].rhs = c0;
    b.axiom_count = 3u;

    /* Goal: 0 = xor(mul(add(v0, 0), 2), shl(v0, 1)) */
    b.goal.lhs = c0;
    b.goal.rhs = lhs_expr;

    /* 0: add(x, 0) = x */
    b.cert.steps[0] = step_ax(0u);
    /* 1: Cong(symTwo, []) -> Const(2) = Const(2) (tests 0-ary Cong) */
    b.cert.steps[1] = step_cong(&a, SYM_TWO, NULL, 0u);
    /* 2: mul(add(x, 0), 2) = mul(x, 2) */
    cong_mul[0] = 0u;
    cong_mul[1] = 1u;
    b.cert.steps[2] = step_cong(&a, SYM_MUL, cong_mul, 2u);
    /* 3: mul(x, 2) = shl(x, 1) */
    b.cert.steps[3] = step_ax(1u);
    /* 4: mul(add(x, 0), 2) = shl(x, 1) */
    b.cert.steps[4] = step_trans(2u, 3u);
    /* 5: shl(x, 1) = shl(x, 1) */
    b.cert.steps[5] = step_refl(shl_v0_1);
    /* 6: xor(mul(add(x, 0), 2), shl(x, 1)) = xor(shl(x, 1), shl(x, 1)) */
    cong_xor[0] = 4u;
    cong_xor[1] = 5u;
    b.cert.steps[6] = step_cong(&a, SYM_XOR, cong_xor, 2u);
    /* 7: xor(x, x) = 0 */
    b.cert.steps[7] = step_ax(2u);
    /* 8: xor(shl(x, 1), shl(x, 1)) = 0 */
    sub_xor[0].var_id = 0u;
    sub_xor[0].replacement = shl_v0_1;
    b.cert.steps[8] = step_subst(&a, 7u, sub_xor, 1u);
    /* 9: xor(mul(add(x, 0), 2), shl(x, 1)) = 0 */
    b.cert.steps[9] = step_trans(6u, 8u);
    /* 10: Symm(9) -> 0 = xor(mul(add(x, 0), 2), shl(x, 1)) */
    b.cert.steps[10] = step_symm(9u);
    b.cert.step_count = 11u;

    CHECK(mb_pk_check_cert(&a, b.axioms, b.axiom_count, &b.goal, &b.cert, NULL) == MB_PK_OK);
    wire_len = test_encode_bzpk01(&a, &b, wire, sizeof(wire));
    CHECK(mb_pk_verify_wire(wire, wire_len, &a_dec, &b_dec, NULL) == MB_PK_OK);

    /* Simultaneous substitution swap: [(0 -> v1), (1 -> v0)] on add(v0, v1) = add(v1, v0)
     * must produce add(v1, v0) = add(v0, v1), NOT sequential add(v0, v0) = add(v0, v0). */
    mb_pk_arena_init(&a);
    memset(&b, 0, sizeof(b));
    v0 = mk_var(&a, 0u);
    v1 = mk_var(&a, 1u);
    b.axioms[0].lhs = mk_bin(&a, SYM_ADD, v0, v1);
    b.axioms[0].rhs = mk_bin(&a, SYM_ADD, v1, v0);
    b.axiom_count = 1u;
    b.goal.lhs = b.axioms[0].rhs;
    b.goal.rhs = b.axioms[0].lhs;
    swap_sub[0].var_id = 0u;
    swap_sub[0].replacement = v1;
    swap_sub[1].var_id = 1u;
    swap_sub[1].replacement = v0;
    b.cert.steps[0] = step_ax(0u);
    b.cert.steps[1] = step_subst(&a, 0u, swap_sub, 2u);
    b.cert.step_count = 2u;
    CHECK(mb_pk_check_cert(&a, b.axioms, b.axiom_count, &b.goal, &b.cert, NULL) == MB_PK_OK);

    /* Sequential-bug goal add(v0, v0) = add(v0, v0) MUST be rejected! */
    b.goal.lhs = mk_bin(&a, SYM_ADD, v0, v0);
    b.goal.rhs = b.goal.lhs;
    CHECK(mb_pk_check_cert(&a, b.axioms, b.axiom_count, &b.goal, &b.cert, NULL) ==
          MB_PK_ERR_GOAL_MISMATCH);
}

static void test_adversarial_step_forgeries(void) {
    static MbPkArena a;
    static MbPkBundle b;
    uint32_t failed = 0u;
    uint32_t step_idx;

    /* 1. Symm direction flip: wrap final goal in extra Symm -> goal mismatch */
    build_lean_blaze_opt_bundle(&a, &b);
    b.cert.steps[15] = step_symm(14u);
    b.cert.step_count = 16u;
    CHECK(mb_pk_check_cert(&a, b.axioms, b.axiom_count, &b.goal, &b.cert, &failed) ==
          MB_PK_ERR_GOAL_MISMATCH);
    CHECK(failed == 15u);

    /* 2. Symm flip breaking middle Trans */
    build_lean_blaze_opt_bundle(&a, &b);
    b.cert.steps[3] = step_symm(3u); /* self-ref -> OOB */
    CHECK(mb_pk_check_cert(&a, b.axioms, b.axiom_count, &b.goal, &b.cert, &failed) ==
          MB_PK_ERR_STEP_INDEX_OOB);
    CHECK(failed == 3u);

    build_lean_blaze_opt_bundle(&a, &b);
    b.cert.steps[6] = step_symm(5u); /* reverses Ax 2; breaks Cong/Trans */
    CHECK(mb_pk_check_cert(&a, b.axioms, b.axiom_count, &b.goal, &b.cert, &failed) ==
          MB_PK_ERR_TRANS_MISMATCH);

    /* 3. Invalid Trans middle term */
    build_lean_blaze_opt_bundle(&a, &b);
    b.cert.steps[4] = step_trans(1u, 2u);
    CHECK(mb_pk_check_cert(&a, b.axioms, b.axiom_count, &b.goal, &b.cert, &failed) ==
          MB_PK_ERR_TRANS_MISMATCH);
    CHECK(failed == 4u);

    /* 4. Mismatched Cong head symbol (symMul -> symAdd) */
    build_lean_blaze_opt_bundle(&a, &b);
    b.cert.steps[8].a = SYM_ADD;
    CHECK(mb_pk_check_cert(&a, b.axioms, b.axiom_count, &b.goal, &b.cert, &failed) ==
          MB_PK_ERR_TRANS_MISMATCH);
    CHECK(failed == 11u);

    /* 5. Mismatched Cong arity (2 -> 1 and 2 -> 3) */
    build_lean_blaze_opt_bundle(&a, &b);
    b.cert.steps[8].count = 1u;
    CHECK(mb_pk_check_cert(&a, b.axioms, b.axiom_count, &b.goal, &b.cert, &failed) ==
          MB_PK_ERR_TRANS_MISMATCH);
    CHECK(failed == 11u);

    build_lean_blaze_opt_bundle(&a, &b);
    {
        uint32_t bad_cong[3] = {6u, 7u, 7u};
        b.cert.steps[8] = step_cong(&a, SYM_MUL, bad_cong, 3u);
    }
    CHECK(mb_pk_check_cert(&a, b.axioms, b.axiom_count, &b.goal, &b.cert, &failed) ==
          MB_PK_ERR_TRANS_MISMATCH);
    CHECK(failed == 11u);

    /* 6. Inconsistent Subst mapping (duplicate var_id with conflicting & identical terms) */
    build_lean_blaze_opt_bundle(&a, &b);
    {
        MbPkSubstEntry dup_conflict[2];
        dup_conflict[0].var_id = 0u;
        dup_conflict[0].replacement = mk_const(&a, SYM_ZERO);
        dup_conflict[1].var_id = 0u;
        dup_conflict[1].replacement = mk_const(&a, SYM_ONE);
        b.cert.steps[1] = step_subst(&a, 0u, dup_conflict, 2u);
    }
    CHECK(mb_pk_check_cert(&a, b.axioms, b.axiom_count, &b.goal, &b.cert, &failed) ==
          MB_PK_ERR_INCONSISTENT_SUBST);
    CHECK(failed == 1u);

    build_lean_blaze_opt_bundle(&a, &b);
    {
        MbPkSubstEntry dup_same[2];
        dup_same[0].var_id = 0u;
        dup_same[0].replacement = mk_const(&a, SYM_ZERO);
        dup_same[1].var_id = 0u;
        dup_same[1].replacement = mk_const(&a, SYM_ZERO);
        b.cert.steps[1] = step_subst(&a, 0u, dup_same, 2u);
    }
    CHECK(mb_pk_check_cert(&a, b.axioms, b.axiom_count, &b.goal, &b.cert, &failed) ==
          MB_PK_ERR_INCONSISTENT_SUBST);
    CHECK(failed == 1u);

    /* 7. Out-of-range Ax index (boundary & large) */
    build_lean_blaze_opt_bundle(&a, &b);
    b.cert.steps[0] = step_ax(5u);
    CHECK(mb_pk_check_cert(&a, b.axioms, b.axiom_count, &b.goal, &b.cert, &failed) ==
          MB_PK_ERR_AXIOM_INDEX_OOB);
    CHECK(failed == 0u);

    build_lean_blaze_opt_bundle(&a, &b);
    b.cert.steps[10] = step_ax(999u);
    CHECK(mb_pk_check_cert(&a, b.axioms, b.axiom_count, &b.goal, &b.cert, &failed) ==
          MB_PK_ERR_AXIOM_INDEX_OOB);
    CHECK(failed == 10u);

    /* 8. Forward-reference step indices in Trans, Cong, Subst */
    build_lean_blaze_opt_bundle(&a, &b);
    b.cert.steps[4] = step_trans(1u, 5u);
    CHECK(mb_pk_check_cert(&a, b.axioms, b.axiom_count, &b.goal, &b.cert, &failed) ==
          MB_PK_ERR_STEP_INDEX_OOB);
    CHECK(failed == 4u);

    build_lean_blaze_opt_bundle(&a, &b);
    {
        uint32_t fwd[2] = {6u, 8u};
        b.cert.steps[8] = step_cong(&a, SYM_MUL, fwd, 2u);
    }
    CHECK(mb_pk_check_cert(&a, b.axioms, b.axiom_count, &b.goal, &b.cert, &failed) ==
          MB_PK_ERR_STEP_INDEX_OOB);
    CHECK(failed == 8u);

    build_lean_blaze_opt_bundle(&a, &b);
    b.cert.steps[1].a = 1u; /* Subst referencing itself */
    CHECK(mb_pk_check_cert(&a, b.axioms, b.axiom_count, &b.goal, &b.cert, &failed) ==
          MB_PK_ERR_STEP_INDEX_OOB);
    CHECK(failed == 1u);

    /* 9. Wrong goal */
    build_lean_blaze_opt_bundle(&a, &b);
    b.goal.rhs = mk_bin(&a, SYM_SHL, mk_var(&a, 0u), mk_const(&a, SYM_ONE));
    CHECK(mb_pk_check_cert(&a, b.axioms, b.axiom_count, &b.goal, &b.cert, &failed) ==
          MB_PK_ERR_GOAL_MISMATCH);

    /* 10. Empty cert & invalid step kind */
    build_lean_blaze_opt_bundle(&a, &b);
    b.cert.step_count = 0u;
    CHECK(mb_pk_check_cert(&a, b.axioms, b.axiom_count, &b.goal, &b.cert, NULL) ==
          MB_PK_ERR_EMPTY_CERT);

    build_lean_blaze_opt_bundle(&a, &b);
    b.cert.steps[7].kind = (MbPkStepKind)99;
    CHECK(mb_pk_check_cert(&a, b.axioms, b.axiom_count, &b.goal, &b.cert, &failed) ==
          MB_PK_ERR_INVALID_STEP_KIND);
    CHECK(failed == 7u);

    /* 11. Tamper EVERY SINGLE step 0..14 of the 15-step Lean certificate -> 100% rejected */
    for (step_idx = 0u; step_idx < 15u; step_idx += 1u) {
        build_lean_blaze_opt_bundle(&a, &b);
        b.cert.steps[step_idx] = step_refl(mk_const(&a, SYM_ZERO));
        CHECK(mb_pk_check_cert(&a, b.axioms, b.axiom_count, &b.goal, &b.cert, NULL) != MB_PK_OK);
    }
}

static void test_wire_adversarial_and_limits(void) {
    static MbPkArena a;
    static MbPkBundle b;
    static MbPkArena a_dec;
    static MbPkBundle b_dec;
    uint8_t wire[4096];
    uint8_t bad[4096];
    size_t wire_len = 0u;
    size_t cut;
    uint32_t i;

    build_lean_blaze_opt_bundle(&a, &b);
    wire_len = test_encode_bzpk01(&a, &b, wire, sizeof(wire));

    /* 1. Exhaustive truncation at EVERY byte prefix 0 .. wire_len - 1 */
    for (cut = 0u; cut < wire_len; cut += 1u) {
        MbPkStatus st = mb_pk_decode_cert(wire, cut, &a_dec, &b_dec);
        CHECK(st == MB_PK_ERR_TRUNCATED);
    }

    /* 2. Trailing byte */
    memcpy(bad, wire, wire_len);
    bad[wire_len] = 0x00u;
    CHECK(mb_pk_decode_cert(bad, wire_len + 1u, &a_dec, &b_dec) == MB_PK_ERR_TRAILING_BYTES);

    /* 3. Corrupted magic, version, reserved, flags */
    memcpy(bad, wire, wire_len);
    bad[5] = '2';
    CHECK(mb_pk_decode_cert(bad, wire_len, &a_dec, &b_dec) == MB_PK_ERR_INVALID_MAGIC);

    memcpy(bad, wire, wire_len);
    bad[6] = 2u;
    CHECK(mb_pk_decode_cert(bad, wire_len, &a_dec, &b_dec) == MB_PK_ERR_UNSUPPORTED_VERSION);

    memcpy(bad, wire, wire_len);
    bad[8] = 1u;
    CHECK(mb_pk_decode_cert(bad, wire_len, &a_dec, &b_dec) == MB_PK_ERR_NONZERO_RESERVED);

    memcpy(bad, wire, wire_len);
    bad[10] = 1u;
    CHECK(mb_pk_decode_cert(bad, wire_len, &a_dec, &b_dec) == MB_PK_ERR_NONZERO_RESERVED);

    /* 4. Non-canonical APP with arity == 0 on wire -> MB_PK_ERR_INVALID_TERM */
    {
        uint8_t noncanon[64];
        size_t p = 0u;
        memcpy(&noncanon[p], "BZPK01", 6u); p += 6u;
        noncanon[p++] = 1u; noncanon[p++] = 0u; /* version 1 */
        noncanon[p++] = 0u; noncanon[p++] = 0u; /* reserved 0 */
        noncanon[p++] = 0u; noncanon[p++] = 0u; /* flags 0 */
        noncanon[p++] = 0u; noncanon[p++] = 0u; noncanon[p++] = 0u; noncanon[p++] = 0u; /* 0 axioms */
        /* goal.lhs = tag 2 (APP), sym=0, arity=0 (illegal non-canonical) */
        noncanon[p++] = 2u;
        noncanon[p++] = 0u; noncanon[p++] = 0u; noncanon[p++] = 0u; noncanon[p++] = 0u;
        noncanon[p++] = 0u; noncanon[p++] = 0u;
        CHECK(mb_pk_decode_cert(noncanon, p, &a_dec, &b_dec) == MB_PK_ERR_INVALID_TERM);

        /* Bad term tag = 9 */
        noncanon[16] = 9u;
        CHECK(mb_pk_decode_cert(noncanon, p, &a_dec, &b_dec) == MB_PK_ERR_INVALID_TERM);

        /* Wire arity > MB_PK_MAX_ARITY */
        noncanon[16] = 2u;
        noncanon[21] = (uint8_t)(MB_PK_MAX_ARITY + 1u);
        CHECK(mb_pk_decode_cert(noncanon, p, &a_dec, &b_dec) == MB_PK_ERR_ARITY_LIMIT);

        /* Invalid step tag = 6 on wire */
        p = 0u;
        memcpy(&noncanon[p], "BZPK01", 6u); p += 6u;
        noncanon[p++] = 1u; noncanon[p++] = 0u;
        noncanon[p++] = 0u; noncanon[p++] = 0u;
        noncanon[p++] = 0u; noncanon[p++] = 0u;
        noncanon[p++] = 0u; noncanon[p++] = 0u; noncanon[p++] = 0u; noncanon[p++] = 0u; /* 0 ax */
        noncanon[p++] = 0u; noncanon[p++] = 0u; noncanon[p++] = 0u; noncanon[p++] = 0u; noncanon[p++] = 0u; /* lhs var 0 */
        noncanon[p++] = 0u; noncanon[p++] = 0u; noncanon[p++] = 0u; noncanon[p++] = 0u; noncanon[p++] = 0u; /* rhs var 0 */
        noncanon[p++] = 1u; noncanon[p++] = 0u; noncanon[p++] = 0u; noncanon[p++] = 0u; /* 1 step */
        noncanon[p++] = 6u; /* invalid step tag */
        CHECK(mb_pk_decode_cert(noncanon, p, &a_dec, &b_dec) == MB_PK_ERR_INVALID_STEP_KIND);
    }

    /* 5. Excessive wire term depth (> MB_PK_MAX_DEPTH) */
    {
        uint8_t deep[512];
        size_t p = 0u;
        memcpy(&deep[p], "BZPK01", 6u); p += 6u;
        deep[p++] = 1u; deep[p++] = 0u;
        deep[p++] = 0u; deep[p++] = 0u;
        deep[p++] = 0u; deep[p++] = 0u;
        deep[p++] = 0u; deep[p++] = 0u; deep[p++] = 0u; deep[p++] = 0u; /* 0 axioms */
        for (i = 0u; i <= MB_PK_MAX_DEPTH + 1u; i += 1u) {
            deep[p++] = 2u; /* APP */
            deep[p++] = 1u; deep[p++] = 0u; deep[p++] = 0u; deep[p++] = 0u;
            deep[p++] = 1u; deep[p++] = 0u; /* arity 1 */
        }
        deep[p++] = 0u; /* VAR 0 */
        deep[p++] = 0u; deep[p++] = 0u; deep[p++] = 0u; deep[p++] = 0u;
        CHECK(mb_pk_decode_cert(deep, p, &a_dec, &b_dec) == MB_PK_ERR_DEPTH_LIMIT);
    }

    /* 6. Excessive arity (> MB_PK_MAX_ARITY) */
    {
        MbPkTermId dummy[MB_PK_MAX_ARITY + 1u];
        MbPkTermId out_id = 0u;
        mb_pk_arena_init(&a);
        dummy[0] = mk_var(&a, 0u);
        for (i = 1u; i < MB_PK_MAX_ARITY + 1u; i += 1u) { dummy[i] = dummy[0]; }
        CHECK(mb_pk_mk_app(&a, SYM_ADD, dummy, MB_PK_MAX_ARITY + 1u, &out_id) ==
              MB_PK_ERR_ARITY_LIMIT);
    }

    /* 7. Cyclic term graph injected directly into arena -> rejected by depth limit */
    mb_pk_arena_init(&a);
    a.terms[0].kind = MB_PK_TERM_APP;
    a.terms[0].id = SYM_ADD;
    a.terms[0].arg_offset = 0u;
    a.terms[0].arg_count = 1u;
    a.args[0] = 0u;
    a.term_count = 1u;
    a.arg_count = 1u;
    CHECK(!mb_pk_term_eq(&a, 0u, 0u));
    memset(&b, 0, sizeof(b));
    b.goal.lhs = 0u;
    b.goal.rhs = 0u;
    b.cert.steps[0] = step_refl(0u);
    b.cert.step_count = 1u;
    CHECK(mb_pk_check_cert(&a, NULL, 0u, &b.goal, &b.cert, NULL) == MB_PK_ERR_DEPTH_LIMIT);

    /* 8. Exponential DAG-bomb via iterated Subst -> bounded & rejected cleanly */
    mb_pk_arena_init(&a);
    memset(&b, 0, sizeof(b));
    {
        MbPkTermId v0 = mk_var(&a, 0u);
        MbPkTermId pair = mk_bin(&a, SYM_ADD, v0, v0);
        MbPkSubstEntry sub[1];
        sub[0].var_id = 0u;
        sub[0].replacement = pair;
        b.cert.steps[0] = step_refl(pair);
        for (i = 1u; i <= MB_PK_MAX_DEPTH + 2u; i += 1u) {
            b.cert.steps[i] = step_subst(&a, i - 1u, sub, 1u);
        }
        b.cert.step_count = MB_PK_MAX_DEPTH + 3u;
        b.goal.lhs = pair;
        b.goal.rhs = pair;
        {
            MbPkStatus st = mb_pk_check_cert(&a, NULL, 0u, &b.goal, &b.cert, NULL);
            CHECK(st == MB_PK_ERR_DEPTH_LIMIT || st == MB_PK_ERR_COMPLEXITY_LIMIT ||
                  st == MB_PK_ERR_ARENA_FULL);
        }
    }

    /* 9. Null arguments, zero-axiom Refl proof, payload too large */
    CHECK(mb_pk_check_cert(NULL, NULL, 0u, &b.goal, &b.cert, NULL) == MB_PK_ERR_NULL_ARG);
    CHECK(mb_pk_decode_cert(NULL, 12u, &a_dec, &b_dec) == MB_PK_ERR_NULL_ARG);
    CHECK(mb_pk_decode_cert(wire, (size_t)MB_PK_MAX_WIRE_BYTES + 1u, &a_dec, &b_dec) ==
          MB_PK_ERR_PAYLOAD_TOO_LARGE);

    /* Zero-axiom Refl proof with axioms == NULL */
    mb_pk_arena_init(&a);
    memset(&b, 0, sizeof(b));
    b.goal.lhs = mk_var(&a, 42u);
    b.goal.rhs = b.goal.lhs;
    b.cert.steps[0] = step_refl(b.goal.lhs);
    b.cert.step_count = 1u;
    CHECK(mb_pk_check_cert(&a, NULL, 0u, &b.goal, &b.cert, NULL) == MB_PK_OK);
}

int main(void) {
    test_lean_15_step_cert_and_wire_roundtrip();
    test_xor_cancel_with_symm_zero_cong_and_simultaneous_subst();
    test_adversarial_step_forgeries();
    test_wire_adversarial_and_limits();
    printf("PASS: test_proof_kernel (%d checks)\n", g_checks);
    return 0;
}
