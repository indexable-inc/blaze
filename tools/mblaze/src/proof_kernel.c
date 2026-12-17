/*
 * proof_kernel.c — Minimal (~325 SLOC), ultra-auditable, zero-dependency
 * strict ISO C99 first-order equational proof-certificate checker (`BZPK01`)
 * mirroring `lean/BlazeVerifiedBootstrap/ProofKernel.lean` 1-to-1.
 */
#include "proof_kernel.h"

#include <string.h>

static const uint8_t MB_PK_MAGIC[MB_PK_MAGIC_LEN] = {'B', 'Z', 'P', 'K', '0', '1'};

#define PK_TRY(expr) do { MbPkStatus pk_st_ = (expr); if (pk_st_ != MB_PK_OK) return pk_st_; } while (0)

typedef struct PkReader { const uint8_t *buf; size_t len; size_t pos; } PkReader;

static bool pk_rd_le(PkReader *r, size_t n, uint32_t *out) {
    uint32_t v = 0u;
    size_t i;
    if (n > sizeof(v) || r->pos > r->len || r->len - r->pos < n) { return false; }
    for (i = 0u; i < n; i += 1u) { v |= ((uint32_t)r->buf[r->pos + i] << (8u * (uint32_t)i)); }
    r->pos += n;
    *out = v;
    return true;
}

void mb_pk_arena_init(MbPkArena *a) {
    if (a != NULL) { a->term_count = a->arg_count = a->subst_count = a->step_arg_count = 0u; }
}

static MbPkStatus pk_push_term(MbPkArena *a, MbPkTermKind kind, uint32_t id,
                               uint32_t off, uint32_t cnt, MbPkTermId *out_id) {
    if (a == NULL || out_id == NULL) { return MB_PK_ERR_NULL_ARG; }
    if (a->term_count >= MB_PK_MAX_TERMS) { return MB_PK_ERR_ARENA_FULL; }
    a->terms[a->term_count].kind = kind;
    a->terms[a->term_count].id = id;
    a->terms[a->term_count].arg_offset = off;
    a->terms[a->term_count].arg_count = cnt;
    *out_id = a->term_count;
    a->term_count += 1u;
    return MB_PK_OK;
}

MbPkStatus mb_pk_mk_var(MbPkArena *a, MbPkVarId v, MbPkTermId *out) {
    return pk_push_term(a, MB_PK_TERM_VAR, v, 0u, 0u, out);
}

MbPkStatus mb_pk_mk_const(MbPkArena *a, MbPkSymId s, MbPkTermId *out) {
    return pk_push_term(a, MB_PK_TERM_CONST, s, 0u, 0u, out);
}

MbPkStatus mb_pk_mk_app(MbPkArena *a, MbPkSymId sym, const MbPkTermId *args,
                        uint32_t cnt, MbPkTermId *out) {
    uint32_t i, off;
    if (a == NULL || out == NULL) { return MB_PK_ERR_NULL_ARG; }
    if (cnt == 0u) { return mb_pk_mk_const(a, sym, out); }
    if (args == NULL) { return MB_PK_ERR_NULL_ARG; }
    if (cnt > MB_PK_MAX_ARITY) { return MB_PK_ERR_ARITY_LIMIT; }
    if (a->term_count >= MB_PK_MAX_TERMS || a->arg_count > MB_PK_MAX_ARGS - cnt) {
        return MB_PK_ERR_ARENA_FULL;
    }
    for (i = 0u; i < cnt; i += 1u) { if (args[i] >= a->term_count) return MB_PK_ERR_INVALID_TERM; }
    off = a->arg_count;
    memmove(&a->args[off], args, (size_t)cnt * sizeof(MbPkTermId));
    a->arg_count += cnt;
    return pk_push_term(a, MB_PK_TERM_APP, sym, off, cnt, out);
}

MbPkStatus mb_pk_add_subst(MbPkArena *a, const MbPkSubstEntry *entries,
                           uint32_t cnt, uint32_t *out_off) {
    if (a == NULL || out_off == NULL) { return MB_PK_ERR_NULL_ARG; }
    if (cnt > MB_PK_MAX_SUBST_PER_STEP) { return MB_PK_ERR_TOO_MANY_SUBST; }
    if (cnt > 0u && entries == NULL) { return MB_PK_ERR_NULL_ARG; }
    if (a->subst_count > MB_PK_MAX_SUBST - cnt) { return MB_PK_ERR_ARENA_FULL; }
    *out_off = a->subst_count;
    if (cnt > 0u) {
        memmove(&a->substs[a->subst_count], entries, (size_t)cnt * sizeof(MbPkSubstEntry));
        a->subst_count += cnt;
    }
    return MB_PK_OK;
}

MbPkStatus mb_pk_add_step_args(MbPkArena *a, const uint32_t *idxs,
                               uint32_t cnt, uint32_t *out_off) {
    if (a == NULL || out_off == NULL) { return MB_PK_ERR_NULL_ARG; }
    if (cnt > MB_PK_MAX_ARITY) { return MB_PK_ERR_ARITY_LIMIT; }
    if (cnt > 0u && idxs == NULL) { return MB_PK_ERR_NULL_ARG; }
    if (a->step_arg_count > MB_PK_MAX_STEP_ARGS - cnt) { return MB_PK_ERR_ARENA_FULL; }
    *out_off = a->step_arg_count;
    if (cnt > 0u) {
        memmove(&a->step_args[a->step_arg_count], idxs, (size_t)cnt * sizeof(uint32_t));
        a->step_arg_count += cnt;
    }
    return MB_PK_OK;
}

/* Validates term bounds, kind, arity, depth, and bounded DAG traversal fuel. */
static MbPkStatus pk_term_valid(const MbPkArena *a, MbPkTermId id, uint32_t depth, uint32_t *fuel) {
    const MbPkTerm *t;
    uint32_t i;
    if (depth > MB_PK_MAX_DEPTH) { return MB_PK_ERR_DEPTH_LIMIT; }
    if (*fuel == 0u) { return MB_PK_ERR_COMPLEXITY_LIMIT; }
    *fuel -= 1u;
    if (id >= a->term_count) { return MB_PK_ERR_INVALID_TERM; }
    t = &a->terms[id];
    if (t->kind == MB_PK_TERM_VAR || t->kind == MB_PK_TERM_CONST) { return MB_PK_OK; }
    if (t->kind != MB_PK_TERM_APP) { return MB_PK_ERR_INVALID_TERM; }
    if (t->arg_count > MB_PK_MAX_ARITY) { return MB_PK_ERR_ARITY_LIMIT; }
    if (t->arg_offset > a->arg_count || t->arg_count > a->arg_count - t->arg_offset) {
        return MB_PK_ERR_INVALID_TERM;
    }
    for (i = 0u; i < t->arg_count; i += 1u) {
        PK_TRY(pk_term_valid(a, a->args[t->arg_offset + i], depth + 1u, fuel));
    }
    return MB_PK_OK;
}

static MbPkStatus pk_goal_valid(const MbPkArena *a, const MbPkEqGoal *g, uint32_t *fuel) {
    PK_TRY(pk_term_valid(a, g->lhs, 0u, fuel));
    return pk_term_valid(a, g->rhs, 0u, fuel);
}

/* Mirrors `termEq` / `termListEq` (Const(f) == App(f, [])). */
static MbPkStatus pk_term_eq_fuel(const MbPkArena *a, MbPkTermId x, MbPkTermId y,
                                  uint32_t depth, uint32_t *fuel, bool *out_eq) {
    const MbPkTerm *tx, *ty;
    uint32_t nx, ny, i;
    if (depth > MB_PK_MAX_DEPTH) { return MB_PK_ERR_DEPTH_LIMIT; }
    if (*fuel == 0u) { return MB_PK_ERR_COMPLEXITY_LIMIT; }
    *fuel -= 1u;
    if (x >= a->term_count || y >= a->term_count) { return MB_PK_ERR_INVALID_TERM; }
    if (x == y) { *out_eq = true; return MB_PK_OK; }
    tx = &a->terms[x]; ty = &a->terms[y];
    if (tx->kind == MB_PK_TERM_VAR || ty->kind == MB_PK_TERM_VAR) {
        *out_eq = (tx->kind == MB_PK_TERM_VAR && ty->kind == MB_PK_TERM_VAR && tx->id == ty->id);
        return MB_PK_OK;
    }
    if ((tx->kind != MB_PK_TERM_CONST && tx->kind != MB_PK_TERM_APP) ||
        (ty->kind != MB_PK_TERM_CONST && ty->kind != MB_PK_TERM_APP)) {
        return MB_PK_ERR_INVALID_TERM;
    }
    nx = (tx->kind == MB_PK_TERM_CONST) ? 0u : tx->arg_count;
    ny = (ty->kind == MB_PK_TERM_CONST) ? 0u : ty->arg_count;
    if (tx->id != ty->id || nx != ny) { *out_eq = false; return MB_PK_OK; }
    for (i = 0u; i < nx; i += 1u) {
        bool eq = false;
        PK_TRY(pk_term_eq_fuel(a, a->args[tx->arg_offset + i], a->args[ty->arg_offset + i],
                               depth + 1u, fuel, &eq));
        if (!eq) { *out_eq = false; return MB_PK_OK; }
    }
    *out_eq = true;
    return MB_PK_OK;
}

bool mb_pk_term_eq(const MbPkArena *a, MbPkTermId x, MbPkTermId y) {
    uint32_t fuel = MB_PK_MAX_TRAVERSAL_STEPS;
    bool eq = false;
    if (a == NULL || a->term_count > MB_PK_MAX_TERMS || a->arg_count > MB_PK_MAX_ARGS ||
        pk_term_valid(a, x, 0u, &fuel) != MB_PK_OK ||
        pk_term_valid(a, y, 0u, &fuel) != MB_PK_OK) { return false; }
    fuel = MB_PK_MAX_TRAVERSAL_STEPS;
    return pk_term_eq_fuel(a, x, y, 0u, &fuel, &eq) == MB_PK_OK && eq;
}

/* Mirrors `lookupSubst` + `applySubst` (simultaneous substitution). */
static MbPkStatus pk_apply_subst(MbPkArena *a, uint32_t off, uint32_t cnt, MbPkTermId tid,
                                 uint32_t depth, uint32_t *fuel, MbPkTermId *out_id) {
    MbPkTerm copy;
    MbPkTermId kids[MB_PK_MAX_ARITY];
    uint32_t i;
    if (depth > MB_PK_MAX_DEPTH) { return MB_PK_ERR_DEPTH_LIMIT; }
    if (*fuel == 0u) { return MB_PK_ERR_COMPLEXITY_LIMIT; }
    *fuel -= 1u;
    if (tid >= a->term_count) { return MB_PK_ERR_INVALID_TERM; }
    copy = a->terms[tid];
    if (copy.kind == MB_PK_TERM_VAR) {
        for (i = 0u; i < cnt; i += 1u) {
            if (a->substs[off + i].var_id == copy.id) {
                *out_id = a->substs[off + i].replacement;
                return MB_PK_OK;
            }
        }
        *out_id = tid;
        return MB_PK_OK;
    }
    if (copy.kind == MB_PK_TERM_CONST || copy.arg_count == 0u) { *out_id = tid; return MB_PK_OK; }
    if (copy.arg_count > MB_PK_MAX_ARITY) { return MB_PK_ERR_ARITY_LIMIT; }
    for (i = 0u; i < copy.arg_count; i += 1u) {
        PK_TRY(pk_apply_subst(a, off, cnt, a->args[copy.arg_offset + i],
                              depth + 1u, fuel, &kids[i]));
    }
    return mb_pk_mk_app(a, copy.id, kids, copy.arg_count, out_id);
}

/* Mirrors `evalStep` + `collectCongArgs` with duplicate-key subst rejection. */
static MbPkStatus pk_eval_step(MbPkArena *a, const MbPkEqGoal *axioms, size_t ax_cnt,
                               const MbPkEqGoal *der, uint32_t der_cnt,
                               const MbPkStep *s, MbPkEqGoal *out) {
    uint32_t i, j, fuel = MB_PK_MAX_TRAVERSAL_STEPS;
    switch (s->kind) {
    case MB_PK_STEP_REFL:
        PK_TRY(pk_term_valid(a, s->a, 0u, &fuel));
        out->lhs = s->a; out->rhs = s->a;
        return MB_PK_OK;
    case MB_PK_STEP_SYMM:
        if (s->a >= der_cnt) { return MB_PK_ERR_STEP_INDEX_OOB; }
        out->lhs = der[s->a].rhs; out->rhs = der[s->a].lhs;
        return MB_PK_OK;
    case MB_PK_STEP_TRANS: {
        bool eq = false;
        if (s->a >= der_cnt || s->b >= der_cnt) { return MB_PK_ERR_STEP_INDEX_OOB; }
        PK_TRY(pk_term_eq_fuel(a, der[s->a].rhs, der[s->b].lhs, 0u, &fuel, &eq));
        if (!eq) { return MB_PK_ERR_TRANS_MISMATCH; }
        out->lhs = der[s->a].lhs; out->rhs = der[s->b].rhs;
        return MB_PK_OK;
    }
    case MB_PK_STEP_CONG: {
        MbPkTermId lhs_a[MB_PK_MAX_ARITY], rhs_a[MB_PK_MAX_ARITY];
        if (s->count > MB_PK_MAX_ARITY) { return MB_PK_ERR_ARITY_LIMIT; }
        if (s->b > a->step_arg_count || s->count > a->step_arg_count - s->b) {
            return MB_PK_ERR_STEP_INDEX_OOB;
        }
        for (i = 0u; i < s->count; i += 1u) {
            uint32_t ref = a->step_args[s->b + i];
            if (ref >= der_cnt) { return MB_PK_ERR_STEP_INDEX_OOB; }
            lhs_a[i] = der[ref].lhs; rhs_a[i] = der[ref].rhs;
        }
        PK_TRY(mb_pk_mk_app(a, s->a, lhs_a, s->count, &out->lhs));
        PK_TRY(mb_pk_mk_app(a, s->a, rhs_a, s->count, &out->rhs));
        return pk_goal_valid(a, out, &fuel);
    }
    case MB_PK_STEP_SUBST:
        if (s->a >= der_cnt) { return MB_PK_ERR_STEP_INDEX_OOB; }
        if (s->count > MB_PK_MAX_SUBST_PER_STEP) { return MB_PK_ERR_TOO_MANY_SUBST; }
        if (s->b > a->subst_count || s->count > a->subst_count - s->b) {
            return MB_PK_ERR_INCONSISTENT_SUBST;
        }
        for (i = 0u; i < s->count; i += 1u) {
            PK_TRY(pk_term_valid(a, a->substs[s->b + i].replacement, 0u, &fuel));
            for (j = 0u; j < i; j += 1u) {
                if (a->substs[s->b + j].var_id == a->substs[s->b + i].var_id) {
                    return MB_PK_ERR_INCONSISTENT_SUBST;
                }
            }
        }
        PK_TRY(pk_apply_subst(a, s->b, s->count, der[s->a].lhs, 0u, &fuel, &out->lhs));
        PK_TRY(pk_apply_subst(a, s->b, s->count, der[s->a].rhs, 0u, &fuel, &out->rhs));
        return pk_goal_valid(a, out, &fuel);
    case MB_PK_STEP_AX:
        if ((size_t)s->a >= ax_cnt) { return MB_PK_ERR_AXIOM_INDEX_OOB; }
        PK_TRY(pk_goal_valid(a, &axioms[s->a], &fuel));
        *out = axioms[s->a];
        return MB_PK_OK;
    default:
        return MB_PK_ERR_INVALID_STEP_KIND;
    }
}

MbPkStatus mb_pk_check_cert(MbPkArena *a, const MbPkEqGoal *axioms, size_t ax_cnt,
                            const MbPkEqGoal *goal, const MbPkCert *cert, uint32_t *failed_step) {
    MbPkEqGoal derived[MB_PK_MAX_STEPS];
    uint32_t i, fuel = MB_PK_MAX_TRAVERSAL_STEPS;
    bool lhs_eq = false, rhs_eq = false;
    if (failed_step != NULL) { *failed_step = 0u; }
    if (a == NULL || goal == NULL || cert == NULL || (ax_cnt > 0u && axioms == NULL)) {
        return MB_PK_ERR_NULL_ARG;
    }
    if (ax_cnt > MB_PK_MAX_AXIOMS) { return MB_PK_ERR_TOO_MANY_AXIOMS; }
    if (a->term_count > MB_PK_MAX_TERMS || a->arg_count > MB_PK_MAX_ARGS ||
        a->subst_count > MB_PK_MAX_SUBST || a->step_arg_count > MB_PK_MAX_STEP_ARGS) {
        return MB_PK_ERR_ARENA_FULL;
    }
    if (cert->step_count == 0u) { return MB_PK_ERR_EMPTY_CERT; }
    if (cert->step_count > MB_PK_MAX_STEPS) { return MB_PK_ERR_TOO_MANY_STEPS; }
    for (i = 0u; i < cert->step_count; i += 1u) {
        MbPkStatus st = pk_eval_step(a, axioms, ax_cnt, derived, i, &cert->steps[i], &derived[i]);
        if (st != MB_PK_OK) { if (failed_step != NULL) *failed_step = i; return st; }
    }
    PK_TRY(pk_goal_valid(a, goal, &fuel));
    PK_TRY(pk_term_eq_fuel(a, derived[cert->step_count - 1u].lhs, goal->lhs, 0u, &fuel, &lhs_eq));
    PK_TRY(pk_term_eq_fuel(a, derived[cert->step_count - 1u].rhs, goal->rhs, 0u, &fuel, &rhs_eq));
    if (!lhs_eq || !rhs_eq) {
        if (failed_step != NULL) { *failed_step = cert->step_count - 1u; }
        return MB_PK_ERR_GOAL_MISMATCH;
    }
    return MB_PK_OK;
}

static MbPkStatus pk_decode_term(PkReader *r, MbPkArena *a, uint32_t depth, MbPkTermId *out) {
    uint32_t tag, id, arity, i;
    MbPkTermId kids[MB_PK_MAX_ARITY];
    if (depth > MB_PK_MAX_DEPTH) { return MB_PK_ERR_DEPTH_LIMIT; }
    if (!pk_rd_le(r, 1u, &tag)) { return MB_PK_ERR_TRUNCATED; }
    if (tag == 0u || tag == 1u) {
        if (!pk_rd_le(r, 4u, &id)) { return MB_PK_ERR_TRUNCATED; }
        return (tag == 0u) ? mb_pk_mk_var(a, id, out) : mb_pk_mk_const(a, id, out);
    }
    if (tag != 2u) { return MB_PK_ERR_INVALID_TERM; }
    if (!pk_rd_le(r, 4u, &id) || !pk_rd_le(r, 2u, &arity)) { return MB_PK_ERR_TRUNCATED; }
    if (arity == 0u) { return MB_PK_ERR_INVALID_TERM; }
    if (arity > MB_PK_MAX_ARITY) { return MB_PK_ERR_ARITY_LIMIT; }
    for (i = 0u; i < arity; i += 1u) { PK_TRY(pk_decode_term(r, a, depth + 1u, &kids[i])); }
    return mb_pk_mk_app(a, id, kids, arity, out);
}

static MbPkStatus pk_decode_goal(PkReader *r, MbPkArena *a, MbPkEqGoal *g) {
    PK_TRY(pk_decode_term(r, a, 0u, &g->lhs));
    return pk_decode_term(r, a, 0u, &g->rhs);
}

MbPkStatus mb_pk_decode_cert(const uint8_t *wire, size_t wire_len, MbPkArena *a, MbPkBundle *out) {
    PkReader r;
    uint32_t ver, rsv, flags, cnt, tag, i, j;
    if (wire == NULL || a == NULL || out == NULL) { return MB_PK_ERR_NULL_ARG; }
    if (wire_len > (size_t)MB_PK_MAX_WIRE_BYTES) { return MB_PK_ERR_PAYLOAD_TOO_LARGE; }
    if (wire_len < MB_PK_HEADER_LEN) { return MB_PK_ERR_TRUNCATED; }
    if (memcmp(wire, MB_PK_MAGIC, MB_PK_MAGIC_LEN) != 0) { return MB_PK_ERR_INVALID_MAGIC; }
    mb_pk_arena_init(a);
    memset(out, 0, sizeof(*out));
    r.buf = wire; r.len = wire_len; r.pos = MB_PK_MAGIC_LEN;
    if (!pk_rd_le(&r, 2u, &ver) || !pk_rd_le(&r, 2u, &rsv) || !pk_rd_le(&r, 2u, &flags)) {
        return MB_PK_ERR_TRUNCATED;
    }
    if (ver != MB_PK_WIRE_VERSION) { return MB_PK_ERR_UNSUPPORTED_VERSION; }
    if (rsv != 0u || flags != 0u) { return MB_PK_ERR_NONZERO_RESERVED; }
    if (!pk_rd_le(&r, 4u, &out->axiom_count)) { return MB_PK_ERR_TRUNCATED; }
    if (out->axiom_count > MB_PK_MAX_AXIOMS) { return MB_PK_ERR_TOO_MANY_AXIOMS; }
    for (i = 0u; i < out->axiom_count; i += 1u) { PK_TRY(pk_decode_goal(&r, a, &out->axioms[i])); }
    PK_TRY(pk_decode_goal(&r, a, &out->goal));
    if (!pk_rd_le(&r, 4u, &out->cert.step_count)) { return MB_PK_ERR_TRUNCATED; }
    if (out->cert.step_count > MB_PK_MAX_STEPS) { return MB_PK_ERR_TOO_MANY_STEPS; }
    for (i = 0u; i < out->cert.step_count; i += 1u) {
        MbPkStep *s = &out->cert.steps[i];
        if (!pk_rd_le(&r, 1u, &tag)) { return MB_PK_ERR_TRUNCATED; }
        s->a = 0u; s->b = 0u; s->count = 0u;
        if (tag == 0u) {
            s->kind = MB_PK_STEP_REFL;
            PK_TRY(pk_decode_term(&r, a, 0u, &s->a));
        } else if (tag == 1u || tag == 5u) {
            s->kind = (tag == 1u) ? MB_PK_STEP_SYMM : MB_PK_STEP_AX;
            if (!pk_rd_le(&r, 4u, &s->a)) { return MB_PK_ERR_TRUNCATED; }
        } else if (tag == 2u) {
            s->kind = MB_PK_STEP_TRANS;
            if (!pk_rd_le(&r, 4u, &s->a) || !pk_rd_le(&r, 4u, &s->b)) { return MB_PK_ERR_TRUNCATED; }
        } else if (tag == 3u) {
            uint32_t idxs[MB_PK_MAX_ARITY];
            s->kind = MB_PK_STEP_CONG;
            if (!pk_rd_le(&r, 4u, &s->a) || !pk_rd_le(&r, 2u, &cnt)) { return MB_PK_ERR_TRUNCATED; }
            if (cnt > MB_PK_MAX_ARITY) { return MB_PK_ERR_ARITY_LIMIT; }
            for (j = 0u; j < cnt; j += 1u) { if (!pk_rd_le(&r, 4u, &idxs[j])) return MB_PK_ERR_TRUNCATED; }
            s->count = cnt;
            PK_TRY(mb_pk_add_step_args(a, (cnt > 0u) ? idxs : NULL, cnt, &s->b));
        } else if (tag == 4u) {
            MbPkSubstEntry es[MB_PK_MAX_SUBST_PER_STEP];
            s->kind = MB_PK_STEP_SUBST;
            if (!pk_rd_le(&r, 4u, &s->a) || !pk_rd_le(&r, 2u, &cnt)) { return MB_PK_ERR_TRUNCATED; }
            if (cnt > MB_PK_MAX_SUBST_PER_STEP) { return MB_PK_ERR_TOO_MANY_SUBST; }
            for (j = 0u; j < cnt; j += 1u) {
                if (!pk_rd_le(&r, 4u, &es[j].var_id)) { return MB_PK_ERR_TRUNCATED; }
                PK_TRY(pk_decode_term(&r, a, 0u, &es[j].replacement));
            }
            s->count = cnt;
            PK_TRY(mb_pk_add_subst(a, (cnt > 0u) ? es : NULL, cnt, &s->b));
        } else {
            return MB_PK_ERR_INVALID_STEP_KIND;
        }
    }
    return (r.pos == r.len) ? MB_PK_OK : MB_PK_ERR_TRAILING_BYTES;
}

MbPkStatus mb_pk_verify_wire(const uint8_t *wire, size_t wire_len, MbPkArena *a,
                             MbPkBundle *out, uint32_t *failed_step) {
    if (failed_step != NULL) { *failed_step = 0u; }
    PK_TRY(mb_pk_decode_cert(wire, wire_len, a, out));
    return mb_pk_check_cert(a, out->axioms, (size_t)out->axiom_count,
                            &out->goal, &out->cert, failed_step);
}
