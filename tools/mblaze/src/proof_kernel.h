/*
 * proof_kernel.h — Minimal (~325 SLOC), zero-dependency strict ISO C99
 * first-order equational proof-certificate checker (`BZPK01`) mirroring
 * `lean/BlazeVerifiedBootstrap/ProofKernel.lean` 1-to-1.
 *
 * Implements Birkhoff's 6 equational inference rules (Refl, Symm, Trans,
 * Cong, Subst, Ax) over first-order terms (Var, Const, App) plus a canonical
 * deterministic binary wire decoder (`BZPK01`) with strict bounds/depth limits.
 *
 * Uses ONLY standard ISO C99 headers (<stdbool.h>, <stddef.h>, <stdint.h>).
 */
#ifndef MBLAZE_PROOF_KERNEL_H
#define MBLAZE_PROOF_KERNEL_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#define MB_PK_MAGIC_LEN 6u
#define MB_PK_WIRE_VERSION 1u
#define MB_PK_HEADER_LEN 12u
#define MB_PK_MAX_WIRE_BYTES (UINT32_C(1024) * UINT32_C(1024))

#define MB_PK_MAX_TERMS 2048u
#define MB_PK_MAX_ARGS 4096u
#define MB_PK_MAX_SUBST 1024u
#define MB_PK_MAX_STEP_ARGS 1024u
#define MB_PK_MAX_STEPS 512u
#define MB_PK_MAX_AXIOMS 256u
#define MB_PK_MAX_ARITY 32u
#define MB_PK_MAX_SUBST_PER_STEP 64u
#define MB_PK_MAX_DEPTH 32u
#define MB_PK_MAX_TRAVERSAL_STEPS UINT32_C(65536)

typedef uint32_t MbPkTermId;
typedef uint32_t MbPkSymId;
typedef uint32_t MbPkVarId;

typedef enum MbPkStatus {
    MB_PK_OK = 0,
    MB_PK_ERR_NULL_ARG,
    MB_PK_ERR_INVALID_MAGIC,
    MB_PK_ERR_UNSUPPORTED_VERSION,
    MB_PK_ERR_NONZERO_RESERVED,
    MB_PK_ERR_PAYLOAD_TOO_LARGE,
    MB_PK_ERR_TRUNCATED,
    MB_PK_ERR_TRAILING_BYTES,
    MB_PK_ERR_ARENA_FULL,
    MB_PK_ERR_DEPTH_LIMIT,
    MB_PK_ERR_ARITY_LIMIT,
    MB_PK_ERR_COMPLEXITY_LIMIT,
    MB_PK_ERR_TOO_MANY_AXIOMS,
    MB_PK_ERR_TOO_MANY_STEPS,
    MB_PK_ERR_TOO_MANY_SUBST,
    MB_PK_ERR_INVALID_TERM,
    MB_PK_ERR_INVALID_STEP_KIND,
    MB_PK_ERR_EMPTY_CERT,
    MB_PK_ERR_STEP_INDEX_OOB,
    MB_PK_ERR_AXIOM_INDEX_OOB,
    MB_PK_ERR_TRANS_MISMATCH,
    MB_PK_ERR_INCONSISTENT_SUBST,
    MB_PK_ERR_GOAL_MISMATCH
} MbPkStatus;

typedef enum MbPkTermKind {
    MB_PK_TERM_VAR = 0,
    MB_PK_TERM_CONST = 1,
    MB_PK_TERM_APP = 2
} MbPkTermKind;

typedef struct MbPkTerm {
    MbPkTermKind kind;
    uint32_t id;          /* var_id for VAR; sym_id for CONST / APP */
    uint32_t arg_offset;  /* index into arena->args for APP */
    uint32_t arg_count;   /* child count for APP (0 for VAR / CONST) */
} MbPkTerm;

typedef struct MbPkEqGoal {
    MbPkTermId lhs;
    MbPkTermId rhs;
} MbPkEqGoal;

typedef struct MbPkSubstEntry {
    MbPkVarId var_id;
    MbPkTermId replacement;
} MbPkSubstEntry;

typedef enum MbPkStepKind {
    MB_PK_STEP_REFL = 0,
    MB_PK_STEP_SYMM = 1,
    MB_PK_STEP_TRANS = 2,
    MB_PK_STEP_CONG = 3,
    MB_PK_STEP_SUBST = 4,
    MB_PK_STEP_AX = 5
} MbPkStepKind;

typedef struct MbPkStep {
    MbPkStepKind kind;
    uint32_t a;     /* Refl: term_id; Symm/Trans/Subst: idx1; Cong: sym; Ax: ax_idx */
    uint32_t b;     /* Trans: idx2; Cong: step_arg_offset; Subst: subst_offset */
    uint32_t count; /* Cong: arg_count; Subst: subst_count */
} MbPkStep;

typedef struct MbPkCert {
    MbPkStep steps[MB_PK_MAX_STEPS];
    uint32_t step_count;
} MbPkCert;

typedef struct MbPkBundle {
    MbPkEqGoal axioms[MB_PK_MAX_AXIOMS];
    uint32_t axiom_count;
    MbPkEqGoal goal;
    MbPkCert cert;
} MbPkBundle;

typedef struct MbPkArena {
    MbPkTerm terms[MB_PK_MAX_TERMS];
    uint32_t term_count;
    MbPkTermId args[MB_PK_MAX_ARGS];
    uint32_t arg_count;
    MbPkSubstEntry substs[MB_PK_MAX_SUBST];
    uint32_t subst_count;
    uint32_t step_args[MB_PK_MAX_STEP_ARGS];
    uint32_t step_arg_count;
} MbPkArena;

/* Initializes an empty term/substitution/argument arena. */
void mb_pk_arena_init(MbPkArena *arena);

/* Term and auxiliary pool constructors (zero heap allocation). */
MbPkStatus mb_pk_mk_var(MbPkArena *arena, MbPkVarId var_id, MbPkTermId *out_id);
MbPkStatus mb_pk_mk_const(MbPkArena *arena, MbPkSymId sym_id, MbPkTermId *out_id);
MbPkStatus mb_pk_mk_app(MbPkArena *arena, MbPkSymId sym_id, const MbPkTermId *args,
                        uint32_t arg_count, MbPkTermId *out_id);
MbPkStatus mb_pk_add_subst(MbPkArena *arena, const MbPkSubstEntry *entries,
                           uint32_t count, uint32_t *out_offset);
MbPkStatus mb_pk_add_step_args(MbPkArena *arena, const uint32_t *indices,
                               uint32_t count, uint32_t *out_offset);

/* Structural equality on first-order terms (Const(f) == App(f, [])). */
bool mb_pk_term_eq(const MbPkArena *arena, MbPkTermId a, MbPkTermId b);

/*
 * Minimal equational proof-certificate checker mirroring Lean's `checkCert`.
 * Verifies every step in order against `axioms`, checks structural equality,
 * congruence, substitution consistency, and verifies the final step equals `goal`.
 * `out_failed_step` is optional (may be NULL).
 */
MbPkStatus mb_pk_check_cert(MbPkArena *arena, const MbPkEqGoal *axioms,
                            size_t axiom_count, const MbPkEqGoal *goal,
                            const MbPkCert *cert, uint32_t *out_failed_step);

/* Decodes canonical `BZPK01` wire bytes into `arena` and `out_bundle`. */
MbPkStatus mb_pk_decode_cert(const uint8_t *wire, size_t wire_len,
                             MbPkArena *arena, MbPkBundle *out_bundle);

/* Decodes and verifies a canonical `BZPK01` wire certificate in one call. */
MbPkStatus mb_pk_verify_wire(const uint8_t *wire, size_t wire_len,
                             MbPkArena *arena, MbPkBundle *out_bundle,
                             uint32_t *out_failed_step);

#endif /* MBLAZE_PROOF_KERNEL_H */
