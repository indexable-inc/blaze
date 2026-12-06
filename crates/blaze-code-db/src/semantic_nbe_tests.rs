//! Unit tests, 256-seed `blaze-sim` DSTs, and planted-bug controls for [`crate::semantic_id`]
//! and [`crate::nbe`].
//!
//! Pure `#![no_std]`, `#![blaze::sans_io]`, `#![forbid(unsafe_code)]`, **zero `core::fmt`**,
//! **zero `as` casts**, **zero leaked allocations** (`Counting::assert_empty()` on every test).

#![blaze::sans_io]

use core::alloc::Allocator;
use core::mem;

use blaze_own::planted::{Plant, Plants};
use blaze_own::testing::{Counting, TestHeap};
use blaze_own::{BrandedAlloc, LinearGuard, with_brand};
use blaze_sim::{Broken, Config, Tape, check, controls};

use crate::nbe::{
    EnvId, NbeArena, NbeEngine, NbeError, NbeLimits, NbeTerm, NbeTermField, NbeType, NbeTypeField,
    NbeTypeId, NormalId, TermId, Val, ValId,
};
use crate::plant::CodeDbPlant;
use crate::semantic_id::{
    BinOp, BlzPgoKey, EffectAtom, ExprId, IntKind, Param, ProofCertDigest, RecordExprField,
    RecordTyField, RefinementClause, RenamePreservationIndex, SemExpr, SemType, SemanticArena,
    SemanticItemId, SemanticItemKind, SourceOrigin, Span, UnOp, WarmCodeKey,
};

// ---------------------------------------------------------------------------
// 1. Struct layout proofs (zero stored allocators) + zero leaks
// ---------------------------------------------------------------------------

#[test]
fn semantic_and_nbe_zero_stored_allocators_and_zero_leaks() {
    #[cfg(target_pointer_width = "64")]
    {
        assert_eq!(mem::size_of::<SemanticItemId>(), 32);
        assert_eq!(mem::size_of::<ProofCertDigest>(), 32);
        assert_eq!(mem::size_of::<BlzPgoKey>(), 32);
        assert_eq!(mem::size_of::<WarmCodeKey>(), 32);
        // The private capability vectors retain 16-byte buffers and store no allocator.
        assert_eq!(mem::size_of::<RenamePreservationIndex<'_>>(), 48);
        assert_eq!(mem::size_of::<NbeArena<'_>>(), 128);
        assert_eq!(mem::size_of::<SemanticArena<'_>>(), 208);
        assert_eq!(mem::size_of::<NbeEngine<'_>>(), 144);
    }

    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let arena = SemanticArena::new();
        arena.free(&alloc);
        let idx = RenamePreservationIndex::new();
        idx.free(&alloc);
        let nbe_arena = NbeArena::new();
        nbe_arena.free(&alloc);
        let engine = NbeEngine::new(NbeLimits::DEFAULT);
        engine.free(&alloc);
    });
    counting.assert_empty();
}

// ---------------------------------------------------------------------------
// 2. Unit tests: Alpha-equivalence & move/path/span/comment invariance
// ---------------------------------------------------------------------------

fn make_origin<'id, A: Allocator>(
    arena: &mut SemanticArena<'id>,
    human_name: &str,
    module_path: &str,
    file_path: &str,
    comment: &str,
    span: Span,
    alloc: &BrandedAlloc<'id, A>,
) -> SourceOrigin {
    SourceOrigin {
        human_name: arena.intern_name(human_name, alloc).expect("human_name"),
        module_path: arena.intern_name(module_path, alloc).expect("module_path"),
        file_path: arena.intern_name(file_path, alloc).expect("file_path"),
        comment: arena.intern_name(comment, alloc).expect("comment"),
        span,
    }
}

#[test]
fn semantic_id_alpha_equivalence_and_move_invariance() {
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let mut arena = LinearGuard::new(SemanticArena::new(), |a| a.free(&alloc));

        // 1. `fn add(a: i32, b: i32) -> i32 { a + b }`
        let i32_ty = arena.add_ty(SemType::Int(IntKind::I32), &alloc).unwrap();
        let n_a = arena.intern_name("a", &alloc).unwrap();
        let n_b = arena.intern_name("b", &alloc).unwrap();
        let e_a = arena.add_expr_with_span(Span::new(10, 11), SemExpr::Var(n_a), &alloc).unwrap();
        let e_b = arena.add_expr_with_span(Span::new(14, 15), SemExpr::Var(n_b), &alloc).unwrap();
        let body_add = arena
            .add_expr_with_span(
                Span::new(10, 15),
                SemExpr::Binary { op: BinOp::Add, lhs: e_a, rhs: e_b },
                &alloc,
            )
            .unwrap();
        let orig1 = make_origin(
            &mut arena,
            "add",
            "crate::math",
            "src/math.rs",
            "/// Adds two integers",
            Span::new(0, 42),
            &alloc,
        );
        let item_add = arena
            .add_item(
                SemanticItemKind::Fn,
                orig1,
                &[],
                &[Param { name: n_a, ty: i32_ty }, Param { name: n_b, ty: i32_ty }],
                i32_ty,
                &[],
                &[],
                body_add,
                &alloc,
            )
            .unwrap();

        // 2. `fn sum(x: i32, y: i32) -> i32 { x + y }` in a totally different file/module/span!
        let n_x = arena.intern_name("x", &alloc).unwrap();
        let n_y = arena.intern_name("y", &alloc).unwrap();
        let e_x =
            arena.add_expr_with_span(Span::new(901, 902), SemExpr::Var(n_x), &alloc).unwrap();
        let e_y =
            arena.add_expr_with_span(Span::new(905, 906), SemExpr::Var(n_y), &alloc).unwrap();
        let body_sum = arena
            .add_expr_with_span(
                Span::new(900, 910),
                SemExpr::Binary { op: BinOp::Add, lhs: e_x, rhs: e_y },
                &alloc,
            )
            .unwrap();
        let orig2 = make_origin(
            &mut arena,
            "sum",
            "crate::core::ops::arith",
            "src/core/ops/arith.rs",
            "// completely different doc comment & whitespace",
            Span::new(850, 999),
            &alloc,
        );
        let item_sum = arena
            .add_item(
                SemanticItemKind::Fn,
                orig2,
                &[],
                &[Param { name: n_x, ty: i32_ty }, Param { name: n_y, ty: i32_ty }],
                i32_ty,
                &[],
                &[],
                body_sum,
                &alloc,
            )
            .unwrap();

        let id_add = arena.compute_semantic_id(item_add, &alloc).unwrap();
        let id_sum = arena.compute_semantic_id(item_sum, &alloc).unwrap();
        assert_eq!(id_add, id_sum, "alpha-renaming + relocation MUST be bit-identical");
        assert!(!id_add.is_empty());

        // 3. Generic type-variable alpha-equivalence + nested let shadowing + lambda alpha-renaming:
        //    `fn pair<T, U>(p: T, q: U) -> (U, T) { let tmp = p; let tmp = (q, tmp); tmp }`
        // vs `fn swap<A, B>(u: A, v: B) -> (B, A) { let z = u; let w = (v, z); w }`
        let tp_t = arena.intern_name("T", &alloc).unwrap();
        let tp_u = arena.intern_name("U", &alloc).unwrap();
        let ty_t = arena.add_ty(SemType::TyVar(tp_t), &alloc).unwrap();
        let ty_u = arena.add_ty(SemType::TyVar(tp_u), &alloc).unwrap();
        let ret_ut = arena.add_tuple_ty(&[ty_u, ty_t], &alloc).unwrap();

        let n_p = arena.intern_name("p", &alloc).unwrap();
        let n_q = arena.intern_name("q", &alloc).unwrap();
        let n_tmp = arena.intern_name("tmp", &alloc).unwrap();
        let ep = arena.add_expr(SemExpr::Var(n_p), &alloc).unwrap();
        let eq = arena.add_expr(SemExpr::Var(n_q), &alloc).unwrap();
        let etmp1 = arena.add_expr(SemExpr::Var(n_tmp), &alloc).unwrap();
        let etup1 = arena.add_tuple(Span::new(1, 5), &[eq, etmp1], &alloc).unwrap();
        let etmp2 = arena.add_expr(SemExpr::Var(n_tmp), &alloc).unwrap();
        let inner_let1 = arena
            .add_expr(
                SemExpr::Let { binder: n_tmp, ty: None, value: etup1, body: etmp2 },
                &alloc,
            )
            .unwrap();
        let outer_let1 = arena
            .add_expr(
                SemExpr::Let { binder: n_tmp, ty: None, value: ep, body: inner_let1 },
                &alloc,
            )
            .unwrap();
        let item_gen1 = arena
            .add_item(
                SemanticItemKind::Fn,
                orig1,
                &[tp_t, tp_u],
                &[Param { name: n_p, ty: ty_t }, Param { name: n_q, ty: ty_u }],
                ret_ut,
                &[],
                &[],
                outer_let1,
                &alloc,
            )
            .unwrap();

        let tp_a = arena.intern_name("A", &alloc).unwrap();
        let tp_b = arena.intern_name("B", &alloc).unwrap();
        let ty_a = arena.add_ty(SemType::TyVar(tp_a), &alloc).unwrap();
        let ty_b = arena.add_ty(SemType::TyVar(tp_b), &alloc).unwrap();
        let ret_ba = arena.add_tuple_ty(&[ty_b, ty_a], &alloc).unwrap();

        let n_u = arena.intern_name("u", &alloc).unwrap();
        let n_v = arena.intern_name("v", &alloc).unwrap();
        let n_z = arena.intern_name("z", &alloc).unwrap();
        let n_w = arena.intern_name("w", &alloc).unwrap();
        let eu = arena.add_expr(SemExpr::Var(n_u), &alloc).unwrap();
        let ev = arena.add_expr(SemExpr::Var(n_v), &alloc).unwrap();
        let ez = arena.add_expr(SemExpr::Var(n_z), &alloc).unwrap();
        let etup2 = arena.add_tuple(Span::new(77, 88), &[ev, ez], &alloc).unwrap();
        let ew = arena.add_expr(SemExpr::Var(n_w), &alloc).unwrap();
        let inner_let2 = arena
            .add_expr(SemExpr::Let { binder: n_w, ty: None, value: etup2, body: ew }, &alloc)
            .unwrap();
        let outer_let2 = arena
            .add_expr(
                SemExpr::Let { binder: n_z, ty: None, value: eu, body: inner_let2 },
                &alloc,
            )
            .unwrap();
        let item_gen2 = arena
            .add_item(
                SemanticItemKind::Fn,
                orig2,
                &[tp_a, tp_b],
                &[Param { name: n_u, ty: ty_a }, Param { name: n_v, ty: ty_b }],
                ret_ba,
                &[],
                &[],
                outer_let2,
                &alloc,
            )
            .unwrap();

        assert_eq!(
            arena.compute_semantic_id(item_gen1, &alloc).unwrap(),
            arena.compute_semantic_id(item_gen2, &alloc).unwrap(),
            "type-param + shadowed let alpha-renaming MUST be bit-identical"
        );
    });
    counting.assert_empty();
}

// ---------------------------------------------------------------------------
// 3. Unit tests: Commutative ops, effect-row sorting, refinement sorting, sensitivity
// ---------------------------------------------------------------------------

#[test]
fn semantic_id_commutative_effects_refinements_and_sensitivity() {
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let mut arena = LinearGuard::new(SemanticArena::new(), |a| a.free(&alloc));

        let i64_ty = arena.add_ty(SemType::Int(IntKind::I64), &alloc).unwrap();
        let n_a = arena.intern_name("a", &alloc).unwrap();
        let n_b = arena.intern_name("b", &alloc).unwrap();
        let n_x = arena.intern_name("x", &alloc).unwrap();
        let n_y = arena.intern_name("y", &alloc).unwrap();
        let orig = make_origin(&mut arena, "f", "m", "f.rs", "", Span::ZERO, &alloc);

        // Commutative `a + b` == `b + a` (with `{Alloc, Fs}` == `{Fs, Alloc, Alloc}` and reordered refinements!)
        let ea = arena.add_expr(SemExpr::Var(n_a), &alloc).unwrap();
        let eb = arena.add_expr(SemExpr::Var(n_b), &alloc).unwrap();
        let ab_add =
            arena.add_expr(SemExpr::Binary { op: BinOp::Add, lhs: ea, rhs: eb }, &alloc).unwrap();

        let ex = arena.add_expr(SemExpr::Var(n_x), &alloc).unwrap();
        let ey = arena.add_expr(SemExpr::Var(n_y), &alloc).unwrap();
        let yx_add =
            arena.add_expr(SemExpr::Binary { op: BinOp::Add, lhs: ey, rhs: ex }, &alloc).unwrap();

        let zero = arena.add_expr(SemExpr::Int(0), &alloc).unwrap();
        let pred_a =
            arena.add_expr(SemExpr::Binary { op: BinOp::Gt, lhs: ea, rhs: zero }, &alloc).unwrap();
        let pred_x =
            arena.add_expr(SemExpr::Binary { op: BinOp::Gt, lhs: ex, rhs: zero }, &alloc).unwrap();

        let f1 = arena
            .add_item(
                SemanticItemKind::Fn,
                orig,
                &[],
                &[Param { name: n_a, ty: i64_ty }, Param { name: n_b, ty: i64_ty }],
                i64_ty,
                &[EffectAtom::Alloc, EffectAtom::Fs],
                &[
                    RefinementClause::IntRange { param_name: n_a, lo: 0, hi: 100 },
                    RefinementClause::NonZero { param_name: n_b },
                    RefinementClause::Predicate(pred_a),
                ],
                ab_add,
                &alloc,
            )
            .unwrap();

        let f2 = arena
            .add_item(
                SemanticItemKind::Fn,
                orig,
                &[],
                &[Param { name: n_x, ty: i64_ty }, Param { name: n_y, ty: i64_ty }],
                i64_ty,
                &[EffectAtom::Fs, EffectAtom::Alloc, EffectAtom::Fs],
                &[
                    RefinementClause::Predicate(pred_x),
                    RefinementClause::NonZero { param_name: n_y },
                    RefinementClause::IntRange { param_name: n_x, lo: 0, hi: 100 },
                ],
                yx_add,
                &alloc,
            )
            .unwrap();

        let id1 = arena.compute_semantic_id(f1, &alloc).unwrap();
        let id2 = arena.compute_semantic_id(f2, &alloc).unwrap();
        assert_eq!(
            id1, id2,
            "commutative operand order + effect-row permutation + refinement permutation MUST match"
        );

        // Non-commutative `a - b` != `b - a`!
        let ab_sub =
            arena.add_expr(SemExpr::Binary { op: BinOp::Sub, lhs: ea, rhs: eb }, &alloc).unwrap();
        let ba_sub =
            arena.add_expr(SemExpr::Binary { op: BinOp::Sub, lhs: eb, rhs: ea }, &alloc).unwrap();
        let f_sub1 = arena
            .add_item(
                SemanticItemKind::Fn,
                orig,
                &[],
                &[Param { name: n_a, ty: i64_ty }, Param { name: n_b, ty: i64_ty }],
                i64_ty,
                &[],
                &[],
                ab_sub,
                &alloc,
            )
            .unwrap();
        let f_sub2 = arena
            .add_item(
                SemanticItemKind::Fn,
                orig,
                &[],
                &[Param { name: n_a, ty: i64_ty }, Param { name: n_b, ty: i64_ty }],
                i64_ty,
                &[],
                &[],
                ba_sub,
                &alloc,
            )
            .unwrap();
        assert_ne!(
            arena.compute_semantic_id(f_sub1, &alloc).unwrap(),
            arena.compute_semantic_id(f_sub2, &alloc).unwrap(),
            "non-commutative Sub MUST preserve operand order"
        );

        // Sensitivity: changing operator (`Add` -> `Mul`) ALWAYS changes SemanticItemId!
        let ab_mul =
            arena.add_expr(SemExpr::Binary { op: BinOp::Mul, lhs: ea, rhs: eb }, &alloc).unwrap();
        let f_mul = arena
            .add_item(
                SemanticItemKind::Fn,
                orig,
                &[],
                &[Param { name: n_a, ty: i64_ty }, Param { name: n_b, ty: i64_ty }],
                i64_ty,
                &[EffectAtom::Alloc, EffectAtom::Fs],
                &[
                    RefinementClause::IntRange { param_name: n_a, lo: 0, hi: 100 },
                    RefinementClause::NonZero { param_name: n_b },
                    RefinementClause::Predicate(pred_a),
                ],
                ab_mul,
                &alloc,
            )
            .unwrap();
        assert_ne!(id1, arena.compute_semantic_id(f_mul, &alloc).unwrap());

        // Sensitivity: changing literal (`Int(1)` -> `Int(2)`) ALWAYS changes SemanticItemId!
        let lit1 = arena.add_expr(SemExpr::Int(1), &alloc).unwrap();
        let lit2 = arena.add_expr(SemExpr::Int(2), &alloc).unwrap();
        assert_ne!(
            arena.compute_expr_semantic_id(lit1, &alloc).unwrap(),
            arena.compute_expr_semantic_id(lit2, &alloc).unwrap()
        );

        // Sensitivity: changing effect row (`{Alloc, Fs}` -> `{Alloc, Net}`) ALWAYS changes id!
        let f_net = arena
            .add_item(
                SemanticItemKind::Fn,
                orig,
                &[],
                &[Param { name: n_a, ty: i64_ty }, Param { name: n_b, ty: i64_ty }],
                i64_ty,
                &[EffectAtom::Alloc, EffectAtom::Net],
                &[
                    RefinementClause::IntRange { param_name: n_a, lo: 0, hi: 100 },
                    RefinementClause::NonZero { param_name: n_b },
                    RefinementClause::Predicate(pred_a),
                ],
                ab_add,
                &alloc,
            )
            .unwrap();
        assert_ne!(id1, arena.compute_semantic_id(f_net, &alloc).unwrap());

        // Sensitivity: changing refinement bound (`0..=100` -> `0..=101`) ALWAYS changes id!
        let f_ref = arena
            .add_item(
                SemanticItemKind::Fn,
                orig,
                &[],
                &[Param { name: n_a, ty: i64_ty }, Param { name: n_b, ty: i64_ty }],
                i64_ty,
                &[EffectAtom::Alloc, EffectAtom::Fs],
                &[
                    RefinementClause::IntRange { param_name: n_a, lo: 0, hi: 101 },
                    RefinementClause::NonZero { param_name: n_b },
                    RefinementClause::Predicate(pred_a),
                ],
                ab_add,
                &alloc,
            )
            .unwrap();
        assert_ne!(id1, arena.compute_semantic_id(f_ref, &alloc).unwrap());

        // Structural record literal field order `{ b: 2, a: 1 }` == `{ a: 1, b: 2 }`!
        let rec1 = arena
            .add_record(
                Span::ZERO,
                &[
                    RecordExprField { label: n_b, value: lit2 },
                    RecordExprField { label: n_a, value: lit1 },
                ],
                &alloc,
            )
            .unwrap();
        let rec2 = arena
            .add_record(
                Span::new(50, 80),
                &[
                    RecordExprField { label: n_a, value: lit1 },
                    RecordExprField { label: n_b, value: lit2 },
                ],
                &alloc,
            )
            .unwrap();
        assert_eq!(
            arena.compute_expr_semantic_id(rec1, &alloc).unwrap(),
            arena.compute_expr_semantic_id(rec2, &alloc).unwrap()
        );

        // Structural record TYPE field order `{ b: i64, a: bool }` == `{ a: bool, b: i64 }`!
        let bool_ty = arena.add_ty(SemType::Bool, &alloc).unwrap();
        let rec_ty1 = arena
            .add_record_ty(
                &[
                    RecordTyField { label: n_b, ty: i64_ty },
                    RecordTyField { label: n_a, ty: bool_ty },
                ],
                &alloc,
            )
            .unwrap();
        let rec_ty2 = arena
            .add_record_ty(
                &[
                    RecordTyField { label: n_a, ty: bool_ty },
                    RecordTyField { label: n_b, ty: i64_ty },
                ],
                &alloc,
            )
            .unwrap();
        let f_rec1 = arena
            .add_item(
                SemanticItemKind::Fn,
                orig,
                &[],
                &[Param { name: n_a, ty: rec_ty1 }],
                rec_ty1,
                &[],
                &[],
                ea,
                &alloc,
            )
            .unwrap();
        let f_rec2 = arena
            .add_item(
                SemanticItemKind::Fn,
                orig,
                &[],
                &[Param { name: n_x, ty: rec_ty2 }],
                rec_ty2,
                &[],
                &[],
                ex,
                &alloc,
            )
            .unwrap();
        assert_eq!(
            arena.compute_semantic_id(f_rec1, &alloc).unwrap(),
            arena.compute_semantic_id(f_rec2, &alloc).unwrap()
        );
    });
    counting.assert_empty();
}

// ---------------------------------------------------------------------------
// 4. Unit tests: Merkle DAG cross-item calls & RenamePreservationIndex
// ---------------------------------------------------------------------------

#[test]
fn semantic_id_merkle_dag_and_rename_preservation_index() {
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let mut arena = LinearGuard::new(SemanticArena::new(), |a| a.free(&alloc));

        let i32_ty = arena.add_ty(SemType::Int(IntKind::I32), &alloc).unwrap();
        let n_a = arena.intern_name("a", &alloc).unwrap();
        let n_b = arena.intern_name("b", &alloc).unwrap();
        let n_x = arena.intern_name("x", &alloc).unwrap();
        let n_y = arena.intern_name("y", &alloc).unwrap();

        // Callee before rename: `crate::math::add(a, b) { a + b }`
        let ea = arena.add_expr(SemExpr::Var(n_a), &alloc).unwrap();
        let eb = arena.add_expr(SemExpr::Var(n_b), &alloc).unwrap();
        let add_body =
            arena.add_expr(SemExpr::Binary { op: BinOp::Add, lhs: ea, rhs: eb }, &alloc).unwrap();
        let orig_add = make_origin(&mut arena, "add", "crate::math", "src/math.rs", "", Span::ZERO, &alloc);
        let add_item = arena
            .add_item(
                SemanticItemKind::Fn,
                orig_add,
                &[],
                &[Param { name: n_a, ty: i32_ty }, Param { name: n_b, ty: i32_ty }],
                i32_ty,
                &[],
                &[],
                add_body,
                &alloc,
            )
            .unwrap();
        let add_sid = arena.compute_semantic_id(add_item, &alloc).unwrap();

        // Callee after rename & module move: `crate::arith::sum(x, y) { y + x }`
        let ex = arena.add_expr(SemExpr::Var(n_x), &alloc).unwrap();
        let ey = arena.add_expr(SemExpr::Var(n_y), &alloc).unwrap();
        let sum_body =
            arena.add_expr(SemExpr::Binary { op: BinOp::Add, lhs: ey, rhs: ex }, &alloc).unwrap();
        let orig_sum =
            make_origin(&mut arena, "sum", "crate::arith", "src/arith.rs", "", Span::new(9, 99), &alloc);
        let sum_item = arena
            .add_item(
                SemanticItemKind::Fn,
                orig_sum,
                &[],
                &[Param { name: n_x, ty: i32_ty }, Param { name: n_y, ty: i32_ty }],
                i32_ty,
                &[],
                &[],
                sum_body,
                &alloc,
            )
            .unwrap();
        let sum_sid = arena.compute_semantic_id(sum_item, &alloc).unwrap();
        assert_eq!(add_sid, sum_sid);

        // Caller calls callee via Merkle DAG `SemExpr::ItemRef(add_sid)`!
        let callee_before = arena.add_expr(SemExpr::ItemRef(add_sid), &alloc).unwrap();
        let call_before = arena.add_call(Span::ZERO, callee_before, &[ea, ea], &alloc).unwrap();
        let caller_orig =
            make_origin(&mut arena, "double", "crate::lib", "src/lib.rs", "", Span::ZERO, &alloc);
        let caller_before = arena
            .add_item(
                SemanticItemKind::Fn,
                caller_orig,
                &[],
                &[Param { name: n_a, ty: i32_ty }],
                i32_ty,
                &[],
                &[],
                call_before,
                &alloc,
            )
            .unwrap();

        let callee_after = arena.add_expr(SemExpr::ItemRef(sum_sid), &alloc).unwrap();
        let call_after = arena.add_call(Span::new(100, 120), callee_after, &[ex, ex], &alloc).unwrap();
        let caller_after_orig =
            make_origin(&mut arena, "twice", "crate::ops", "src/ops.rs", "", Span::new(50, 150), &alloc);
        let caller_after = arena
            .add_item(
                SemanticItemKind::Fn,
                caller_after_orig,
                &[],
                &[Param { name: n_x, ty: i32_ty }],
                i32_ty,
                &[],
                &[],
                call_after,
                &alloc,
            )
            .unwrap();

        let caller_sid_before = arena.compute_semantic_id(caller_before, &alloc).unwrap();
        let caller_sid_after = arena.compute_semantic_id(caller_after, &alloc).unwrap();
        assert_eq!(
            caller_sid_before, caller_sid_after,
            "renaming helper + caller MUST preserve caller SemanticItemId"
        );

        // Populate RenamePreservationIndex with ProofDb / .blzpgo / WarmCodeImage bindings.
        let mut idx_before =
            LinearGuard::new(RenamePreservationIndex::new(), |i| i.free(&alloc));
        let proof_add = ProofCertDigest([0xA1; 32]);
        let pgo_add = BlzPgoKey([0xB1; 32]);
        let warm_add = WarmCodeKey([0xC1; 32]);
        idx_before
            .register_item(add_sid, "crate::math::add", proof_add, pgo_add, warm_add, &alloc)
            .unwrap();

        let proof_caller = ProofCertDigest([0xA2; 32]);
        let pgo_caller = BlzPgoKey([0xB2; 32]);
        let warm_caller = WarmCodeKey([0xC2; 32]);
        idx_before
            .register_item(
                caller_sid_before,
                "crate::lib::double",
                proof_caller,
                pgo_caller,
                warm_caller,
                &alloc,
            )
            .unwrap();

        // Snapshot index before refactor, then execute renames/moves on `idx_after`.
        let mut idx_after =
            LinearGuard::new(idx_before.clone_in(&alloc).unwrap(), |i| i.free(&alloc));
        assert!(
            idx_after
                .rename_human_path(add_sid, "crate::math::add", "crate::arith::sum", &alloc)
                .unwrap()
        );
        assert!(
            idx_after
                .rename_human_path(
                    caller_sid_after,
                    "crate::lib::double",
                    "crate::ops::twice",
                    &alloc,
                )
                .unwrap()
        );

        // Verify 0 invalidations across ProofDb, .blzpgo, and WarmCodeImage!
        let report = RenamePreservationIndex::verify_refactor_preserves_proofs(
            &idx_before,
            &idx_after,
            &[add_sid, caller_sid_before],
        );
        assert!(report.is_zero_invalidation());
        assert_eq!(report.preserved_count, 2);
        assert_eq!(report.invalidated_proofs, 0);
        assert_eq!(report.invalidated_pgo, 0);
        assert_eq!(report.invalidated_warm_code, 0);

        // Query by SemanticItemId returns preserved artifacts + updated human path!
        let view = idx_after.query_by_semantic_id(add_sid).expect("found");
        assert_eq!(view.proof_cert_digest, proof_add);
        assert_eq!(view.blzpgo_key, pgo_add);
        assert_eq!(view.warm_code_key, warm_add);
        assert_eq!(view.human_path_count(), 1);
        assert_eq!(view.human_path(0), Some("crate::arith::sum"));
        assert!(!view.contains_human_path("crate::math::add"));

        // Register an alpha-equivalent duplicate in another crate -> detected by find_alpha_duplicates!
        idx_after
            .register_item(
                add_sid,
                "crate::legacy::plus_two",
                ProofCertDigest::EMPTY,
                BlzPgoKey::EMPTY,
                WarmCodeKey::EMPTY,
                &alloc,
            )
            .unwrap();
        let dupes =
            LinearGuard::new(idx_after.find_alpha_duplicates(&alloc).unwrap(), |d| d.free(&alloc));
        assert_eq!(dupes.len(), 1);
        assert_eq!(dupes.as_slice()[0].semantic_id, add_sid);
        assert_eq!(dupes.as_slice()[0].path_count, 2);
    });
    counting.assert_empty();
}

// ---------------------------------------------------------------------------
// 5. Unit tests: NbE beta/eta equivalence, comptime types & bounded fuel
// ---------------------------------------------------------------------------

#[test]
fn nbe_beta_eta_comptime_types_and_bounded_fuel() {
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let mut arena = LinearGuard::new(NbeArena::new(), |a| a.free(&alloc));
        let mut engine = LinearGuard::new(NbeEngine::new(NbeLimits::DEFAULT), |e| e.free(&alloc));

        let ty_any = arena.add_type(NbeType::Any, &alloc).unwrap();
        let ty_unit = arena.add_type(NbeType::Unit, &alloc).unwrap();
        let ty_bool = arena.add_type(NbeType::Bool, &alloc).unwrap();
        let ty_i64 = arena.add_type(NbeType::Int(IntKind::I64), &alloc).unwrap();
        let ty_u0 = arena.add_type(NbeType::Universe(0), &alloc).unwrap();

        // 1. Beta equivalence: `(λx. x + 1) 41` == `42` (EXACT same NormalTerm & SemanticItemId!)
        let v0 = arena.add_term(NbeTerm::Var(0), &alloc).unwrap();
        let lit1 = arena.add_term(NbeTerm::Int(1), &alloc).unwrap();
        let lit41 = arena.add_term(NbeTerm::Int(41), &alloc).unwrap();
        let lit42 = arena.add_term(NbeTerm::Int(42), &alloc).unwrap();
        let add_x_1 = arena
            .add_term(NbeTerm::BinOp { op: BinOp::Add, lhs: v0, rhs: lit1 }, &alloc)
            .unwrap();
        let inc_lam =
            arena.add_term(NbeTerm::Lam { param_ty: ty_i64, body: add_x_1 }, &alloc).unwrap();
        let app_41 = arena.add_term(NbeTerm::App { fun: inc_lam, arg: lit41 }, &alloc).unwrap();

        let (nf_app, sid_app) = engine.normalize_to_semantic_id(&arena, app_41, &alloc).unwrap();
        let (nf_42, sid_42) = engine.normalize_to_semantic_id(&arena, lit42, &alloc).unwrap();
        assert!(engine.normal_terms_equal(&arena, nf_app, nf_42).unwrap());
        assert_eq!(sid_app, sid_42);

        // 2. Type-level const normalization: `[u32; (λx. x + 1) 41]` == `[u32; 42]`!
        let ty_u32_term = arena.add_term(NbeTerm::TyInt(IntKind::U32), &alloc).unwrap();
        let arr_ty_redex = arena
            .add_term(NbeTerm::TyArray { elem: ty_u32_term, len: app_41 }, &alloc)
            .unwrap();
        let arr_ty_42 = arena
            .add_term(NbeTerm::TyArray { elem: ty_u32_term, len: lit42 }, &alloc)
            .unwrap();
        let (nf_t1, sid_t1) =
            engine.normalize_to_semantic_id(&arena, arr_ty_redex, &alloc).unwrap();
        let (nf_t2, sid_t2) = engine.normalize_to_semantic_id(&arena, arr_ty_42, &alloc).unwrap();
        assert!(engine.normal_terms_equal(&arena, nf_t1, nf_t2).unwrap());
        assert_eq!(sid_t1, sid_t2);

        // 3. First-class comptime type function: `(λ(T: Type 0). (T, T)) u32` == `(u32, u32)`!
        let pair_t = arena.ty_level_tuple(&[v0, v0], &alloc).unwrap();
        let pair_fn =
            arena.add_term(NbeTerm::Lam { param_ty: ty_u0, body: pair_t }, &alloc).unwrap();
        let pair_u32_redex =
            arena.add_term(NbeTerm::App { fun: pair_fn, arg: ty_u32_term }, &alloc).unwrap();
        let pair_u32_direct = arena.ty_level_tuple(&[ty_u32_term, ty_u32_term], &alloc).unwrap();
        let (nf_p1, sid_p1) =
            engine.normalize_to_semantic_id(&arena, pair_u32_redex, &alloc).unwrap();
        let (nf_p2, sid_p2) =
            engine.normalize_to_semantic_id(&arena, pair_u32_direct, &alloc).unwrap();
        assert!(engine.normal_terms_equal(&arena, nf_p1, nf_p2).unwrap());
        assert_eq!(sid_p1, sid_p2);

        // 4. Function eta equivalence: `λ(f: i64 -> i64). λ(x: i64). f x` == `λ(f: i64 -> i64). f`!
        let ty_fn = arena.ty_arrow(ty_i64, ty_i64, &alloc).unwrap();
        let v1 = arena.add_term(NbeTerm::Var(1), &alloc).unwrap();
        let f_app_x = arena.add_term(NbeTerm::App { fun: v1, arg: v0 }, &alloc).unwrap();
        let lam_x_fx =
            arena.add_term(NbeTerm::Lam { param_ty: ty_i64, body: f_app_x }, &alloc).unwrap();
        let eta_expanded_fn =
            arena.add_term(NbeTerm::Lam { param_ty: ty_fn, body: lam_x_fx }, &alloc).unwrap();
        let eta_short_fn =
            arena.add_term(NbeTerm::Lam { param_ty: ty_fn, body: v0 }, &alloc).unwrap();
        let (nf_e1, sid_e1) =
            engine.normalize_to_semantic_id(&arena, eta_expanded_fn, &alloc).unwrap();
        let (nf_e2, sid_e2) =
            engine.normalize_to_semantic_id(&arena, eta_short_fn, &alloc).unwrap();
        assert!(engine.normal_terms_equal(&arena, nf_e1, nf_e2).unwrap());
        assert_eq!(sid_e1, sid_e2);

        // 5. Tuple eta equivalence: `λ(p: (i64, bool)). (p.0, p.1)` == `λ(p: (i64, bool)). p`!
        let ty_pair = arena.ty_tuple(&[ty_i64, ty_bool], &alloc).unwrap();
        let p0 = arena.add_term(NbeTerm::TupleProj { base: v0, index: 0 }, &alloc).unwrap();
        let p1 = arena.add_term(NbeTerm::TupleProj { base: v0, index: 1 }, &alloc).unwrap();
        let pair_p0_p1 = arena.tuple(&[p0, p1], &alloc).unwrap();
        let tup_eta1 =
            arena.add_term(NbeTerm::Lam { param_ty: ty_pair, body: pair_p0_p1 }, &alloc).unwrap();
        let tup_eta2 =
            arena.add_term(NbeTerm::Lam { param_ty: ty_pair, body: v0 }, &alloc).unwrap();
        let (nf_te1, sid_te1) =
            engine.normalize_to_semantic_id(&arena, tup_eta1, &alloc).unwrap();
        let (nf_te2, sid_te2) =
            engine.normalize_to_semantic_id(&arena, tup_eta2, &alloc).unwrap();
        assert!(engine.normal_terms_equal(&arena, nf_te1, nf_te2).unwrap());
        assert_eq!(sid_te1, sid_te2);

        // 6. Record eta + field-order canonicalization:
        //    `λ(r: { a: i64, b: bool }). { b: r.b, a: r.a }` == `λ(r: { a: i64, b: bool }). r`!
        let fa = arena.intern_field("a", &alloc).unwrap();
        let fb = arena.intern_field("b", &alloc).unwrap();
        let ty_rec = arena
            .ty_record(
                &[NbeTypeField { label: fb, ty: ty_bool }, NbeTypeField { label: fa, ty: ty_i64 }],
                &alloc,
            )
            .unwrap();
        let r_a = arena.add_term(NbeTerm::RecordProj { base: v0, field: fa }, &alloc).unwrap();
        let r_b = arena.add_term(NbeTerm::RecordProj { base: v0, field: fb }, &alloc).unwrap();
        let rec_rebuilt = arena
            .record(
                &[NbeTermField { label: fb, term: r_b }, NbeTermField { label: fa, term: r_a }],
                &alloc,
            )
            .unwrap();
        let rec_eta1 =
            arena.add_term(NbeTerm::Lam { param_ty: ty_rec, body: rec_rebuilt }, &alloc).unwrap();
        let rec_eta2 =
            arena.add_term(NbeTerm::Lam { param_ty: ty_rec, body: v0 }, &alloc).unwrap();
        let (nf_re1, sid_re1) =
            engine.normalize_to_semantic_id(&arena, rec_eta1, &alloc).unwrap();
        let (nf_re2, sid_re2) =
            engine.normalize_to_semantic_id(&arena, rec_eta2, &alloc).unwrap();
        assert!(engine.normal_terms_equal(&arena, nf_re1, nf_re2).unwrap());
        assert_eq!(sid_re1, sid_re2);

        // 7. Unit eta equivalence: `λ(u: ()). u` == `λ(u: ()). ()`!
        let unit_lit = arena.add_term(NbeTerm::Unit, &alloc).unwrap();
        let u_eta1 = arena.add_term(NbeTerm::Lam { param_ty: ty_unit, body: v0 }, &alloc).unwrap();
        let u_eta2 =
            arena.add_term(NbeTerm::Lam { param_ty: ty_unit, body: unit_lit }, &alloc).unwrap();
        let (nf_ue1, sid_ue1) = engine.normalize_to_semantic_id(&arena, u_eta1, &alloc).unwrap();
        let (nf_ue2, sid_ue2) = engine.normalize_to_semantic_id(&arena, u_eta2, &alloc).unwrap();
        assert!(engine.normal_terms_equal(&arena, nf_ue1, nf_ue2).unwrap());
        assert_eq!(sid_ue1, sid_ue2);

        // 8. Stuck commutative canonicalization: `λx. x + 1` == `λx. 1 + x`!
        let add_1_x = arena
            .add_term(NbeTerm::BinOp { op: BinOp::Add, lhs: lit1, rhs: v0 }, &alloc)
            .unwrap();
        let lam_1_x =
            arena.add_term(NbeTerm::Lam { param_ty: ty_i64, body: add_1_x }, &alloc).unwrap();
        let (nf_c1, sid_c1) = engine.normalize_to_semantic_id(&arena, inc_lam, &alloc).unwrap();
        let (nf_c2, sid_c2) = engine.normalize_to_semantic_id(&arena, lam_1_x, &alloc).unwrap();
        assert!(engine.normal_terms_equal(&arena, nf_c1, nf_c2).unwrap());
        assert_eq!(sid_c1, sid_c2);

        // 9. Lowering bridge from `SemanticArena` -> `NbeArena` -> `SemanticItemId`!
        let mut sem = LinearGuard::new(SemanticArena::new(), |a| a.free(&alloc));
        let i64_sem = sem.add_ty(SemType::Int(IntKind::I64), &alloc).unwrap();
        let sx = sem.intern_name("x", &alloc).unwrap();
        let svx = sem.add_expr(SemExpr::Var(sx), &alloc).unwrap();
        let s1 = sem.add_expr(SemExpr::Int(1), &alloc).unwrap();
        let s41 = sem.add_expr(SemExpr::Int(41), &alloc).unwrap();
        let sadd =
            sem.add_expr(SemExpr::Binary { op: BinOp::Add, lhs: svx, rhs: s1 }, &alloc).unwrap();
        let slam = sem
            .add_lambda(Span::ZERO, &[Param { name: sx, ty: i64_sem }], Some(i64_sem), sadd, &alloc)
            .unwrap();
        let scall = sem.add_call(Span::ZERO, slam, &[s41], &alloc).unwrap();
        let lowered = arena.lower_sem_expr(&sem, scall, &alloc).unwrap();
        let (nf_low, sid_low) = engine.normalize_to_semantic_id(&arena, lowered, &alloc).unwrap();
        assert!(engine.normal_terms_equal(&arena, nf_low, nf_42).unwrap());
        assert_eq!(sid_low, sid_42);

        // 10. Bounded-fuel refusal on diverging Omega combinator `(λx. x x) (λx. x x)`!
        let self_app = arena.add_term(NbeTerm::App { fun: v0, arg: v0 }, &alloc).unwrap();
        let omega_half =
            arena.add_term(NbeTerm::Lam { param_ty: ty_any, body: self_app }, &alloc).unwrap();
        let omega =
            arena.add_term(NbeTerm::App { fun: omega_half, arg: omega_half }, &alloc).unwrap();
        let mut bounded_engine = LinearGuard::new(
            NbeEngine::new(NbeLimits { max_fuel: 128, max_depth: 64, max_nodes: 4096 }),
            |e| e.free(&alloc),
        );
        let div_res = bounded_engine.normalize(&arena, omega, &alloc);
        assert_eq!(div_res, Err(NbeError::FuelExhausted));
    });
    counting.assert_empty();
}

// ---------------------------------------------------------------------------
// 6. 256-Seed blaze-sim DST + Planted-Bug Controls for SemanticItemId
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum SemanticPlant {
    None,
    HashRawIdentifiers,
    HashSourceSpans,
    SkipEffectRowHash,
}

impl Plants for SemanticPlant {}

impl SemanticPlant {
    const fn to_codedb(self) -> CodeDbPlant {
        match self {
            SemanticPlant::None => CodeDbPlant::None,
            SemanticPlant::HashRawIdentifiers => CodeDbPlant::HashRawIdentifiers,
            SemanticPlant::HashSourceSpans => CodeDbPlant::HashSourceSpans,
            SemanticPlant::SkipEffectRowHash => CodeDbPlant::SkipEffectRowHash,
        }
    }
}

blaze_sim::plants! {
    impl SemanticPlant breaks &'static str {
        None,
        HashRawIdentifiers => &"alpha-equivalence violated",
        HashSourceSpans => &"move-invariance violated",
        SkipEffectRowHash => &"effect-row sensitivity violated",
    }
}

const NAMES_A: [&str; 8] = ["a0", "a1", "a2", "a3", "loc0", "loc1", "loc2", "loc3"];
const NAMES_B: [&str; 8] = ["z_alpha", "z_beta", "z_gamma", "z_delta", "v_tmp0", "v_tmp1", "v_tmp2", "v_tmp3"];
const TP_NAMES_A: [&str; 3] = ["T0", "T1", "T2"];
const TP_NAMES_B: [&str; 3] = ["U_first", "U_second", "U_third"];
const MODS_A: [&str; 4] = ["crate::a", "crate::b::c", "crate::math", "crate::core"];
const MODS_B: [&str; 4] = ["crate::moved::x", "crate::other::y", "crate::z", "crate::refactor::dst"];
const FILES_A: [&str; 4] = ["src/a.rs", "src/b.rs", "src/math.rs", "src/lib.rs"];
const FILES_B: [&str; 4] = ["src/moved/x.rs", "src/other/y.rs", "src/z.rs", "src/dst.rs"];
const EFFECTS_POOL: [EffectAtom; 6] = [
    EffectAtom::Alloc,
    EffectAtom::Fs,
    EffectAtom::Net,
    EffectAtom::Clock,
    EffectAtom::Panic,
    EffectAtom::Io,
];
const BINOPS_POOL: [BinOp; 10] = [
    BinOp::Add,
    BinOp::Sub,
    BinOp::Mul,
    BinOp::BitAnd,
    BinOp::BitOr,
    BinOp::BitXor,
    BinOp::Eq,
    BinOp::Ne,
    BinOp::Lt,
    BinOp::Ge,
];

/// Generates two structurally identical ASTs in `arena`:
/// - `e1`: using `NAMES_A` and `span_offset_1`
/// - `e2`: alpha-renamed using `NAMES_B` and `span_offset_2`, with random commutative operand swaps!
fn gen_paired_expr<'id, A: Allocator>(
    tape: &Tape,
    arena: &mut SemanticArena<'id>,
    scope_a: &[crate::semantic_id::NameId],
    scope_b: &[crate::semantic_id::NameId],
    next_local_idx: usize,
    depth: u32,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(ExprId, ExprId), &'static str> {
    let sp1 = Span::new(
        u32::try_from(tape.range(0..500, "span1_start")).unwrap_or(0),
        u32::try_from(tape.range(500..1000, "span1_end")).unwrap_or(500),
    );
    let sp2 = Span::new(
        u32::try_from(tape.range(2000..4000, "span2_start")).unwrap_or(2000),
        u32::try_from(tape.range(4000..6000, "span2_end")).unwrap_or(4000),
    );

    let max_kind = if depth == 0 { 2 } else { 5 };
    let kind = tape.range(0..max_kind, "expr_kind");
    match kind {
        0 => {
            // Bound variable reference (same De Bruijn slot, completely different identifier name!)
            let idx = usize::try_from(tape.range(0..u64::try_from(scope_a.len()).unwrap_or(1), "var_idx"))
                .unwrap_or(0);
            let e1 = arena
                .add_expr_with_span(sp1, SemExpr::Var(scope_a[idx]), alloc)
                .map_err(|_| "alloc")?;
            let e2 = arena
                .add_expr_with_span(sp2, SemExpr::Var(scope_b[idx]), alloc)
                .map_err(|_| "alloc")?;
            Ok((e1, e2))
        }
        1 => {
            // Integer literal
            let raw = tape.range(0..200, "int_lit");
            let v = i64::try_from(raw).unwrap_or(0) - 100;
            let e1 = arena.add_expr_with_span(sp1, SemExpr::Int(v), alloc).map_err(|_| "alloc")?;
            let e2 = arena.add_expr_with_span(sp2, SemExpr::Int(v), alloc).map_err(|_| "alloc")?;
            Ok((e1, e2))
        }
        2 => {
            // Binary op (randomly swap operands in `e2` when commutative!)
            let op_idx = usize::try_from(tape.range(0..10, "binop")).unwrap_or(0);
            let op = BINOPS_POOL[op_idx];
            let (l1, l2) = gen_paired_expr(tape, arena, scope_a, scope_b, next_local_idx, depth - 1, alloc)?;
            let (r1, r2) = gen_paired_expr(tape, arena, scope_a, scope_b, next_local_idx, depth - 1, alloc)?;
            let swap = op.is_commutative() && tape.bool("swap_comm");
            let e1 = arena
                .add_expr_with_span(sp1, SemExpr::Binary { op, lhs: l1, rhs: r1 }, alloc)
                .map_err(|_| "alloc")?;
            let (l2_use, r2_use) = if swap { (r2, l2) } else { (l2, r2) };
            let e2 = arena
                .add_expr_with_span(sp2, SemExpr::Binary { op, lhs: l2_use, rhs: r2_use }, alloc)
                .map_err(|_| "alloc")?;
            Ok((e1, e2))
        }
        3 => {
            // Let binding with alpha-renamed local binder!
            let (v1, v2) = gen_paired_expr(tape, arena, scope_a, scope_b, next_local_idx, depth - 1, alloc)?;
            let slot = next_local_idx % NAMES_A.len();
            let na = arena.intern_name(NAMES_A[slot], alloc).map_err(|_| "alloc")?;
            let nb = arena.intern_name(NAMES_B[slot], alloc).map_err(|_| "alloc")?;
            let mut next_a = [na; 16];
            let mut next_b = [nb; 16];
            let len = scope_a.len().min(15);
            next_a[..len].copy_from_slice(&scope_a[..len]);
            next_b[..len].copy_from_slice(&scope_b[..len]);
            next_a[len] = na;
            next_b[len] = nb;
            let (b1, b2) = gen_paired_expr(
                tape,
                arena,
                &next_a[..=len],
                &next_b[..=len],
                next_local_idx + 1,
                depth - 1,
                alloc,
            )?;
            let e1 = arena
                .add_expr_with_span(
                    sp1,
                    SemExpr::Let { binder: na, ty: None, value: v1, body: b1 },
                    alloc,
                )
                .map_err(|_| "alloc")?;
            let e2 = arena
                .add_expr_with_span(
                    sp2,
                    SemExpr::Let { binder: nb, ty: None, value: v2, body: b2 },
                    alloc,
                )
                .map_err(|_| "alloc")?;
            Ok((e1, e2))
        }
        _ => {
            // Unary op
            let u_idx = tape.range(0..2, "unop");
            let op = if u_idx == 0 { UnOp::Neg } else { UnOp::BitNot };
            let (x1, x2) = gen_paired_expr(tape, arena, scope_a, scope_b, next_local_idx, depth - 1, alloc)?;
            let e1 = arena
                .add_expr_with_span(sp1, SemExpr::Unary { op, operand: x1 }, alloc)
                .map_err(|_| "alloc")?;
            let e2 = arena
                .add_expr_with_span(sp2, SemExpr::Unary { op, operand: x2 }, alloc)
                .map_err(|_| "alloc")?;
            Ok((e1, e2))
        }
    }
}

fn run_semantic_id_dst(tape: &Tape, sem_plant: SemanticPlant) -> Result<(), Broken<&'static str>> {
    let plant = Plant(sem_plant.to_codedb());
    let counting = Counting::new(TestHeap);
    let mut outcome: Result<(), Broken<&'static str>> = Ok(());

    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let mut arena = LinearGuard::new(SemanticArena::new(), |a| a.free(&alloc));

        let n_params = usize::try_from(tape.range(1..4, "param_count")).unwrap_or(1);
        let n_tparams = usize::try_from(tape.range(1..3, "tparam_count")).unwrap_or(1);
        let depth = u32::try_from(tape.range(1..4, "ast_depth")).unwrap_or(2);

        let i64_ty = arena.add_ty(SemType::Int(IntKind::I64), &alloc).unwrap();
        let mut tp_a = [crate::semantic_id::NameId(0); 3];
        let mut tp_b = [crate::semantic_id::NameId(0); 3];
        for i in 0..n_tparams {
            tp_a[i] = arena.intern_name(TP_NAMES_A[i], &alloc).unwrap();
            tp_b[i] = arena.intern_name(TP_NAMES_B[i], &alloc).unwrap();
        }
        let tv_a0 = arena.add_ty(SemType::TyVar(tp_a[0]), &alloc).unwrap();
        let tv_b0 = arena.add_ty(SemType::TyVar(tp_b[0]), &alloc).unwrap();

        let mut p_names_a = [crate::semantic_id::NameId(0); 4];
        let mut p_names_b = [crate::semantic_id::NameId(0); 4];
        let mut params_a = [Param { name: p_names_a[0], ty: i64_ty }; 4];
        let mut params_b = [Param { name: p_names_b[0], ty: i64_ty }; 4];
        for i in 0..n_params {
            p_names_a[i] = arena.intern_name(NAMES_A[i], &alloc).unwrap();
            p_names_b[i] = arena.intern_name(NAMES_B[i], &alloc).unwrap();
            let ty_a = if i == 0 && tape.bool("use_tyvar") { tv_a0 } else { i64_ty };
            let ty_b = if ty_a == tv_a0 { tv_b0 } else { i64_ty };
            params_a[i] = Param { name: p_names_a[i], ty: ty_a };
            params_b[i] = Param { name: p_names_b[i], ty: ty_b };
        }

        let (body_a, body_b) = match gen_paired_expr(
            tape,
            &mut arena,
            &p_names_a[..n_params],
            &p_names_b[..n_params],
            n_params,
            depth,
            &alloc,
        ) {
            Ok(pair) => pair,
            Err(why) => {
                outcome = Err(Broken::Oracle(why));
                return;
            }
        };

        // Random effect row + reversed/duplicated equivalent row + mutated row with extra effect.
        let e_idx1 = usize::try_from(tape.range(0..5, "eff1")).unwrap_or(0);
        let e_idx2 = (e_idx1 + 1) % 5;
        let eff_a = [EFFECTS_POOL[e_idx1], EFFECTS_POOL[e_idx2]];
        let eff_b = [EFFECTS_POOL[e_idx2], EFFECTS_POOL[e_idx1], EFFECTS_POOL[e_idx2]];
        let eff_mut = [EFFECTS_POOL[e_idx1], EFFECTS_POOL[e_idx2], EFFECTS_POOL[5]];

        let m_idx = usize::try_from(tape.range(0..4, "mod_idx")).unwrap_or(0);
        let orig_a = make_origin(
            &mut arena,
            "orig_fn",
            MODS_A[m_idx],
            FILES_A[m_idx],
            "// doc A",
            Span::new(10, 80),
            &alloc,
        );
        let orig_b = make_origin(
            &mut arena,
            "renamed_fn",
            MODS_B[m_idx],
            FILES_B[m_idx],
            "// moved doc B",
            Span::new(400, 950),
            &alloc,
        );

        // Item 1: original
        let item_orig = arena
            .add_item(
                SemanticItemKind::Fn,
                orig_a,
                &tp_a[..n_tparams],
                &params_a[..n_params],
                i64_ty,
                &eff_a,
                &[RefinementClause::NonZero { param_name: p_names_a[0] }],
                body_a,
                &alloc,
            )
            .unwrap();

        // Item 2: alpha-renamed ONLY (same origin & spans) -> isolates `HashRawIdentifiers`!
        let item_alpha_only = arena
            .add_item(
                SemanticItemKind::Fn,
                orig_a,
                &tp_b[..n_tparams],
                &params_b[..n_params],
                i64_ty,
                &eff_b,
                &[RefinementClause::NonZero { param_name: p_names_b[0] }],
                body_b,
                &alloc,
            )
            .unwrap();

        // Item 3: moved across files/modules/spans/comments ONLY (same names) -> isolates `HashSourceSpans`!
        let item_moved_only = arena
            .add_item(
                SemanticItemKind::Fn,
                orig_b,
                &tp_a[..n_tparams],
                &params_a[..n_params],
                i64_ty,
                &eff_b,
                &[RefinementClause::NonZero { param_name: p_names_a[0] }],
                body_a,
                &alloc,
            )
            .unwrap();

        // Item 4: alpha-renamed AND moved across files/modules/spans!
        let item_alpha_and_moved = arena
            .add_item(
                SemanticItemKind::Fn,
                orig_b,
                &tp_b[..n_tparams],
                &params_b[..n_params],
                i64_ty,
                &eff_b,
                &[RefinementClause::NonZero { param_name: p_names_b[0] }],
                body_b,
                &alloc,
            )
            .unwrap();

        // Item 5: mutated effect row -> isolates `SkipEffectRowHash`!
        let item_mut_eff = arena
            .add_item(
                SemanticItemKind::Fn,
                orig_a,
                &tp_a[..n_tparams],
                &params_a[..n_params],
                i64_ty,
                &eff_mut,
                &[RefinementClause::NonZero { param_name: p_names_a[0] }],
                body_a,
                &alloc,
            )
            .unwrap();

        let id_orig = arena.compute_semantic_id_planted(item_orig, &alloc, plant).unwrap();
        let id_alpha = arena.compute_semantic_id_planted(item_alpha_only, &alloc, plant).unwrap();
        let id_moved = arena.compute_semantic_id_planted(item_moved_only, &alloc, plant).unwrap();
        let id_both =
            arena.compute_semantic_id_planted(item_alpha_and_moved, &alloc, plant).unwrap();
        let id_mut_eff = arena.compute_semantic_id_planted(item_mut_eff, &alloc, plant).unwrap();

        // Check move-invariance FIRST (same names, different origin/spans), so HashSourceSpans is
        // cleanly distinguished from HashRawIdentifiers!
        if id_orig != id_moved {
            outcome = Err(Broken::Oracle("move-invariance violated"));
            return;
        }
        if id_orig != id_alpha || id_orig != id_both {
            outcome = Err(Broken::Oracle("alpha-equivalence violated"));
            return;
        }
        if id_orig == id_mut_eff {
            outcome = Err(Broken::Oracle("effect-row sensitivity violated"));
            return;
        }
    });

    counting.assert_empty();
    outcome
}

/// The invariant: for every randomly generated typed AST, alpha-renaming bound variables/params/
/// type-params, permuting commutative operands/effect-rows/refinements, and relocating across
/// files/modules/spans preserves `SemanticItemId` bit-for-bit, while changing the effect row
/// changes `SemanticItemId`.
#[test]
fn dst_256_seeds_semantic_id_alpha_rename_and_relocation_invariance() {
    check(Config::cases(256), |tape| run_semantic_id_dst(tape, SemanticPlant::None));
}

#[test]
fn the_oracle_catches_semantic_planted_bugs() {
    controls(Config::cases(64), run_semantic_id_dst);
}

// ---------------------------------------------------------------------------
// 7. 256-Seed blaze-sim DST for NbE: `eval(e) == eval(nbe_normalize(e))`
// ---------------------------------------------------------------------------

/// Generates a random well-typed closed integer NbE term with lambdas, beta-redexes, lets,
/// tuples, records, arrays, ifs, and checked small integer arithmetic (guaranteed no overflow).
fn gen_well_typed_int_term<'id, A: Allocator>(
    tape: &Tape,
    arena: &mut NbeArena<'id>,
    ty_i64: NbeTypeId,
    ty_bool: NbeTypeId,
    fa: crate::nbe::FieldTag,
    fb: crate::nbe::FieldTag,
    int_var_count: u32,
    depth: u32,
    alloc: &BrandedAlloc<'id, A>,
) -> TermId {
    if depth == 0 {
        if int_var_count > 0 && tape.bool("pick_var") {
            let v = u32::try_from(tape.range(0..u64::from(int_var_count), "var_idx")).unwrap_or(0);
            return arena.add_term(NbeTerm::Var(v), alloc).unwrap();
        }
        let lit = i64::try_from(tape.range(0..21, "small_int")).unwrap_or(0) - 10;
        return arena.add_term(NbeTerm::Int(lit), alloc).unwrap();
    }

    let kind = tape.range(0..7, "nbe_kind");
    match kind {
        0 => {
            // Beta-redex: `(λ(x: i64). body) arg`
            let arg = gen_well_typed_int_term(
                tape,
                arena,
                ty_i64,
                ty_bool,
                fa,
                fb,
                int_var_count,
                depth - 1,
                alloc,
            );
            let body = gen_well_typed_int_term(
                tape,
                arena,
                ty_i64,
                ty_bool,
                fa,
                fb,
                int_var_count + 1,
                depth - 1,
                alloc,
            );
            let lam = arena.add_term(NbeTerm::Lam { param_ty: ty_i64, body }, alloc).unwrap();
            arena.add_term(NbeTerm::App { fun: lam, arg }, alloc).unwrap()
        }
        1 => {
            // `let x = val in body`
            let value = gen_well_typed_int_term(
                tape,
                arena,
                ty_i64,
                ty_bool,
                fa,
                fb,
                int_var_count,
                depth - 1,
                alloc,
            );
            let body = gen_well_typed_int_term(
                tape,
                arena,
                ty_i64,
                ty_bool,
                fa,
                fb,
                int_var_count + 1,
                depth - 1,
                alloc,
            );
            arena.add_term(NbeTerm::Let { ty: ty_i64, value, body }, alloc).unwrap()
        }
        2 => {
            // Binary arithmetic (`+`, `-`, `*` kept small via mod/small leaves)
            let lhs = gen_well_typed_int_term(
                tape,
                arena,
                ty_i64,
                ty_bool,
                fa,
                fb,
                int_var_count,
                depth - 1,
                alloc,
            );
            let rhs = gen_well_typed_int_term(
                tape,
                arena,
                ty_i64,
                ty_bool,
                fa,
                fb,
                int_var_count,
                depth - 1,
                alloc,
            );
            let op = match tape.range(0..3, "arith_op") {
                0 => BinOp::Add,
                1 => BinOp::Sub,
                _ => BinOp::BitXor,
            };
            arena.add_term(NbeTerm::BinOp { op, lhs, rhs }, alloc).unwrap()
        }
        3 => {
            // Tuple construction + projection `(e0, e1).idx`
            let e0 = gen_well_typed_int_term(
                tape,
                arena,
                ty_i64,
                ty_bool,
                fa,
                fb,
                int_var_count,
                depth - 1,
                alloc,
            );
            let e1 = gen_well_typed_int_term(
                tape,
                arena,
                ty_i64,
                ty_bool,
                fa,
                fb,
                int_var_count,
                depth - 1,
                alloc,
            );
            let tup = arena.tuple(&[e0, e1], alloc).unwrap();
            let idx = u32::try_from(tape.range(0..2, "tup_idx")).unwrap_or(0);
            arena.add_term(NbeTerm::TupleProj { base: tup, index: idx }, alloc).unwrap()
        }
        4 => {
            // Structural record construction (random field order) + projection
            let e0 = gen_well_typed_int_term(
                tape,
                arena,
                ty_i64,
                ty_bool,
                fa,
                fb,
                int_var_count,
                depth - 1,
                alloc,
            );
            let e1 = gen_well_typed_int_term(
                tape,
                arena,
                ty_i64,
                ty_bool,
                fa,
                fb,
                int_var_count,
                depth - 1,
                alloc,
            );
            let rec = if tape.bool("flip_rec_fields") {
                arena
                    .record(
                        &[NbeTermField { label: fb, term: e1 }, NbeTermField { label: fa, term: e0 }],
                        alloc,
                    )
                    .unwrap()
            } else {
                arena
                    .record(
                        &[NbeTermField { label: fa, term: e0 }, NbeTermField { label: fb, term: e1 }],
                        alloc,
                    )
                    .unwrap()
            };
            let proj = if tape.bool("proj_a") { fa } else { fb };
            arena.add_term(NbeTerm::RecordProj { base: rec, field: proj }, alloc).unwrap()
        }
        5 => {
            // Array indexing or ArrayLen
            let e0 = gen_well_typed_int_term(
                tape,
                arena,
                ty_i64,
                ty_bool,
                fa,
                fb,
                int_var_count,
                depth - 1,
                alloc,
            );
            let e1 = gen_well_typed_int_term(
                tape,
                arena,
                ty_i64,
                ty_bool,
                fa,
                fb,
                int_var_count,
                depth - 1,
                alloc,
            );
            let arr = arena.array(ty_i64, &[e0, e1], alloc).unwrap();
            if tape.bool("arr_len") {
                arena.add_term(NbeTerm::ArrayLen { base: arr }, alloc).unwrap()
            } else {
                let idx_val = i64::try_from(tape.range(0..2, "arr_idx")).unwrap_or(0);
                let idx = arena.add_term(NbeTerm::Int(idx_val), alloc).unwrap();
                arena.add_term(NbeTerm::ArrayIndex { base: arr, index: idx }, alloc).unwrap()
            }
        }
        _ => {
            // Conditional `if lhs < rhs { t } else { e }`
            let cl = gen_well_typed_int_term(
                tape,
                arena,
                ty_i64,
                ty_bool,
                fa,
                fb,
                int_var_count,
                depth - 1,
                alloc,
            );
            let cr = gen_well_typed_int_term(
                tape,
                arena,
                ty_i64,
                ty_bool,
                fa,
                fb,
                int_var_count,
                depth - 1,
                alloc,
            );
            let cond = arena.add_term(NbeTerm::BinOp { op: BinOp::Lt, lhs: cl, rhs: cr }, alloc).unwrap();
            let t = gen_well_typed_int_term(
                tape,
                arena,
                ty_i64,
                ty_bool,
                fa,
                fb,
                int_var_count,
                depth - 1,
                alloc,
            );
            let e = gen_well_typed_int_term(
                tape,
                arena,
                ty_i64,
                ty_bool,
                fa,
                fb,
                int_var_count,
                depth - 1,
                alloc,
            );
            arena.add_term(NbeTerm::If { cond, then_br: t, else_br: e }, alloc).unwrap()
        }
    }
}

fn ground_val_eq(engine: &NbeEngine<'_>, a: ValId, b: ValId) -> bool {
    match (engine.get_val(a), engine.get_val(b)) {
        (Ok(Val::Int(x)), Ok(Val::Int(y))) => x == y,
        (Ok(Val::Bool(x)), Ok(Val::Bool(y))) => x == y,
        (Ok(Val::Unit), Ok(Val::Unit)) => true,
        (Ok(Val::TyArray { elem: ea, len: la }), Ok(Val::TyArray { elem: eb, len: lb })) => {
            ground_val_eq(engine, ea, eb) && ground_val_eq(engine, la, lb)
        }
        (Ok(Val::TyInt(ka)), Ok(Val::TyInt(kb))) => ka == kb,
        _ => false,
    }
}

/// The invariant: for every randomly generated closed typed NbE term `e` (ground int, open lambda,
/// or type-level `[u32; e]`), NbE normalization preserves evaluation semantics
/// (`eval(e) == eval(nbe_normalize(e))`) and is strictly idempotent (`nbe(nbe(e)) == nbe(e)` and
/// `semantic_id(nbe(e)) == semantic_id(nbe(nbe(e)))`).
#[test]
fn dst_256_seeds_nbe_normalization_preserves_eval_semantics() {
    let counting = Counting::new(TestHeap);
    check(Config::cases(256), |tape| {
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(&counting, brand);
            let mut arena = LinearGuard::new(NbeArena::new(), |a| a.free(&alloc));
            let mut engine =
                LinearGuard::new(NbeEngine::new(NbeLimits::DEFAULT), |e| e.free(&alloc));

            let ty_i64 = arena.add_type(NbeType::Int(IntKind::I64), &alloc).unwrap();
            let ty_bool = arena.add_type(NbeType::Bool, &alloc).unwrap();
            let fa = arena.intern_field("a", &alloc).unwrap();
            let fb = arena.intern_field("b", &alloc).unwrap();

            let depth = u32::try_from(tape.range(1..4, "nbe_depth")).unwrap_or(2);
            let mode = tape.range(0..3, "term_mode");

            if mode == 0 {
                // Closed ground integer expression: check `eval(e) == eval(nbe_normalize(e))`!
                let e = gen_well_typed_int_term(
                    tape, &mut arena, ty_i64, ty_bool, fa, fb, 0, depth, &alloc,
                );
                let v1 = engine.eval(&arena, EnvId::EMPTY, e, &alloc).unwrap();
                let nf1: NormalId = engine.reify(&arena, 0, v1, &alloc).unwrap();
                let sid1 = engine.semantic_id_of_normal(&arena, nf1).unwrap();

                let e_norm = engine.normal_to_term(&mut arena, nf1, &alloc).unwrap();
                let v2 = engine.eval(&arena, EnvId::EMPTY, e_norm, &alloc).unwrap();
                let nf2 = engine.reify(&arena, 0, v2, &alloc).unwrap();
                let sid2 = engine.semantic_id_of_normal(&arena, nf2).unwrap();

                assert!(
                    ground_val_eq(&engine, v1, v2),
                    "eval(e) MUST equal eval(nbe_normalize(e))"
                );
                assert!(engine.normal_terms_equal(&arena, nf1, nf2).unwrap());
                assert_eq!(sid1, sid2);
            } else if mode == 1 {
                // Type-level const array `[u32; e]`: check `eval(ty) == eval(nbe_normalize(ty))`!
                let len_expr = gen_well_typed_int_term(
                    tape, &mut arena, ty_i64, ty_bool, fa, fb, 0, depth, &alloc,
                );
                let elem_ty = arena.add_term(NbeTerm::TyInt(IntKind::U32), &alloc).unwrap();
                let ty_term = arena
                    .add_term(NbeTerm::TyArray { elem: elem_ty, len: len_expr }, &alloc)
                    .unwrap();
                let v1 = engine.eval(&arena, EnvId::EMPTY, ty_term, &alloc).unwrap();
                let nf1 = engine.reify(&arena, 0, v1, &alloc).unwrap();
                let sid1 = engine.semantic_id_of_normal(&arena, nf1).unwrap();

                let ty_norm = engine.normal_to_term(&mut arena, nf1, &alloc).unwrap();
                let v2 = engine.eval(&arena, EnvId::EMPTY, ty_norm, &alloc).unwrap();
                let nf2 = engine.reify(&arena, 0, v2, &alloc).unwrap();
                let sid2 = engine.semantic_id_of_normal(&arena, nf2).unwrap();

                assert!(
                    ground_val_eq(&engine, v1, v2),
                    "eval([u32; e]) MUST equal eval(nbe_normalize([u32; e]))"
                );
                assert!(engine.normal_terms_equal(&arena, nf1, nf2).unwrap());
                assert_eq!(sid1, sid2);
            } else {
                // Function `λ(x: i64). body`: check extensional equality on drawn input AND idempotence!
                let body = gen_well_typed_int_term(
                    tape, &mut arena, ty_i64, ty_bool, fa, fb, 1, depth, &alloc,
                );
                let lam = arena.add_term(NbeTerm::Lam { param_ty: ty_i64, body }, &alloc).unwrap();
                let (nf1, sid1) = engine.normalize_to_semantic_id(&arena, lam, &alloc).unwrap();
                let lam_norm = engine.normal_to_term(&mut arena, nf1, &alloc).unwrap();
                let (nf2, sid2) = engine.normalize_to_semantic_id(&arena, lam_norm, &alloc).unwrap();
                assert!(engine.normal_terms_equal(&arena, nf1, nf2).unwrap());
                assert_eq!(sid1, sid2);

                // Apply BOTH original `lam` and normalized `lam_norm` to a random concrete arg!
                let arg_i = i64::try_from(tape.range(0..21, "apply_arg")).unwrap_or(0) - 10;
                let arg_t = arena.add_term(NbeTerm::Int(arg_i), &alloc).unwrap();
                let app1 = arena.add_term(NbeTerm::App { fun: lam, arg: arg_t }, &alloc).unwrap();
                let app2 =
                    arena.add_term(NbeTerm::App { fun: lam_norm, arg: arg_t }, &alloc).unwrap();
                let v1 = engine.eval(&arena, EnvId::EMPTY, app1, &alloc).unwrap();
                let v2 = engine.eval(&arena, EnvId::EMPTY, app2, &alloc).unwrap();
                assert!(
                    ground_val_eq(&engine, v1, v2),
                    "eval(f(arg)) MUST equal eval(nbe_normalize(f)(arg))"
                );
            }
        });
    });
    counting.assert_empty();
}
