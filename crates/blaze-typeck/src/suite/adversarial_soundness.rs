//! Adversarial safe-Rust soundness regression suite for `blaze-typeck`.
//!
//! Actively probes every high-risk frontend soundness boundary and asserts that invalid/UB
//! safe-Rust programs are REJECTED at compile time with the exact expected diagnostic:
//! 1. **Match exhaustiveness** (`rules/match_exhaust.rs`): missing enum variant, missing `bool`
//!    branch, guarded catch-all, open integer domain without wildcard, missing tuple combination,
//!    plus sound acceptance of uninhabited `!`/`Void` and `Result<T, Void>`.
//! 2. **`&out T` definite initialization** (`rules/out_init.rs`): `loop { break; }`, conditional
//!    `break` before init, reading `*dst` in `break *dst`, escaping `&out *dst` into an alias
//!    local, and capturing an uninitialized `&out T` inside a closure.
//! 3. **View Types** (`rules/view_types.rs`): overlapping `&S.{a}` + `&S.{mut a}` call-site
//!    conflict from a non-view caller, overlapping `&S.{mut a}` + `&S.{mut a}` through a local
//!    alias, escalating `&S` to `&S.{mut a}`, mutating a shared view field, and escaping whole
//!    `&mut self` from a narrowed view.
//! 4. **Lexical Regions (`region` / `T in r` / `using`)** (`rules/using_regions.rs`): escaping
//!    `T in tmp` directly, inside a tuple, inside a struct, inside an enum tuple-variant
//!    constructor (`Opt::Some(x)`), inside an escaping closure (`move || x` and `move || { &x; 0 }`),
//!    through destructuring `let (y, _) = (x, 0); y`, through `match Opt::Some(x) { Opt::Some(y) => y, .. }`,
//!    and G1 nested `region tmp` UAF mutation of an outer receiver.

use std::vec::Vec;

use blaze_own::testing::heap;
use blaze_ty::view_ty::{FieldSet, FieldView};

use crate::body::{Expr, IntSuffix, Lit, UnOp};
use crate::diag::DiagCode;
use crate::fixture::{Bb, Fx};
use crate::ids::{ExprId, IntTy, ItemKey, Mutbl, Name, UintTy};
use crate::infer::InferCtx;
use crate::machine::Plant;
use crate::portable::PNode;
use crate::world::{CtorKind, Needs};
use crate::{Outcome, check_with};

fn run_diags(fx: &Fx, b: &Bb, owner: ItemKey, root: ExprId) -> Vec<(DiagCode, Option<Name>)> {
    let a = heap().alloc();
    let mut tc = InferCtx::new_in(a);
    match check_with(&b.view(owner, root), fx, &mut tc, &Needs::new_in(a), Plant::None, a).expect("check") {
        Outcome::Done(c) => c.diags.iter().map(|d| (d.code, d.name)).collect(),
        Outcome::Need(n) => panic!("unexpected world miss: {:?}", n.questions),
    }
}

fn has_code(diags: &[(DiagCode, Option<Name>)], code: DiagCode) -> bool {
    diags.iter().any(|&(c, _)| c == code)
}

fn has_code_named(diags: &[(DiagCode, Option<Name>)], code: DiagCode, name: &str) -> bool {
    diags.iter().any(|&(c, n)| c == code && n == Some(Name::of(name)))
}

// =================================================================================================
// 1. Match Exhaustiveness Soundness (`enum`, `bool`, integers, tuples, guards, uninhabited types)
// =================================================================================================

#[test]
fn adversarial_non_exhaustive_matches_must_be_rejected() {
    let mut fx = Fx::new();
    let u32_t = fx.ty(PNode::Uint(UintTy::U32));
    let i32_t = fx.ty(PNode::Int(IntTy::I32));
    let bool_t = fx.ty(PNode::Bool);
    let empty = fx.list(&[]);

    // `enum Color { Red, Green, Blue }`
    let (color, _) = fx.enum_full(
        "Color",
        0,
        &[
            ("Red", CtorKind::Unit, &[]),
            ("Green", CtorKind::Unit, &[]),
            ("Blue", CtorKind::Unit, &[]),
        ],
    );
    let color_ty = fx.ty(PNode::Adt(color, empty));

    // `enum Void {}` (uninhabited!)
    let (void_adt, _) = fx.enum_full("Void", 0, &[]);
    let void_ty = fx.ty(PNode::Adt(void_adt, empty));

    // `enum Res { Ok(u32), Err(Void) }`
    let (res_adt, _) = fx.enum_full(
        "Res",
        0,
        &[
            ("Ok", CtorKind::Tuple, &[("0", u32_t)]),
            ("Err", CtorKind::Tuple, &[("0", void_ty)]),
        ],
    );
    let res_ty = fx.ty(PNode::Adt(res_adt, empty));

    let tup_bb_l = fx.list(&[bool_t, bool_t]);
    let tup_bb_ty = fx.ty(PNode::Tuple(tup_bb_l));

    let f_color = fx.func("m_color", 0, &[color_ty], u32_t, Default::default());
    let f_bool = fx.func("m_bool", 0, &[bool_t], u32_t, Default::default());
    let f_int = fx.func("m_int", 0, &[i32_t], u32_t, Default::default());
    let f_tup = fx.func("m_tup", 0, &[tup_bb_ty], u32_t, Default::default());
    let f_void = fx.func("m_void", 0, &[void_ty], u32_t, Default::default());
    let f_res = fx.func("m_res", 0, &[res_ty], u32_t, Default::default());
    fx.finish();

    // 1. Missing enum variant (`Color::Red`, `Color::Green`, missing `Color::Blue`) -> E0004!
    {
        let mut b = Bb::new();
        let c = b.param("c");
        let scr = b.local(c);
        let p_red = b.path_pat(&["Color", "Red"]);
        let p_green = b.path_pat(&["Color", "Green"]);
        let e1 = b.int(Some(IntSuffix::Uint(UintTy::U32)));
        let e2 = b.int(Some(IntSuffix::Uint(UintTy::U32)));
        let m = b.match_(scr, &[(p_red, e1), (p_green, e2)]);
        let diags = run_diags(&fx, &b, f_color, m);
        assert!(
            has_code(&diags, DiagCode::NonExhaustiveMatch),
            "missing Color::Blue must fail with NonExhaustiveMatch, got {diags:?}"
        );
    }

    // 2. Exhaustive enum with or-pattern (`Color::Red | Color::Green`, `Color::Blue`) -> CLEAN!
    {
        let mut b = Bb::new();
        let c = b.param("c");
        let scr = b.local(c);
        let p_red = b.path_pat(&["Color", "Red"]);
        let p_green = b.path_pat(&["Color", "Green"]);
        let p_or = b.or_pat(&[p_red, p_green]);
        let p_blue = b.path_pat(&["Color", "Blue"]);
        let e1 = b.int(Some(IntSuffix::Uint(UintTy::U32)));
        let e2 = b.int(Some(IntSuffix::Uint(UintTy::U32)));
        let m = b.match_(scr, &[(p_or, e1), (p_blue, e2)]);
        let diags = run_diags(&fx, &b, f_color, m);
        assert!(diags.is_empty(), "exhaustive Color match must pass, got {diags:?}");
    }

    // 3. Missing `false` on `bool` -> E0004!
    {
        let mut b = Bb::new();
        let flag = b.param("flag");
        let scr = b.local(flag);
        let p_true = b.lit_pat(Lit::Bool(true));
        let e1 = b.int(Some(IntSuffix::Uint(UintTy::U32)));
        let m = b.match_(scr, &[(p_true, e1)]);
        let diags = run_diags(&fx, &b, f_bool, m);
        assert!(
            has_code(&diags, DiagCode::NonExhaustiveMatch),
            "missing bool false arm must fail with NonExhaustiveMatch, got {diags:?}"
        );
    }

    // 4. Guarded wildcard `_ if flag => 1` on `bool` does NOT cover `bool` -> E0004!
    {
        let mut b = Bb::new();
        let flag = b.param("flag");
        let scr = b.local(flag);
        let w = b.wild();
        let g = b.local(flag);
        let e1 = b.int(Some(IntSuffix::Uint(UintTy::U32)));
        let m = b.match_guarded(scr, &[(w, Some(g), e1)]);
        let diags = run_diags(&fx, &b, f_bool, m);
        assert!(
            has_code(&diags, DiagCode::NonExhaustiveMatch),
            "guarded wildcard must NOT make match exhaustive, got {diags:?}"
        );
    }

    // 5. Missing wildcard on `i32` (literal arms only) -> E0004!
    {
        let mut b = Bb::new();
        let x = b.param("x");
        let scr = b.local(x);
        let p0 = b.lit_pat(Lit::Int(Some(IntSuffix::Int(IntTy::I32))));
        let e1 = b.int(Some(IntSuffix::Uint(UintTy::U32)));
        let m = b.match_(scr, &[(p0, e1)]);
        let diags = run_diags(&fx, &b, f_int, m);
        assert!(
            has_code(&diags, DiagCode::NonExhaustiveMatch),
            "integer match without wildcard must fail with NonExhaustiveMatch, got {diags:?}"
        );
    }

    // 6. Missing `(false, false)` on `(bool, bool)` -> E0004!
    {
        let mut b = Bb::new();
        let pair = b.param("pair");
        let scr = b.local(pair);
        let tt = {
            let t1 = b.lit_pat(Lit::Bool(true));
            let t2 = b.lit_pat(Lit::Bool(true));
            b.tuple_pat(&[t1, t2])
        };
        let tf = {
            let t1 = b.lit_pat(Lit::Bool(true));
            let f2 = b.lit_pat(Lit::Bool(false));
            b.tuple_pat(&[t1, f2])
        };
        let ft = {
            let f1 = b.lit_pat(Lit::Bool(false));
            let t2 = b.lit_pat(Lit::Bool(true));
            b.tuple_pat(&[f1, t2])
        };
        let e1 = b.int(Some(IntSuffix::Uint(UintTy::U32)));
        let e2 = b.int(Some(IntSuffix::Uint(UintTy::U32)));
        let e3 = b.int(Some(IntSuffix::Uint(UintTy::U32)));
        let m = b.match_(scr, &[(tt, e1), (tf, e2), (ft, e3)]);
        let diags = run_diags(&fx, &b, f_tup, m);
        assert!(
            has_code(&diags, DiagCode::NonExhaustiveMatch),
            "tuple (bool, bool) missing (false, false) must fail with NonExhaustiveMatch, got {diags:?}"
        );
    }

    // 7. Empty match on uninhabited `enum Void {}` -> CLEAN!
    {
        let mut b = Bb::new();
        let v = b.param("v");
        let scr = b.local(v);
        let m = b.match_(scr, &[]);
        let diags = run_diags(&fx, &b, f_void, m);
        assert!(diags.is_empty(), "empty match on Void must pass, got {diags:?}");
    }

    // 8. `Res::Ok(v) => v` on `enum Res { Ok(u32), Err(Void) }` (uninhabited Err) -> CLEAN!
    {
        let mut b = Bb::new();
        let r = b.param("r");
        let scr = b.local(r);
        let v = b.bind("v");
        let p_ok = b.variant_pat(&["Res", "Ok"], &[v]);
        let v_e = b.local(v);
        let m = b.match_(scr, &[(p_ok, v_e)]);
        let diags = run_diags(&fx, &b, f_res, m);
        assert!(diags.is_empty(), "match skipping uninhabited Err(Void) must pass, got {diags:?}");
    }
}

#[test]
fn empty_match_agrees_with_structural_and_generic_inhabitation() {
    let mut fx = Fx::new();
    let never = fx.never();
    let byte = fx.u8();
    let shared = fx.r(Mutbl::Not, never);
    let out = fx.ty(PNode::OutRef(never));
    let zero = fx.array(never, 0);
    let one = fx.array(never, 1);
    let usize_ty = fx.usize();
    // The match walker only proves a positive length when it fits in u64.
    let wide = fx.ty(PNode::ConstValue { ty: usize_ty, bits: 1u128 << 64 });
    let oversized = fx.ty(PNode::Array(never, wide));
    let empty_members = fx.list(&[never, one]);
    let live_members = fx.list(&[never, zero]);
    let (void, _) = fx.enum_full("Void", 0, &[]);
    let t = fx.param(0);
    let wrap = fx.tuple_strukt("Wrap", 1, &[t]);
    let cases = [
        ("never", never, true),
        ("shared", shared, true),
        ("mutable", fx.r(Mutbl::Mut, never), true),
        ("out", out, false),
        ("zero", zero, false),
        ("one", one, true),
        ("oversized", oversized, false),
        ("nested", fx.tuple(&[byte, oversized]), false),
        ("tuple", fx.tuple(&[byte, shared]), true),
        ("record", fx.record(&[("x", byte), ("y", never)]), true),
        ("empty_union", fx.ty(PNode::Union(empty_members)), true),
        ("live_union", fx.ty(PNode::Union(live_members)), false),
        ("void", fx.adt(void, &[]), true),
        ("empty_wrap", fx.adt(wrap, &[one]), true),
        ("live_wrap", fx.adt(wrap, &[zero]), false),
    ].map(|(name, ty, empty)| (name, fx.func(name, 0, &[ty], byte, Vec::new()), empty));
    fx.finish();

    for (name, owner, empty) in cases {
        let mut b = Bb::new();
        let x = b.param("x");
        let scr = b.local(x);
        let m = b.match_(scr, &[]);
        let diags = run_diags(&fx, &b, owner, m);
        assert_eq!(has_code(&diags, DiagCode::NonExhaustiveMatch), !empty, "{name}: {diags:?}");
    }
}

/// Regression & causal proof (Rule 23) for the `match_exhaust::is_uninhabited` cold-ADT hole
/// infinite loop: when `World::stops_at_holes()` is `false` (batch-hole mode, matching `front2`)
/// and `World::adt(inner)` returns `Err(Missing)` (so `Reads::adt` records a `Hole` and yields
/// `Ok(None)`), `is_uninhabited` MUST terminate immediately, return `Outcome::Need` containing
/// `Question::Adt(inner)`, and once `inner` is loaded still enforce exact exhaustiveness verdicts
/// for both uninhabited and inhabited payloads.
#[test]
fn match_exhaust_is_uninhabited_cold_adt_hole_terminates_and_records_need() {
    use crate::world::Question;

    // Case A: withheld `Inner` is uninhabited (`enum Inner {}`).
    let mut fx = Fx::new();
    let u32_t = fx.ty(PNode::Uint(UintTy::U32));
    let empty = fx.list(&[]);
    let (inner_void, _) = fx.enum_full("InnerVoid", 0, &[]);
    let inner_void_ty = fx.ty(PNode::Adt(inner_void, empty));
    let (wrap_void, _) = fx.enum_full(
        "WrapVoid",
        0,
        &[
            ("Ok", CtorKind::Tuple, &[("0", u32_t)]),
            ("Err", CtorKind::Tuple, &[("0", inner_void_ty)]),
        ],
    );
    let wrap_void_ty = fx.ty(PNode::Adt(wrap_void, empty));
    let f_void = fx.func("m_wrap_void", 0, &[wrap_void_ty], u32_t, Default::default());
    let never = fx.never();
    let pair = fx.tuple(&[inner_void_ty, never]);
    let f_pair = fx.func("m_pair", 0, &[pair], u32_t, Vec::new());

    // Case B: withheld `Inner` is inhabited (`struct InnerLive { x: u32 }`).
    let inner_live = fx.strukt("InnerLive", 0, &[("x", u32_t)]);
    let inner_live_ty = fx.ty(PNode::Adt(inner_live, empty));
    let (wrap_live, _) = fx.enum_full(
        "WrapLive",
        0,
        &[
            ("Ok", CtorKind::Tuple, &[("0", u32_t)]),
            ("Err", CtorKind::Tuple, &[("0", inner_live_ty)]),
        ],
    );
    let wrap_live_ty = fx.ty(PNode::Adt(wrap_live, empty));
    let f_live = fx.func("m_wrap_live", 0, &[wrap_live_ty], u32_t, Default::default());
    fx.finish();

    let build_match = |enum_name: &str| {
        let mut b = Bb::new();
        let r = b.param("r");
        let scr = b.local(r);
        let v = b.bind("v");
        let p_ok = b.variant_pat(&[enum_name, "Ok"], &[v]);
        let v_e = b.local(v);
        let m = b.match_(scr, &[(p_ok, v_e)]);
        (b, m)
    };

    // Round 1 (cold hole): withholding `Question::Adt(inner_void)` must terminate and ask for it.
    let (b_void, m_void) = build_match("WrapVoid");
    {
        fx.withhold(Question::Adt(inner_void));
        let a = heap().alloc();
        let mut tc = InferCtx::new_in(a);
        match check_with(&b_void.view(f_void, m_void), &fx, &mut tc, &Needs::new_in(a), Plant::None, a)
            .expect("cold check")
        {
            Outcome::Need(needs) => {
                assert!(
                    needs.questions.contains(&Question::Adt(inner_void)),
                    "cold hole must record Question::Adt(inner_void), got {:?}",
                    needs.questions
                );
            }
            Outcome::Done(c) => panic!("expected Outcome::Need on withheld ADT, got Done({:?})", c.diags),
        }
        // The second field proves the product empty, but the first still reads the cold ADT.
        let mut b = Bb::new();
        let x = b.param("x");
        let scr = b.local(x);
        let m = b.match_(scr, &[]);
        let mut tc = InferCtx::new_in(a);
        let result = check_with(&b.view(f_pair, m), &fx, &mut tc, &Needs::new_in(a), Plant::None, a)
            .expect("cold tuple");
        assert!(matches!(result, Outcome::Need(n) if n.questions.contains(&Question::Adt(inner_void))));
        fx.clear_withheld();
    }

    // Round 2 (warm): once `inner_void` is loaded, `WrapVoid::Ok(v) => v` is cleanly exhaustive.
    let diags_void = run_diags(&fx, &b_void, f_void, m_void);
    assert!(diags_void.is_empty(), "loaded uninhabited Err(InnerVoid) must pass, got {diags_void:?}");

    // Round 1 & 2 for inhabited `InnerLive`: cold round terminates with Need, warm round rejects E0004.
    let (b_live, m_live) = build_match("WrapLive");
    {
        fx.withhold(Question::Adt(inner_live));
        let a = heap().alloc();
        let mut tc = InferCtx::new_in(a);
        match check_with(&b_live.view(f_live, m_live), &fx, &mut tc, &Needs::new_in(a), Plant::None, a)
            .expect("cold check")
        {
            Outcome::Need(needs) => {
                assert!(
                    needs.questions.contains(&Question::Adt(inner_live)),
                    "cold hole must record Question::Adt(inner_live), got {:?}",
                    needs.questions
                );
            }
            Outcome::Done(c) => panic!("expected Outcome::Need on withheld ADT, got Done({:?})", c.diags),
        }
        fx.clear_withheld();
    }
    let diags_live = run_diags(&fx, &b_live, f_live, m_live);
    assert!(
        has_code(&diags_live, DiagCode::NonExhaustiveMatch),
        "loaded inhabited Err(InnerLive) missing arm must fail E0004, got {diags_live:?}"
    );
}

/// Scaling & cycle-termination proof (Rule 23): recursive self-referential structs (`&Node` x 4)
/// and wide diamond DAGs (`4^6 = 4,096` paths) MUST terminate in bounded steps/memory inside
/// `is_uninhabited`, rejecting missing arms while still proving `(Node, Void)` uninhabited.
#[test]
fn match_exhaust_is_uninhabited_recursive_and_wide_adts_stay_bounded() {
    let mut fx = Fx::new();
    let u32_t = fx.ty(PNode::Uint(UintTy::U32));
    let empty = fx.list(&[]);

    // Self-referential 4-way recursive struct `struct Node { a: &Node, b: &Node, c: &Node, d: &Node }`.
    let node = fx.strukt("Node", 0, &[]);
    let node_ty = fx.ty(PNode::Adt(node, empty));
    let ref_node_ty = fx.ty(PNode::Ref(Mutbl::Not, node_ty));
    fx.set_struct_fields(
        node,
        &[("a", ref_node_ty), ("b", ref_node_ty), ("c", ref_node_ty), ("d", ref_node_ty)],
    );

    // Wide 6-level 4-way diamond DAG (`4^6 = 4,096` paths, 7 unique structs).
    let s0 = fx.strukt("S0", 0, &[("x", u32_t)]);
    let mut prev_ty = fx.ty(PNode::Adt(s0, empty));
    for name in ["S1", "S2", "S3", "S4", "S5", "S6"] {
        let sk = fx.strukt(name, 0, &[("a", prev_ty), ("b", prev_ty), ("c", prev_ty), ("d", prev_ty)]);
        prev_ty = fx.ty(PNode::Adt(sk, empty));
    }
    let dag_ty = prev_ty;

    let (void_adt, _) = fx.enum_full("Void2", 0, &[]);
    let void_ty = fx.ty(PNode::Adt(void_adt, empty));
    let node_void_l = fx.list(&[node_ty, void_ty]);
    let node_void_ty = fx.ty(PNode::Tuple(node_void_l));

    let (e_rec, _) = fx.enum_full(
        "ERec",
        0,
        &[("Ok", CtorKind::Tuple, &[("0", u32_t)]), ("Rec", CtorKind::Tuple, &[("0", node_ty)])],
    );
    let (e_dag, _) = fx.enum_full(
        "EDag",
        0,
        &[("Ok", CtorKind::Tuple, &[("0", u32_t)]), ("Dag", CtorKind::Tuple, &[("0", dag_ty)])],
    );
    let (e_uninhab, _) = fx.enum_full(
        "EUninhab",
        0,
        &[
            ("Ok", CtorKind::Tuple, &[("0", u32_t)]),
            ("Dead", CtorKind::Tuple, &[("0", node_void_ty)]),
        ],
    );
    let e_rec_ty = fx.ty(PNode::Adt(e_rec, empty));
    let e_dag_ty = fx.ty(PNode::Adt(e_dag, empty));
    let e_uninhab_ty = fx.ty(PNode::Adt(e_uninhab, empty));
    let f_rec = fx.func("m_rec", 0, &[e_rec_ty], u32_t, Default::default());
    let f_dag = fx.func("m_dag", 0, &[e_dag_ty], u32_t, Default::default());
    let f_uninhab = fx.func("m_uninhab", 0, &[e_uninhab_ty], u32_t, Default::default());
    fx.finish();

    let check_only_ok = |enum_name: &str, f: ItemKey| {
        let mut b = Bb::new();
        let r = b.param("r");
        let scr = b.local(r);
        let v = b.bind("v");
        let p_ok = b.variant_pat(&[enum_name, "Ok"], &[v]);
        let v_e = b.local(v);
        let m = b.match_(scr, &[(p_ok, v_e)]);
        run_diags(&fx, &b, f, m)
    };

    let d_rec = check_only_ok("ERec", f_rec);
    assert!(
        has_code(&d_rec, DiagCode::NonExhaustiveMatch),
        "recursive Node variant must not be dropped as uninhabited: {d_rec:?}"
    );
    let d_dag = check_only_ok("EDag", f_dag);
    assert!(
        has_code(&d_dag, DiagCode::NonExhaustiveMatch),
        "diamond DAG variant must not be dropped as uninhabited: {d_dag:?}"
    );
    let d_uninhab = check_only_ok("EUninhab", f_uninhab);
    assert!(
        d_uninhab.is_empty(),
        "tuple `(Node, Void2)` must still prove uninhabited after cycle guard: {d_uninhab:?}"
    );
}

/// Causal proof (Rule 23) that `is_uninhabited` short-circuits enums with a 0-field unit variant
/// (like `Option::None`) without fetching or lowering the payload ADTs of sibling variants.
#[test]
fn match_exhaust_is_uninhabited_unit_variant_enum_short_circuits_without_fetching_fields() {
    use crate::world::Question;

    let mut fx = Fx::new();
    let u32_t = fx.ty(PNode::Uint(UintTy::U32));
    let empty = fx.list(&[]);
    let huge = fx.strukt("HugePayload", 0, &[("x", u32_t)]);
    let huge_ty = fx.ty(PNode::Adt(huge, empty));
    let (opt_huge, _) = fx.enum_full(
        "OptHuge",
        0,
        &[("None", CtorKind::Unit, &[]), ("Some", CtorKind::Tuple, &[("0", huge_ty)])],
    );
    let opt_huge_ty = fx.ty(PNode::Adt(opt_huge, empty));
    let (outer, _) = fx.enum_full(
        "OuterOpt",
        0,
        &[
            ("Ok", CtorKind::Tuple, &[("0", u32_t)]),
            ("HasOpt", CtorKind::Tuple, &[("0", opt_huge_ty)]),
        ],
    );
    let outer_ty = fx.ty(PNode::Adt(outer, empty));
    let f = fx.func("m_outer", 0, &[outer_ty], u32_t, Default::default());
    // Withhold `HugePayload`: if `is_uninhabited(OptHuge)` eagerly lowered `Some(HugePayload)`,
    // it would either trigger `Outcome::Need(Question::Adt(huge))` or waste work. Because
    // `OptHuge::None` is a 0-field unit variant, `is_uninhabited` short-circuits immediately.
    fx.withhold(Question::Adt(huge));
    fx.finish();

    let mut b = Bb::new();
    let r = b.param("r");
    let scr = b.local(r);
    let v = b.bind("v");
    let p_ok = b.variant_pat(&["OuterOpt", "Ok"], &[v]);
    let v_e = b.local(v);
    let m = b.match_(scr, &[(p_ok, v_e)]);

    let a = heap().alloc();
    let mut tc = InferCtx::new_in(a);
    match check_with(&b.view(f, m), &fx, &mut tc, &Needs::new_in(a), Plant::None, a).expect("check") {
        Outcome::Done(c) => {
            assert!(
                c.diags.iter().any(|d| d.code == DiagCode::NonExhaustiveMatch),
                "missing OuterOpt::HasOpt(OptHuge) must report NonExhaustiveMatch, got {:?}",
                c.diags
            );
        }
        Outcome::Need(n) => {
            panic!("unit-variant enum OptHuge should short-circuit without fetching HugePayload, got Need({:?})", n.questions);
        }
    }
}

/// Regression test for GitHub issue #3251 (`const_at::pull -> front2::check::check_body ->
/// stalled::check_deferring -> blaze_typeck::run -> walk` 100% CPU hang on `serde_json::to_string`):
/// matching a `Result`-like enum whose `Err` payload wraps a cold/unfetched nested ADT
/// (e.g. `serde_json::Error` wrapping `ErrorImpl`) through `stalled::check_deferring` MUST
/// terminate immediately on round 1 with `Outcome::Need(Question::Adt(inner))` instead of spinning
/// forever in `match_exhaust::is_uninhabited`, and settle cleanly once the ADT is loaded.
#[test]
fn check_deferring_const_pull_cold_adt_match_terminates_issue_3251() {
    use crate::world::Question;

    let mut fx = Fx::new();
    let u32_t = fx.ty(PNode::Uint(UintTy::U32));
    let empty = fx.list(&[]);
    let err_inner = fx.strukt("SerdeErrInner", 0, &[("code", u32_t)]);
    let err_inner_ty = fx.ty(PNode::Adt(err_inner, empty));
    let err_wrap = fx.strukt("SerdeErr", 0, &[("inner", err_inner_ty)]);
    let err_wrap_ty = fx.ty(PNode::Adt(err_wrap, empty));
    let (res_enum, _) = fx.enum_full(
        "SerdeRes",
        0,
        &[
            ("Ok", CtorKind::Tuple, &[("0", u32_t)]),
            ("Err", CtorKind::Tuple, &[("0", err_wrap_ty)]),
        ],
    );
    let res_ty = fx.ty(PNode::Adt(res_enum, empty));
    let f_partial = fx.func("pull_const_partial_match", 0, &[res_ty], u32_t, Default::default());
    let f_full = fx.func("pull_const_full_match", 0, &[res_ty], u32_t, Default::default());
    fx.finish();

    let mut b_partial = Bb::new();
    let r = b_partial.param("r");
    let scr = b_partial.local(r);
    let v = b_partial.bind("v");
    let p_ok = b_partial.variant_pat(&["SerdeRes", "Ok"], &[v]);
    let v_e = b_partial.local(v);
    let m_partial = b_partial.match_(scr, &[(p_ok, v_e)]);

    // Round 1 (cold nested ADT hole via `stalled::check_deferring`, matching `const_at::pull`).
    fx.withhold(Question::Adt(err_inner));
    {
        let a = heap().alloc();
        let mut tc = InferCtx::new_in(a);
        match crate::check_deferring(&b_partial.view(f_partial, m_partial), &fx, &mut tc, &Needs::new_in(a), a) {
            Ok(Outcome::Need(needs)) => {
                assert!(
                    needs.questions.contains(&Question::Adt(err_inner)),
                    "cold nested ADT hole in check_deferring must record Question::Adt(SerdeErrInner), got {:?}",
                    needs.questions
                );
            }
            Ok(Outcome::Done(c)) => {
                panic!("expected Outcome::Need on withheld SerdeErrInner, got Done({:?})", c.diags);
            }
            Err(e) => panic!("check_deferring failed on cold nested ADT hole: {e:?}"),
        }
    }
    fx.clear_withheld();

    // Round 2 (warm): missing `Err(SerdeErr)` arm is diagnosed cleanly without hanging.
    {
        let a = heap().alloc();
        let mut tc = InferCtx::new_in(a);
        match crate::check_deferring(&b_partial.view(f_partial, m_partial), &fx, &mut tc, &Needs::new_in(a), a) {
            Ok(Outcome::Done(c)) => {
                assert!(
                    c.diags.iter().any(|d| d.code == DiagCode::NonExhaustiveMatch),
                    "loaded inhabited SerdeErr missing arm must report NonExhaustiveMatch, got {:?}",
                    c.diags
                );
            }
            Ok(Outcome::Need(n)) => panic!("unexpected Need on warm check_deferring: {:?}", n.questions),
            Err(e) => panic!("warm check_deferring failed: {e:?}"),
        }
    }

    // Control: exhaustive `Ok(v) => v | Err(_) => 0u32` passes cleanly via `check_deferring`.
    let mut b_full = Bb::new();
    let r2 = b_full.param("r");
    let scr2 = b_full.local(r2);
    let v2 = b_full.bind("v");
    let p_ok2 = b_full.variant_pat(&["SerdeRes", "Ok"], &[v2]);
    let v2_e = b_full.local(v2);
    let w_err = b_full.wild();
    let p_err2 = b_full.variant_pat(&["SerdeRes", "Err"], &[w_err]);
    let zero = b_full.int(Some(IntSuffix::Uint(UintTy::U32)));
    let m_full = b_full.match_(scr2, &[(p_ok2, v2_e), (p_err2, zero)]);
    {
        let a = heap().alloc();
        let mut tc = InferCtx::new_in(a);
        match crate::check_deferring(&b_full.view(f_full, m_full), &fx, &mut tc, &Needs::new_in(a), a) {
            Ok(Outcome::Done(c)) => {
                assert!(c.diags.is_empty(), "exhaustive SerdeRes match must check clean, got {:?}", c.diags);
            }
            Ok(Outcome::Need(n)) => panic!("unexpected Need on exhaustive SerdeRes match: {:?}", n.questions),
            Err(e) => panic!("exhaustive check_deferring failed: {e:?}"),
        }
    }
}

// =================================================================================================
// 2. `&out T` Definite-Initialization Soundness (loops, breaks, aliases, closures)
// =================================================================================================

#[test]
fn adversarial_out_ref_loop_break_alias_and_closure_escapes_rejected() {
    let mut fx = Fx::new();
    let u64_t = fx.ty(PNode::Uint(UintTy::U64));
    let bool_t = fx.ty(PNode::Bool);
    let unit_t = fx.unit();
    let out_u64 = fx.ty(PNode::OutRef(u64_t));

    let f_unit = fx.func("out_unit", 0, &[out_u64], unit_t, Default::default());
    let f_cond = fx.func("out_cond", 0, &[out_u64, bool_t], unit_t, Default::default());
    let f_val = fx.func("out_val", 0, &[out_u64], u64_t, Default::default());
    fx.finish();

    // 1. `loop { break; }` leaving `&out u64` uninitialized -> OutRefInit!
    {
        let mut b = Bb::new();
        let _dst = b.param("dst");
        let brk = b.e(Expr::Break { value: None, target: ExprId(2) });
        let s = b.semi(brk);
        let lbody = b.block(&[s], None);
        let lp = b.e(Expr::Loop { body: lbody });
        b.exprs[brk.ix()] = Expr::Break { value: None, target: lp };
        let diags = run_diags(&fx, &b, f_unit, lp);
        assert!(
            has_code(&diags, DiagCode::OutRefInit),
            "`loop {{ break; }}` with uninit &out MUST be rejected, got {diags:?}"
        );
    }

    // 2. `loop { if cond { break; } *dst = 1; }` -> uninit on break path -> OutRefInit!
    {
        let mut b = Bb::new();
        let dst = b.param("dst");
        let cond = b.param("cond");
        let c_e = b.local(cond);
        let brk = b.e(Expr::Break { value: None, target: ExprId(0) });
        let s_brk = b.semi(brk);
        let then_b = b.block(&[s_brk], None);
        let if_e = b.e(Expr::If { cond: c_e, then: then_b, else_: None });
        let s_if = b.semi(if_e);
        let p_dst = b.local(dst);
        let lhs = b.e(Expr::Unary { op: UnOp::Deref, operand: p_dst });
        let one = b.int(Some(IntSuffix::Uint(UintTy::U64)));
        let asgn = b.e(Expr::Assign { lhs, rhs: one });
        let s_asgn = b.semi(asgn);
        let lbody = b.block(&[s_if, s_asgn], None);
        let lp = b.e(Expr::Loop { body: lbody });
        b.exprs[brk.ix()] = Expr::Break { value: None, target: lp };
        let diags = run_diags(&fx, &b, f_cond, lp);
        assert!(
            has_code(&diags, DiagCode::OutRefInit),
            "conditional break before &out init MUST be rejected, got {diags:?}"
        );
    }

    // 3. `loop { break *dst; }` reading uninit `*dst` in break value -> OutRefInit!
    {
        let mut b = Bb::new();
        let dst = b.param("dst");
        let p_dst = b.local(dst);
        let read_dst = b.e(Expr::Unary { op: UnOp::Deref, operand: p_dst });
        let brk = b.e(Expr::Break { value: Some(read_dst), target: ExprId(0) });
        let lbody = b.block(&[], Some(brk));
        let lp = b.e(Expr::Loop { body: lbody });
        b.exprs[brk.ix()] = Expr::Break { value: Some(read_dst), target: lp };
        let diags = run_diags(&fx, &b, f_val, lp);
        assert!(
            has_code(&diags, DiagCode::OutRefInit),
            "`break *dst` before init MUST be rejected, got {diags:?}"
        );
    }

    // 4. `let alias = &out *dst; *dst = 1;` escaping `&out *dst` before init -> OutRefInit!
    {
        let mut b = Bb::new();
        let dst = b.param("dst");
        let p1 = b.local(dst);
        let deref1 = b.e(Expr::Unary { op: UnOp::Deref, operand: p1 });
        let out_e = b.e(Expr::OutRef { operand: deref1 });
        let alias = b.bind("alias");
        let st_let = b.let_(alias, None, out_e);
        let p2 = b.local(dst);
        let lhs = b.e(Expr::Unary { op: UnOp::Deref, operand: p2 });
        let one = b.int(Some(IntSuffix::Uint(UintTy::U64)));
        let asgn = b.e(Expr::Assign { lhs, rhs: one });
        let st_asgn = b.semi(asgn);
        let root = b.block(&[st_let, st_asgn], None);
        let diags = run_diags(&fx, &b, f_unit, root);
        assert!(
            has_code(&diags, DiagCode::OutRefInit),
            "escaping uninit `&out *dst` into local alias MUST be rejected, got {diags:?}"
        );
    }

    // 5. `let _f = || *dst; *dst = 1;` capturing uninit `&out` in a closure -> OutRefInit!
    {
        let mut b = Bb::new();
        let dst = b.param("dst");
        let p1 = b.local(dst);
        let read1 = b.e(Expr::Unary { op: UnOp::Deref, operand: p1 });
        let cl = b.closure(&[], read1);
        let fpat = b.bind("_f");
        let st_cl = b.let_(fpat, None, cl);
        let p2 = b.local(dst);
        let lhs = b.e(Expr::Unary { op: UnOp::Deref, operand: p2 });
        let one = b.int(Some(IntSuffix::Uint(UintTy::U64)));
        let asgn = b.e(Expr::Assign { lhs, rhs: one });
        let st_asgn = b.semi(asgn);
        let root = b.block(&[st_cl, st_asgn], None);
        let diags = run_diags(&fx, &b, f_unit, root);
        assert!(
            has_code(&diags, DiagCode::OutRefInit),
            "capturing uninit `&out` inside closure MUST be rejected, got {diags:?}"
        );
    }

    // 6. Control: `loop { *dst = 1; break; }` initializes before breaking -> CLEAN!
    {
        let mut b = Bb::new();
        let dst = b.param("dst");
        let p1 = b.local(dst);
        let lhs = b.e(Expr::Unary { op: UnOp::Deref, operand: p1 });
        let one = b.int(Some(IntSuffix::Uint(UintTy::U64)));
        let asgn = b.e(Expr::Assign { lhs, rhs: one });
        let s1 = b.semi(asgn);
        let brk = b.e(Expr::Break { value: None, target: ExprId(0) });
        let s2 = b.semi(brk);
        let lbody = b.block(&[s1, s2], None);
        let lp = b.e(Expr::Loop { body: lbody });
        b.exprs[brk.ix()] = Expr::Break { value: None, target: lp };
        let diags = run_diags(&fx, &b, f_unit, lp);
        assert!(diags.is_empty(), "valid init-before-break loop must pass, got {diags:?}");
    }
}

// =================================================================================================
// 3. View Types Soundness (conflicts, aliases, shared mutation, whole-&mut escapes)
// =================================================================================================

#[test]
fn adversarial_view_types_conflicts_and_escapes_rejected() {
    let mut fx = Fx::new();
    let u32_t = fx.ty(PNode::Uint(UintTy::U32));
    let unit_t = fx.unit();
    let empty = fx.list(&[]);
    let s_adt = fx.strukt("State", 0, &[("a", u32_t), ("b", u32_t), ("c", u32_t)]);
    let s_ty = fx.ty(PNode::Adt(s_adt, empty));
    let ref_s = fx.ty(PNode::Ref(Mutbl::Not, s_ty));
    let mut_s = fx.ty(PNode::Ref(Mutbl::Mut, s_ty));

    // `fn overlap_rw(x: &State.{a}, y: &State.{mut a})`
    let f_overlap_rw = fx.func("overlap_rw", 0, &[ref_s, mut_s], unit_t, Default::default());
    fx.set_param_views(
        f_overlap_rw,
        &[
            (0, FieldView::shared(FieldSet::singleton(0))),
            (1, FieldView::new(FieldSet::singleton(0), FieldSet::singleton(0))),
        ],
    );
    // `fn overlap_ww(x: &State.{mut a}, y: &State.{mut a})`
    let f_overlap_ww = fx.func("overlap_ww", 0, &[mut_s, mut_s], unit_t, Default::default());
    fx.set_param_views(
        f_overlap_ww,
        &[
            (0, FieldView::new(FieldSet::singleton(0), FieldSet::singleton(0))),
            (1, FieldView::new(FieldSet::singleton(0), FieldSet::singleton(0))),
        ],
    );
    // `fn disjoint(x: &State.{a}, y: &State.{mut b})`
    let f_disjoint = fx.func("disjoint", 0, &[ref_s, mut_s], unit_t, Default::default());
    fx.set_param_views(
        f_disjoint,
        &[
            (0, FieldView::shared(FieldSet::singleton(0))),
            (1, FieldView::new(FieldSet::singleton(1), FieldSet::singleton(1))),
        ],
    );
    // `fn needs_mut_a(x: &State.{mut a})`
    let f_needs_mut_a = fx.func("needs_mut_a", 0, &[mut_s], unit_t, Default::default());
    fx.set_param_views(
        f_needs_mut_a,
        &[(0, FieldView::new(FieldSet::singleton(0), FieldSet::singleton(0)))],
    );
    let _ = (f_overlap_rw, f_overlap_ww, f_disjoint, f_needs_mut_a);

    // Caller with NO view annotation on its own signature: `fn caller(s: &mut State)`
    let f_caller_mut = fx.func("caller_mut", 0, &[mut_s], unit_t, Default::default());
    let f_caller_shared = fx.func("caller_shared", 0, &[ref_s], unit_t, Default::default());
    // Narrowed view fn returning whole `&mut State`: `fn escape_whole(s: &State.{a, mut b}) -> &mut State`
    let f_escape = fx.func("escape_whole", 0, &[mut_s], mut_s, Default::default());
    fx.set_param_views(
        f_escape,
        &[(0, FieldView::new(FieldSet::from_fields(&[0, 1]), FieldSet::singleton(1)))],
    );
    fx.finish();

    // 1. Non-view caller calling `overlap_rw(&*s, &mut *s)` (`&S.{a}` + `&S.{mut a}`) -> ViewConflict on `a`!
    {
        let mut b = Bb::new();
        let s = b.param("s");
        let s1 = b.local(s);
        let d1 = b.e(Expr::Unary { op: UnOp::Deref, operand: s1 });
        let r1 = b.e(Expr::Ref { mutbl: Mutbl::Not, operand: d1 });
        let s2 = b.local(s);
        let d2 = b.e(Expr::Unary { op: UnOp::Deref, operand: s2 });
        let r2 = b.e(Expr::Ref { mutbl: Mutbl::Mut, operand: d2 });
        let callee = b.path(&["overlap_rw"]);
        let call = b.call(callee, &[r1, r2]);
        let diags = run_diags(&fx, &b, f_caller_mut, call);
        assert!(
            has_code_named(&diags, DiagCode::ViewConflict, "a"),
            "overlapping &S.{{a}} + &S.{{mut a}} MUST fail with ViewConflict(a), got {diags:?}"
        );
    }

    // 2. Aliasing conflict through `let y = &mut *s; overlap_ww(s, y)` -> ViewConflict on `a`!
    {
        let mut b = Bb::new();
        let s = b.param("s");
        let s0 = b.local(s);
        let d0 = b.e(Expr::Unary { op: UnOp::Deref, operand: s0 });
        let r0 = b.e(Expr::Ref { mutbl: Mutbl::Mut, operand: d0 });
        let y = b.bind("y");
        let st_let = b.let_(y, None, r0);
        let s1 = b.local(s);
        let y1 = b.local(y);
        let callee = b.path(&["overlap_ww"]);
        let call = b.call(callee, &[s1, y1]);
        let st_call = b.semi(call);
        let root = b.block(&[st_let, st_call], None);
        let diags = run_diags(&fx, &b, f_caller_mut, root);
        assert!(
            has_code_named(&diags, DiagCode::ViewConflict, "a"),
            "aliased &S.{{mut a}} + &S.{{mut a}} MUST fail with ViewConflict(a), got {diags:?}"
        );
    }

    // 3. Control: disjoint `disjoint(&*s, &mut *s)` (`&S.{a}` + `&S.{mut b}`) -> CLEAN!
    {
        let mut b = Bb::new();
        let s = b.param("s");
        let s1 = b.local(s);
        let d1 = b.e(Expr::Unary { op: UnOp::Deref, operand: s1 });
        let r1 = b.e(Expr::Ref { mutbl: Mutbl::Not, operand: d1 });
        let s2 = b.local(s);
        let d2 = b.e(Expr::Unary { op: UnOp::Deref, operand: s2 });
        let r2 = b.e(Expr::Ref { mutbl: Mutbl::Mut, operand: d2 });
        let callee = b.path(&["disjoint"]);
        let call = b.call(callee, &[r1, r2]);
        let diags = run_diags(&fx, &b, f_caller_mut, call);
        assert!(diags.is_empty(), "disjoint views must succeed, got {diags:?}");
    }

    // 4. Escaping narrowed `&State.{a, mut b}` as whole `&mut State` -> ViewInvalidNarrowing!
    {
        let mut b = Bb::new();
        let s = b.param("s");
        let tail = b.local(s);
        let diags = run_diags(&fx, &b, f_escape, tail);
        assert!(
            has_code(&diags, DiagCode::ViewInvalidNarrowing),
            "returning narrowed view as whole &mut State MUST fail, got {diags:?}"
        );
    }

    // 5. Shared caller `&State` trying to call `needs_mut_a(&State.{mut a})` -> error!
    {
        let mut b = Bb::new();
        let s = b.param("s");
        let s1 = b.local(s);
        let callee = b.path(&["needs_mut_a"]);
        let call = b.call(callee, &[s1]);
        let diags = run_diags(&fx, &b, f_caller_shared, call);
        assert!(
            !diags.is_empty(),
            "passing &State to &State.{{mut a}} MUST fail, got {diags:?}"
        );
    }
}

// =================================================================================================
// 4. Lexical Region Escape Soundness (tuple, struct, enum ctor, closure, destructuring, match, G1)
// =================================================================================================

#[test]
fn adversarial_region_escapes_through_aggregates_closures_destructuring_and_g1_rejected() {
    let mut fx = Fx::new();
    let u32_t = fx.ty(PNode::Uint(UintTy::U32));
    let unit_t = fx.unit();
    let empty = fx.list(&[]);

    let arena = fx.strukt("Arena", 0, &[]);
    let arena_ty = fx.ty(PNode::Adt(arena, empty));
    let val = fx.strukt("Node", 0, &[("id", u32_t)]);
    let val_ty = fx.ty(PNode::Adt(val, empty));
    let wrap = fx.strukt("Wrap", 0, &[("inner", val_ty)]);
    let wrap_ty = fx.ty(PNode::Adt(wrap, empty));
    let (opt, _) = fx.enum_full(
        "Opt",
        0,
        &[
            ("Some", CtorKind::Tuple, &[("0", val_ty)]),
            ("None", CtorKind::Unit, &[]),
        ],
    );
    let opt_ty = fx.ty(PNode::Adt(opt, empty));
    let list_adt = fx.strukt("ListBuf", 0, &[]);
    let list_ty = fx.ty(PNode::Adt(list_adt, empty));
    let mut_list_ty = fx.ty(PNode::Ref(Mutbl::Mut, list_ty));

    let imp_list = fx.imp("impl ListBuf", 0, list_ty, None, &[], Vec::new());
    let _push_fn = fx.impl_fn(imp_list, "push", true, &[mut_list_ty, val_ty], unit_t);

    let _new_arena = fx.func("new_arena", 0, &[], arena_ty, Default::default());
    let _make_node = fx.func("make_node", 0, &[], val_ty, Default::default());
    let _make_list = fx.func("make_list", 0, &[], list_ty, Default::default());

    let tup_l = fx.list(&[val_ty, u32_t]);
    let tup_ty = fx.ty(PNode::Tuple(tup_l));

    let f_tup = fx.func("esc_tuple", 0, &[], tup_ty, Default::default());
    let f_struct = fx.func("esc_struct", 0, &[], wrap_ty, Default::default());
    let f_enum = fx.func("esc_enum", 0, &[], opt_ty, Default::default());
    let f_closure = fx.func("esc_closure", 0, &[], unit_t, Default::default());
    let f_destruct = fx.func("esc_destruct", 0, &[], val_ty, Default::default());
    let f_match = fx.func("esc_match", 0, &[], val_ty, Default::default());
    let f_g1 = fx.func("esc_g1", 0, &[], unit_t, Default::default());
    let f_prim_ok = fx.func("prim_ok", 0, &[], u32_t, Default::default());
    fx.finish();

    // Helper: creates `region tmp = new_arena(); let x: Node in tmp = make_node();`
    let setup_region_and_node = |b: &mut Bb| -> (crate::ids::StmtId, crate::ids::StmtId, crate::ids::PatId) {
        let tmp = b.bind("tmp");
        let na = b.path(&["new_arena"]);
        let call_a = b.call(na, &[]);
        let st_reg = b.let_(tmp, None, call_a);
        b.mark_region(st_reg);

        let x = b.bind("x");
        let mn = b.path(&["make_node"]);
        let call_n = b.call(mn, &[]);
        let st_x = b.let_(x, None, call_n);
        b.pat_in_region(x, "tmp");
        (st_reg, st_x, x)
    };

    // 1. Escaping `Node in tmp` inside a tuple `(x, 1u32)` -> RegionEscape!
    {
        let mut b = Bb::new();
        let (st_reg, st_x, x) = setup_region_and_node(&mut b);
        let xe = b.local(x);
        let one = b.int(Some(IntSuffix::Uint(UintTy::U32)));
        let tup = b.tuple(&[xe, one]);
        let root = b.block(&[st_reg, st_x], Some(tup));
        let diags = run_diags(&fx, &b, f_tup, root);
        assert!(has_code(&diags, DiagCode::RegionEscape), "tuple escape MUST fail, got {diags:?}");
    }

    // 2. Escaping `Node in tmp` inside a struct `Wrap { inner: x }` -> RegionEscape!
    {
        let mut b = Bb::new();
        let (st_reg, st_x, x) = setup_region_and_node(&mut b);
        let xe = b.local(x);
        let st = b.struct_lit(&["Wrap"], &[("inner", xe)], None);
        let root = b.block(&[st_reg, st_x], Some(st));
        let diags = run_diags(&fx, &b, f_struct, root);
        assert!(has_code(&diags, DiagCode::RegionEscape), "struct escape MUST fail, got {diags:?}");
    }

    // 3. Escaping `Node in tmp` inside an enum tuple variant `Opt::Some(x)` -> RegionEscape!
    {
        let mut b = Bb::new();
        let (st_reg, st_x, x) = setup_region_and_node(&mut b);
        let xe = b.local(x);
        let ctor = b.path(&["Opt", "Some"]);
        let call = b.call(ctor, &[xe]);
        let root = b.block(&[st_reg, st_x], Some(call));
        let diags = run_diags(&fx, &b, f_enum, root);
        assert!(
            has_code(&diags, DiagCode::RegionEscape),
            "enum tuple-variant Opt::Some(x) escape MUST fail, got {diags:?}"
        );
    }

    // 4. Escaping `Node in tmp` inside a closure `let _f = { region tmp = ...; let x in tmp = ...; || x };` -> RegionEscape!
    {
        let mut b = Bb::new();
        let (st_reg, st_x, x) = setup_region_and_node(&mut b);
        let xe = b.local(x);
        let cl = b.closure(&[], xe);
        let inner_blk = b.block(&[st_reg, st_x], Some(cl));
        let fp = b.bind("_f");
        let st_outer = b.let_(fp, None, inner_blk);
        let root = b.block(&[st_outer], None);
        let diags = run_diags(&fx, &b, f_closure, root);
        assert!(
            has_code(&diags, DiagCode::RegionEscape),
            "closure capturing `Node in tmp` escaping region block MUST fail, got {diags:?}"
        );
    }

    // 5. Escaping `Node in tmp` via destructuring `let (y, _) = (x, 1u32); y` -> RegionEscape!
    {
        let mut b = Bb::new();
        let (st_reg, st_x, x) = setup_region_and_node(&mut b);
        let xe = b.local(x);
        let one = b.int(Some(IntSuffix::Uint(UintTy::U32)));
        let pair = b.tuple(&[xe, one]);
        let y = b.bind("y");
        let w = b.wild();
        let pat_tup = b.tuple_pat(&[y, w]);
        let st_destr = b.let_(pat_tup, None, pair);
        let ye = b.local(y);
        let root = b.block(&[st_reg, st_x, st_destr], Some(ye));
        let diags = run_diags(&fx, &b, f_destruct, root);
        assert!(
            has_code(&diags, DiagCode::RegionEscape),
            "destructuring `let (y, _) = (x_in_tmp, 1); y` escape MUST fail, got {diags:?}"
        );
    }

    // 6. Escaping `Node in tmp` via `match Opt::Some(x) { Opt::Some(y) => y, Opt::None => make_node() }` -> RegionEscape!
    {
        let mut b = Bb::new();
        let (st_reg, st_x, x) = setup_region_and_node(&mut b);
        let xe = b.local(x);
        let ctor = b.path(&["Opt", "Some"]);
        let some_x = b.call(ctor, &[xe]);
        let y = b.bind("y");
        let p_some = b.variant_pat(&["Opt", "Some"], &[y]);
        let ye = b.local(y);
        let p_none = b.path_pat(&["Opt", "None"]);
        let mn2 = b.path(&["make_node"]);
        let fallback = b.call(mn2, &[]);
        let m = b.match_(some_x, &[(p_some, ye), (p_none, fallback)]);
        let root = b.block(&[st_reg, st_x], Some(m));
        let diags = run_diags(&fx, &b, f_match, root);
        assert!(
            has_code(&diags, DiagCode::RegionEscape),
            "match destructuring `Opt::Some(x_in_tmp)` escape MUST fail, got {diags:?}"
        );
    }

    // 7. G1 nested `region tmp` UAF: pushing `x_in_tmp` into an outer `mut buf: ListBuf` -> RegionEscape!
    {
        let mut b = Bb::new();
        let buf = b.bind_mut("buf");
        let ml = b.path(&["make_list"]);
        let call_l = b.call(ml, &[]);
        let st_buf = b.let_(buf, None, call_l);

        let (st_reg, st_x, x) = setup_region_and_node(&mut b);
        let recv = b.local(buf);
        let arg = b.local(x);
        let push_call = b.method(recv, "push", &[arg]);
        let st_push = b.semi(push_call);
        let inner = b.block(&[st_reg, st_x, st_push], None);
        let st_inner = b.semi(inner);
        let root = b.block(&[st_buf, st_inner], None);
        let diags = run_diags(&fx, &b, f_g1, root);
        assert!(
            has_code(&diags, DiagCode::RegionEscape),
            "G1 pushing shorter-lived `Node in tmp` into outer `buf` MUST fail, got {diags:?}"
        );
    }

    // 8. Control: returning plain primitive `x.id: u32` copied out of `region tmp` -> CLEAN!
    {
        let mut b = Bb::new();
        let (st_reg, st_x, x) = setup_region_and_node(&mut b);
        let xe = b.local(x);
        let fid = b.e(Expr::Field { base: xe, name: Name::of("id") });
        let root = b.block(&[st_reg, st_x], Some(fid));
        let diags = run_diags(&fx, &b, f_prim_ok, root);
        assert!(diags.is_empty(), "returning primitive field u32 from region must pass, got {diags:?}");
    }
}

#[test]
fn record_match_exhaustiveness_and_uninhabited_record_fields() {
    let mut fx = Fx::new();
    let bool_t = fx.ty(PNode::Bool);
    let u32_t = fx.ty(PNode::Uint(UintTy::U32));
    let never_t = fx.never();

    let rec_ty = fx.record(&[("ok", bool_t), ("x", u32_t)]);
    let uninhab_rec_ty = fx.record(&[("boom", never_t), ("x", u32_t)]);

    let f_non_exh = fx.func("rec_non_exh", 0, &[rec_ty], u32_t, Vec::new());
    let f_exh = fx.func("rec_exh", 0, &[rec_ty], u32_t, Vec::new());
    let f_uninhab = fx.func("rec_uninhab", 0, &[uninhab_rec_ty], u32_t, Vec::new());
    fx.finish();

    // 1. `match r { { ok: true, .. } => 1 }` misses `{ ok: false, .. }` -> E0004!
    {
        let mut b = Bb::new();
        let r = b.param("r");
        let scr = b.local(r);
        let p_true = b.lit_pat(Lit::Bool(true));
        let p_rec = b.record_pat(&[("ok", p_true)], true);
        let e1 = b.int(Some(IntSuffix::Uint(UintTy::U32)));
        let m = b.match_(scr, &[(p_rec, e1)]);
        let diags = run_diags(&fx, &b, f_non_exh, m);
        assert!(
            has_code(&diags, DiagCode::NonExhaustiveMatch),
            "record match missing `ok: false` must fail with NonExhaustiveMatch, got {diags:?}"
        );
    }

    // 2. `match r { { ok: true, .. } => 1, { ok: false, .. } => 2 }` -> CLEAN!
    {
        let mut b = Bb::new();
        let r = b.param("r");
        let scr = b.local(r);
        let p_true = b.lit_pat(Lit::Bool(true));
        let p_false = b.lit_pat(Lit::Bool(false));
        let r_true = b.record_pat(&[("ok", p_true)], true);
        let r_false = b.record_pat(&[("ok", p_false)], true);
        let e1 = b.int(Some(IntSuffix::Uint(UintTy::U32)));
        let e2 = b.int(Some(IntSuffix::Uint(UintTy::U32)));
        let m = b.match_(scr, &[(r_true, e1), (r_false, e2)]);
        let diags = run_diags(&fx, &b, f_exh, m);
        assert!(diags.is_empty(), "exhaustive record match must pass, got {diags:?}");
    }

    // 3. Empty match on uninhabited `{ boom: !, x: u32 }` -> CLEAN!
    {
        let mut b = Bb::new();
        let r = b.param("r");
        let scr = b.local(r);
        let m = b.match_(scr, &[]);
        let diags = run_diags(&fx, &b, f_uninhab, m);
        assert!(
            diags.is_empty(),
            "empty match on record with uninhabited `!` field must pass, got {diags:?}"
        );
    }
}
