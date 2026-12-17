//! A by-value binding of a part that needs drop in an `if let` on a local, and a `let` whose
//! pattern leaves such a part unbound (`_`, a left-out field): the first moves that part out of
//! the local by its field flags (walk/lets.rs `let_link`, walk/moves.rs `move_out`), the second
//! leaves it with its owner (walk/matches/irrefutable.rs `bind_let_owned`).
//!
//! The Reference:
//! - "Wildcard pattern": "Unlike identifier patterns, it does not copy, move or borrow the
//!   value it matches."
//! - "Destructors": "When control flow leaves a drop scope all variables associated to that
//!   scope are dropped in reverse order of declaration"; "If a variable has been partially
//!   initialized, only its initialized fields are dropped"; "Temporary scopes": the `let`
//!   statement is the temporary scope of its initializer.
//!
//! The library's own uses: bstd's `Placed::new` (`if let Some(frame) = frame { .. }`, `frame` a
//! parameter) and `World::new` (`let Start { driver, env: _, .. } = start;`). `G { x }` logs `x`
//! when dropped; the world is tests.rs `match_world` (`enum E { A(G, G), .. }`) and a struct
//! `S { p: G, q: G }`.

use super::{
    Abi, Adt, Adts, Alloc, Arm, BodyBuf, BodyView, BuildError, CtorKind, Expr, ExprId, FieldInit,
    FieldPat, Global, I32, InferCtx, Instance, ItemKey, LayoutFacts, List, MAIN, Mutbl, Name, Needs,
    Outcome, PNode, PTy, Pat, PatId, PortableTys, Scrut, Stmt, String, Subst, TestAdts,
    TestWorld, U32, UNIT, USIZE, build_instance, fixture_ok, format, g_drops, g_lit, g_world,
    guard, match_world, scrut_value, variant_pat,
};
#[cfg(target_arch = "aarch64")]
use super::{Built, DROPPED, DROP_IN_PLACE, G_DROP, host_g_drop, run_native_with};
use crate::body_lower::{MISSING_DROP_ALLOC, WRONG_ALLOC_DROP};
use blaze_typeck::typed_body::{LocalKind, StmtKind};

fn let_stmt(pat: PatId, init: ExprId) -> Stmt {
    Stmt::Let { pat, ty: None, init: Some(init), else_: None }
}

/// `(G{1}, G{2}, ..)` of the given `x`s.
fn g_tuple(b: &mut BodyBuf, xs: &[u128]) -> ExprId {
    let mut elems: Vec<ExprId, Global> = Vec::new_in(Global);
    for &x in xs {
        elems.push(g_lit(b, x));
    }
    b.tuple(&elems)
}

/// Which body `drops` builds.
#[derive(Clone, Copy, Debug)]
enum Form {
    /// `let x = A(G{1}, G{2}); if let A(a, _) = x {} let k = G{9};`
    IfLetLocal,
    /// `let x = (G{1}, G{2}, G{3}); let (a, b, _) = x; let k = G{9};`
    LetLocalTuple,
    /// `let (a, _) = (G{1}, G{2}); let k = G{9};`
    LetTempTuple,
    /// `let s = S { p: G{1}, q: G{2} }; let S { p, q: _ } = s; let k = G{9};`
    LetLocalStruct,
}

/// `fn main() { <form> }` built, and run natively with the glue of `G`, `N` and `E`: the order
/// of the drops (each `G`'s `x`; 9 is `k`).
fn drops(form: Form) -> Result<Vec<i32, Global>, String> {
    let mut w = TestWorld::new();
    let (g, n, e) = match_world(&mut w);
    w.strukt(140, "S", &[("p", g), ("q", g)]);
    let mut b = BodyBuf::new();
    let mut stmts: Vec<Stmt, Global> = Vec::new_in(Global);
    match form {
        Form::IfLetLocal => {
            let Ok(e_ty) = b.types.intern(e) else { panic!("a type interns") };
            let x = b.bind("x");
            let value = scrut_value(&mut b, Scrut::A);
            stmts.push(Stmt::Let { pat: x, ty: Some(e_ty), init: Some(value), else_: None });
            let (a, w0) = (b.bind("a"), b.pat(Pat::Wild));
            let pa = variant_pat(&mut b, "A", &[a, w0]);
            let init = b.local(x);
            let cond = b.e(Expr::Let { pat: pa, init });
            let then = b.block(&[], None);
            let iff = b.e(Expr::If { cond, then, else_: None });
            stmts.push(Stmt::Expr { expr: iff, semi: true });
        }
        Form::LetLocalTuple => {
            let x = b.bind("x");
            let value = g_tuple(&mut b, &[1, 2, 3]);
            stmts.push(let_stmt(x, value));
            let (a, bb, w0) = (b.bind("a"), b.bind("b"), b.pat(Pat::Wild));
            let elems = b.pats_list(&[a, bb, w0]);
            let pat = b.pat(Pat::Tuple { elems, rest: None });
            let init = b.local(x);
            stmts.push(let_stmt(pat, init));
        }
        Form::LetTempTuple => {
            let value = g_tuple(&mut b, &[1, 2]);
            let (a, w0) = (b.bind("a"), b.pat(Pat::Wild));
            let elems = b.pats_list(&[a, w0]);
            let pat = b.pat(Pat::Tuple { elems, rest: None });
            stmts.push(let_stmt(pat, value));
        }
        Form::LetLocalStruct => {
            let s = b.bind("s");
            let s_path = b.path("S");
            let (g1, g2) = (g_lit(&mut b, 1), g_lit(&mut b, 2));
            let Ok(start) = u32::try_from(b.field_inits.0.len()) else { panic!("fixture fits u32") };
            with alloc = blaze_own::testing::heap().alloc() {
                b.field_inits.0.push(FieldInit { name: Name::of("p"), expr: g1 });
                b.field_inits.0.push(FieldInit { name: Name::of("q"), expr: g2 });
            }
            let value = b.e(Expr::Struct { path: s_path, fields: List { start, len: 2 }, base: blaze_typeck::StructBase::None });
            stmts.push(let_stmt(s, value));
            let (p, w0) = (b.bind("p"), b.pat(Pat::Wild));
            let Ok(fstart) = u32::try_from(b.field_pats.0.len()) else { panic!("fixture fits u32") };
            with alloc = blaze_own::testing::heap().alloc() {
                b.field_pats.0.push(FieldPat { name: Name::of("p"), pat: p });
                b.field_pats.0.push(FieldPat { name: Name::of("q"), pat: w0 });
            }
            let sp_path = b.path("S");
            let pat = b.pat(Pat::Struct { path: sp_path, fields: List { start: fstart, len: 2 }, rest: false });
            let init = b.local(s);
            stmts.push(let_stmt(pat, init));
        }
    }
    let k = b.bind("k");
    let k_init = g_lit(&mut b, 9);
    stmts.push(let_stmt(k, k_init));
    let root = b.block(&stmts, None);
    g_drops(&w, &b, root, [g, n, e])
}

/// Each form built (before: refused with "pattern N: a binding by value of a part that needs
/// drop, in a match by tests (a move out)" for the `if let`, "pattern N: a `_` pattern over a
/// value that needs drop" for the `let`s), and every `G` dropped once, in the Reference's order:
/// - `if let A(a, _) = x {}`: `a` (G1) moved out of `x` and dropped at the `if`'s end: 1; then
///   at the block's end `k` (9) and `x`'s rest, never G1 again: 2.
/// - `let (a, b, _) = x;`: nothing dropped at the `let`; at the block's end, in reverse order of
///   declaration, `k`, `b`, `a`, then `x`'s rest (G3, which `_` left in `x`): 9, 2, 1, 3. A
///   build that owned the bindings last part first would drop `a` before `b` (9, 1, 2, 3).
/// - `let (a, _) = (G{1}, G{2});`: the temporary's rest (G2) at the statement's end: 2; then
///   `k`, `a`: 9, 1.
/// - `let S { p, q: _ } = s;`: `k`, `p`, then `s`'s rest (its `q`): 9, 1, 2.
///
/// `cargo test -p blaze-build drop_patterns` prints
/// `test tests::drop_patterns::a_let_or_if_let_leaving_or_moving_a_part_drops_each_part_once ... ok`.
#[test]
fn a_let_or_if_let_leaving_or_moving_a_part_drops_each_part_once() {
    let cases: &[(Form, &[i32])] = &[
        (Form::IfLetLocal, &[1, 9, 2]),
        (Form::LetLocalTuple, &[9, 2, 1, 3]),
        (Form::LetTempTuple, &[2, 9, 1]),
        (Form::LetLocalStruct, &[9, 1, 2]),
    ];
    let mut failed = String::new();
    for &(form, want) in cases {
        match drops(form) {
            Ok(seen) if seen.as_slice() == want => {}
            Ok(seen) => failed.push_str(&format!("{form:?}: dropped {seen:?}, want {want:?}\n")),
            Err(e) => failed.push_str(&format!("{form:?}: {e}\n")),
        }
    }
    assert!(failed.is_empty(), "{failed}");
}

/// The fn `main` calls in the parameter tests.
const F: ItemKey = ItemKey(250);

/// Which parameters `param_drops` gives `f`.
#[derive(Clone, Copy, Debug)]
enum Param {
    /// `fn f(_: G) { let k = G{9}; }`, `f(G{1})`
    Wild,
    /// The Reference's own example ("Destructors", "Drop scopes"):
    /// `fn f((x, _): (G, G), (_, y): (G, G)) {}`, `f((G{0}, G{1}), (G{2}, G{3}))`
    TwoTuples,
    /// `fn f(((a, _), _): ((G, G), G)) { let k = G{9}; }`, `f(((G{1}, G{2}), G{3}))`
    Nested,
}

/// `fn main() { f(..); }` and `f` of `param` built in one table and run natively with the glue
/// of `G`, `(G, G)` and `((G, G), G)`: the order of the drops (each `G`'s `x`).
fn param_drops(param: Param) -> Result<Vec<i32, Global>, String> {
    let mut w = TestWorld::new();
    w.func(1, "main", &[], UNIT);
    let g = g_world(&mut w);
    let pair = w.tuple(&[g, g]);
    let nested = w.tuple(&[pair, g]);
    let inputs: &[PNode] = match param {
        Param::Wild => &[g],
        Param::TwoTuples => &[pair, pair],
        Param::Nested => &[nested],
    };
    w.func(F.0, "f", inputs, UNIT);
    let mut fb = BodyBuf::new();
    let mut fstmts: Vec<Stmt, Global> = Vec::new_in(Global);
    let mut mb = BodyBuf::new();
    let args: Vec<ExprId, Global> = match param {
        Param::Wild => {
            let w0 = fb.pat(Pat::Wild);
            with alloc = blaze_own::testing::heap().alloc() {
                fb.params.0.push(w0);
            }
            let mut a = Vec::new_in(Global);
            a.push(g_lit(&mut mb, 1));
            a
        }
        Param::TwoTuples => {
            let (x, w0) = (fb.bind("x"), fb.pat(Pat::Wild));
            let first = fb.pats_list(&[x, w0]);
            let first = fb.pat(Pat::Tuple { elems: first, rest: None });
            let (w1, y) = (fb.pat(Pat::Wild), fb.bind("y"));
            let second = fb.pats_list(&[w1, y]);
            let second = fb.pat(Pat::Tuple { elems: second, rest: None });
            with alloc = blaze_own::testing::heap().alloc() {
                fb.params.0.extend_from_slice(&[first, second]);
            }
            let mut a = Vec::new_in(Global);
            a.push(g_tuple(&mut mb, &[0, 1]));
            a.push(g_tuple(&mut mb, &[2, 3]));
            a
        }
        Param::Nested => {
            let (a, w0, w1) = (fb.bind("a"), fb.pat(Pat::Wild), fb.pat(Pat::Wild));
            let inner = fb.pats_list(&[a, w0]);
            let inner = fb.pat(Pat::Tuple { elems: inner, rest: None });
            let outer = fb.pats_list(&[inner, w1]);
            let outer = fb.pat(Pat::Tuple { elems: outer, rest: None });
            with alloc = blaze_own::testing::heap().alloc() {
                fb.params.0.push(outer);
            }
            let inner_v = g_tuple(&mut mb, &[1, 2]);
            let third = g_lit(&mut mb, 3);
            let mut v = Vec::new_in(Global);
            v.push(mb.tuple(&[inner_v, third]));
            v
        }
    };
    if let Param::Wild | Param::Nested = param {
        let k = fb.bind("k");
        let k_init = g_lit(&mut fb, 9);
        fstmts.push(let_stmt(k, k_init));
    }
    let froot = fb.block(&fstmts, None);
    let call = mb.call("f", &args);
    let mroot = mb.block(&[Stmt::Expr { expr: call, semi: true }], None);
    let mut ground = PortableTys::new_in(Alloc::global());
    let f = build_instance(&w, &fb, F, froot, &[], &mut ground)?;
    let main = build_instance(&w, &mb, MAIN, mroot, &[], &mut ground)?;
    #[cfg(not(target_arch = "aarch64"))]
    {
        let _ = (f, main, g, pair, nested);
        Ok(Vec::new_in(Global))
    }
    #[cfg(target_arch = "aarch64")]
    {
        let mut gb = BodyBuf::new();
        let p = gb.bind("to_drop");
        with alloc = blaze_own::testing::heap().alloc() {
            gb.params.0.push(p);
        }
        let groot = gb.block(&[], None);
        let view = gb.view(DROP_IN_PLACE, groot);
        let mut cx = InferCtx::new_in(Alloc::global());
        let checked = match blaze_typeck::check(&view, &w, &mut cx, &Needs::new_in(Alloc::global()), Alloc::global()) {
            Ok(Outcome::Done(c)) => c,
            other => return Err(format!("the glue's check did not finish: {:?}", other.err())),
        };
        let Some(sig) = w.sig(DROP_IN_PLACE) else { panic!("a signature") };
        // The nodes of the ground table (the world's `pair` and `nested` name its own lists):
        // `G`'s first, then `(G, G)`, then `((G, G), G)`, each glue placed after its callees'.
        let _ = (pair, nested);
        let Ok(gt) = ground.intern(g) else { panic!("intern") };
        let Ok(pair_fields) = ground.intern_list(&[gt, gt]) else { panic!("intern") };
        let pair = PNode::Tuple(pair_fields);
        let Ok(pt) = ground.intern(pair) else { panic!("intern") };
        let Ok(nested_fields) = ground.intern_list(&[pt, gt]) else { panic!("intern") };
        let nested = PNode::Tuple(nested_fields);
        let types = [g, pair, nested];
        let mut glues: Vec<(List, Built<Global>), Global> = Vec::new_in(Global);
        for &t in types.iter() {
            let Ok(ty) = ground.intern(t) else { panic!("intern") };
            let Ok(args) = ground.intern_list(&[ty]) else { panic!("intern") };
            let mut subst = Subst { args: &[ty], ground: &mut ground, scratch: Alloc::global() };
            let built = crate::build_drop_glue(&view, &checked, &sig, &mut subst, &TestAdts { world: &w, body: &gb }, Global)
                .map_err(|e| format!("the glue: {e}"))?;
            glues.push((args, built));
        }
        {
            let v = ground.view();
            for built in [&f, &main] {
                for r in built.refs.iter().filter(|r| r.item == DROP_IN_PLACE) {
                    let args = v.list(r.args).map_err(|error| format!("read drop arguments {:?}: {error:?}", r.args))?;
                    let node = args.first().and_then(|&t| v.get(t));
                    if !matches!(node, Some(n) if types.contains(n)) {
                        return Err(format!("a drop at arguments {:?} with no glue placed:\n{}", r.args, blaze_lir::print(built.func.view())));
                    }
                }
            }
        }
        let mut fns: Vec<(ItemKey, Option<List>, &Built<Global>), Global> = Vec::new_in(Global);
        for (args, built) in glues.iter() {
            fns.push((DROP_IN_PLACE, Some(*args), built));
        }
        fns.push((F, None, &f));
        fns.push((MAIN, None, &main));
        DROPPED.with(|d| d.borrow_mut().clear());
        run_native_with(&[(G_DROP, crate::tests::host_address::<extern "C" fn(_) -> _>(host_g_drop))], &fns);
        let seen = DROPPED.with(|d| d.borrow().clone());
        if std::env::var_os("BLAZE_TEST_PRINT").is_some() {
            println!("{param:?}: {seen:?}\n{}", blaze_lir::print(f.func.view()));
        }
        Ok(seen)
    }
}

/// A parameter pattern that leaves a part that needs drop unbound (walk/matches/irrefutable.rs
/// `bind_param`; tempo's census of 04:02: 30 refusals, "pattern N: a `_` pattern over a value
/// that needs drop", std's `impl From<NulError> for io::Error { fn from(_: NulError) .. }`).
/// The Reference, "Destructors", "Drop scopes": "All function parameters are in the scope of
/// the entire function body, so are dropped last when evaluating a function. Each actual
/// function parameter is dropped after any bindings introduced in that parameter's pattern";
/// "Wildcard pattern": `_` does not move what it matches, so the argument keeps it.
/// - `fn f(_: G) { let k = G{9}; }`: `k`, then the argument: 9, 1.
/// - `fn f((x, _): (G, G), (_, y): (G, G)) {}` (the Reference's example, "drop order is 3 2 0
///   1"): the second parameter's `y`, its rest, the first's `x`, its rest: 3, 2, 0, 1. A build
///   that dropped every rest after every binding would give 3, 0, 2, 1.
/// - `fn f(((a, _), _): ((G, G), G)) { let k = G{9}; }`: `k`, `a`, then the argument's rest
///   in declaration order (its `.0.1`, then its `.1`): 9, 1, 2, 3.
///
/// `cargo test -p blaze-build drop_patterns` prints
/// `test tests::drop_patterns::a_parameter_pattern_leaving_a_part_drops_it_after_its_bindings ... ok`.
#[test]
fn a_parameter_pattern_leaving_a_part_drops_it_after_its_bindings() {
    let cases: &[(Param, &[i32])] = &[(Param::Wild, &[9, 1]), (Param::TwoTuples, &[3, 2, 0, 1]), (Param::Nested, &[9, 1, 2, 3])];
    let mut failed = String::new();
    for &(param, want) in cases {
        match param_drops(param) {
            Ok(seen) if seen.as_slice() == want || (!cfg!(target_arch = "aarch64") && seen.is_empty()) => {}
            Ok(seen) => failed.push_str(&format!("{param:?}: dropped {seen:?}, want {want:?}\n")),
            Err(e) => failed.push_str(&format!("{param:?}: {e}\n")),
        }
    }
    assert!(failed.is_empty(), "{failed}");
}

/// `let (a, b): (G, G); b = G{2}; a = G{1}; let k = G{9};` (num-bigint's `let (mut q, r1, d);`;
/// tempo's census of 04:02: 39 refusals, "pattern N: a pattern other than a binding or `_`"):
/// the Reference, "let statements": the pattern's variables are declared, none initialized;
/// each assignment initializes one, and at the block's end they drop in reverse order of
/// declaration, whatever order they were assigned in: `k`, `b`, `a`: 9, 2, 1 (walk/matches/
/// irrefutable.rs `declare_let`). A build that owned them in assignment order gives 9, 1, 2.
///
/// `cargo test -p blaze-build drop_patterns` prints
/// `test tests::drop_patterns::a_let_without_an_initializer_declares_each_binding_of_its_pattern ... ok`.
#[test]
fn a_let_without_an_initializer_declares_each_binding_of_its_pattern() {
    let mut w = TestWorld::new();
    let (g, n, e) = match_world(&mut w);
    let mut b = BodyBuf::new();
    let Ok(gt) = b.types.intern(g) else { panic!("a type interns") };
    let Ok(gs) = b.types.intern_list(&[gt, gt]) else { panic!("a list interns") };
    let Ok(pair) = b.types.intern(PNode::Tuple(gs)) else { panic!("a type interns") };
    let (a, bb) = (b.bind("a"), b.bind("b"));
    let elems = b.pats_list(&[a, bb]);
    let pat = b.pat(Pat::Tuple { elems, rest: None });
    let mut stmts: Vec<Stmt, Global> = Vec::new_in(Global);
    stmts.push(Stmt::Let { pat, ty: Some(pair), init: None, else_: None });
    for (binding, x) in [(bb, 2), (a, 1)] {
        let lhs = b.local(binding);
        let rhs = g_lit(&mut b, x);
        let expr = b.e(Expr::Assign { lhs, rhs });
        stmts.push(Stmt::Expr { expr, semi: true });
    }
    let k = b.bind("k");
    let k_init = g_lit(&mut b, 9);
    stmts.push(let_stmt(k, k_init));
    let root = b.block(&stmts, None);
    let seen = fixture_ok(g_drops(&w, &b, root, [g, n, e]), "declared tuple drops");
    if cfg!(target_arch = "aarch64") {
        assert_eq!(seen.as_slice(), &[9, 2, 1]);
    }
}

/// Which body `order_drops` builds: one pattern binding every part by value.
#[derive(Clone, Copy, Debug)]
enum Order {
    /// `match (G{1}, G{2}) { (a, b) => {} }`
    MatchTuple,
    /// `if let (a, b) = (G{1}, G{2}) {}`
    IfLetTuple,
    /// `match Trio { x: G{1}, y: G{2}, z: G{3} } { Trio { z, x, y } => {} }`
    MatchStructOutOfOrder,
    /// `let (a, b) = (G{1}, G{2});`
    LetTuple,
}

/// `fn main() { <order> }` built, and run natively with the glue of `G`, `N` and `E`: the
/// order of the drops (each `G`'s `x`). The struct is named `Trio`, not `P`: tests.rs
/// `match_world` already has a variant `P`, and variants resolve by their own name.
fn order_drops(order: Order) -> Result<Vec<i32, Global>, String> {
    let mut w = TestWorld::new();
    let (g, n, e) = match_world(&mut w);
    w.strukt(141, "Trio", &[("x", g), ("y", g), ("z", g)]);
    let mut b = BodyBuf::new();
    let mut stmts: Vec<Stmt, Global> = Vec::new_in(Global);
    match order {
        Order::MatchTuple | Order::IfLetTuple | Order::LetTuple => {
            let value = g_tuple(&mut b, &[1, 2]);
            let (a, bb) = (b.bind("a"), b.bind("b"));
            let elems = b.pats_list(&[a, bb]);
            let pat = b.pat(Pat::Tuple { elems, rest: None });
            match order {
                Order::MatchTuple => {
                    let body = b.block(&[], None);
                    let Ok(start) = u32::try_from(b.arms.0.len()) else { panic!("fixture fits u32") };
                    with alloc = blaze_own::testing::heap().alloc() {
                        b.arms.0.push(Arm { pat, guard: None, body });
                    }
                    let m = b.e(Expr::Match { scrutinee: value, arms: List { start, len: 1 } });
                    stmts.push(Stmt::Expr { expr: m, semi: true });
                }
                Order::IfLetTuple => {
                    let cond = b.e(Expr::Let { pat, init: value });
                    let then = b.block(&[], None);
                    let iff = b.e(Expr::If { cond, then, else_: None });
                    stmts.push(Stmt::Expr { expr: iff, semi: true });
                }
                Order::LetTuple | Order::MatchStructOutOfOrder => stmts.push(let_stmt(pat, value)),
            }
        }
        Order::MatchStructOutOfOrder => {
            let path = b.path("Trio");
            let (g1, g2, g3) = (g_lit(&mut b, 1), g_lit(&mut b, 2), g_lit(&mut b, 3));
            let Ok(start) = u32::try_from(b.field_inits.0.len()) else { panic!("fixture fits u32") };
            with alloc = blaze_own::testing::heap().alloc() {
                b.field_inits.0.push(FieldInit { name: Name::of("x"), expr: g1 });
                b.field_inits.0.push(FieldInit { name: Name::of("y"), expr: g2 });
                b.field_inits.0.push(FieldInit { name: Name::of("z"), expr: g3 });
            }
            let value = b.e(Expr::Struct { path, fields: List { start, len: 3 }, base: blaze_typeck::StructBase::None });
            let (z, x, y) = (b.bind("z"), b.bind("x"), b.bind("y"));
            let Ok(fstart) = u32::try_from(b.field_pats.0.len()) else { panic!("fixture fits u32") };
            with alloc = blaze_own::testing::heap().alloc() {
                b.field_pats.0.push(FieldPat { name: Name::of("z"), pat: z });
                b.field_pats.0.push(FieldPat { name: Name::of("x"), pat: x });
                b.field_pats.0.push(FieldPat { name: Name::of("y"), pat: y });
            }
            let pat_path = b.path("Trio");
            let pat = b.pat(Pat::Struct { path: pat_path, fields: List { start: fstart, len: 3 }, rest: false });
            let body = b.block(&[], None);
            let Ok(astart) = u32::try_from(b.arms.0.len()) else { panic!("fixture fits u32") };
            with alloc = blaze_own::testing::heap().alloc() {
                b.arms.0.push(Arm { pat, guard: None, body });
            }
            let m = b.e(Expr::Match { scrutinee: value, arms: List { start: astart, len: 1 } });
            stmts.push(Stmt::Expr { expr: m, semi: true });
        }
    }
    let root = b.block(&stmts, None);
    g_drops(&w, &b, root, [g, n, e])
}

/// The bindings of one pattern drop in reverse order of declaration, which is the order they
/// are written ("Destructors": "When control flow leaves a drop scope all variables associated
/// to that scope are dropped in reverse order of declaration"), in a match arm and an `if let`
/// (matches.rs `bind_with`) as in a plain `let` (walk.rs `own_pat`):
/// - `match (G{1}, G{2}) { (a, b) => {} }`: `b`, `a`: 2, 1.
/// - `if let (a, b) = (G{1}, G{2}) {}`: 2, 1.
/// - `match Trio { x: G{1}, y: G{2}, z: G{3} } { Trio { z, x, y } => {} }`: the reverse of the
///   order written (`z`, `x`, `y`), not of the fields': `y`, `x`, `z`: 2, 1, 3.
/// - `let (a, b) = (G{1}, G{2});` (the control, already right through `own_pat`): 2, 1.
///
/// A build that owns a tested pattern's bindings last part first gives 1, 2 for the first two
/// and 3, 1, 2 for the third.
///
/// `cargo test -p blaze-build drop_patterns` prints
/// `test tests::drop_patterns::a_patterns_bindings_drop_in_reverse_of_the_order_written ... ok`.
#[test]
fn a_patterns_bindings_drop_in_reverse_of_the_order_written() {
    let cases: &[(Order, &[i32])] = &[
        (Order::MatchTuple, &[2, 1]),
        (Order::IfLetTuple, &[2, 1]),
        (Order::MatchStructOutOfOrder, &[2, 1, 3]),
        (Order::LetTuple, &[2, 1]),
    ];
    let mut failed = String::new();
    for &(order, want) in cases {
        match order_drops(order) {
            Ok(seen) if seen.as_slice() == want => {}
            Ok(seen) => failed.push_str(&format!("{order:?}: dropped {seen:?}, want {want:?}\n")),
            Err(e) => failed.push_str(&format!("{order:?}: {e}\n")),
        }
    }
    assert!(failed.is_empty(), "{failed}");
}

/// G has contextual impls and no ordinary destructor. Only supply impl and
/// item facts so these tests use the same obligation and bump queries as builds.
struct ContextAdts<'a>(TestAdts<'a>, Option<crate::layout::ClosureFacts<'a>>);

impl LayoutFacts for ContextAdts<'_> {
    fn adt(&self, key: ItemKey) -> Option<Adt<'_>> { self.0.facts().adt(key) }
    fn repr(&self, key: ItemKey) -> Result<super::ReprAttrs, super::Missing> {
        self.0.facts().repr(key)
    }
    fn discriminant(&self, key: ItemKey, variant: u32) -> Result<Option<i128>, super::Missing> {
        self.0.facts().discriminant(key, variant)
    }
    fn valid_range(&self, key: ItemKey) -> Result<super::ValidRange, super::Missing> {
        self.0.facts().valid_range(key)
    }
    fn normalize(
        &self, trait_: ItemKey, name: Name, args: &[PTy], ground: &mut PortableTys<'_>,
    ) -> Result<crate::NormStep, BuildError> {
        self.0.facts().normalize(trait_, name, args, ground)
    }
    fn closure(&self, owner: ItemKey, ordinal: u32) -> Option<crate::layout::ClosureFacts<'_>> {
        self.1.filter(|_| owner == F && ordinal == 0)
    }
}

const BUFFER: ItemKey = ItemKey(509);
const HEAP: ItemKey = ItemKey(510);
const BUMP: ItemKey = ItemKey(511);
const RELEASE: ItemKey = ItemKey(512);
const BITS: ItemKey = ItemKey(513);
const RELEASE_BITS: ItemKey = ItemKey(514);
const OTHER: ItemKey = ItemKey(515);
const WRAPPER: ItemKey = ItemKey(530);
const OWNED_BOX: ItemKey = ItemKey(531);
const EMPTY_VEC_IDX: ItemKey = ItemKey(532);
const UNKNOWN_CTOR: ItemKey = ItemKey(533);
const RELEASE_WRAPPER: ItemKey = ItemKey(535);
const VEC_IDX: ItemKey = ItemKey(536);
const RELEASE_VEC_IDX: ItemKey = ItemKey(537);
const WRONG_RESULT_CTOR: ItemKey = ItemKey(538);
const RELEASE_BOX: ItemKey = ItemKey(539);
const RELEASE_BUMP: ItemKey = ItemKey(540);
const RELEASE_BITS_HEAP: ItemKey = ItemKey(541);
const CONSUME_ALLOC: ItemKey = ItemKey(543);
const CONSUME_CLOCK: ItemKey = ItemKey(544);
const IDENTITY_ALLOC: ItemKey = ItemKey(545);
const REBUILD_ALLOC: ItemKey = ItemKey(546);
const IDENTITY_PAIR: ItemKey = ItemKey(547);
const PROVIDE_ALLOC: ItemKey = ItemKey(548);
const REPLACE_TUPLE: ItemKey = ItemKey(549);
const CONSUME_MIXED: ItemKey = ItemKey(550);
const BORROW_MIXED: ItemKey = ItemKey(551);
const REBIND: ItemKey = ItemKey(552);
const REPLACE_PAIR: ItemKey = ItemKey(553);
const CONSUME_EMPTY_REFS: ItemKey = ItemKey(554);
const OBSERVE_REF: ItemKey = ItemKey(557);
const IDENTITY_OTHER: ItemKey = ItemKey(559);
const CHOOSE: ItemKey = ItemKey(564);
const MAKE: ItemKey = ItemKey(565);
const BOXED: ItemKey = ItemKey(523);
const REPLACE: ItemKey = ItemKey(527);

impl crate::type_name::TypeNames for ContextAdts<'_> {
    fn item_path(&self, item: ItemKey, out: &mut dyn FnMut(&str)) -> bool {
        out(match item {
            HEAP => "blaze_own::alloc_ref::Alloc",
            BUMP => "blaze_own::alloc_ref::Bump",
            BUFFER => "app::G",
            RELEASE => "app::G::drop_with",
            BITS => "blaze_own::cap::BitCol",
            RELEASE_BITS => "<blaze_own::cap::BitCol as blaze_own::brand::DropWith<blaze_own::alloc_ref::Bump>>::drop_with",
            OTHER => "app::Other",
            WRAPPER => "app::W",
            RELEASE_WRAPPER => "app::W::drop_with",
            OWNED_BOX => "app::Box",
            RELEASE_BOX => "app::Box::drop_with",
            RELEASE_BUMP => "<app::G as blaze_own::brand::DropWith<blaze_own::alloc_ref::Bump>>::drop_with",
            RELEASE_BITS_HEAP => "blaze_own::cap::BitCol::drop_with",
            VEC_IDX => "blaze_own::cap::VecIdx",
            RELEASE_VEC_IDX => "blaze_own::cap::VecIdx::drop_with",
            EMPTY_VEC_IDX => "<blaze_own::cap::VecIdx<i32, usize>>::new",
            WRONG_RESULT_CTOR => "blaze_own::cap::VecIdx::new",
            UNKNOWN_CTOR => "blaze_own::cap::Unknown::new",
            _item => return false,
        });
        true
    }
}

impl Adts for ContextAdts<'_> {
    fn using_params(&self, item: ItemKey) -> Option<&[blaze_typeck::UsingParam]> {
        use blaze_typeck::{UsingCap, UsingParam};
        const ALLOC: [UsingParam; 1] = [UsingParam::from_cap(UsingCap::Alloc, Mutbl::Not, 1)];
        const FIRST: [UsingParam; 1] = [UsingParam::from_cap(UsingCap::Alloc, Mutbl::Not, 0)];
        const SECOND: [UsingParam; 1] = [UsingParam::from_cap(UsingCap::Alloc, Mutbl::Not, 2)];
        const CLOCK: [UsingParam; 1] = [
            UsingParam::from_cap(UsingCap::Custom(Name::of("clock")), Mutbl::Not, 1),
        ];
        const PAIR: [UsingParam; 2] = [
            UsingParam::from_cap(UsingCap::Custom(Name::of("clock")), Mutbl::Not, 1),
            UsingParam::from_cap(UsingCap::Alloc, Mutbl::Not, 2),
        ];
        const OTHER_PAIR: [UsingParam; 2] = [
            UsingParam::from_cap(UsingCap::Custom(Name::of("other")), Mutbl::Not, 1),
            UsingParam::from_cap(UsingCap::Alloc, Mutbl::Not, 2),
        ];
        match item {
            MAKE => Some(&FIRST),
            BOXED | REPLACE | REPLACE_TUPLE | CONSUME_ALLOC | IDENTITY_ALLOC
            | CONSUME_MIXED | BORROW_MIXED | REBIND | CONSUME_EMPTY_REFS | OBSERVE_REF => Some(&ALLOC),
            REBUILD_ALLOC => Some(&SECOND),
            CONSUME_CLOCK => Some(&CLOCK),
            IDENTITY_PAIR | REPLACE_PAIR => Some(&PAIR),
            IDENTITY_OTHER => Some(&OTHER_PAIR),
            _item => None,
        }
    }

    fn adt(&self, key: ItemKey) -> Option<Adt<'_>> { self.0.adt(key) }
    fn lang_adt(&self, item: blaze_typeck::LangItem) -> Option<ItemKey> { self.0.lang_adt(item) }
    fn facts(&self) -> &dyn LayoutFacts { self }
    fn fn_trait_method(&self, which: crate::FnTrait) -> Option<ItemKey> {
        self.1.filter(|facts| facts.kind == which).map(|_| ItemKey(563))
    }
    fn panic(&self) -> crate::Panic { self.0.panic() }
    fn overflow_checks(&self) -> crate::OverflowChecks { self.0.overflow_checks() }
    fn ub_checks(&self) -> crate::UbChecks { self.0.ub_checks() }
    fn abi(&self, item: ItemKey) -> Option<Abi> { self.0.abi(item) }
    fn int_lit(&self, owner: ItemKey, expr: ExprId) -> Option<u128> { self.0.int_lit(owner, expr) }

    fn track_caller(&self, instance: Instance, ground: &mut PortableTys<'_>) -> Result<Option<bool>, BuildError> {
        self.0.track_caller(instance, ground)
    }

    fn drop_impl(&self, ty: PTy, ground: &mut PortableTys<'_>) -> Result<Option<ItemKey>, BuildError> {
        self.0.drop_impl(ty, ground)
    }

    fn type_names(&self) -> Option<&dyn crate::type_name::TypeNames> {
        Some(self)
    }

    fn drop_with_impl(
        &self, ty: PTy, context: PTy, ground: &mut PortableTys<'_>,
    ) -> Result<Instance, BuildError> {
        let tys = ground.view();
        let item = match (tys.get(ty), tys.get(context)) {
            (Some(PNode::Adt(BUFFER, _)), Some(PNode::Adt(HEAP, _))) => RELEASE,
            (Some(PNode::Adt(BUFFER, _)), Some(PNode::Adt(BUMP, _))) => RELEASE_BUMP,
            (Some(PNode::Adt(WRAPPER, _)), Some(PNode::Adt(HEAP, _))) => RELEASE_WRAPPER,
            (Some(PNode::Adt(OWNED_BOX, _)), Some(PNode::Adt(HEAP, _))) => RELEASE_BOX,
            (Some(PNode::Adt(VEC_IDX, _)), Some(PNode::Adt(HEAP, _))) => RELEASE_VEC_IDX,
            (Some(PNode::Adt(BITS, _)), Some(PNode::Adt(HEAP, _))) => RELEASE_BITS_HEAP,
            (Some(PNode::Adt(BITS, _)), Some(PNode::Adt(BUMP, _))) => RELEASE_BITS,
            _unimplemented => return Err(BuildError::Select(blaze_typeck::ResolveError::NoImpl {
                trait_: ItemKey(516), item: RELEASE,
            })),
        };
        Ok(Instance { item, args: List::EMPTY })
    }
}

/// `struct Plain(u32); fn f(plain: Plain) {}`. The trait is known, but neither
/// type table contains Alloc and Plain has no contextual destructor.
#[test]
fn plain_adt_lowers_without_an_alloc_type() {
    let alloc = blaze_own::testing::heap().alloc();
    let mut world = TestWorld::new();
    let plain = ItemKey(520);
    world.strukt(plain.0, "Plain", &[("0", U32)]);
    let Some(variant) = world.structs.0.last_mut().and_then(|s| s.variants.0.first_mut()) else {
        panic!("missing Plain constructor")
    };
    variant.ctor = CtorKind::Tuple;
    world.func(F.0, "f", &[PNode::Adt(plain, List::EMPTY)], UNIT);
    let mut body = BodyBuf::new();
    let binding = body.bind("plain");
    with alloc = alloc { body.params.0.push(binding); }
    let root = body.block(&[], None);
    let view = body.view(F, root);
    let mut infer = InferCtx::new_in(alloc);
    let Outcome::Done(checked) = fixture_ok(
        blaze_typeck::check(&view, &world, &mut infer, &Needs::new_in(alloc), alloc), "check Plain",
    ) else { panic!("missing fixture facts") };
    assert!(checked.diags.is_empty(), "{:?}", checked.diags);
    let Some(sig) = world.sig(F) else { panic!("missing fixture signature") };
    let mut ground = PortableTys::new_in(alloc);
    let mut subst = Subst { args: &[], ground: &mut ground, scratch: alloc };
    let adts = ContextAdts(TestAdts { world: &world, body: &body }, None);
    let result = crate::lower_checked_to_air(&view, &checked, &sig, &mut subst, &adts, alloc);
    let air = guard(fixture_ok(result, "lower Plain without Alloc"), alloc);
    let stage = fixture_ok(
        crate::build_air_stage_b(&air.0, &mut subst, &adts, None, alloc, alloc), "lower Plain to LIR",
    );
    assert!(stage.refs.is_empty());
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ContextUse {
    Drop,
    LiveArray,
    ReturnArray,
    LiveEnum,
    Return,
    ReturnFirst,
    Replace,
    LibraryBits,
}

fn check_contextual_binding(provider: Option<ItemKey>, usage: ContextUse) {
    use blaze_typeck::typed_body::{Proj, Unwind};
    use blaze_typeck::{UsingCap, UsingParam};

    let alloc = blaze_own::testing::heap().alloc();
    let mut world = TestWorld::new();
    let move_out = matches!(usage, ContextUse::Return | ContextUse::ReturnArray);
    let partial = usage == ContextUse::ReturnFirst;
    let elidable = usage == ContextUse::LibraryBits;
    // The source name G can also denote the library BitCol in this fixture.
    let key = if elidable { BITS } else { BUFFER };
    world.strukt(key.0, "G", &[("x", I32)]);
    world.strukt(HEAP.0, "Alloc", &[("handle", USIZE)]);
    let buffer = PNode::Adt(key, List::EMPTY);
    let output = if usage == ContextUse::ReturnArray {
        world.array(buffer, 1)
    } else if move_out || partial {
        buffer
    } else {
        UNIT
    };
    let mut body = BodyBuf::new();
    if let Some(key) = provider {
        if key == BUMP {
            world.strukt(key.0, "BumpAlloc", &[("handle", USIZE)]);
        }
        let ctx = PNode::Adt(key, List::EMPTY);
        world.func(F.0, "f", &[I32, ctx], output);
        let method = if elidable { RELEASE_BITS } else if key == BUMP { RELEASE_BUMP } else { RELEASE };
        world.func(method.0, "drop_with", &[buffer, ctx], UNIT);
        let arg = body.bind("arg");
        let binding = body.bind("alloc");
        with alloc = alloc { body.params.0.extend_from_slice(&[arg, binding]); }
    } else {
        world.func(F.0, "f", &[], output);
    }
    let pat = body.bind("buffer");
    let (init, tail) = if partial {
        let pair = g_tuple(&mut body, &[42, 43]);
        let base = body.local(pat);
        (pair, Some(body.tfield(base, 0)))
    } else if matches!(usage, ContextUse::LiveArray | ContextUse::ReturnArray) {
        let element = g_lit(&mut body, 42);
        (body.array(&[element]), move_out.then(|| body.local(pat)))
    } else if usage == ContextUse::LiveEnum {
        // The first variant has no fields. Looking at variant zero alone misses G.
        world.enum_(517, &[("Empty", CtorKind::Unit, &[]), ("Full", CtorKind::Tuple, &[("0", buffer)])]);
        let field = g_lit(&mut body, 42);
        (body.call("Full", &[field]), None)
    } else {
        (g_lit(&mut body, 42), move_out.then(|| body.local(pat)))
    };
    let root = if usage == ContextUse::Replace {
        let lhs = body.local(pat);
        let rhs = g_lit(&mut body, 43);
        let expr = body.e(Expr::Assign { lhs, rhs });
        body.block(&[let_stmt(pat, init), Stmt::Expr { expr, semi: true }], tail)
    } else {
        body.block(&[let_stmt(pat, init)], tail)
    };
    let view = body.view(F, root);
    let mut infer = InferCtx::new_in(alloc);
    let Outcome::Done(checked) = fixture_ok(
        blaze_typeck::check(&view, &world, &mut infer, &Needs::new_in(alloc), alloc), "check buffer binding",
    ) else { panic!("missing fixture facts") };
    assert!(checked.diags.is_empty(), "{:?}", checked.diags);
    assert!(checked.local_region_owners.is_empty());
    let Some(mut sig) = world.sig(F) else { panic!("missing fixture signature") };
    // Written capabilities occupy ordinary parameter slots. Annotate the second
    // slot so choosing the first parameter unconditionally would fail this test.
    let using = [UsingParam::from_cap(UsingCap::Alloc, Mutbl::Not, 1)];
    if provider.is_some() {
        sig.using_params = &using;
    }
    let mut ground = PortableTys::new_in(alloc);
    fixture_ok(ground.intern(PNode::Adt(HEAP, List::EMPTY)), "world Alloc type");
    let mut subst = Subst { args: &[], ground: &mut ground, scratch: alloc };
    let adts = ContextAdts(TestAdts { world: &world, body: &body }, None);
    let result = crate::lower_checked_to_air(&view, &checked, &sig, &mut subst, &adts, alloc);
    if matches!(usage, ContextUse::LiveArray | ContextUse::LiveEnum) {
        let Err(BuildError::UnsupportedSig { what }) = result else {
            panic!("live contextual owners require element or variant teardown")
        };
        let expected = if usage == ContextUse::LiveArray {
            "contextual drop of live array elements"
        } else {
            "contextual drop of live enum fields"
        };
        assert_eq!(what, expected);
        return;
    }
    if provider.is_none() && !move_out {
        let Err(BuildError::UnsupportedPat { pat: source, what }) = result else {
            panic!("missing allocator must identify the binding")
        };
        assert_eq!(source, pat);
        assert_eq!(what, MISSING_DROP_ALLOC);
        return;
    }
    let air = guard(fixture_ok(result, "implicit contextual drop"), alloc);
    let rows = fixture_ok(air.0.body.verify(), "valid contextual AIR").view();
    let drops = rows.statements.iter().filter_map(|row| {
        let StmtKind::DropWith { place, ctx, is_bump_alloc, needs_drop, unwind, .. } = row.kind else {
            return None;
        };
        let place = rows.places.get(place.index())?;
        let decl = rows.locals.get(place.local.index())?;
        if decl.kind != LocalKind::Var(pat.0) {
            return None;
        }
        if !partial {
            assert_eq!(place.projection, None);
            assert_eq!(decl.drop_context.map(|c| c.binding), Some(ctx));
        }
        assert_eq!(rows.locals.get(ctx.index()).map(|c| c.kind), Some(LocalKind::Param(1)));
        assert_eq!(needs_drop, is_bump_alloc && !elidable);
        assert_eq!(is_bump_alloc, provider == Some(BUMP));
        if elidable {
            assert_eq!(unwind, Unwind::Unreachable);
        }
        Some(place.projection)
    });
    if partial {
        // Both fields have obligations in AIR. The move of field 0 leaves
        // exactly one release in the emitted function.
        assert!(drops.eq([Some(Proj::Field(0)), Some(Proj::Field(1))]));
    } else {
        let count = usize::from(provider.is_some()) + usize::from(usage == ContextUse::Replace);
        assert_eq!(drops.count(), count);
    }
    let stage = fixture_ok(
        crate::build_air_stage_b(&air.0, &mut subst, &adts, None, alloc, alloc), "contextual drop lowers",
    );
    let lir = stage.lir.view();
    let calls = (0..lir.len()).filter(|&i| matches!(lir.op(i), blaze_lir::Op::Call | blaze_lir::Op::Invoke));
    if elidable || move_out {
        assert!(stage.refs.is_empty());
        assert_eq!(calls.count(), 0);
        if elidable {
            assert_eq!(lir.blocks(), 1);
        }
    } else {
        assert_eq!(stage.refs.len(), 1);
        let release = if provider == Some(BUMP) { RELEASE_BUMP } else { RELEASE };
        assert_eq!(stage.refs.first().map(|r| r.item), Some(release));
        assert_eq!(calls.count(), if usage == ContextUse::Replace { 2 } else { 1 });
    }
}

#[test]
fn using_alloc_supplies_the_lexical_drop_context() {
    check_contextual_binding(Some(HEAP), ContextUse::Drop);
}

#[test]
fn live_array_of_contextual_owners_is_refused() {
    check_contextual_binding(Some(HEAP), ContextUse::LiveArray);
}

#[test]
fn returning_a_contextual_array_discharges_its_local_drop() {
    check_contextual_binding(None, ContextUse::ReturnArray);
}

#[test]
fn live_enum_with_a_contextual_field_is_refused() {
    check_contextual_binding(Some(HEAP), ContextUse::LiveEnum);
}

#[test]
fn reassignment_drops_the_previous_and_final_contextual_values() {
    check_contextual_binding(Some(HEAP), ContextUse::Replace);
}

#[test]
fn returning_the_buffer_consumes_its_contextual_drop() {
    check_contextual_binding(Some(HEAP), ContextUse::Return);
}

#[test]
fn returning_one_tuple_field_drops_only_the_other_with_alloc() {
    check_contextual_binding(Some(HEAP), ContextUse::ReturnFirst);
}

#[test]
fn returning_the_buffer_needs_no_allocator_for_teardown() {
    check_contextual_binding(None, ContextUse::Return);
}

#[test]
fn bump_context_elides_only_the_proven_library_destructor() {
    check_contextual_binding(Some(BUMP), ContextUse::Drop);
    check_contextual_binding(Some(BUMP), ContextUse::LibraryBits);
}

#[test]
fn missing_using_alloc_reports_the_source_binding() {
    check_contextual_binding(None, ContextUse::Drop);
}

#[test]
fn dropping_an_unchanged_contextual_parameter_reports_missing_alloc() {
    let mut body = BodyBuf::new();
    let x = body.bind("x");
    with alloc = blaze_own::testing::heap().alloc() { body.params.0.push(x); }
    let root = body.block(&[], None);
    let result = region_drops(&body, root, &[], HEAP, RegionExit::DropParam);
    assert!(matches!(result,
        Err(BuildError::UnsupportedPat { pat, what: MISSING_DROP_ALLOC }) if pat == x
    ), "{result:?}");
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum RegionExit {
    Unit,
    DropParam,
    FnMut(ExprId),
    UsingCall { call: ExprId, binding: PatId },
    UsingConvert { call: ExprId, binding: PatId, target: PatId },
    UsingPair { call: ExprId, first: PatId, second: PatId },
    UsingTailPair { call: ExprId, first: PatId, second: PatId },
    UsingFromParam { call: ExprId, binding: PatId },
    UsingTail { call: ExprId, binding: PatId },
    Reinitialize,
    Unwind,
    Return,
    ReturnPair,
    ReturnPairArray,
    ReturnArray { call: ExprId, binding: PatId },
    Constructor,
    ElideBump,
}

fn region_params() -> (BodyBuf, PatId, PatId) {
    let mut body = BodyBuf::new();
    let arena = body.bind("arena");
    let param = body.bind("alloc");
    with alloc = blaze_own::testing::heap().alloc() {
        body.params.0.extend_from_slice(&[arena, param]);
    }
    (body, arena, param)
}

fn region_body() -> (BodyBuf, PatId, Stmt, PatId) {
    let (mut body, arena, param) = region_params();
    let shadow = body.bind("alloc");
    let provider = body.local(arena);
    (body, shadow, let_stmt(shadow, provider), param)
}

#[derive(Debug, PartialEq, Eq)]
struct RegionDrop {
    owner: LocalKind,
    provider: LocalKind,
    bump: bool,
    needs_drop: bool,
}

fn region_drops(
    body: &BodyBuf, root: ExprId, blocks: &[ExprId], provider_key: ItemKey, exit: RegionExit,
) -> Result<Vec<RegionDrop, Global>, BuildError> {
    use blaze_typeck::{UsingCap, UsingParam};

    let alloc = blaze_own::testing::heap().alloc();
    let mut world = TestWorld::new();
    let key = if exit == RegionExit::ElideBump { BITS } else { BUFFER };
    if exit == RegionExit::Unwind {
        world.panic = crate::Panic::Unwind;
    }
    // Passing G as the first parameter lets the fixture supply a live writable
    // pointer without manufacturing one from an integer literal.
    let field = if provider_key == BUFFER {
        let reference = world.ref_(Mutbl::Not, I32);
        PNode::Ptr(Mutbl::Mut, world.ty(reference))
    } else {
        I32
    };
    world.strukt(BUFFER.0, if key == BUFFER { "G" } else { "Buffer" }, &[("x", field)]);
    world.strukt(BITS.0, if key == BITS { "G" } else { "BitCol" }, &[("x", I32)]);
    world.strukt(HEAP.0, "Alloc", &[("handle", USIZE)]);
    world.strukt(BUMP.0, "Bump", &[("handle", USIZE)]);
    if provider_key == OTHER {
        world.strukt(provider_key.0, "Clock", &[("handle", USIZE)]);
    }
    let heap = PNode::Adt(HEAP, List::EMPTY);
    let g = PNode::Adt(key, List::EMPTY);
    world.strukt(WRAPPER.0, "W", &[("f", g)]);
    world.generic_strukt(VEC_IDX.0, "VecIdx", 2, &[("len", USIZE)]);
    let elem = world.ty(I32);
    let index = world.ty(USIZE);
    let vec_idx = PNode::Adt(VEC_IDX, fixture_ok(world.types.intern_list(&[elem, index]), "VecIdx args"));
    let buffer = PNode::Adt(BUFFER, List::EMPTY);
    let bits = PNode::Adt(BITS, List::EMPTY);
    let bump = PNode::Adt(BUMP, List::EMPTY);
    let bump_ref = world.ref_(Mutbl::Not, bump);
    world.func(PROVIDE_ALLOC.0, "provide", &[bump_ref], heap);
    world.func(RELEASE.0, "drop_with", &[buffer, heap], UNIT);
    world.func(RELEASE_BUMP.0, "drop_with_bump", &[buffer, bump], UNIT);
    world.func(RELEASE_BITS.0, "drop_with_bits", &[bits, bump], UNIT);
    world.func(RELEASE_BITS_HEAP.0, "drop_with_heap_bits", &[bits, heap], UNIT);
    world.func(RELEASE_WRAPPER.0, "drop_with_wrapper", &[PNode::Adt(WRAPPER, List::EMPTY), heap], UNIT);
    world.func(RELEASE_VEC_IDX.0, "drop_with_vec_idx", &[vec_idx, heap], UNIT);
    world.func(525, "identity", &[g], g);
    world.func(526, "from_elem_in", &[heap], g);
    world.func(521, "consume", &[g], UNIT);
    world.func(CONSUME_ALLOC.0, "consume_alloc", &[g], UNIT);
    world.func(CONSUME_CLOCK.0, "consume_clock", &[g], UNIT);
    world.func(IDENTITY_ALLOC.0, "identity_alloc", &[g], g);
    world.func(IDENTITY_PAIR.0, "identity_pair", &[g], g);
    world.func(IDENTITY_OTHER.0, "identity_other", &[g], g);
    world.func(REBUILD_ALLOC.0, "rebuild_alloc", &[g, heap], g);
    world.func(522, "cond", &[], PNode::Bool);
    world.func(CHOOSE.0, "choose", &[], heap);
    world.func(MAKE.0, "make", &[], g);
    let exclusive = world.ref_(Mutbl::Mut, g);
    world.func(REPLACE.0, "replace", &[exclusive], UNIT);
    world.func(REPLACE_PAIR.0, "replace_pair", &[exclusive], UNIT);
    world.func(528, "rebuild", &[g, heap], g);
    world.func(529, "hidden_factory", &[], g);
    world.func(EMPTY_VEC_IDX.0, "empty_vec_idx", &[], vec_idx);
    world.func(WRONG_RESULT_CTOR.0, "wrong_result_ctor", &[], g);
    world.func(UNKNOWN_CTOR.0, "unknown_ctor", &[], g);
    let nested = world.tuple(&[exclusive]);
    world.func(REPLACE_TUPLE.0, "replace_tuple", &[nested], UNIT);
    let mixed = world.tuple(&[g, exclusive]);
    let mixed_ref = world.ref_(Mutbl::Mut, mixed);
    world.func(CONSUME_MIXED.0, "consume_mixed", &[mixed], UNIT);
    world.func(BORROW_MIXED.0, "borrow_mixed", &[mixed_ref], UNIT);
    let shared = world.ref_(Mutbl::Not, g);
    let shared_tuple = world.tuple(&[shared]);
    world.func(534, "pick", &[shared, shared_tuple], shared);
    world.func(OBSERVE_REF.0, "observe_ref", &[shared], UNIT);
    let slot = world.ref_(Mutbl::Mut, exclusive);
    world.func(REBIND.0, "rebind", &[slot], UNIT);
    let empty_refs = world.array(exclusive, 0);
    world.func(CONSUME_EMPTY_REFS.0, "consume_empty_refs", &[empty_refs], UNIT);
    world.func(542, "swap_refs", &[slot, slot], UNIT);
    world.func(555, "swap_owners", &[exclusive, exclusive], UNIT);
    world.func(556, "replace_owner", &[exclusive, g], UNIT);
    world.func(558, "replace_in", &[exclusive, heap], UNIT);
    let heap_ref = world.ref_(Mutbl::Not, heap);
    world.func(560, "replace_in_ref", &[exclusive, heap_ref], UNIT);
    world.func(561, "rebuild_ref", &[g, heap_ref], g);
    let provider_slot = world.ref_(Mutbl::Mut, heap_ref);
    world.func(562, "rebind_provider", &[provider_slot], UNIT);
    let t = world.ty(super::T);
    world.generic_strukt(OWNED_BOX.0, "Box", 1, &[("p", PNode::Ptr(Mutbl::Mut, t))]);
    world.owned_box = Some(OWNED_BOX);
    let inner = world.ty(g);
    let boxed = PNode::Adt(OWNED_BOX, fixture_ok(world.types.intern_list(&[inner]), "box args"));
    world.func(BOXED.0, "boxed", &[g], boxed);
    world.func(RELEASE_BOX.0, "drop_with_box", &[boxed, heap], UNIT);
    let receiver = world.ref_(Mutbl::Not, boxed);
    let box_deref = ItemKey(524);
    world.func(box_deref.0, "box_deref", &[receiver], shared);
    world.deref_impl(boxed, g, box_deref);
    let output = match exit {
        RegionExit::Return | RegionExit::Constructor => PNode::Adt(key, List::EMPTY),
        RegionExit::ReturnPair => world.tuple(&[PNode::Adt(key, List::EMPTY), I32]),
        RegionExit::ReturnPairArray => {
            let pair = world.tuple(&[g, g]);
            world.array(pair, 1)
        }
        RegionExit::ReturnArray { .. } => world.array(g, 1),
        RegionExit::Unit | RegionExit::DropParam | RegionExit::FnMut(_)
        | RegionExit::UsingCall { .. } | RegionExit::UsingTail { .. }
        | RegionExit::UsingFromParam { .. } | RegionExit::UsingPair { .. } | RegionExit::UsingConvert { .. }
        | RegionExit::UsingTailPair { .. } | RegionExit::Reinitialize | RegionExit::Unwind | RegionExit::ElideBump => UNIT,
    };
    if exit == RegionExit::DropParam {
        world.func(F.0, "f", &[g], output);
    } else {
        let entry = if matches!(exit, RegionExit::UsingFromParam { .. }) { g } else { heap };
        world.func(F.0, "f", &[PNode::Adt(provider_key, List::EMPTY), entry], output);
    }
    // Each with block begins with its provider binding.
    let mut bindings = Vec::new_in(Global);
    for block in blocks {
        let Some(Expr::Block { stmts, .. }) = body.exprs.0.get(block.ix()) else {
            panic!("expected a with block")
        };
        let Some(&binding) = body.stmt_lists.0.get(super::idx(stmts.start)) else {
            panic!("missing with binding")
        };
        bindings.push(binding);
    }
    let view = BodyView { with_stmts: &bindings, with_blocks: blocks, ..body.view(F, root) };
    let mut infer = InferCtx::new_in(alloc);
    let Outcome::Done(mut checked) = fixture_ok(
        blaze_typeck::check(&view, &world, &mut infer, &Needs::new_in(alloc), alloc), "check with alloc",
    ) else { panic!("missing lexical capability facts") };
    if matches!(exit, RegionExit::UsingTail { .. } | RegionExit::UsingTailPair { .. }) {
        // As in become_refusals, exercise lowering despite the fixture's
        // different declared input lists for f(arena, alloc) and consume(G).
        assert!(checked.diags.iter().all(|d| d.code == blaze_typeck::DiagCode::BecomeSignature),
            "{:?}", checked.diags);
        checked.diags.clear();
    }
    assert!(checked.diags.is_empty(), "{:?}", checked.diags);
    // TestWorld records only explicit inputs. Supply the resolved trailing
    // capabilities at the same boundary as the entry signature below.
    let mut supply = |call: ExprId, ordinal: u32, binding: PatId| {
        let Some(&target_ty) = checked.local_ty.get(binding.ix()) else { panic!("missing provider type") };
        checked.call_using_args.push(blaze_typeck::ResolvedUsingArg {
            call, binding, ordinal, pass: blaze_typeck::UsingPassMode::CopyLocal, target_ty,
        });
    };
    if let RegionExit::UsingCall { call, binding } | RegionExit::UsingTail { call, binding }
        | RegionExit::UsingFromParam { call, binding } | RegionExit::ReturnArray { call, binding } = exit
    {
        supply(call, 0, binding);
    } else if let RegionExit::UsingPair { call, first, second }
        | RegionExit::UsingTailPair { call, first, second } = exit
    {
        supply(call, 0, first);
        supply(call, 1, second);
    } else if let RegionExit::UsingConvert { call, binding, target } = exit {
        let Some(&target_ty) = checked.local_ty.get(target.ix()) else { panic!("missing Alloc type") };
        checked.call_using_args.push(blaze_typeck::ResolvedUsingArg {
            call, binding, ordinal: 0, target_ty,
            pass: blaze_typeck::UsingPassMode::Convert { fn_key: PROVIDE_ALLOC, reborrow: false },
        });
    }
    let Some(mut sig) = world.sig(F) else { panic!("missing fixture signature") };
    let caps = [UsingParam::from_cap(UsingCap::Alloc, Mutbl::Not, 1)];
    if !matches!(exit, RegionExit::Constructor | RegionExit::DropParam | RegionExit::UsingFromParam { .. }) {
        sig.using_params = &caps;
    }
    let mut ground = PortableTys::new_in(alloc);
    let mut subst = Subst { args: &[], ground: &mut ground, scratch: alloc };
    let mut table = PortableTys::new_in(alloc);
    let closure = if checked.closures.len() == 0 {
        None
    } else {
        let (kind, sig, env) = crate::layout::closure_facts(&view, &checked, 0, 0, &mut table, alloc)?;
        Some(crate::layout::ClosureFacts { types: table.view(), kind, sig, env })
    };
    let adts = ContextAdts(TestAdts { world: &world, body }, closure);
    let air = guard(if let RegionExit::FnMut(expr) = exit {
        crate::lower_closure_to_air(&view, &checked, expr, crate::FnTrait::FnMut, &mut subst, &adts, alloc)?
    } else {
        crate::lower_checked_to_air(&view, &checked, &sig, &mut subst, &adts, alloc)?
    }, alloc);
    let rows = fixture_ok(air.0.body.verify(), "verified lexical capability AIR").view();
    let mut drops = Vec::new_in(Global);
    for row in rows.statements {
        if let StmtKind::DropWith { place, ctx, is_bump_alloc, needs_drop, .. } = row.kind {
            let Some(place) = rows.places.get(place.index()) else { panic!("missing owner place") };
            let Some(owner) = rows.locals.get(place.local.index()) else { panic!("missing owner") };
            let Some(provider) = rows.locals.get(ctx.index()) else { panic!("missing provider") };
            if place.parent.is_none() {
                assert_eq!(owner.drop_context.map(|c| c.binding), Some(ctx));
            }
            drops.push(RegionDrop { owner: owner.kind, provider: provider.kind, bump: is_bump_alloc, needs_drop });
        }
    }
    if exit == RegionExit::Reinitialize {
        let stage = crate::build_air_stage_b(&air.0, &mut subst, &adts, None, alloc, alloc)?;
        assert!(stage.refs.iter().any(|r| r.item == RELEASE));
    }
    Ok(drops)
}

fn check_shadowed_context(provider_key: ItemKey, move_out: bool) {
    let (mut body, shadow, binding, _) = region_body();
    let inner = body.bind("inner");
    let first = g_lit(&mut body, 1);
    let tail = move_out.then(|| body.local(inner));
    let block = body.block(&[binding, let_stmt(inner, first)], tail);
    let outer = body.bind("outer");
    let root = if move_out {
        body.block(&[let_stmt(outer, block)], None)
    } else {
        let second = g_lit(&mut body, 2);
        body.block(&[Stmt::Expr { expr: block, semi: true }, let_stmt(outer, second)], None)
    };
    let result = region_drops(&body, root, &[block], provider_key, RegionExit::Unit);
    if move_out || provider_key == OTHER {
        let Err(BuildError::UnsupportedPat { pat, what }) = result else {
            panic!("expected a binding diagnostic, got {result:?}")
        };
        assert_eq!(pat, if move_out { outer } else { inner });
        assert_eq!(what, if move_out { WRONG_ALLOC_DROP } else { "incompatible using alloc provider to drop local" });
        return;
    }
    let drops = fixture_ok(result, "lower with alloc");
    assert_eq!(drops.as_slice(), &[
        RegionDrop {
            owner: LocalKind::Var(inner.0), provider: LocalKind::Var(shadow.0),
            bump: provider_key == BUMP, needs_drop: provider_key == BUMP,
        },
        RegionDrop { owner: LocalKind::Var(outer.0), provider: LocalKind::Param(1), bump: false, needs_drop: false },
    ]);
}

#[test]
fn with_alloc_shadows_the_parameter_only_until_its_block_exits() {
    check_shadowed_context(HEAP, false);
    check_shadowed_context(BUMP, false);
}

#[test]
fn incompatible_shadow_cannot_erase_the_alloc_obligation() {
    check_shadowed_context(OTHER, false);
}

#[test]
fn moving_an_inner_owner_out_refuses_the_outer_drop_for_every_provider() {
    for provider in [HEAP, BUMP, OTHER] {
        check_shadowed_context(provider, true);
    }
}

#[test]
fn shadowed_bump_preserves_elision_for_library_bits() {
    let (mut body, shadow, binding, _) = region_body();
    let inner = body.bind("inner");
    let value = g_lit(&mut body, 1);
    let block = body.block(&[binding, let_stmt(inner, value)], None);
    let root = body.block(&[], Some(block));
    let drops = fixture_ok(region_drops(&body, root, &[block], BUMP, RegionExit::ElideBump), "bump drop");
    assert_eq!(drops.as_slice(), &[RegionDrop {
        owner: LocalKind::Var(inner.0), provider: LocalKind::Var(shadow.0), bump: true, needs_drop: false,
    }]);
}

#[test]
fn direct_tail_and_tuple_field_cannot_escape_their_allocator() {
    for pair in [false, true] {
        let (mut body, _, binding, _) = region_body();
        let value = g_lit(&mut body, 1);
        let tail = if pair {
            let seven = body.int(7, None);
            body.tuple(&[value, seven])
        } else {
            value
        };
        let block = body.block(&[binding], Some(tail));
        let outer = body.bind("outer");
        let root = body.block(&[let_stmt(outer, block)], None);
        let result = region_drops(&body, root, &[block], HEAP, RegionExit::Unit);
        assert!(matches!(result, Err(BuildError::UnsupportedPat { pat, what: WRONG_ALLOC_DROP }) if pat == outer), "{result:?}");
    }
}

#[test]
fn returning_a_tuple_checks_its_contextual_field() {
    let (mut body, _, binding, _) = region_body();
    let value = g_lit(&mut body, 1);
    let seven = body.int(7, None);
    let pair = body.tuple(&[value, seven]);
    let block = body.block(&[binding], Some(pair));
    let result = region_drops(&body, block, &[block], HEAP, RegionExit::ReturnPair);
    assert!(matches!(result, Err(BuildError::UnsupportedSig { what: WRONG_ALLOC_DROP })), "{result:?}");
}

#[test]
fn nested_product_move_preserves_each_fields_provider() {
    let (mut body, shadow, binding, _) = region_body();
    let outer = body.bind("outer");
    let init = g_lit(&mut body, 1);
    let from_outer = body.local(outer);
    let from_inner = g_lit(&mut body, 2);
    let pair = body.tuple(&[from_outer, from_inner]);
    let seven = body.int(7, None);
    let nested = body.tuple(&[seven, pair]);
    let source = body.bind("source");
    let moved = body.local(source);
    let dest = body.bind("dest");
    let block = body.block(&[binding, let_stmt(source, nested), let_stmt(dest, moved)], None);
    let root = body.block(&[let_stmt(outer, init), Stmt::Expr { expr: block, semi: true }], None);
    let drops = fixture_ok(region_drops(&body, root, &[block], HEAP, RegionExit::Unit), "nested move");
    let providers = drops.iter().filter(|d| d.owner == LocalKind::Var(dest.0)).map(|d| d.provider);
    assert!(providers.eq([LocalKind::Param(1), LocalKind::Var(shadow.0)]), "{drops:?}");
}

#[test]
fn both_return_paths_require_the_entry_allocator() {
    for explicit in [false, true] {
        let (mut body, _, binding, _) = region_body();
        let inner = body.bind("inner");
        let init = g_lit(&mut body, 1);
        let value = body.local(inner);
        let block = if explicit {
            let expr = body.e(Expr::Return { value: Some(value) });
            body.block(&[binding, let_stmt(inner, init), Stmt::Expr { expr, semi: true }], None)
        } else {
            body.block(&[binding, let_stmt(inner, init)], Some(value))
        };
        let root = body.block(&[], Some(block));
        let result = region_drops(&body, root, &[block], HEAP, RegionExit::Return);
        assert!(matches!(result, Err(BuildError::UnsupportedSig { what: WRONG_ALLOC_DROP })), "{result:?}");
    }
}

#[test]
fn constructor_without_using_alloc_can_return_a_moved_owner() {
    let (mut body, _, binding, _) = region_body();
    let init = g_lit(&mut body, 1);
    let block = body.block(&[binding], Some(init));
    let outer = body.bind("outer");
    let value = body.local(outer);
    let root = body.block(&[let_stmt(outer, block)], Some(value));
    let drops = fixture_ok(region_drops(&body, root, &[block], HEAP, RegionExit::Constructor), "move out");
    assert!(drops.is_empty());
}

#[test]
fn replacement_uses_the_outer_region_for_the_old_and_new_owner() {
    for deref in [false, true] {
        for fresh in [false, true] {
            let (mut body, _, binding, _) = region_body();
            let outer = body.bind("outer");
            let init = g_lit(&mut body, 1);
            let mut stmts = Vec::new_in(Global);
            stmts.push(let_stmt(outer, init));
            let place = body.local(outer);
            let (lhs, target) = if deref {
                let r = body.bind("r");
                let reference = body.e(Expr::Ref { mutbl: Mutbl::Mut, operand: place });
                stmts.push(let_stmt(r, reference));
                let operand = body.local(r);
                (body.e(Expr::Unary { op: blaze_typeck::UnOp::Deref, operand }), r)
            } else {
                (place, outer)
            };
            let value = g_lit(&mut body, 2);
            let rhs = if fresh {
                value
            } else {
                let other = body.bind("other_a");
                stmts.push(let_stmt(other, value));
                body.local(other)
            };
            let expr = body.e(Expr::Assign { lhs, rhs });
            let block = body.block(&[binding, Stmt::Expr { expr, semi: true }], None);
            stmts.push(Stmt::Expr { expr: block, semi: true });
            let root = body.block(&stmts, None);
            let result = region_drops(&body, root, &[block], HEAP, RegionExit::Unit);
            if fresh && deref {
                assert!(matches!(result, Err(BuildError::UnsupportedSig { what: WRONG_ALLOC_DROP }))
                    || matches!(result, Err(BuildError::UnsupportedPat { pat, what: WRONG_ALLOC_DROP })
                        if pat == target || pat == outer), "{result:?}");
            } else if fresh {
                assert!(matches!(result,
                    Err(BuildError::UnsupportedPat { pat, what: WRONG_ALLOC_DROP }) if pat == target
                ), "{result:?}");
            } else {
                let drops = fixture_ok(result, "outer replacement");
                let owners = drops.iter().filter(|drop| {
                    drop.owner == LocalKind::Var(target.0) || drop.owner == LocalKind::Var(outer.0)
                }).map(|drop| (drop.owner, drop.provider));
                assert!(owners.eq([
                    (LocalKind::Var(target.0), LocalKind::Param(1)),
                    (LocalKind::Var(outer.0), LocalKind::Param(1)),
                ]), "{drops:?}");
            }
        }
    }
}

#[test]
fn early_return_drops_inner_then_outer_with_their_own_bindings() {
    let (mut body, shadow, binding, _) = region_body();
    let outer = body.bind("outer");
    let outer_init = g_lit(&mut body, 1);
    let inner = body.bind("inner");
    let inner_init = g_lit(&mut body, 2);
    let expr = body.e(Expr::Return { value: None });
    let block = body.block(&[binding, let_stmt(inner, inner_init), Stmt::Expr { expr, semi: true }], None);
    let root = body.block(&[let_stmt(outer, outer_init), Stmt::Expr { expr: block, semi: true }], None);
    let drops = fixture_ok(region_drops(&body, root, &[block], HEAP, RegionExit::Unit), "early return");
    assert_eq!(drops.as_slice(), &[
        RegionDrop { owner: LocalKind::Var(inner.0), provider: LocalKind::Var(shadow.0), bump: false, needs_drop: false },
        RegionDrop { owner: LocalKind::Var(outer.0), provider: LocalKind::Param(1), bump: false, needs_drop: false },
    ]);
    let unwind = fixture_ok(region_drops(&body, root, &[block], HEAP, RegionExit::Unwind), "return with cleanup");
    // The outer owner has a normal exit and a cleanup if the inner drop panics.
    let outer_drops = unwind.iter().filter(|drop| drop.owner == LocalKind::Var(outer.0));
    assert!(outer_drops.map(|drop| drop.provider).eq([LocalKind::Param(1), LocalKind::Param(1)]));
}

#[test]
fn sibling_blocks_at_the_same_depth_have_distinct_regions() {
    let (mut body, _, binding, param) = region_body();
    let init = g_lit(&mut body, 1);
    let first = body.block(&[binding], Some(init));
    let escaped = body.bind("escaped");
    let second_alloc = body.bind("alloc");
    let second_provider = body.local(param);
    let inner = body.bind("inner");
    let moved = body.local(escaped);
    let second = body.block(&[let_stmt(second_alloc, second_provider), let_stmt(inner, moved)], None);
    let root = body.block(&[let_stmt(escaped, first), Stmt::Expr { expr: second, semi: true }], None);
    let result = region_drops(&body, root, &[first, second], HEAP, RegionExit::Unit);
    assert!(matches!(result, Err(BuildError::UnsupportedPat { pat, what: WRONG_ALLOC_DROP }) if pat == inner), "{result:?}");
}

#[track_caller]
fn assert_wrong_alloc(body: &BodyBuf, root: ExprId, blocks: &[ExprId]) {
    let result = region_drops(body, root, blocks, HEAP, RegionExit::Unit);
    assert!(matches!(result,
        Err(BuildError::UnsupportedPat { what: WRONG_ALLOC_DROP, .. }
            | BuildError::Unsupported { what: WRONG_ALLOC_DROP, .. }
            | BuildError::UnsupportedSig { what: WRONG_ALLOC_DROP })
    ), "{result:?}");
}

#[test]
fn a_borrow_inside_the_shadow_keeps_the_original_owner() {
    for reborrow in [false, true] {
        let (mut body, _, binding, _) = region_body();
        let x = body.bind("x");
        let init = g_lit(&mut body, 1);
        let source = body.local(x);
        let r = body.bind("r");
        let reference = body.e(Expr::Ref { mutbl: Mutbl::Mut, operand: source });
        let mut stmts = Vec::new_in(Global);
        stmts.extend_from_slice(&[binding, let_stmt(r, reference)]);
        let operand = body.local(r);
        let mut lhs = body.e(Expr::Unary { op: blaze_typeck::UnOp::Deref, operand });
        if reborrow {
            let s = body.bind("s");
            let second = body.e(Expr::Ref { mutbl: Mutbl::Mut, operand: lhs });
            stmts.push(let_stmt(s, second));
            let operand = body.local(s);
            lhs = body.e(Expr::Unary { op: blaze_typeck::UnOp::Deref, operand });
        }
        let rhs = g_lit(&mut body, 2);
        let expr = body.e(Expr::Assign { lhs, rhs });
        stmts.push(Stmt::Expr { expr, semi: true });
        let block = body.block(&stmts, None);
        let root = body.block(&[let_stmt(x, init), Stmt::Expr { expr: block, semi: true }], None);
        assert_wrong_alloc(&body, root, &[block]);
    }
}

#[test]
fn replacing_a_box_pointee_cannot_change_its_region() {
    let (mut body, _, binding, alloc) = region_body();
    let b = body.bind("b");
    let value = g_lit(&mut body, 1);
    let init = body.call("boxed", &[value]);
    let operand = body.local(b);
    let lhs = body.e(Expr::Unary { op: blaze_typeck::UnOp::Deref, operand });
    let rhs = g_lit(&mut body, 2);
    let expr = body.e(Expr::Assign { lhs, rhs });
    let block = body.block(&[binding, Stmt::Expr { expr, semi: true }], None);
    let root = body.block(&[let_stmt(b, init), Stmt::Expr { expr: block, semi: true }], None);
    let exit = RegionExit::UsingCall { call: init, binding: alloc };
    let drops = fixture_ok(region_drops(&body, root, &[], HEAP, exit), "replace box in entry region");
    assert!(drops.iter().any(|d| d.owner == LocalKind::Var(b.0) && d.provider == LocalKind::Param(1)));
    let result = region_drops(&body, root, &[block], HEAP, exit);
    assert!(matches!(result,
        Err(BuildError::UnsupportedPat { what: WRONG_ALLOC_DROP, .. }
            | BuildError::Unsupported { what: WRONG_ALLOC_DROP, .. }
            | BuildError::UnsupportedSig { what: WRONG_ALLOC_DROP })
    ), "{result:?}");
}

#[test]
fn a_contextual_parameter_without_an_entry_allocator_cannot_adopt_a_local_provider() {
    let mut body = BodyBuf::new();
    let arena = body.bind("arena");
    let x = body.bind("x");
    with alloc = blaze_own::testing::heap().alloc() {
        body.params.0.extend_from_slice(&[arena, x]);
    }
    let binding = body.bind("alloc");
    let provider = body.local(arena);
    let arg = body.local(x);
    let call = body.call("consume_alloc", &[arg]);
    let block = body.block(&[let_stmt(binding, provider)], Some(call));
    let exit = RegionExit::UsingFromParam { call, binding };
    let result = region_drops(&body, block, &[block], HEAP, exit);
    assert!(matches!(result, Err(BuildError::UnsupportedSig { what: WRONG_ALLOC_DROP })), "{result:?}");
}

#[test]
fn a_live_allocator_binding_cannot_be_reassigned_or_mutably_borrowed() {
    for borrow in [false, true] {
        let (mut body, arena, alloc) = region_params();
        let lhs = body.local(alloc);
        let expr = if borrow {
            body.e(Expr::Ref { mutbl: Mutbl::Mut, operand: lhs })
        } else {
            let rhs = body.local(arena);
            body.e(Expr::Assign { lhs, rhs })
        };
        let root = body.block(&[Stmt::Expr { expr, semi: true }], None);
        let result = region_drops(&body, root, &[], HEAP, RegionExit::Unit);
        assert!(matches!(result, Err(BuildError::UnsupportedSig { what: WRONG_ALLOC_DROP })), "{result:?}");
    }
}

#[test]
fn a_using_callee_cannot_consume_an_outer_owner_under_a_shadow() {
    let (mut body, shadow, binding, _) = region_body();
    let x = body.bind("x");
    let init = g_lit(&mut body, 1);
    let arg = body.local(x);
    let call = body.call("consume_alloc", &[arg]);
    let block = body.block(&[binding, Stmt::Expr { expr: call, semi: true }], None);
    let root = body.block(&[let_stmt(x, init), Stmt::Expr { expr: block, semi: true }], None);
    let exit = RegionExit::UsingCall { call, binding: shadow };
    let result = region_drops(&body, root, &[block], HEAP, exit);
    assert!(matches!(result, Err(BuildError::UnsupportedSig { what: WRONG_ALLOC_DROP })), "{result:?}");
}

#[test]
fn identity_cannot_launder_a_moved_owner() {
    let (mut body, _, binding, _) = region_body();
    let x = body.bind("x");
    let init = g_lit(&mut body, 1);
    let block = body.block(&[binding], Some(init));
    let arg = body.local(x);
    let y = body.bind("y");
    let call = body.call("identity", &[arg]);
    let root = body.block(&[let_stmt(x, block), let_stmt(y, call)], None);
    let result = region_drops(&body, root, &[block], HEAP, RegionExit::Unit);
    assert!(matches!(result,
        Err(BuildError::UnsupportedPat { pat, what: WRONG_ALLOC_DROP }) if pat == y
    ), "{result:?}");
}

#[test]
fn explicit_provider_constructor_requires_its_own_teardown() {
    for returning in [false, true] {
        let (mut body, arena, _) = region_params();
        let provider = body.local(arena);
        let call = body.call("from_elem_in", &[provider]);
        let y = body.bind("y");
        let tail = returning.then(|| body.local(y));
        let root = body.block(&[let_stmt(y, call)], tail);
        if returning {
            let result = region_drops(&body, root, &[], HEAP, RegionExit::Constructor);
            assert!(fixture_ok(result, "return explicitly allocated value").is_empty());
        } else {
            assert_wrong_alloc(&body, root, &[]);
        }
    }
}

#[test]
fn a_backedge_rechecks_the_drop_on_an_earlier_return() {
    let (mut body, _, binding, _) = region_body();
    let x = body.bind("x");
    let init = g_lit(&mut body, 1);
    let cond = body.call("cond", &[]);
    let ret = body.e(Expr::Return { value: None });
    let then = body.block(&[Stmt::Expr { expr: ret, semi: true }], None);
    let branch = body.e(Expr::If { cond, then, else_: None });
    let lhs = body.local(x);
    let rhs = g_lit(&mut body, 2);
    let expr = body.e(Expr::Assign { lhs, rhs });
    let block = body.block(&[binding, Stmt::Expr { expr, semi: true }], None);
    let loop_body = body.block(&[
        Stmt::Expr { expr: branch, semi: true },
        Stmt::Expr { expr: block, semi: true },
    ], None);
    let repeat = body.e(Expr::Loop { body: loop_body });
    let root = body.block(&[let_stmt(x, init)], Some(repeat));
    assert_wrong_alloc(&body, root, &[block]);
}

#[test]
fn replacing_a_field_respects_the_whole_values_destructor() {
    let (mut body, _, binding, _) = region_body();
    let w = body.bind("w");
    let path = body.path("W");
    let value = g_lit(&mut body, 1);
    let start = fixture_ok(super::len32(body.field_inits.0.len()), "field index");
    with alloc = blaze_own::testing::heap().alloc() {
        body.field_inits.0.push(FieldInit { name: Name::of("f"), expr: value });
    }
    let init = body.e(Expr::Struct { path, fields: List { start, len: 1 }, base: blaze_typeck::StructBase::None });
    let base = body.local(w);
    let lhs = body.field(base, "f");
    let rhs = g_lit(&mut body, 2);
    let expr = body.e(Expr::Assign { lhs, rhs });
    let block = body.block(&[binding, Stmt::Expr { expr, semi: true }], None);
    let root = body.block(&[let_stmt(w, init), Stmt::Expr { expr: block, semi: true }], None);
    assert_wrong_alloc(&body, root, &[block]);
}

#[test]
fn a_closure_capturing_arena_b_cannot_consume_an_arena_a_owner() {
    for foreign in [false, true] {
        let (mut body, arena_b, binding, alloc_a) = region_body();
        let x_a = body.bind("x_a");
        let init = g_lit(&mut body, 1);
        let param = body.bind("owner");
        let params = body.pats_list(&[param]);
        let owner = body.local(param);
        let provider = body.local(if foreign { arena_b } else { alloc_a });
        let teardown = body.call("drop_with", &[owner, provider]);
        let closure = body.e(Expr::Closure {
            params, param_tys: List::EMPTY, ret: None,
            body: teardown, is_async: false, is_move: true,
        });
        let block = body.block(&[binding], Some(closure));
        let f = body.bind("teardown");
        let callee = body.local(f);
        let arg = body.local(x_a);
        let args = body.exprs_list(&[arg]);
        let call = body.e(Expr::Call { callee, args });
        let root = body.block(&[let_stmt(x_a, init), let_stmt(f, block)], Some(call));
        let result = region_drops(&body, root, &[block], HEAP, RegionExit::Unit);
        if foreign {
            assert!(matches!(result, Err(BuildError::UnsupportedSig { what: WRONG_ALLOC_DROP })), "{result:?}");
        } else {
            fixture_ok(result, "closure captured the owner's allocator");
        }
    }
}

#[test]
fn fn_mut_invocation_requires_a_single_matching_captured_allocator() {
    for (foreign, mixed) in [(false, false), (true, false), (false, true)] {
        let (mut body, arena_b, binding, alloc_a) = region_body();
        let x_a = body.bind("x_a");
        let init = g_lit(&mut body, 1);
        let spare = if mixed {
            let pat = body.bind("spare");
            Some((pat, let_stmt(pat, body.local(arena_b))))
        } else {
            None
        };
        let state = body.bind("state");
        let initial = body.int(0, None);
        // Mutate a captured scalar to force call_mut without moving the provider.
        let lhs = body.local(state);
        let rhs = body.int(1, None);
        let assign = body.e(Expr::Assign { lhs, rhs });
        let param = body.bind("owner");
        let params = body.pats_list(&[param]);
        let owner = body.local(param);
        let operand = body.local(if foreign { arena_b } else { alloc_a });
        let provider = body.e(Expr::Ref { mutbl: Mutbl::Not, operand });
        let rebuild = body.call("rebuild_ref", &[owner, provider]);
        let update = Stmt::Expr { expr: assign, semi: true };
        let inner = if let Some((pat, _)) = spare {
            let operand = body.local(pat);
            let read = body.e(Expr::Ref { mutbl: Mutbl::Not, operand });
            body.block(&[update, Stmt::Expr { expr: read, semi: true }], Some(rebuild))
        } else {
            body.block(&[update], Some(rebuild))
        };
        let closure = body.e(Expr::Closure {
            params, param_tys: List::EMPTY, ret: None,
            body: inner, is_async: false, is_move: true,
        });
        let block = if let Some((_, stmt)) = spare {
            body.block(&[binding, stmt], Some(closure))
        } else {
            body.block(&[binding], Some(closure))
        };
        let f = body.bind("rebuild_owner");
        let callee = body.local(f);
        let arg = body.local(x_a);
        let args = body.exprs_list(&[arg]);
        let call = body.e(Expr::Call { callee, args });
        let y = body.bind("y");
        let root = body.block(&[
            let_stmt(x_a, init), let_stmt(state, initial), let_stmt(f, block), let_stmt(y, call),
        ], None);
        let result = region_drops(&body, root, &[block], HEAP, RegionExit::Unit);
        if foreign || mixed {
            assert!(matches!(result, Err(BuildError::UnsupportedSig { what: WRONG_ALLOC_DROP })), "{result:?}");
        } else {
            let drops = fixture_ok(result, "FnMut invocation with the owner's allocator");
            assert!(drops.iter().any(|d| d.owner == LocalKind::Var(y.0)));
        }
    }
}

#[test]
fn move_closure_cannot_pair_an_outer_owner_with_a_shadow_provider() {
    let (mut body, shadow, binding, _) = region_body();
    let x = body.bind("x");
    let init = g_lit(&mut body, 1);
    let owner = body.local(x);
    let provider = body.local(shadow);
    let pair = body.tuple(&[owner, provider]);
    let closure = body.e(Expr::Closure {
        params: List::EMPTY, param_tys: List::EMPTY, ret: None,
        body: pair, is_async: false, is_move: true,
    });
    let f = body.bind("f");
    let block = body.block(&[binding, let_stmt(f, closure)], None);
    let root = body.block(&[let_stmt(x, init), Stmt::Expr { expr: block, semi: true }], None);
    let result = region_drops(&body, root, &[block], HEAP, RegionExit::Unit);
    assert!(matches!(result,
        Err(BuildError::Unsupported { expr, what: WRONG_ALLOC_DROP }) if expr == closure
    ), "{result:?}");
}

#[test]
fn consuming_a_whole_local_before_reinitialization_starts_a_new_epoch() {
    let (mut body, _, binding, _) = region_body();
    let x = body.bind("x");
    let init = g_lit(&mut body, 1);
    let block = body.block(&[binding], Some(init));
    let arg = body.local(x);
    let consume = body.call("consume", &[arg]);
    let lhs = body.local(x);
    let rhs = g_lit(&mut body, 2);
    let replace = body.e(Expr::Assign { lhs, rhs });
    let root = body.block(&[
        let_stmt(x, block),
        Stmt::Expr { expr: consume, semi: true },
        Stmt::Expr { expr: replace, semi: true },
    ], None);
    let drops = fixture_ok(region_drops(&body, root, &[block], HEAP, RegionExit::Reinitialize), "reinitialize x");
    let mut owners = drops.iter().filter(|drop| drop.owner == LocalKind::Var(x.0)).peekable();
    assert!(owners.peek().is_some() && owners.all(|drop| drop.provider == LocalKind::Param(1)), "{drops:?}");
}

#[test]
fn a_prior_drop_pins_the_local_even_after_a_whole_move() {
    let (mut body, _, binding, _) = region_body();
    let a1 = body.bind("a1");
    let a2 = body.bind("a2");
    let first = g_lit(&mut body, 1);
    let second = g_lit(&mut body, 2);
    let x = body.bind("x");
    let init = body.local(a1);
    let lhs = body.local(x);
    let rhs = body.local(a2);
    let replace = body.e(Expr::Assign { lhs, rhs });
    let arg = body.local(x);
    let consume = body.call("consume", &[arg]);
    let lhs = body.local(x);
    let rhs = g_lit(&mut body, 3);
    let reinitialize = body.e(Expr::Assign { lhs, rhs });
    let block = body.block(&[
        binding,
        let_stmt(x, init),
        Stmt::Expr { expr: replace, semi: true },
        Stmt::Expr { expr: consume, semi: true },
        Stmt::Expr { expr: reinitialize, semi: true },
    ], None);
    let root = body.block(&[let_stmt(a1, first), let_stmt(a2, second)], Some(block));
    assert_wrong_alloc(&body, root, &[block]);
}

#[test]
fn a_using_callee_cannot_replace_an_outer_owner_through_a_reference() {
    let (mut body, shadow, binding, _) = region_body();
    let x = body.bind("x");
    let init = g_lit(&mut body, 1);
    let operand = body.local(x);
    let arg = body.e(Expr::Ref { mutbl: Mutbl::Mut, operand });
    let call = body.call("replace", &[arg]);
    let block = body.block(&[binding, Stmt::Expr { expr: call, semi: true }], None);
    let root = body.block(&[let_stmt(x, init)], Some(block));
    let exit = RegionExit::UsingCall { call, binding: shadow };
    let result = region_drops(&body, root, &[block], HEAP, exit);
    assert!(matches!(result, Err(BuildError::UnsupportedSig { what: WRONG_ALLOC_DROP })), "{result:?}");
}

#[test]
fn a_moved_owner_cannot_mask_an_explicit_result_provider() {
    for using in [false, true] {
        for same in [false, true] {
            let (mut body, arena, alloc) = region_params();
            let x = body.bind("x");
            let init = g_lit(&mut body, 1);
            let owner = body.local(x);
            let provider = body.local(if same { alloc } else { arena });
            let call = body.call(if using { "rebuild_alloc" } else { "rebuild" }, &[owner, provider]);
            let y = body.bind("y");
            let root = body.block(&[let_stmt(x, init), let_stmt(y, call)], None);
            let exit = if using { RegionExit::UsingCall { call, binding: alloc } } else { RegionExit::Unit };
            let result = region_drops(&body, root, &[], HEAP, exit);
            if using && same {
                let drops = fixture_ok(result, "active allocator copied into an argument temp");
                assert!(drops.iter().any(|d| d.owner == LocalKind::Var(y.0) && d.provider == LocalKind::Param(1)));
            } else {
                assert!(matches!(result,
                    Err(BuildError::UnsupportedPat { pat, what: WRONG_ALLOC_DROP }) if pat == y
                ), "{result:?}");
            }
        }
    }
}

#[test]
fn an_opaque_rebuild_can_be_torn_down_with_its_own_provider() {
    let (mut body, arena, alloc) = region_params();
    let x = body.bind("x");
    let init = g_lit(&mut body, 1);
    let owner = body.local(x);
    let input_provider = body.local(alloc);
    let call = body.call("rebuild", &[owner, input_provider]);
    let y = body.bind("y");
    let result = body.local(y);
    let output_provider = body.local(arena);
    let teardown = body.call("drop_with", &[result, output_provider]);
    let root = body.block(&[let_stmt(x, init), let_stmt(y, call)], Some(teardown));
    let drops = region_drops(&body, root, &[], HEAP, RegionExit::Unit);
    fixture_ok(drops, "explicit teardown of an opaque result");
}

#[test]
fn only_the_resolved_alloc_binding_can_authorize_a_call_result() {
    let (mut body, other, alloc) = region_params();
    let x = body.bind("x");
    let init = g_lit(&mut body, 1);
    let owner = body.local(x);
    let call = body.call("identity_alloc", &[owner]);
    let y = body.bind("y");
    let root = body.block(&[let_stmt(x, init), let_stmt(y, call)], None);
    // Both parameters are Alloc. The incoming owner alone proves nothing
    // about what the opaque callee returns, even when it receives using other.
    for exit in [RegionExit::Unit, RegionExit::UsingCall { call, binding: other }] {
        let result = region_drops(&body, root, &[], HEAP, exit);
        assert!(matches!(result, Err(BuildError::UnsupportedSig { what: WRONG_ALLOC_DROP })), "{result:?}");
    }
    let exit = RegionExit::UsingCall { call, binding: alloc };
    let drops = fixture_ok(region_drops(&body, root, &[], HEAP, exit), "using alloc");
    assert!(drops.iter().any(|d| d.owner == LocalKind::Var(y.0) && d.provider == LocalKind::Param(1)));
}

#[test]
fn providing_alloc_from_bump_keeps_the_result_in_the_bump_region() {
    for callee in ["identity_alloc", "hidden_factory"] {
        let (mut body, shadow, binding, entry) = region_body();
        let call = if callee == "identity_alloc" {
            let owner = g_lit(&mut body, 1);
            body.call(callee, &[owner])
        } else {
            body.call(callee, &[])
        };
        let y = body.bind("y");
        let block = body.block(&[binding, let_stmt(y, call)], None);
        let root = body.block(&[], Some(block));
        // The entry parameter supplies only the target type of Provide<Alloc>.
        let exit = RegionExit::UsingConvert { call, binding: shadow, target: entry };
        let drops = fixture_ok(region_drops(&body, root, &[block], BUMP, exit), "provided Alloc");
        assert!(drops.iter().any(|d| d.owner == LocalKind::Var(y.0)
            && d.provider == LocalKind::Var(shadow.0) && d.bump));
    }
}

#[test]
fn missing_callee_capabilities_accept_alloc_but_not_clock() {
    let mut body = BodyBuf::new();
    let clock = body.bind("clock");
    let alloc = body.bind("alloc");
    with alloc = blaze_own::testing::heap().alloc() {
        body.params.0.extend_from_slice(&[clock, alloc]);
    }
    let call = body.call("hidden_factory", &[]);
    let y = body.bind("y");
    let root = body.block(&[let_stmt(y, call)], None);
    let exit = RegionExit::UsingCall { call, binding: alloc };
    let drops = fixture_ok(region_drops(&body, root, &[], OTHER, exit), "implicit Alloc");
    assert!(drops.iter().any(|d| d.owner == LocalKind::Var(y.0) && d.provider == LocalKind::Param(1)));
    let exit = RegionExit::UsingCall { call, binding: clock };
    let result = region_drops(&body, root, &[], OTHER, exit);
    assert!(matches!(result,
        Err(BuildError::UnsupportedPat { pat, what: WRONG_ALLOC_DROP }) if pat == y
    ), "{result:?}");
}

#[test]
fn the_allocator_must_be_passed_at_the_callees_requested_ordinal() {
    let (mut body, other, alloc) = region_params();
    let owner = g_lit(&mut body, 1);
    let call = body.call("identity_pair", &[owner]);
    let y = body.bind("y");
    let root = body.block(&[let_stmt(y, call)], None);
    let exit = RegionExit::UsingPair { call, first: alloc, second: other };
    let result = region_drops(&body, root, &[], HEAP, exit);
    assert!(matches!(result, Err(BuildError::UnsupportedSig { what: WRONG_ALLOC_DROP })), "{result:?}");
    let exit = RegionExit::UsingPair { call, first: other, second: alloc };
    fixture_ok(region_drops(&body, root, &[], OTHER, exit), "clock followed by the allocator");

    let (mut body, other, alloc) = region_params();
    let owner = g_lit(&mut body, 1);
    let call = body.call("identity_other", &[owner]);
    let y = body.bind("y");
    let root = body.block(&[let_stmt(y, call)], None);
    let exit = RegionExit::UsingPair { call, first: other, second: alloc };
    let result = region_drops(&body, root, &[], HEAP, exit);
    assert!(matches!(result,
        Err(BuildError::UnsupportedPat { pat, what: WRONG_ALLOC_DROP }) if pat == y
    ), "{result:?}");
}

#[test]
fn a_unit_replacement_requires_the_owners_explicit_provider() {
    for foreign in [false, true] {
        let (mut body, arena_b, alloc) = region_params();
        let x = body.bind("x_a");
        let init = g_lit(&mut body, 1);
        let operand = body.local(x);
        let arg = body.e(Expr::Ref { mutbl: Mutbl::Mut, operand });
        let provider = body.local(if foreign { arena_b } else { alloc });
        let call = body.call("replace_in", &[arg, provider]);
        let root = body.block(&[let_stmt(x, init)], Some(call));
        let result = region_drops(&body, root, &[], HEAP, RegionExit::Unit);
        if foreign {
            assert!(matches!(result, Err(BuildError::UnsupportedSig { what: WRONG_ALLOC_DROP })), "{result:?}");
        } else {
            fixture_ok(result, "replace with the owner's allocator");
        }
    }
}

#[test]
fn an_indirect_provider_write_follows_the_rebound_slot_on_the_backedge() {
    check_rebound_provider_write(false, true);
}

#[test]
fn an_opaque_provider_write_follows_the_rebound_slot_on_the_backedge() {
    check_rebound_provider_write(true, false);
    check_rebound_provider_write(true, true);
}

fn check_rebound_provider_write(opaque: bool, repeats: bool) {
    let (mut body, arena_b, alloc) = region_params();
    let x = body.bind("x_a");
    let init = g_lit(&mut body, 1);
    let q = body.bind("q");
    let operand = body.local(alloc);
    let q_init = body.e(Expr::Ref { mutbl: Mutbl::Not, operand });
    let p = body.bind("p");
    let operand = body.local(alloc);
    let p_init = body.e(Expr::Ref { mutbl: Mutbl::Not, operand });
    let slot = body.bind("slot");
    let operand = body.local(q);
    let slot_init = body.e(Expr::Ref { mutbl: Mutbl::Mut, operand });

    // The write can change q first, then p before replace_in_ref on the next iteration.
    let operand = body.local(slot);
    let write = if opaque {
        body.call("rebind_provider", &[operand])
    } else {
        let lhs = body.e(Expr::Unary { op: blaze_typeck::UnOp::Deref, operand });
        let operand = body.local(arena_b);
        let rhs = body.e(Expr::Ref { mutbl: Mutbl::Not, operand });
        body.e(Expr::Assign { lhs, rhs })
    };
    let operand = body.local(x);
    let owner = body.e(Expr::Ref { mutbl: Mutbl::Mut, operand });
    let provider = body.local(p);
    let call = body.call("replace_in_ref", &[owner, provider]);
    let repeat = body.e(Expr::Missing);
    let finish = if repeats {
        let lhs = body.local(slot);
        let operand = body.local(p);
        let rhs = body.e(Expr::Ref { mutbl: Mutbl::Mut, operand });
        body.e(Expr::Assign { lhs, rhs })
    } else {
        body.e(Expr::Break { target: repeat, value: None })
    };
    let loop_body = body.block(&[
        Stmt::Expr { expr: write, semi: true },
        Stmt::Expr { expr: call, semi: true },
        Stmt::Expr { expr: finish, semi: true },
    ], None);
    body.set(repeat, Expr::Loop { body: loop_body });
    let root = body.block(&[
        let_stmt(x, init),
        let_stmt(q, q_init),
        let_stmt(p, p_init),
        let_stmt(slot, slot_init),
    ], Some(repeat));
    let result = region_drops(&body, root, &[], HEAP, RegionExit::Unit);
    if repeats {
        assert!(matches!(result, Err(BuildError::UnsupportedSig { what: WRONG_ALLOC_DROP })), "{result:?}");
    } else {
        fixture_ok(result, "rebinding q leaves p untouched");
    }
}

#[test]
fn a_second_shared_allocator_capture_is_rechecked_on_the_backedge() {
    let (mut body, arena_b, alloc) = region_params();
    let p = body.bind("p");
    let operand = body.local(alloc);
    let initial = body.e(Expr::Ref { mutbl: Mutbl::Not, operand });
    let operand = body.local(alloc);
    let primary = body.e(Expr::Ref { mutbl: Mutbl::Not, operand });
    let secondary = body.local(p);
    let pair = body.tuple(&[primary, secondary]);
    let closure = body.e(Expr::Closure {
        params: List::EMPTY, param_tys: List::EMPTY, ret: None,
        body: pair, is_async: false, is_move: false,
    });
    let f = body.bind("f");
    let lhs = body.local(p);
    let operand = body.local(arena_b);
    let rhs = body.e(Expr::Ref { mutbl: Mutbl::Not, operand });
    let rebind = body.e(Expr::Assign { lhs, rhs });
    let loop_body = body.block(&[
        let_stmt(f, closure),
        Stmt::Expr { expr: rebind, semi: true },
    ], None);
    let repeat = body.e(Expr::Loop { body: loop_body });
    let root = body.block(&[let_stmt(p, initial)], Some(repeat));
    let result = region_drops(&body, root, &[], HEAP, RegionExit::Unit);
    assert!(matches!(result, Err(BuildError::UnsupportedSig { what: WRONG_ALLOC_DROP })), "{result:?}");
}

#[test]
fn shared_provider_rebindings_are_checked_only_on_reachable_backedges() {
    for rebuild in [false, true] {
        for (inside, repeat) in [(true, false), (false, false), (false, true)] {
            let (mut body, arena, alloc) = region_params();
            let p = body.bind("p");
            let operand = body.local(alloc);
            let initial = body.e(Expr::Ref { mutbl: Mutbl::Not, operand });
            let x = body.bind("x_a");
            let value = g_lit(&mut body, 1);
            let operand = body.local(x);
            let provider = body.local(p);
            let check = if rebuild {
                let call = body.call("rebuild_ref", &[operand, provider]);
                // The input provider is checked independently of the opaque result.
                let expr = body.call("consume", &[call]);
                Stmt::Expr { expr, semi: true }
            } else {
                let owner = body.e(Expr::Ref { mutbl: Mutbl::Mut, operand });
                let expr = body.call("replace_in_ref", &[owner, provider]);
                Stmt::Expr { expr, semi: true }
            };
            let lhs = body.local(p);
            let operand = body.local(arena);
            let rhs = body.e(Expr::Ref { mutbl: Mutbl::Not, operand });
            let expr = body.e(Expr::Assign { lhs, rhs });
            let rebind = Stmt::Expr { expr, semi: true };
            let jump = body.e(Expr::Return { value: None });
            let then = body.block(&[Stmt::Expr { expr: jump, semi: true }], None);
            let cond = body.call("cond", &[]);
            let expr = body.e(Expr::If { cond, then, else_: None });
            let stop = Stmt::Expr { expr, semi: true };
            let init = let_stmt(x, value);
            let inner_body = if inside {
                body.block(&[init, check, stop, rebind], None)
            } else {
                body.block(&[init, check, stop], None)
            };
            let inner = body.e(Expr::Loop { body: inner_body });
            body.set(jump, Expr::Break { target: inner, value: None });
            let run = Stmt::Expr { expr: inner, semi: true };
            let tail = if repeat { None } else { Some(body.e(Expr::Return { value: None })) };
            let outer_body = if inside {
                body.block(&[run], tail)
            } else {
                body.block(&[run, rebind], tail)
            };
            let outer = body.e(Expr::Loop { body: outer_body });
            if let Some(finish) = tail {
                body.set(finish, Expr::Break { target: outer, value: None });
            }
            let root = body.block(&[let_stmt(p, initial)], Some(outer));
            let result = region_drops(&body, root, &[], HEAP, RegionExit::Unit);
            if inside || repeat {
                assert!(matches!(result, Err(BuildError::UnsupportedSig { what: WRONG_ALLOC_DROP })), "{result:?}");
            } else {
                fixture_ok(result, "provider changes after the last iteration");
            }
        }
    }
}

#[test]
fn opaque_owner_exchange_requires_a_common_region() {
    for (swap, shadow) in [(true, false), (true, true), (false, true)] {
        let (mut body, arena, _) = region_params();
        let x = body.bind("x");
        let y = body.bind("y");
        let first = g_lit(&mut body, 1);
        let second = g_lit(&mut body, 2);
        let operand = body.local(x);
        let left = body.e(Expr::Ref { mutbl: Mutbl::Mut, operand });
        let operand = body.local(y);
        let call = if swap {
            let right = body.e(Expr::Ref { mutbl: Mutbl::Mut, operand });
            body.call("swap_owners", &[left, right])
        } else {
            body.call("replace_owner", &[left, operand])
        };
        if shadow {
            let binding = let_stmt(body.bind("alloc"), body.local(arena));
            let block = body.block(&[binding, let_stmt(y, second)], Some(call));
            let root = body.block(&[let_stmt(x, first)], Some(block));
            assert_wrong_alloc(&body, root, &[block]);
        } else {
            let root = body.block(&[let_stmt(x, first), let_stmt(y, second)], Some(call));
            let drops = fixture_ok(region_drops(&body, root, &[], HEAP, RegionExit::Unit), "same-region swap");
            for owner in [x, y] {
                assert!(drops.iter().any(|d| d.owner == LocalKind::Var(owner.0) && d.provider == LocalKind::Param(1)));
            }
        }
    }
}

#[test]
fn an_opaque_swap_invalidates_the_references_in_both_slots() {
    for (swap, shadow, write) in [
        (false, false, Some("r")), (false, false, Some("s")),
        (true, false, None), (true, false, Some("r")), (true, false, Some("s")),
        (true, true, None),
    ] {
        let (mut body, arena, _) = region_params();
        let x = body.bind("x_a");
        let y = body.bind(if shadow { "y_b" } else { "y_a" });
        let first = g_lit(&mut body, 1);
        let second = g_lit(&mut body, 2);
        let r = body.bind("r");
        let s = body.bind("s");
        let operand = body.local(x);
        let borrow_x = body.e(Expr::Ref { mutbl: Mutbl::Mut, operand });
        let operand = body.local(y);
        let borrow_y = body.e(Expr::Ref { mutbl: Mutbl::Mut, operand });
        let mut stmts = Vec::new_in(Global);
        if shadow {
            stmts.push(let_stmt(body.bind("alloc"), body.local(arena)));
        }
        stmts.extend_from_slice(&[let_stmt(y, second), let_stmt(r, borrow_x), let_stmt(s, borrow_y)]);
        if swap {
            let operand = body.local(r);
            let left = body.e(Expr::Ref { mutbl: Mutbl::Mut, operand });
            let operand = body.local(s);
            let right = body.e(Expr::Ref { mutbl: Mutbl::Mut, operand });
            let expr = body.call("swap_refs", &[left, right]);
            stmts.push(Stmt::Expr { expr, semi: true });
        }
        if let Some(slot) = write {
            let operand = body.local(if slot == "r" { r } else { s });
            let lhs = body.e(Expr::Unary { op: blaze_typeck::UnOp::Deref, operand });
            let rhs = g_lit(&mut body, 3);
            let expr = body.e(Expr::Assign { lhs, rhs });
            stmts.push(Stmt::Expr { expr, semi: true });
        }
        let block = body.block(&stmts, None);
        let root = body.block(&[let_stmt(x, first)], Some(block));
        if shadow {
            assert_wrong_alloc(&body, root, &[block]);
        } else if swap && write.is_some() {
            assert_wrong_alloc(&body, root, &[]);
        } else {
            fixture_ok(region_drops(&body, root, &[], HEAP, RegionExit::Unit), "swap or write alone");
        }
    }
}

#[test]
fn rebinding_through_a_mutable_reference_invalidates_the_original_target() {
    let (mut body, _, binding, _) = region_body();
    let x = body.bind("x_a");
    let y = body.bind("y_b");
    let first = g_lit(&mut body, 1);
    let second = g_lit(&mut body, 2);
    let block = body.block(&[binding], Some(second));
    let r = body.bind("r");
    let operand = body.local(x);
    let borrow_x = body.e(Expr::Ref { mutbl: Mutbl::Mut, operand });
    let rr = body.bind("rr");
    let operand = body.local(r);
    let borrow_r = body.e(Expr::Ref { mutbl: Mutbl::Mut, operand });
    let operand = body.local(rr);
    let lhs = body.e(Expr::Unary { op: blaze_typeck::UnOp::Deref, operand });
    let operand = body.local(y);
    let rhs = body.e(Expr::Ref { mutbl: Mutbl::Mut, operand });
    let rebind = body.e(Expr::Assign { lhs, rhs });
    let operand = body.local(r);
    let lhs = body.e(Expr::Unary { op: blaze_typeck::UnOp::Deref, operand });
    let rhs = g_lit(&mut body, 3);
    let replace = body.e(Expr::Assign { lhs, rhs });
    // Move y out so its own implicit teardown cannot cause the refusal.
    let arg = body.local(y);
    let consume = body.call("consume", &[arg]);
    let root = body.block(&[
        let_stmt(x, first),
        let_stmt(y, block),
        let_stmt(r, borrow_x),
        let_stmt(rr, borrow_r),
        Stmt::Expr { expr: rebind, semi: true },
        Stmt::Expr { expr: replace, semi: true },
        Stmt::Expr { expr: consume, semi: true },
    ], None);
    assert_wrong_alloc(&body, root, &[block]);
}

#[test]
fn become_cannot_forward_an_outer_owner_with_a_shadow_allocator() {
    let (mut body, shadow, binding, _) = region_body();
    let x = body.bind("x");
    let init = g_lit(&mut body, 1);
    let arg = body.local(x);
    let call = body.call("consume_alloc", &[arg]);
    let tail = body.e(Expr::Become { value: call });
    let block = body.block(&[binding], Some(tail));
    let root = body.block(&[let_stmt(x, init)], Some(block));
    let exit = RegionExit::UsingTail { call, binding: shadow };
    let result = region_drops(&body, root, &[block], HEAP, exit);
    assert!(matches!(result, Err(BuildError::UnsupportedSig { what: WRONG_ALLOC_DROP })), "{result:?}");
}

#[test]
fn a_backedge_rechecks_the_drop_of_an_earlier_move_destination() {
    let (mut body, _, binding, _) = region_body();
    let x = body.bind("x");
    let init = g_lit(&mut body, 1);
    let y = body.bind("y");
    let moved = body.local(x);
    let drop_y = body.block(&[let_stmt(y, moved)], None);
    let lhs = body.local(x);
    let rhs = g_lit(&mut body, 2);
    let assign = body.e(Expr::Assign { lhs, rhs });
    let block = body.block(&[binding, Stmt::Expr { expr: assign, semi: true }], None);
    let loop_body = body.block(&[
        Stmt::Expr { expr: drop_y, semi: true },
        Stmt::Expr { expr: block, semi: true },
    ], None);
    let repeat = body.e(Expr::Loop { body: loop_body });
    let root = body.block(&[let_stmt(x, init)], Some(repeat));
    let result = region_drops(&body, root, &[block], HEAP, RegionExit::Unit);
    assert!(matches!(result,
        Err(BuildError::UnsupportedPat { pat, what: WRONG_ALLOC_DROP }) if pat == y
    ), "{result:?}");
}

#[test]
fn a_borrowed_capture_cannot_pair_an_outer_owner_with_a_shadow_allocator() {
    for mutbl in [Mutbl::Not, Mutbl::Mut] {
        let (mut body, shadow, binding, _) = region_body();
        let x = body.bind("x");
        let init = g_lit(&mut body, 1);
        let operand = body.local(x);
        let borrow = body.e(Expr::Ref { mutbl, operand });
        let provider = body.local(shadow);
        let inner = body.block(&[
            Stmt::Expr { expr: borrow, semi: true },
            Stmt::Expr { expr: provider, semi: true },
        ], None);
        let closure = body.e(Expr::Closure {
            params: List::EMPTY, param_tys: List::EMPTY, ret: None,
            body: inner, is_async: false, is_move: false,
        });
        let f = body.bind("f");
        let block = body.block(&[binding, let_stmt(f, closure)], None);
        let root = body.block(&[let_stmt(x, init)], Some(block));
        let result = region_drops(&body, root, &[block], HEAP, RegionExit::Unit);
        assert!(matches!(result,
            Err(BuildError::Unsupported { expr, what: WRONG_ALLOC_DROP }) if expr == closure
        ), "{result:?}");
    }
}

#[test]
fn an_opaque_zero_argument_factory_cannot_inherit_the_callers_allocator() {
    for factory in ["hidden_factory", "unknown_ctor", "wrong_result_ctor"] {
        let (mut body, _, _) = region_params();
        let call = body.call(factory, &[]);
        let x = body.bind("x");
        let root = body.block(&[let_stmt(x, call)], None);
        assert_wrong_alloc(&body, root, &[]);
    }
}

#[test]
fn a_known_empty_constructor_can_use_the_callers_allocator() {
    let (mut body, _, _) = region_params();
    let call = body.call("empty_vec_idx", &[]);
    let x = body.bind("x");
    let root = body.block(&[let_stmt(x, call)], None);
    let drops = fixture_ok(region_drops(&body, root, &[], HEAP, RegionExit::Unit), "empty constructor");
    assert!(drops.iter().any(|d| d.owner == LocalKind::Var(x.0) && d.provider == LocalKind::Param(1)));
}

#[test]
fn a_returned_reference_can_come_from_a_tuple_argument() {
    for observe in [false, true] {
        let (mut body, _, binding, alloc) = region_body();
        let x = body.bind("x_a");
        let y = body.bind("y_b");
        let first = g_lit(&mut body, 1);
        let second = g_lit(&mut body, 2);
        let block = body.block(&[binding], Some(second));
        let operand = body.local(x);
        let direct = body.e(Expr::Ref { mutbl: Mutbl::Not, operand });
        let operand = body.local(y);
        let indirect = body.e(Expr::Ref { mutbl: Mutbl::Not, operand });
        let nested = body.tuple(&[indirect]);
        let call = body.call("pick", &[direct, nested]);
        let r = body.bind("r");
        let mut stmts = Vec::new_in(Global);
        stmts.extend_from_slice(&[let_stmt(x, first), let_stmt(y, block), let_stmt(r, call)]);
        let exit = if observe {
            let arg = body.local(r);
            let call = body.call("observe_ref", &[arg]);
            stmts.push(Stmt::Expr { expr: call, semi: true });
            RegionExit::UsingCall { call, binding: alloc }
        } else {
            RegionExit::Unit
        };
        let arg = body.local(y);
        let expr = body.call("consume", &[arg]);
        stmts.push(Stmt::Expr { expr, semi: true });
        let root = body.block(&stmts, None);
        let result = region_drops(&body, root, &[block], HEAP, exit);
        if observe {
            assert!(matches!(result, Err(BuildError::UnsupportedSig { what: WRONG_ALLOC_DROP })), "{result:?}");
        } else {
            fixture_ok(result, "pick without an allocator-sensitive consumer");
        }
    }
}

#[test]
fn an_untracked_tuple_reference_cannot_default_to_the_entry_allocator() {
    let (mut body, _, _) = region_params();
    let x = body.bind("x");
    let init = g_lit(&mut body, 1);
    let operand = body.local(x);
    let reference = body.e(Expr::Ref { mutbl: Mutbl::Mut, operand });
    let pair = body.tuple(&[reference]);
    let refs = body.bind("refs");
    let base = body.local(refs);
    let operand = body.tfield(base, 0);
    let lhs = body.e(Expr::Unary { op: blaze_typeck::UnOp::Deref, operand });
    let rhs = g_lit(&mut body, 2);
    let expr = body.e(Expr::Assign { lhs, rhs });
    let root = body.block(&[let_stmt(x, init), let_stmt(refs, pair), Stmt::Expr { expr, semi: true }], None);
    assert_wrong_alloc(&body, root, &[]);
}

#[test]
fn a_loop_local_reborrow_follows_its_rebound_source_on_the_backedge() {
    let (mut body, shadow, binding, _) = region_body();
    let outer = body.bind("outer");
    let inner = body.bind("inner");
    let first = g_lit(&mut body, 1);
    let second = g_lit(&mut body, 2);
    let carried = body.bind("carried");
    let operand = body.local(inner);
    let borrow = body.e(Expr::Ref { mutbl: Mutbl::Mut, operand });
    let local = body.bind("local");
    let operand = body.local(carried);
    let operand = body.e(Expr::Unary { op: blaze_typeck::UnOp::Deref, operand });
    let reborrow = body.e(Expr::Ref { mutbl: Mutbl::Mut, operand });
    let arg = body.local(local);
    let call = body.call("replace", &[arg]);
    let lhs = body.local(carried);
    let operand = body.local(outer);
    let rhs = body.e(Expr::Ref { mutbl: Mutbl::Mut, operand });
    let rebind = body.e(Expr::Assign { lhs, rhs });
    let loop_body = body.block(&[
        let_stmt(local, reborrow),
        Stmt::Expr { expr: call, semi: true },
        Stmt::Expr { expr: rebind, semi: true },
    ], None);
    let repeat = body.e(Expr::Loop { body: loop_body });
    let block = body.block(&[binding, let_stmt(inner, second), let_stmt(carried, borrow)], Some(repeat));
    let root = body.block(&[let_stmt(outer, first)], Some(block));
    let exit = RegionExit::UsingCall { call, binding: shadow };
    let result = region_drops(&body, root, &[block], HEAP, exit);
    assert!(matches!(result, Err(BuildError::UnsupportedSig { what: WRONG_ALLOC_DROP })), "{result:?}");
}

#[test]
fn a_reassignment_after_an_inner_loop_only_reaches_a_repeating_outer_loop() {
    #[derive(Clone, Copy)]
    enum Enclosing { Branch, SinglePass, Repeating }
    for enclosing in [Enclosing::Branch, Enclosing::SinglePass, Enclosing::Repeating] {
        let (mut body, shadow, binding, _) = region_body();
        let y = body.bind("y_b");
        let outer = g_lit(&mut body, 1);
        let x = body.bind("x_a");
        let inner = g_lit(&mut body, 2);
        let r = body.bind("r");
        let operand = body.local(x);
        let borrow = body.e(Expr::Ref { mutbl: Mutbl::Mut, operand });
        let arg = body.local(r);
        let call = body.call("replace", &[arg]);
        let jump = body.e(Expr::Return { value: None });
        let then = body.block(&[Stmt::Expr { expr: jump, semi: true }], None);
        let cond = body.call("cond", &[]);
        let stop = body.e(Expr::If { cond, then, else_: None });
        let loop_body = body.block(&[
            Stmt::Expr { expr: call, semi: true },
            Stmt::Expr { expr: stop, semi: true },
        ], None);
        let target = body.e(Expr::Loop { body: loop_body });
        body.set(jump, Expr::Break { target, value: None });
        let lhs = body.local(r);
        let operand = body.local(y);
        let rhs = body.e(Expr::Ref { mutbl: Mutbl::Mut, operand });
        let rebind = body.e(Expr::Assign { lhs, rhs });
        let run = Stmt::Expr { expr: target, semi: true };
        let write = Stmt::Expr { expr: rebind, semi: true };
        let enclosing_expr = match enclosing {
            Enclosing::Branch => {
                let then = body.block(&[run, write], None);
                let cond = body.call("cond", &[]);
                body.e(Expr::If { cond, then, else_: None })
            }
            Enclosing::SinglePass => {
                let finish = body.e(Expr::Return { value: None });
                let loop_body = body.block(&[run, write, Stmt::Expr { expr: finish, semi: true }], None);
                let target = body.e(Expr::Loop { body: loop_body });
                body.set(finish, Expr::Break { target, value: None });
                target
            }
            Enclosing::Repeating => {
                let loop_body = body.block(&[run, write], None);
                body.e(Expr::Loop { body: loop_body })
            }
        };
        let block = body.block(&[binding, let_stmt(x, inner), let_stmt(r, borrow)], Some(enclosing_expr));
        let root = body.block(&[let_stmt(y, outer)], Some(block));
        let exit = RegionExit::UsingCall { call, binding: shadow };
        let result = region_drops(&body, root, &[block], HEAP, exit);
        if matches!(enclosing, Enclosing::Repeating) {
            assert!(matches!(result, Err(BuildError::UnsupportedSig { what: WRONG_ALLOC_DROP })), "{result:?}");
        } else {
            fixture_ok(result, "rebind after the last iteration");
        }
    }
}

#[test]
fn a_backedge_rechecks_an_earlier_reference_argument() {
    let (mut body, _, binding, alloc) = region_body();
    let x = body.bind("x");
    let init = g_lit(&mut body, 1);
    let operand = body.local(x);
    let arg = body.e(Expr::Ref { mutbl: Mutbl::Mut, operand });
    let call = body.call("replace", &[arg]);
    let lhs = body.local(x);
    let rhs = g_lit(&mut body, 2);
    let assign = body.e(Expr::Assign { lhs, rhs });
    let block = body.block(&[binding, Stmt::Expr { expr: assign, semi: true }], None);
    let loop_body = body.block(&[
        Stmt::Expr { expr: call, semi: true },
        Stmt::Expr { expr: block, semi: true },
    ], None);
    let repeat = body.e(Expr::Loop { body: loop_body });
    let root = body.block(&[let_stmt(x, init)], Some(repeat));
    let exit = RegionExit::UsingCall { call, binding: alloc };
    let result = region_drops(&body, root, &[block], HEAP, exit);
    assert!(matches!(result, Err(BuildError::UnsupportedSig { what: WRONG_ALLOC_DROP })), "{result:?}");
}

#[test]
fn an_unrelated_using_operand_does_not_forward_the_active_allocator() {
    let (mut body, clock, alloc) = region_params();
    let x = body.bind("x");
    let init = g_lit(&mut body, 1);
    let shadow = body.bind("alloc");
    let provider = body.local(alloc);
    let arg = body.local(x);
    let call = body.call("consume_clock", &[arg]);
    let block = body.block(&[let_stmt(shadow, provider), Stmt::Expr { expr: call, semi: true }], None);
    let root = body.block(&[let_stmt(x, init)], Some(block));
    let exit = RegionExit::UsingCall { call, binding: clock };
    fixture_ok(region_drops(&body, root, &[block], OTHER, exit), "unrelated capability");
    fixture_ok(region_drops(&body, root, &[block], HEAP, exit), "unrelated capability of type Alloc");
    let exit = RegionExit::UsingCall { call, binding: shadow };
    fixture_ok(region_drops(&body, root, &[block], HEAP, exit), "clock supplied by active alloc");
}

#[test]
fn moving_a_reference_into_a_closure_still_checks_its_owner() {
    let (mut body, shadow, binding, _) = region_body();
    let x = body.bind("x");
    let init = g_lit(&mut body, 1);
    let operand = body.local(x);
    let borrow = body.e(Expr::Ref { mutbl: Mutbl::Mut, operand });
    let r = body.bind("r");
    let captured = body.local(r);
    let provider = body.local(shadow);
    let pair = body.tuple(&[captured, provider]);
    let closure = body.e(Expr::Closure {
        params: List::EMPTY, param_tys: List::EMPTY, ret: None,
        body: pair, is_async: false, is_move: true,
    });
    let f = body.bind("f");
    let block = body.block(&[binding, let_stmt(f, closure)], None);
    let root = body.block(&[let_stmt(x, init), let_stmt(r, borrow)], Some(block));
    let result = region_drops(&body, root, &[block], HEAP, RegionExit::Unit);
    assert!(matches!(result,
        Err(BuildError::Unsupported { expr, what: WRONG_ALLOC_DROP }) if expr == closure
    ), "{result:?}");
}

#[test]
fn a_using_callee_can_borrow_a_same_region_owner_with_a_writable_pointer() {
    let (mut body, owner, alloc) = region_params();
    let operand = body.local(owner);
    let arg = body.e(Expr::Ref { mutbl: Mutbl::Mut, operand });
    let call = body.call("replace", &[arg]);
    let exit = RegionExit::UsingCall { call, binding: alloc };
    let drops = fixture_ok(region_drops(&body, call, &[], BUFFER, exit), "borrow G before invalidation");
    assert!(drops.iter().any(|d| d.owner == LocalKind::Param(0) && d.provider == LocalKind::Param(1)));
}

#[test]
fn an_owned_field_cannot_mask_a_reference_to_an_outer_owner() {
    for borrowed in [false, true] {
        let (mut body, shadow, binding, _) = region_body();
        let outer = body.bind("outer");
        let init = g_lit(&mut body, 1);
        let inner = g_lit(&mut body, 2);
        let operand = body.local(outer);
        let reference = body.e(Expr::Ref { mutbl: Mutbl::Mut, operand });
        let pair = body.tuple(&[inner, reference]);
        let call = if borrowed {
            let arg = body.e(Expr::Ref { mutbl: Mutbl::Mut, operand: pair });
            body.call("borrow_mixed", &[arg])
        } else {
            body.call("consume_mixed", &[pair])
        };
        let block = body.block(&[binding], Some(call));
        let root = body.block(&[let_stmt(outer, init)], Some(block));
        let exit = RegionExit::UsingCall { call, binding: shadow };
        let result = region_drops(&body, root, &[block], HEAP, exit);
        assert!(matches!(result, Err(BuildError::UnsupportedSig { what: WRONG_ALLOC_DROP })), "{result:?}");
    }
}

#[test]
fn a_non_allocator_capability_cannot_borrow_an_outer_owner() {
    for tail in [false, true] {
        let (mut body, shadow, binding, _) = region_body();
        let outer = body.bind("outer");
        let init = g_lit(&mut body, 1);
        let cap = body.bind("clock");
        let operand = body.local(outer);
        let borrow = body.e(Expr::Ref { mutbl: Mutbl::Mut, operand });
        let inner = body.bind("inner");
        let value = g_lit(&mut body, 2);
        let operand = body.local(inner);
        let arg = body.e(Expr::Ref { mutbl: Mutbl::Mut, operand });
        let call = body.call("replace_pair", &[arg]);
        let (expr, exit) = if tail {
            (body.e(Expr::Become { value: call }), RegionExit::UsingTailPair { call, first: cap, second: shadow })
        } else {
            (call, RegionExit::UsingPair { call, first: cap, second: shadow })
        };
        let block = body.block(&[binding, let_stmt(cap, borrow), let_stmt(inner, value)], Some(expr));
        let root = body.block(&[let_stmt(outer, init)], Some(block));
        let result = region_drops(&body, root, &[block], HEAP, exit);
        assert!(matches!(result, Err(BuildError::UnsupportedSig { what: WRONG_ALLOC_DROP })), "{result:?}");
    }
}

#[test]
fn a_writable_capability_preserves_explicit_argument_proof_until_the_call() {
    let (mut body, _, alloc) = region_params();
    let owner = body.bind("owner");
    let init = g_lit(&mut body, 1);
    let value = body.bind("value");
    let number = body.int(2, None);
    let r = body.bind("r");
    let operand = body.local(value);
    let borrow = body.e(Expr::Ref { mutbl: Mutbl::Mut, operand });
    let cap = body.bind("clock");
    let operand = body.local(r);
    let slot = body.e(Expr::Ref { mutbl: Mutbl::Mut, operand });
    // Passing (&mut &mut i32,) invalidates all referents after the call.
    let tuple = body.tuple(&[slot]);
    let operand = body.local(owner);
    let arg = body.e(Expr::Ref { mutbl: Mutbl::Mut, operand });
    let call = body.call("replace_pair", &[arg]);
    let root = body.block(&[
        let_stmt(owner, init), let_stmt(value, number), let_stmt(r, borrow), let_stmt(cap, tuple),
    ], Some(call));
    let exit = RegionExit::UsingPair { call, first: cap, second: alloc };
    fixture_ok(region_drops(&body, root, &[], HEAP, exit), "validate before capability invalidation");
}

fn rebind_call(body: &mut BodyBuf, owner: PatId) -> (Stmt, ExprId) {
    let r = body.bind("r");
    let operand = body.local(owner);
    let borrow = body.e(Expr::Ref { mutbl: Mutbl::Mut, operand });
    let operand = body.local(r);
    let slot = body.e(Expr::Ref { mutbl: Mutbl::Mut, operand });
    (let_stmt(r, borrow), body.call("rebind", &[slot]))
}

#[test]
fn only_a_loop_can_revisit_a_call_after_it_invalidates_a_reference_slot() {
    for repeat in [false, true] {
        let (mut body, _, alloc) = region_params();
        let owner = body.bind("owner");
        let init = g_lit(&mut body, 1);
        let (reference, call) = rebind_call(&mut body, owner);
        let then = body.block(&[Stmt::Expr { expr: call, semi: true }], None);
        let cond = body.call("cond", &[]);
        let branch = body.e(Expr::If { cond, then, else_: None });
        let expr = if repeat {
            let block = body.block(&[Stmt::Expr { expr: branch, semi: true }], None);
            body.e(Expr::Loop { body: block })
        } else {
            branch
        };
        let root = body.block(&[let_stmt(owner, init), reference], Some(expr));
        let exit = RegionExit::UsingCall { call, binding: alloc };
        let result = region_drops(&body, root, &[], HEAP, exit);
        if repeat {
            assert!(matches!(result, Err(BuildError::UnsupportedSig { what: WRONG_ALLOC_DROP })), "{result:?}");
        } else {
            fixture_ok(result, "one call before reference invalidation");
        }
    }
}

#[test]
fn an_unconditional_break_prevents_rechecking_an_invalidated_reference() {
    let (mut body, _, alloc) = region_params();
    let x = body.bind("x");
    let init = g_lit(&mut body, 1);
    let (reference, call) = rebind_call(&mut body, x);
    let jump = body.e(Expr::Return { value: None });
    let block = body.block(&[
        Stmt::Expr { expr: call, semi: true },
        Stmt::Expr { expr: jump, semi: true },
    ], None);
    let target = body.e(Expr::Loop { body: block });
    body.set(jump, Expr::Break { target, value: None });
    let root = body.block(&[let_stmt(x, init), reference], Some(target));
    let exit = RegionExit::UsingCall { call, binding: alloc };
    fixture_ok(region_drops(&body, root, &[], HEAP, exit), "break after rebind");
}

#[test]
fn a_single_pass_outer_loop_keeps_only_the_inner_loops_rechecks() {
    for inside in [false, true] {
        let (mut body, _, alloc) = region_params();
        let x = body.bind("x");
        let init = g_lit(&mut body, 1);
        let (reference, call) = rebind_call(&mut body, x);
        let jump = body.e(Expr::Return { value: None });
        let then = body.block(&[Stmt::Expr { expr: jump, semi: true }], None);
        let cond = body.call("cond", &[]);
        let branch = body.e(Expr::If { cond, then, else_: None });
        let check = Stmt::Expr { expr: call, semi: true };
        let test = Stmt::Expr { expr: branch, semi: true };
        let inner_body = if inside { body.block(&[check, test], None) } else { body.block(&[test], None) };
        let inner = body.e(Expr::Loop { body: inner_body });
        body.set(jump, Expr::Break { target: inner, value: None });
        let finish = body.e(Expr::Return { value: None });
        let run = Stmt::Expr { expr: inner, semi: true };
        let stop = Stmt::Expr { expr: finish, semi: true };
        let outer_body = if inside { body.block(&[run, stop], None) } else { body.block(&[check, run, stop], None) };
        let outer = body.e(Expr::Loop { body: outer_body });
        body.set(finish, Expr::Break { target: outer, value: None });
        let root = body.block(&[let_stmt(x, init), reference], Some(outer));
        let exit = RegionExit::UsingCall { call, binding: alloc };
        let result = region_drops(&body, root, &[], HEAP, exit);
        if inside {
            assert!(matches!(result, Err(BuildError::UnsupportedSig { what: WRONG_ALLOC_DROP })), "{result:?}");
        } else {
            fixture_ok(result, "only the inner loop repeats");
        }
    }
}

#[test]
fn a_fresh_reference_each_iteration_rechecks_the_persistent_owner() {
    for overwrite in [false, true] {
        let (mut body, arena, alloc) = region_params();
        let x = body.bind("x");
        let init = g_lit(&mut body, 1);
        let (reference, call) = rebind_call(&mut body, x);
        let shadow = overwrite.then(|| {
            let binding = let_stmt(body.bind("alloc"), body.local(arena));
            let lhs = body.local(x);
            let rhs = g_lit(&mut body, 2);
            let assign = body.e(Expr::Assign { lhs, rhs });
            body.block(&[binding, Stmt::Expr { expr: assign, semi: true }], None)
        });
        let block = body.block(&[reference, Stmt::Expr { expr: call, semi: true }], shadow);
        let repeat = body.e(Expr::Loop { body: block });
        let root = body.block(&[let_stmt(x, init)], Some(repeat));
        let exit = RegionExit::UsingCall { call, binding: alloc };
        let result = region_drops(&body, root, shadow.as_slice(), HEAP, exit);
        if overwrite {
            assert!(matches!(result, Err(BuildError::UnsupportedSig { what: WRONG_ALLOC_DROP })), "{result:?}");
        } else {
            fixture_ok(result, "fresh reference to the same owner");
        }
    }
}

#[test]
fn an_empty_array_has_no_contextual_references_at_an_allocator_call() {
    let (mut body, _, alloc) = region_params();
    let empty = body.array(&[]);
    let call = body.call("consume_empty_refs", &[empty]);
    let exit = RegionExit::UsingCall { call, binding: alloc };
    fixture_ok(region_drops(&body, call, &[], HEAP, exit), "pass an empty array of mutable references");
}

#[test]
fn a_foreign_allocator_cannot_borrow_an_owner_inside_a_tuple_even_when_returning_unit() {
    let (mut body, other, _) = region_params();
    let x = body.bind("x");
    let init = g_lit(&mut body, 1);
    let operand = body.local(x);
    let borrow = body.e(Expr::Ref { mutbl: Mutbl::Mut, operand });
    let arg = body.tuple(&[borrow]);
    let call = body.call("replace_tuple", &[arg]);
    let root = body.block(&[let_stmt(x, init)], Some(call));
    let exit = RegionExit::UsingCall { call, binding: other };
    let result = region_drops(&body, root, &[], HEAP, exit);
    assert!(matches!(result, Err(BuildError::UnsupportedSig { what: WRONG_ALLOC_DROP })), "{result:?}");
}

#[test]
fn a_foreign_allocator_cannot_consume_an_owner_even_when_returning_unit() {
    let (mut body, other, alloc) = region_params();
    let x = body.bind("x");
    let init = g_lit(&mut body, 1);
    let arg = body.local(x);
    let call = body.call("consume_alloc", &[arg]);
    let root = body.block(&[let_stmt(x, init)], Some(call));
    let exit = RegionExit::UsingCall { call, binding: other };
    let result = region_drops(&body, root, &[], HEAP, exit);
    assert!(matches!(result, Err(BuildError::UnsupportedSig { what: WRONG_ALLOC_DROP })), "{result:?}");
    let exit = RegionExit::UsingCall { call, binding: alloc };
    fixture_ok(region_drops(&body, root, &[], HEAP, exit), "consume with the active provider");
}

#[test]
fn a_labelled_break_can_skip_a_reference_reassignment() {
    let (mut body, shadow, binding, _) = region_body();
    let x = body.bind("outer");
    let first = g_lit(&mut body, 1);
    let y = body.bind("inner");
    let second = g_lit(&mut body, 2);
    let r = body.bind("r");
    let operand = body.local(x);
    let borrow = body.e(Expr::Ref { mutbl: Mutbl::Mut, operand });
    let cond = body.call("cond", &[]);
    let jump = body.e(Expr::Return { value: None });
    let then = body.block(&[Stmt::Expr { expr: jump, semi: true }], None);
    let branch = body.e(Expr::If { cond, then, else_: None });
    let lhs = body.local(r);
    let operand = body.local(y);
    let rhs = body.e(Expr::Ref { mutbl: Mutbl::Mut, operand });
    let rebind = body.e(Expr::Assign { lhs, rhs });
    let target = body.block(&[
        Stmt::Expr { expr: branch, semi: true },
        Stmt::Expr { expr: rebind, semi: true },
    ], None);
    body.set(jump, Expr::Break { target, value: None });
    let arg = body.local(r);
    let call = body.call("replace", &[arg]);
    let block = body.block(&[
        binding, let_stmt(y, second), let_stmt(r, borrow), Stmt::Expr { expr: target, semi: true },
    ], Some(call));
    let root = body.block(&[let_stmt(x, first)], Some(block));
    let exit = RegionExit::UsingCall { call, binding: shadow };
    let result = region_drops(&body, root, &[block], HEAP, exit);
    assert!(matches!(result, Err(BuildError::UnsupportedSig { what: WRONG_ALLOC_DROP })), "{result:?}");
}

#[test]
fn fn_mut_can_write_a_capture_beside_its_allocator() {
    for write_alloc in [false, true] {
        let (mut body, arena, alloc) = region_params();
        let spare = body.bind("spare");
        let initial = body.local(arena);
        let operand = body.local(if write_alloc { spare } else { alloc });
        let sibling = body.e(Expr::Ref { mutbl: Mutbl::Not, operand });
        let lhs = body.local(if write_alloc { alloc } else { spare });
        let path = body.path("Alloc");
        let handle = body.int(1, None);
        let start = fixture_ok(super::len32(body.field_inits.0.len()), "field index");
        with alloc = blaze_own::testing::heap().alloc() {
            body.field_inits.0.push(FieldInit { name: Name::of("handle"), expr: handle });
        }
        let rhs = body.e(Expr::Struct {
            path, fields: List { start, len: 1 }, base: blaze_typeck::StructBase::None,
        });
        let assign = body.e(Expr::Assign { lhs, rhs });
        let x = body.bind("x");
        let init = g_lit(&mut body, 2);
        let inner = body.block(&[
            Stmt::Expr { expr: sibling, semi: true },
            Stmt::Expr { expr: assign, semi: true },
            let_stmt(x, init),
        ], None);
        let closure = body.e(Expr::Closure {
            params: List::EMPTY, param_tys: List::EMPTY, ret: None,
            body: inner, is_async: false, is_move: true,
        });
        let f = body.bind("f");
        let root = body.block(&[let_stmt(spare, initial), let_stmt(f, closure)], None);
        let result = region_drops(&body, root, &[], HEAP, RegionExit::FnMut(closure));
        if write_alloc {
            assert!(matches!(result, Err(BuildError::UnsupportedSig { what: WRONG_ALLOC_DROP })), "{result:?}");
        } else {
            let drops = fixture_ok(result, "FnMut body");
            assert!(drops.iter().any(|d| d.owner == LocalKind::Var(x.0)));
        }
    }
}

#[test]
fn a_break_result_needs_its_own_provider_but_never_crosses_the_backedge() {
    for scoped in [false, true] {
        let (mut body, right, _) = region_params();
        let cond = body.call("cond", &[]);
        let next = body.e(Expr::Return { value: None });
        let then = body.block(&[Stmt::Expr { expr: next, semi: true }], None);
        let branch = body.e(Expr::If { cond, then, else_: None });
        let provider = body.local(right);
        let value = if scoped {
            body.call("make", &[])
        } else {
            body.call("from_elem_in", &[provider])
        };
        let stop = body.e(Expr::Return { value: Some(value) });
        let (tail, exit) = if scoped {
            let shadow = body.bind("alloc");
            let block = body.block(&[let_stmt(shadow, provider)], Some(stop));
            (block, RegionExit::UsingCall { call: value, binding: shadow })
        } else {
            (stop, RegionExit::Unit)
        };
        let loop_body = body.block(&[Stmt::Expr { expr: branch, semi: true }], Some(tail));
        let repeat = body.e(Expr::Loop { body: loop_body });
        body.set(next, Expr::Continue { target: repeat });
        body.set(stop, Expr::Break { target: repeat, value: Some(value) });
        let x = body.bind("x");
        let blocks = if scoped { core::slice::from_ref(&tail) } else { &[] };
        let root = body.block(&[let_stmt(x, repeat)], None);
        let result = region_drops(&body, root, blocks, HEAP, exit);
        assert!(matches!(result,
            Err(BuildError::UnsupportedPat { pat, what: WRONG_ALLOC_DROP }) if pat == x
        ), "{result:?}");

        let owner = body.local(x);
        let provider = body.local(right);
        let teardown = body.call("drop_with", &[owner, provider]);
        let root = body.block(&[let_stmt(x, repeat)], Some(teardown));
        let drops = region_drops(&body, root, blocks, HEAP, exit);
        fixture_ok(drops, "manual teardown after break");
    }
}

#[test]
fn an_early_continue_does_not_carry_a_write_before_break() {
    for break_first in [false, true] {
        for write_before_branch in [false, true] {
            let (mut body, right, _) = region_params();
            let x = body.bind("x");
            let ty = fixture_ok(body.types.intern(PNode::Adt(BUFFER, List::EMPTY)), "owner type");
            let declare = Stmt::Let { pat: x, ty: Some(ty), init: None, else_: None };
            let cond = body.call("cond", &[]);
            let next = body.e(Expr::Return { value: None });
            let resume = body.block(&[Stmt::Expr { expr: next, semi: true }], None);
            let stop = body.e(Expr::Return { value: None });
            let shadow = body.bind("alloc");
            let provider = body.local(right);
            let lhs = body.local(x);
            let make = body.call("make", &[]);
            let assign = body.e(Expr::Assign { lhs, rhs: make });
            let write = [let_stmt(shadow, provider), Stmt::Expr { expr: assign, semi: true }];
            let (block, loop_body) = if write_before_branch {
                // Both the break and the continue see the assignment.
                let finish = body.block(&[], Some(stop));
                let (then, other) = if break_first { (finish, resume) } else { (resume, finish) };
                let branch = body.e(Expr::If { cond, then, else_: Some(other) });
                let block = body.block(&write, Some(branch));
                (block, block)
            } else {
                let block = body.block(&write, Some(stop));
                let loop_body = if break_first {
                    body.e(Expr::If { cond, then: block, else_: Some(resume) })
                } else {
                    let branch = body.e(Expr::If { cond, then: resume, else_: None });
                    body.block(&[Stmt::Expr { expr: branch, semi: true }], Some(block))
                };
                (block, loop_body)
            };
            let repeat = body.e(Expr::Loop { body: loop_body });
            body.set(next, Expr::Continue { target: repeat });
            body.set(stop, Expr::Break { target: repeat, value: None });
            let stmts = [declare, Stmt::Expr { expr: repeat, semi: true }];
            let exit = RegionExit::UsingCall { call: make, binding: shadow };
            let root = body.block(&stmts, None);
            let result = region_drops(&body, root, &[block], HEAP, exit);
            assert!(matches!(result,
                Err(BuildError::UnsupportedPat { pat, what: WRONG_ALLOC_DROP }) if pat == x
            ), "break_first={break_first}, write_before_branch={write_before_branch}: {result:?}");

            let owner = body.local(x);
            let provider = body.local(right);
            let teardown = body.call("drop_with", &[owner, provider]);
            let root = body.block(&stmts, Some(teardown));
            let result = region_drops(&body, root, &[block], HEAP, exit);
            if write_before_branch {
                assert!(matches!(result, Err(BuildError::UnsupportedSig { what: WRONG_ALLOC_DROP }))
                    || matches!(result, Err(BuildError::UnsupportedPat { pat, what: WRONG_ALLOC_DROP }) if pat == x),
                    "break_first={break_first}: {result:?}");
            } else {
                fixture_ok(result, "manual teardown after break");
            }
        }
    }
}

#[test]
fn an_opaque_origin_in_an_outer_slot_is_not_a_loop_local_scope() {
    let (mut body, right, _) = region_params();
    let x = body.bind("x");
    let ty = fixture_ok(body.types.intern(PNode::Adt(BUFFER, List::EMPTY)), "owner type");
    let declare = Stmt::Let { pat: x, ty: Some(ty), init: None, else_: None };
    let shadow = body.bind("alloc");
    let choose = body.call("choose", &[]);
    let cond = body.call("cond", &[]);
    let next = body.e(Expr::Return { value: None });
    let then = body.block(&[Stmt::Expr { expr: next, semi: true }], None);
    let branch = body.e(Expr::If { cond, then, else_: None });
    let lhs = body.local(x);
    let provider = body.local(right);
    let rhs = body.call("from_elem_in", &[provider]);
    let assign = body.e(Expr::Assign { lhs, rhs });
    let stop = body.e(Expr::Return { value: None });
    let block = body.block(&[
        let_stmt(shadow, choose),
        Stmt::Expr { expr: branch, semi: true },
        Stmt::Expr { expr: assign, semi: true },
    ], Some(stop));
    let repeat = body.e(Expr::Loop { body: block });
    body.set(next, Expr::Continue { target: repeat });
    body.set(stop, Expr::Break { target: repeat, value: None });
    let owner = body.local(x);
    let provider = body.local(right);
    let teardown = body.call("drop_with", &[owner, provider]);
    let root = body.block(&[declare, Stmt::Expr { expr: repeat, semi: true }], Some(teardown));
    let result = region_drops(&body, root, &[block], HEAP, RegionExit::Unit);
    fixture_ok(result, "manual teardown after initializing an outer slot");
}

#[test]
fn conditional_consumption_does_not_discharge_a_loop_carried_owner() {
    let (mut body, _, _) = region_params();
    let x = body.bind("x");
    let init = g_lit(&mut body, 0);
    let shadow = body.bind("alloc");
    let choose = body.call("choose", &[]);
    let cond = body.call("cond", &[]);
    let owner = body.local(x);
    let consume = body.call("consume", &[owner]);
    let then = body.block(&[Stmt::Expr { expr: consume, semi: true }], None);
    let branch = body.e(Expr::If { cond, then, else_: None });
    let lhs = body.local(x);
    let make = body.call("make", &[]);
    let assign = body.e(Expr::Assign { lhs, rhs: make });
    let block = body.block(&[
        let_stmt(shadow, choose),
        Stmt::Expr { expr: branch, semi: true },
        Stmt::Expr { expr: assign, semi: true },
    ], None);
    let repeat = body.e(Expr::Loop { body: block });
    let root = body.block(&[let_stmt(x, init)], Some(repeat));
    let exit = RegionExit::UsingCall { call: make, binding: shadow };
    let result = region_drops(&body, root, &[block], HEAP, exit);
    assert!(matches!(result,
        Err(BuildError::UnsupportedPat { pat, what: WRONG_ALLOC_DROP }) if pat == x
    ), "{result:?}");
}

#[test]
fn a_loop_carried_owner_cannot_reuse_a_fresh_allocator_on_the_backedge() {
    #[derive(Clone, Copy)]
    enum Scope { LocalOwner, OuterProvider, CarriedOwner }
    for scope in [Scope::LocalOwner, Scope::OuterProvider, Scope::CarriedOwner] {
        let (mut body, _, _) = region_params();
        let shadow = body.bind("alloc");
        let choose = body.call("choose", &[]);
        let binding = let_stmt(shadow, choose);
        let x = body.bind("x");
        let make = body.call("make", &[]);
        let (root, block) = match scope {
            Scope::LocalOwner => {
                let block = body.block(&[binding, let_stmt(x, make)], None);
                (body.e(Expr::Loop { body: block }), block)
            }
            Scope::OuterProvider | Scope::CarriedOwner => {
                // The first assignment initializes x. Only the backedge makes
                // the old value live at the reassignment drop.
                let ty = fixture_ok(body.types.intern(PNode::Adt(BUFFER, List::EMPTY)), "owner type");
                let declare = Stmt::Let { pat: x, ty: Some(ty), init: None, else_: None };
                let lhs = body.local(x);
                let expr = body.e(Expr::Assign { lhs, rhs: make });
                let assign = Stmt::Expr { expr, semi: true };
                if matches!(scope, Scope::OuterProvider) {
                    let inner = body.block(&[assign], None);
                    let repeat = body.e(Expr::Loop { body: inner });
                    let block = body.block(&[binding, declare], Some(repeat));
                    (block, block)
                } else {
                    let block = body.block(&[binding, assign], None);
                    let repeat = body.e(Expr::Loop { body: block });
                    (body.block(&[declare], Some(repeat)), block)
                }
            }
        };
        let exit = RegionExit::UsingCall { call: make, binding: shadow };
        let result = region_drops(&body, root, &[block], HEAP, exit);
        if matches!(scope, Scope::CarriedOwner) {
            assert!(matches!(result,
                Err(BuildError::UnsupportedPat { pat, what: WRONG_ALLOC_DROP }) if pat == x
            ), "{result:?}");
        } else {
            let drops = fixture_ok(result, "owner and allocator have compatible loop lifetimes");
            assert!(drops.iter().any(|d| d.owner == LocalKind::Var(x.0) && d.provider == LocalKind::Var(shadow.0)));
        }
    }
}

#[test]
fn a_reborrow_through_a_box_keeps_the_outer_box_allocator() {
    for foreign in [false, true] {
        let (mut body, shadow, binding, alloc) = region_body();
        let outer = body.bind("outer_box");
        let value = g_lit(&mut body, 1);
        let init = body.call("boxed", &[value]);
        let r = body.bind("r");
        let operand = body.local(outer);
        let borrow = body.e(Expr::Ref { mutbl: Mutbl::Mut, operand });
        let operand = body.local(r);
        let operand = body.e(Expr::Unary { op: blaze_typeck::UnOp::Deref, operand });
        let operand = body.e(Expr::Unary { op: blaze_typeck::UnOp::Deref, operand });
        let arg = body.e(Expr::Ref { mutbl: Mutbl::Mut, operand });
        let provider = body.local(if foreign { shadow } else { alloc });
        let call = body.call("replace_in", &[arg, provider]);
        let block = body.block(&[binding, let_stmt(r, borrow)], Some(call));
        let root = body.block(&[let_stmt(outer, init)], Some(block));
        let exit = RegionExit::UsingCall { call: init, binding: alloc };
        let result = region_drops(&body, root, &[block], HEAP, exit);
        if foreign {
            assert!(matches!(result, Err(BuildError::UnsupportedSig { what: WRONG_ALLOC_DROP })), "{result:?}");
        } else {
            fixture_ok(result, "replace through a box with its original provider");
        }
    }
}

#[test]
fn a_returned_array_repeat_checks_each_tuple_field() {
    let (mut body, _, binding, _) = region_body();
    let left = g_lit(&mut body, 1);
    let right = g_lit(&mut body, 2);
    let block = body.block(&[binding], Some(right));
    let pair = body.tuple(&[left, block]);
    let tuple = body.bind("tuple");
    let elem = body.local(tuple);
    let len = fixture_ok(body.types.usize_value(1), "repeat length");
    let repeat = body.e(Expr::Repeat { elem, len, count: None });
    let root = body.block(&[let_stmt(tuple, pair)], Some(repeat));
    let exit = RegionExit::ReturnPairArray;
    fixture_ok(region_drops(&body, root, &[], HEAP, exit), "return a same-region tuple repeat");
    let result = region_drops(&body, root, &[block], HEAP, exit);
    assert!(matches!(result, Err(BuildError::UnsupportedSig { what: WRONG_ALLOC_DROP })), "{result:?}");
}

#[test]
fn a_returned_array_literal_keeps_the_element_allocator_across_shadowing() {
    for inside in [false, true] {
        let (mut body, shadow, binding, alloc) = region_body();
        let x = body.bind("x");
        let make = body.call("make", &[]);
        let elem = body.local(x);
        let array = body.array(&[elem]);
        let (root, block, provider) = if inside {
            let block = body.block(&[binding, let_stmt(x, make)], Some(array));
            (block, block, shadow)
        } else {
            let block = body.block(&[binding], Some(array));
            (body.block(&[let_stmt(x, make)], Some(block)), block, alloc)
        };
        let exit = RegionExit::ReturnArray { call: make, binding: provider };
        let result = region_drops(&body, root, &[block], HEAP, exit);
        if inside {
            assert!(matches!(result, Err(BuildError::UnsupportedSig { what: WRONG_ALLOC_DROP })), "{result:?}");
        } else {
            fixture_ok(result, "return an entry-allocated element under a shadow allocator");
        }
    }
}

#[test]
fn a_returned_array_repeat_keeps_the_element_allocator() {
    for repeat_inside in [false, true] {
        let (mut body, shadow, binding, alloc) = region_body();
        let inner = body.bind("inner");
        let make = body.call("make", &[]);
        let elem = body.local(inner);
        let len = fixture_ok(body.types.usize_value(1), "repeat length");
        let repeat = body.e(Expr::Repeat { elem, len, count: None });
        let arr = body.bind("arr");
        let tail = body.local(arr);
        let (root, block) = if repeat_inside {
            let block = body.block(&[binding, let_stmt(inner, make)], Some(repeat));
            (body.block(&[let_stmt(arr, block)], Some(tail)), block)
        } else {
            // The repeat itself runs under the entry allocator. Only the
            // operand can identify the allocator used by make().
            let block = body.block(&[binding], Some(make));
            (body.block(&[let_stmt(inner, block), let_stmt(arr, repeat)], Some(tail)), block)
        };
        let entry = RegionExit::ReturnArray { call: make, binding: alloc };
        fixture_ok(region_drops(&body, root, &[], HEAP, entry), "return a same-region repeat");
        let exit = RegionExit::ReturnArray { call: make, binding: shadow };
        let result = region_drops(&body, root, &[block], HEAP, exit);
        assert!(matches!(result, Err(BuildError::UnsupportedSig { what: WRONG_ALLOC_DROP })), "{result:?}");
    }
}
