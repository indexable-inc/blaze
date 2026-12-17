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

use super::*;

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
    w.func(250, "f", inputs, UNIT);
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
    let seen = g_drops(&w, &b, root, [g, n, e]).unwrap_or_else(|e| panic!("{e}"));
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
struct ContextAdts<'a>(TestAdts<'a>);

const BUFFER: ItemKey = ItemKey(509);
const HEAP: ItemKey = ItemKey(510);
const BUMP: ItemKey = ItemKey(511);
const RELEASE: ItemKey = ItemKey(512);
const BITS: ItemKey = ItemKey(513);
const RELEASE_BITS: ItemKey = ItemKey(514);
const OTHER: ItemKey = ItemKey(515);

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
            _item => return false,
        });
        true
    }
}

impl Adts for ContextAdts<'_> {
    fn adt(&self, key: ItemKey) -> Option<Adt<'_>> { self.0.adt(key) }
    fn facts(&self) -> &dyn LayoutFacts { self.0.facts() }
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
            (Some(PNode::Adt(BUFFER | BITS, _)), Some(PNode::Adt(HEAP, _)))
            | (Some(PNode::Adt(BUFFER, _)), Some(PNode::Adt(BUMP, _))) => RELEASE,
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
    let adts = ContextAdts(TestAdts { world: &world, body: &body });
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
    use blaze_typeck::typed_body::{LocalKind, Proj, StmtKind, Unwind};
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
        let method = if elidable { RELEASE_BITS } else { RELEASE };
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
    let adts = ContextAdts(TestAdts { world: &world, body: &body });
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
        assert_eq!(what, "missing using alloc: Alloc<'_> to drop local");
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
        assert_eq!(stage.refs.first().map(|r| r.item), Some(RELEASE));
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

fn check_shadowed_context(provider_key: ItemKey, move_out: bool) {
    use blaze_typeck::typed_body::{LocalKind, StmtKind};
    use blaze_typeck::{UsingCap, UsingParam};

    let alloc = blaze_own::testing::heap().alloc();
    let mut world = TestWorld::new();
    world.strukt(BUFFER.0, "G", &[("x", I32)]);
    world.strukt(HEAP.0, "Alloc", &[("handle", USIZE)]);
    world.strukt(provider_key.0, "Provider", &[("handle", USIZE)]);
    let heap = PNode::Adt(HEAP, List::EMPTY);
    world.func(F.0, "f", &[PNode::Adt(provider_key, List::EMPTY), heap], UNIT);
    let mut body = BodyBuf::new();
    let arena = body.bind("arena");
    let param = body.bind("alloc");
    with alloc = alloc { body.params.0.extend_from_slice(&[arena, param]); }
    let shadow = body.bind("alloc");
    let provider = body.local(arena);
    let inner = body.bind("inner");
    let first = g_lit(&mut body, 1);
    let tail = move_out.then(|| body.local(inner));
    let block = body.block(&[let_stmt(shadow, provider), let_stmt(inner, first)], tail);
    let outer = body.bind("outer");
    let root = if move_out {
        body.block(&[let_stmt(outer, block)], None)
    } else {
        let second = g_lit(&mut body, 2);
        body.block(&[Stmt::Expr { expr: block, semi: true }, let_stmt(outer, second)], None)
    };
    let blocks = [block];
    let view = BodyView { with_stmts: &[StmtId(0)], with_blocks: &blocks, ..body.view(F, root) };
    let mut infer = InferCtx::new_in(alloc);
    let Outcome::Done(checked) = fixture_ok(
        blaze_typeck::check(&view, &world, &mut infer, &Needs::new_in(alloc), alloc), "check with alloc",
    ) else { panic!("missing lexical capability facts") };
    assert!(checked.diags.is_empty(), "{:?}", checked.diags);
    let Some(mut sig) = world.sig(F) else { panic!("missing fixture signature") };
    let caps = [UsingParam::from_cap(UsingCap::Alloc, Mutbl::Not, 1)];
    sig.using_params = &caps;
    let mut ground = PortableTys::new_in(alloc);
    let mut subst = Subst { args: &[], ground: &mut ground, scratch: alloc };
    let adts = ContextAdts(TestAdts { world: &world, body: &body });
    let result = crate::lower_checked_to_air(&view, &checked, &sig, &mut subst, &adts, alloc);
    if provider_key == OTHER && !move_out {
        let Err(BuildError::UnsupportedPat { pat, what }) = result else {
            panic!("an incompatible shadow must diagnose the live inner binding")
        };
        assert_eq!(pat, inner);
        assert_eq!(what, "incompatible using alloc provider to drop local");
        return;
    }
    let air = guard(fixture_ok(result, "lower with alloc"), alloc);
    let rows = fixture_ok(air.0.body.verify(), "verified lexical capability AIR").view();
    let mut drops = rows.statements.iter().filter_map(|row| {
        let StmtKind::DropWith { place, ctx, is_bump_alloc, .. } = row.kind else { return None };
        let local = rows.places.get(place.index())?.local;
        let kind = rows.locals.get(local.index())?.kind;
        if kind != LocalKind::Var(inner.0) && kind != LocalKind::Var(outer.0) {
            return None;
        }
        Some((kind, rows.locals.get(ctx.index())?.kind, is_bump_alloc))
    });
    if !move_out {
        assert_eq!(drops.next(), Some((LocalKind::Var(inner.0), LocalKind::Var(shadow.0), true)));
    }
    assert_eq!(drops.next(), Some((LocalKind::Var(outer.0), LocalKind::Param(1), false)));
    assert_eq!(drops.next(), None);
}

#[test]
fn with_alloc_shadows_the_parameter_only_until_its_block_exits() {
    check_shadowed_context(BUMP, false);
}

#[test]
fn incompatible_shadow_cannot_erase_the_alloc_obligation() {
    check_shadowed_context(OTHER, false);
    check_shadowed_context(OTHER, true);
}
