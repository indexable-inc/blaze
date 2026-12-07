//! The lowering's tests: each form's dump, the desugarings against rustc's expansions, the
//! scopes, the record-equality property, the depth bound and the planted bug's control.

use std::{format, string::String, thread, vec, vec::Vec as StdVec};

use blaze_ids::ContentId;
use blaze_sim::{Broke, Config, Tape};

use crate::columns::View;
use crate::driver::{Expansion, ItemRef, Outcome, What};
use crate::form::*;
use crate::plant::{self, Plant};
use crate::{Cfg, CfgAnswer, Edition, Expand, Lowered, Sink, lower_body, lower_file, lower_signature};

/// The tests' cfg set: `unix` and nothing else.
struct Unix;

impl Cfg for Unix {
    fn atom(&mut self, name: &str, value: Option<&str>) -> CfgAnswer {
        match (name, value) {
            ("unix", None) => CfgAnswer::Yes,
            _ => CfgAnswer::No,
        }
    }
}

fn body(text: &str) -> Lowered<'static, '_> {
    match lower_body(text, Edition::E2024, &mut Unix, &mut crate::NoModule, blaze_own::testing::heap().alloc()) {
        Ok(l) => l,
        Err(need) => panic!("{text}: needs {:?}", need.atoms),
    }
}

fn signature(text: &str) -> Lowered<'static, '_> {
    match lower_signature(text, Edition::E2024, &mut Unix, blaze_own::testing::heap().alloc()) {
        Ok(l) => l,
        Err(need) => panic!("{text}: needs {:?}", need.atoms),
    }
}

#[test]
fn fn_text_prefix_stops_at_the_definition_block() {
    use blaze_surface::ItemDetail;

    for (prefix, body, body_holds_items) in [
        ("fn f() ", "{ fn g() {} g() }", true),
        ("fn f(_: impl Copy) -> impl Copy ", "{ 1u8 }", false),
        ("async fn f() ", "{}", false),
        ("const fn f() -> u8 ", "{ 1 }", false),
        ("fn f() -> ty!{u8} /* { */ ", "{ 1 }", false),
    ] {
        let text = format!("{prefix}{body}");
        let lowered = signature(&text);
        assert_eq!(lowered.view().fn_text_prefix(ItemDetail::Fn { body_holds_items }), Ok(Some(prefix.len() as u32)), "{text}");
    }
    for (text, detail) in [
        ("fn f();", ItemDetail::Fn { body_holds_items: false }),
        ("const X: u8 = { 1 };", ItemDetail::Const { body_holds_items: false }),
    ] {
        assert_eq!(signature(text).view().fn_text_prefix(detail), Ok(None), "{text}");
    }
    let text = "static X: u8 /* = */ = { 1 };";
    assert_eq!(
        signature(text).view().fn_text_prefix(ItemDetail::Static { body_holds_items: false }),
        Ok(Some("static X: u8 /* = */ ".len() as u32)),
    );
}

fn dump_of(l: &Lowered<'_, '_>) -> String {
    let mut out = String::new();
    crate::dump::dump(&l.view(), blaze_own::testing::heap().alloc(), &mut out).expect("a String takes every write");
    out
}

/// Whether `fragments` are in `dump`, each after the one before.
fn in_order(dump: &str, fragments: &[&str]) -> Result<(), String> {
    let mut at = 0;
    for f in fragments {
        match dump[at..].find(f) {
            Some(i) => at += i + f.len(),
            None => return Err(format!("`{f}` not found after byte {at} of\n{dump}")),
        }
    }
    Ok(())
}

#[track_caller]
fn assert_body(text: &str, fragments: &[&str]) {
    let l = body(text);
    let dump = dump_of(&l);
    if let Err(why) = in_order(&dump, fragments) {
        panic!("{text}:\n{why}");
    }
    let v = l.view();
    assert!(v.unhandled.is_empty(), "{text}: unhandled forms\n{dump}");
    assert!(v.diags.is_empty(), "{text}: diagnostics\n{dump}");
}

// ---------------------------------------------------------------------------------------------
// One per form

#[test]
fn every_expression_form_dumps() {
    let cases: &[(&str, &[&str])] = &[
        ("fn f() -> u8 { 1 }", &["(body", "(block e", "(tail (lit 1))"]),
        ("fn f() { let x = 1; }", &["(let x@p0 (lit 1))"]),
        ("fn f(x: u8) -> u8 { x }", &["(body x@p0", "(tail x@p0)"]),
        ("fn f() { g(1, 2); }", &["(semi (call (path g) (lit 1) (lit 2)))"]),
        ("fn f(v: V) { v.m::<u8>(1); }", &["(method v@p0 m (path u8) (lit 1))"]),
        ("fn f(v: V) { v.a; v.0; }", &["(field v@p0 a)", "(field v@p0 0)"]),
        ("fn f(a: u8) { -a; !a; }", &["(neg a@p0)", "(not a@p0)"]),
        ("fn f(a: &u8) -> u8 { *a }", &["(deref a@p0)"]),
        ("fn f(a: u8) { a + 1 * 2; }", &["(bin Add a@p0 (bin Mul (lit 1) (lit 2)))"]),
        ("fn f(mut a: u8) { a = 1; a += 2; }", &["(assign a@p0 (lit 1))", "(assign-op Add a@p0 (lit 2))"]),
        ("fn f(a: u8) { &a; &mut a; }", &["(ref a@p0)", "(ref-mut a@p0)"]),
        ("fn f(a: u8) { &raw const a; }", &["(raw-const a@p0)"]),
        ("fn f(a: u8) { a as u32; }", &["(cast a@p0 (path u32))"]),
        ("fn f() { (1, 2); [1, 2]; [0; 4]; }", &["(tuple (lit 1) (lit 2))", "(array (lit 1) (lit 2))", "(repeat (lit 0) (lit 4))"]),
        ("fn f(s: S) { S { a: 1, ..s }; }", &["(struct (path S) (init a (lit 1)) .. s@p0)"]),
        ("fn f(v: V) { v[0]; }", &["(index v@p0 (lit 0))"]),
        ("fn f(c: bool) { if c { 1 } else { 2 }; }", &["(if c@p0 (block", "(lit 1)", "(block", "(lit 2)"]),
        ("fn f(o: O) { match o { E::A => 1, _ if true => 2 }; }", &["(match o@p0 (arm (path E A) (lit 1)) (arm _ (if (lit true)) (lit 2)))"]),
        ("fn f() { loop { break; } }", &["(loop e", "(break ->e"]),
        ("fn f() -> u8 { return 1; }", &["(return (lit 1))"]),
        ("fn f() { let g = |x: u8| -> u8 { x }; }", &["(closure (param x@p", "(path u8))", "(-> (path u8))"]),
        ("fn f() { let g = move || 1; }", &["(closure move"]),
        ("fn f() { unsafe { g() } }", &["(unsafe e"]),
        ("fn f() { const { 1 }; }", &["(const e"]),
        ("fn f() { async { 1 }; }", &["(async-block"]),
        ("fn f() { 'a: { break 'a 1; } }", &["(block e", "(break ->e"]),
        ("fn f(x: u8) { format_args!(\"{} {x}\", 1); }", &["(format-args \"{} {x}\"", "(arg (lit 1))", "(captured x x@p0)"]),
        ("fn f() { (1); }", &["(paren (lit 1))"]),
        ("fn f() { become g(); }", &["(become (call (path g)))"]),
    ];
    for (text, fragments) in cases {
        assert_body(text, fragments);
    }
}

#[test]
fn every_pattern_form_dumps() {
    let cases: &[(&str, &[&str])] = &[
        ("fn f() { let _ = 1; }", &["(let _ (lit 1))"]),
        ("fn f() { let (a, ..) = t; }", &["(tuple a@p0)"]),
        ("fn f() { let &mut a = r; }", &["(ref a@p0)"]),
        ("fn f() { let ref mut a = r; }", &["ref mut a@p0"]),
        ("fn f() { let a @ Some(_) = o; }", &["a@p", "(@ (tuple-struct (path Some) _))"]),
        ("fn f() { let S { a, b: c, .. } = s; }", &["(struct (path S) (field a a@p", "(field b c@p", ".."]),
        ("fn f() { let [a, b] = s; }", &["(slice a@p0 b@p1)"]),
        ("fn f() { match x { 1 | 2 => {} 3..=4 => {} -1 => {} _ => {} } }", &["(or (lit 1) (lit 2))", "(range= (lit 3) (lit 4))", "(neg-lit -1)"]),
        ("fn f() { let box a = b; }", &["(box a@p0)"]),
    ];
    for (text, fragments) in cases {
        let l = body(text);
        let dump = dump_of(&l);
        if let Err(why) = in_order(&dump, fragments) {
            panic!("{text}:\n{why}");
        }
    }
}

#[test]
fn every_signature_form_dumps() {
    let cases: &[(&str, &[&str])] = &[
        // The dump's order: attributes, generics, where, parameters, bounds, fields, items,
        // then the trait, the self type and the type.
        ("pub fn f<T: Clone>(x: T) -> T where T: Copy { x }", &["(sig FN f", "Pub", "(generics (type T (bound (path Clone))))", "(where (pred (path T) (bound (path Copy))))", "(params (param x@p0 (path T)))", "(ty (path T))"]),
        ("struct S { pub a: u8, b: Vec<u8> }", &["(sig STRUCT S", "(field Pub a (path u8))", "(field b (path (seg Vec (path u8))))"]),
        ("enum E { A, B(u8), C = 3 }", &["(sig ENUM E", "(variant A unit)", "(variant B () (field (path u8)))", "(variant C unit = 3)"]),
        ("trait T: Clone { fn f(&self); }", &["(sig TRAIT T", "(bounds (bound (path Clone)))", "(item FN f)"]),
        ("impl<T> Tr for S<T> { fn f(&self) {} }", &["(sig IMPL", "(item FN f)", "(trait (path Tr))", "(self (path (seg S (path T))))"]),
        ("type A = [u8; 4];", &["(sig TYPE_ALIAS A", "(ty (array (path u8) 4))"]),
        ("const C: &'static str = \"\";", &["(sig CONST C", "(ty (& ", "(path str)))"]),
        ("static S: fn(u8) -> u8 = f;", &["(sig STATIC S", "(ty (fn"]),
        ("#[cfg(windows)] fn f() {}", &["(cfg-out)"]),
    ];
    for (text, fragments) in cases {
        let l = signature(text);
        let dump = dump_of(&l);
        if let Err(why) = in_order(&dump, fragments) {
            panic!("{text}:\n{why}");
        }
    }
}

/// An item of a block whose outer `cfg` is false is removed (the Reference, "Conditional
/// compilation", [cfg.attr.behavior]), as a statement is: it is no row of its block's scope.
/// The pinned std's `sanitize_standard_fds` writes `#[cfg(all(target_os = "linux", target_env
/// = "gnu"))] use libc::open64 as open;` beside the `use libc::open;` of every other target,
/// and the block's imports were read with both. A true `cfg`, a `cfg` after another
/// attribute, a `cfg_attr` that adds a false `cfg`, and one after a doc comment are read;
/// each kept item's range still starts at its first attribute. The control: the same body
/// with every `cfg` true keeps all six.
#[test]
fn a_block_item_whose_cfg_is_false_is_no_row() {
    let with_items = |text: &str, f: &dyn Fn(&[&str])| {
        let alloc = blaze_own::testing::heap().alloc();
        let l = body(text);
        let v = l.view();
        let mut out = blaze_own::Vec::new_in(alloc);
        for s in 0..v.scopes.len() {
            let scope = v.scope(ScopeId(s as u32)).expect("a scope the lowering wrote");
            for i in scope.items.start..scope.items.start + scope.items.len {
                let row = v.row(RowIdx(i)).expect("a local item's row");
                let item = v.local_item(row).expect("a local item");
                out.push(v.text_at(item.range).expect("its text"));
            }
        }
        f(out.as_slice());
    };
    let text = "fn f() -> u32 {\n    #[cfg(windows)]\n    use libc::open64 as open;\n    #[cfg(unix)]\n    use libc::open;\n    #[allow(dead_code)] #[cfg(windows)] fn g() -> u32 { 9 }\n    #[cfg_attr(unix, cfg(windows))] struct S;\n    /// A doc comment.\n    #[cfg(windows)] const C: u32 = 1;\n    #[inline] fn g() -> u32 { 3 }\n    g()\n}";
    with_items(text, &|got| {
        assert_eq!(got, &["#[cfg(unix)]\n    use libc::open;", "#[inline] fn g() -> u32 { 3 }"], "the kept items of {text}");
    });
    with_items(&text.replace("windows", "unix"), &|all| {
        assert_eq!(all.len(), 6, "every item with a true cfg is a row: {all:?}");
    });
}

// ---------------------------------------------------------------------------------------------
// The desugarings, against rustc's (rustc_ast_lowering, as `-Zunpretty=hir` prints them)

/// The refinement: lowering desugars `for` loops (including breaking on `None`) and other Rust syntax forms identically to rustc.
/// rustc: `match IntoIterator::into_iter(xs) { mut iter => loop { match Iterator::next(&mut
/// iter) { None => break, Some(x) => { .. } } } }`, the `None` arm first.
#[test]
fn for_is_rustcs() {
    assert_body(
        "fn f(xs: X) { for x in xs { g(x); } }",
        &[
            "(match/for (call #into_iter xs@p0)",
            "(arm mut $iter@p",
            "(loop/for e",
            "(match/for (call #next (ref-mut $iter@p",
            "(arm #None (break ->e",
            "(arm (tuple-struct #Some x@p",
            "(call (path g) x@p",
        ],
    );
    let v = body("fn f(xs: X) { for x in xs {} }");
    let langs: StdVec<_> = v.view().langs().collect();
    assert_eq!(langs, vec![LangItem::IntoIterIntoIter, LangItem::IteratorNext, LangItem::OptionSome, LangItem::OptionNone]);
}

/// rustc: `loop { if c { .. } else { break } }`.
#[test]
fn while_is_rustcs() {
    assert_body("fn f(c: bool) { while c { g(); } }", &["(loop/while e", "(tail (if c@p0 (block", "(stmt (break ->e"]);
}

/// The Reference, "Destructuring assignments": "the assignee expression is first evaluated
/// ... desugared to a `let` binding of fresh variables by the corresponding pattern, followed
/// by the assignment of those variables to the places, in order"; so the right side (`p()`,
/// `q()`) runs before any place's index (`n()`, `m()`), and the places are assigned in the
/// order written. `_` is a wildcard, `..` a rest, nested assignees nest, and a struct's `..`
/// is its pattern's rest. Before the fix every one was "unhandled BIN_EXPR".
#[test]
fn destructuring_assignment_is_a_let_then_assignments() {
    assert_body(
        "fn f(v: V, w: W) { (v[n()], w[m()]) = (p(), q()); }",
        &[
            "(let (tuple $made@p",
            "(call (path p)",
            "(call (path q)",
            "(semi (assign (index v@p0 (call (path n)",
            "(semi (assign (index w@p1 (call (path m)",
        ],
    );
    assert_body("fn f(a: A, b: B) { (a, b) = (b, a); }", &["(let (tuple $made@p", "(assign a@p0 $made@p", "(assign b@p1 $made@p"]);
    assert_body("fn f(a: A, t: T) { (a, _) = t; }", &["(let (tuple $made@p", "_", "(assign a@p0 $made@p"]);
    assert_body("fn f(x: X, y: Y, arr: R) { [x, .., y] = arr; }", &["(let (slice $made@p", "..", "(assign x@p0", "(assign y@p1"]);
    assert_body("fn f(g: G, s: S) { S { f: g, .. } = s; }", &["(let (struct (path S) (field f $made@p", "..", "(assign g@p0"]);
    assert_body(
        "fn f(a: A, b: B, c: C) { ((a, Pair(b, ..)), [c]) = z(); }",
        &["(let (tuple (tuple $made@p", "(tuple-struct (path Pair) $made@p", "(slice $made@p", "(assign a@p0", "(assign b@p1", "(assign c@p2"],
    );
    // `..base` has no place in an assignee.
    let l = body("fn f(g: G, s: S) { S { f: g, ..s } = s; }");
    let dump = dump_of(&l);
    assert!(dump.contains("diag FruInDestructuringAssignment"), "{dump}");
}

/// rustc: `if let` and `while let` chains stay `let` expressions in a condition.
#[test]
fn let_chains_stay_lets() {
    assert_body(
        "fn f(o: O) { if let Some(x) = o && x > 1 { g(x); } }",
        &["(if (bin And (let (tuple-struct (path Some) x@p", "o@p0)", "(bin Gt x@p"],
    );
    assert_body("fn f(o: O) { while let Some(x) = o { g(x); } }", &["(loop/while e", "(tail (if (let (tuple-struct (path Some) x@p"]);
}

/// rustc: `let PAT = INIT else { DIVERGE };` stays one statement.
#[test]
fn let_else_stays_a_statement() {
    assert_body("fn f(o: O) { let Some(x) = o else { return; }; }", &["(let (tuple-struct (path Some) x@p", "o@p0", "(else (block", "(return)"]);
}

/// rustc: `match Try::branch(e) { ControlFlow::Break(residual) =>
/// return FromResidual::from_residual(residual), ControlFlow::Continue(val) => val }`.
#[test]
fn question_mark_is_rustcs() {
    assert_body(
        "fn f(r: R) -> R { r?; r }",
        &[
            "(match/try (call #branch r@p0)",
            "(arm (tuple-struct #Break $residual@p",
            "(return (call #from_residual $residual@p",
            "(arm (tuple-struct #Continue $val@p",
            "$val@p",
        ],
    );
    // In a `try` block, `?` breaks to the block.
    assert_body("fn f(r: R) { try { r?; }; }", &["(try e", "(break ->e", "(call #from_residual"]);
}

/// rustc: the range structs with `start`/`end`, `RangeInclusive::new` for `a..=b`.
#[test]
fn ranges_are_rustcs() {
    assert_body(
        "fn f(a: u8, b: u8) { a..b; a..; ..b; ..; a..=b; ..=b; }",
        &[
            "(struct #Range (init $start a@p0) (init $end b@p1))",
            "(struct #RangeFrom (init $start a@p0))",
            "(struct #RangeTo (init $end b@p1))",
            "(struct #RangeFull)",
            "(call #range_inclusive_new a@p0 b@p1)",
            "(struct #RangeToInclusive (init $end b@p1))",
        ],
    );
}

/// The Reference, "Async functions": "async fn example<'a>(x: &'a str) -> usize { .. } is
/// roughly equivalent to: fn example<'a>(x: &'a str) -> impl Future<Output = usize> + 'a {
/// async move { .. } }". So the lowered body's ROOT (the function's returned expression) is an
/// `async move` block (a coroutine closure: kind async, source block, captures by value, no
/// parameters), whose body is a block holding the parameter's `let` and then the written block.
/// Before `Machine::async_fn` made that shape the root was the plain block and this test fails
/// at "the root is an async block". Should print: "test tests::an_async_fn_returns_its_async_move_block ... ok".
#[test]
fn an_async_fn_returns_its_async_move_block() {
    let l = body("async fn af(x: u8) -> u8 { x }");
    let v = l.view();
    let root = ExprId(v.head[crate::columns::head::ROOT]);
    let Ok(Expr::Closure { row }) = v.expr(root) else { panic!("the root is an async block: {}", dump_of(&l)) };
    let c = Closure::decode(v.row(row).expect("the closure's row")).expect("a closure row");
    assert_eq!((c.kind, c.source, c.capture_by_value), (CoroutineKind::Async, CoroutineSource::Block, true), "{}", dump_of(&l));
    assert_eq!((c.params.len, c.ret, c.konst, c.immovable), (0, None, false, false), "{}", dump_of(&l));
    let Ok(Expr::Block { stmts, tail: Some(tail), kind: BlockKind::Plain, .. }) = v.expr(c.body) else {
        panic!("the async block's body is a block with a tail: {}", dump_of(&l))
    };
    // `let x = x;`: the parameter moved into the future.
    assert_eq!(stmts.len, 1, "{}", dump_of(&l));
    // The tail is the written `{ x }`.
    assert!(matches!(v.expr(tail), Ok(Expr::Block { tail: Some(_), .. })), "{}", dump_of(&l));
    // The head still says async, with the written return type.
    assert_ne!(v.head[crate::columns::head::FLAGS] & crate::machine::sig::ASYNC, 0);
    assert!(v.head_opt(crate::columns::head::TY).is_some());
}

/// `.await` is one node, in an async body only; an async fn's body is an `async move` block
/// (the test above), its head marked async with the written return type; an async block is a
/// coroutine closure.
#[test]
fn await_is_one_node() {
    assert_body("async fn f() -> u8 { g().await }", &["(body (async-block move", "(block e", "(await (call (path g)))"]);
    let l = body("async fn f() -> u8 { g().await }");
    assert!(!dump_of(&l).contains("yield"), "{}", dump_of(&l));
    assert_body("fn f() { async move { g().await }; }", &["(async-block move", "(await (call (path g)))"]);
    // E0728: outside an async body, and in a plain closure inside one, and in a `gen` block.
    for text in ["fn f() { g().await; }", "async fn f() { let c = || g().await; }", "fn f() { gen { g().await }; }"] {
        let l = body(text);
        assert!(l.view().diags().any(|d| d.is_ok_and(|d| d.kind == DiagKind::AwaitOutsideAsync)), "{text}");
        assert!(!dump_of(&l).contains("(await"), "{text}");
    }
}

/// An async fn's body converts with its coroutine output: the written return type, `()` when
/// none is written; `.await` and an async block convert to their nodes.
#[test]
fn an_async_body_converts_with_its_output() {
    use crate::typeck::{Refused, Types, to_typeck};
    use blaze_typeck::{PNode, PTy, PortableTys};
    /// Every written type is `u8`.
    struct U8;
    impl Types for U8 {
        fn ty(&mut self, _: &View<'_>, _: TypeId, tys: &mut PortableTys<'_>) -> Result<PTy, Refused> {
            tys.intern(PNode::Uint(blaze_typeck::UintTy::U8)).map_err(Refused::Check)
        }
        fn const_arg(&mut self, view: &View<'_>, c: ConstIdx, _: &mut blaze_typeck::PortableTys<'_>) -> Result<blaze_typeck::PTy, Refused> {
            Err(crate::typeck::no_const_arg(view, c))
        }
        fn repeat_len(&mut self, _: &View<'_>, _: ExprId) -> Result<u64, Refused> {
            Ok(0)
        }
    }
    let mut tys = PortableTys::new_in(blaze_own::testing::heap().alloc());
    let u8_ = tys.intern(PNode::Uint(blaze_typeck::UintTy::U8)).expect("u8");
    let none = tys.intern_list(&[]).expect("()");
    let unit = tys.intern(PNode::Tuple(none)).expect("()");
    let cases = [
        ("async fn f() -> u8 { g().await }", Some(u8_)),
        ("async fn f() { g().await; }", Some(unit)),
        ("fn f() { let _ = async { 1 }; }", None),
    ];
    for (text, output) in cases {
        let l = body(text);
        let b = to_typeck(&l.view(), blaze_typeck::ItemKey(0), &mut tys, &mut U8, blaze_own::testing::heap().alloc()).expect(text);
        assert_eq!(b.coroutine, output.map(|output| blaze_typeck::CoroutineKind::Async { output }), "{text}");
        let awaits = b.exprs.iter().filter(|e| matches!(e, blaze_typeck::Expr::Await(_))).count();
        let blocks = b.exprs.iter().filter(|e| matches!(e, blaze_typeck::Expr::AsyncBlock { .. })).count();
        // One async block each: the written one, or the one an async fn's body is (the
        // Reference, "Async functions": `fn f() -> impl Future<Output = T> { async move { .. } }`).
        assert_eq!((awaits, blocks), (usize::from(output.is_some()), 1), "{text}");
        if output.is_some() {
            assert!(b.exprs.iter().any(|e| matches!(e, blaze_typeck::Expr::AsyncBlock { capture: blaze_typeck::Capture::Move, .. })), "{text}");
        }
    }
}

/// Postfix `.do` lowers to `blaze_typeck::Expr::Do` without requiring `async`, and chains cleanly.
#[test]
fn postfix_do_lowers_to_typeck_expr_do() {
    use crate::typeck::{Refused, Types, to_typeck};
    use blaze_typeck::{PNode, PTy, PortableTys};
    struct U8;
    impl Types for U8 {
        fn ty(&mut self, _: &View<'_>, _: TypeId, tys: &mut PortableTys<'_>) -> Result<PTy, Refused> {
            tys.intern(PNode::Uint(blaze_typeck::UintTy::U8)).map_err(Refused::Check)
        }
        fn const_arg(&mut self, view: &View<'_>, c: ConstIdx, _: &mut PortableTys<'_>) -> Result<PTy, Refused> {
            Err(crate::typeck::no_const_arg(view, c))
        }
        fn repeat_len(&mut self, _: &View<'_>, _: ExprId) -> Result<u64, Refused> {
            Ok(0)
        }
    }
    let alloc = blaze_own::testing::heap().alloc();
    let mut tys = PortableTys::new_in(alloc);
    for (text, want_dos) in [
        ("fn f(x: R) { x.do; }", 1usize),
        ("fn f(dir: D, opts: O) { dir.open_write(opts).do.flush().do; }", 2usize),
        ("fn f(a: R) { let _ = a.do.b; }", 1usize),
    ] {
        let l = body(text);
        assert!(l.view().diags.is_empty(), "{text}: {:?}", l.view().diags);
        let b = to_typeck(&l.view(), blaze_typeck::ItemKey(0), &mut tys, &mut U8, alloc).expect(text);
        let dos = b.exprs.iter().filter(|e| matches!(e, blaze_typeck::Expr::Do(_))).count();
        assert_eq!(dos, want_dos, "{text}: exprs={:?}", b.exprs);
        assert_eq!(b.coroutine, None, "{text}: `.do` does not wrap in async coroutine");
    }
    assert_body("fn f(x: R) { x.do }", &["(do x@p"]);
}

/// Lexical `defer { ... }` lowers to `blaze_typeck::Expr::Defer` containing its block body
/// (including nested `Expr::Do`) and dumps as `(defer ...)`.
#[test]
fn defer_block_lowers_to_typeck_expr_defer() {
    use crate::typeck::{Refused, Types, to_typeck};
    use blaze_typeck::{PNode, PTy, PortableTys};
    struct U8;
    impl Types for U8 {
        fn ty(&mut self, _: &View<'_>, _: TypeId, tys: &mut PortableTys<'_>) -> Result<PTy, Refused> {
            tys.intern(PNode::Uint(blaze_typeck::UintTy::U8)).map_err(Refused::Check)
        }
        fn const_arg(&mut self, view: &View<'_>, c: ConstIdx, _: &mut PortableTys<'_>) -> Result<PTy, Refused> {
            Err(crate::typeck::no_const_arg(view, c))
        }
        fn repeat_len(&mut self, _: &View<'_>, _: ExprId) -> Result<u64, Refused> {
            Ok(0)
        }
    }
    let alloc = blaze_own::testing::heap().alloc();
    let mut tys = PortableTys::new_in(alloc);
    let text = "fn f(x: R) { defer { x.do; }; }";
    let l = body(text);
    assert!(l.view().diags.is_empty(), "{text}: {:?}", l.view().diags);
    let b = to_typeck(&l.view(), blaze_typeck::ItemKey(0), &mut tys, &mut U8, alloc).expect(text);
    let defers = b.exprs.iter().filter(|e| matches!(e, blaze_typeck::Expr::Defer(_))).count();
    let dos = b.exprs.iter().filter(|e| matches!(e, blaze_typeck::Expr::Do(_))).count();
    assert_eq!((defers, dos), (1, 1), "{text}: exprs={:?}", b.exprs);
    assert_body(text, &["(defer (block", "(do x@p"]);
}

/// rustc's `lower_coroutine_body_with_moved_arguments`: a plain binding is moved by a `let`
/// of the same name, any other pattern through `__argN`.
#[test]
fn async_fn_moves_its_arguments() {
    assert_body(
        "async fn f(a: u8, (b, c): (u8, u8)) {}",
        &["(body a@p", "$made@p", "(let a@p", "(let mut $made@p", "(let (tuple b@p"],
    );
}

// ---------------------------------------------------------------------------------------------
// Scopes

fn binds(v: &View<'_>, name: &str) -> StdVec<PatId> {
    (0..v.pats.len() as u32)
        .map(PatId)
        .filter(|p| matches!(v.pat(*p), Ok(Pat::Bind { name: n, .. }) if v.name_text(n) == Ok(name)))
        .collect()
}

/// Every local expression's binding, in expression order.
fn locals(v: &View<'_>) -> StdVec<PatId> {
    (0..v.exprs.len() as u32)
        .filter_map(|e| match v.expr(ExprId(e)) {
            Ok(Expr::Local { pat, .. }) => Some(pat),
            _ => None,
        })
        .collect()
}

fn of_kind(v: &View<'_>, want: fn(&Expr) -> bool) -> StdVec<ExprId> {
    (0..v.exprs.len() as u32).map(ExprId).filter(|e| v.expr(*e).is_ok_and(|x| want(&x))).collect()
}

#[test]
fn shadowing_finds_the_innermost() {
    let text = "fn f() -> u8 { let x = 1; let x = x; x }";
    let l = body(text);
    let v = l.view();
    let xs = binds(&v, "x");
    assert_eq!(xs.len(), 2);
    assert_eq!(locals(&v), vec![xs[0], xs[1]], "the second let's init sees the first, the tail the second");
    assert!(matches!(v.pat(xs[1]), Ok(Pat::Bind { shadows: Some(s), .. }) if s == xs[0]));
    // A binding is not in scope in its own initializer, and a block's end ends it.
    let text = "fn f(x: u8) -> u8 { { let x = 2; } x }";
    let l = body(text);
    let v = l.view();
    let xs = binds(&v, "x");
    assert_eq!(locals(&v), vec![xs[0]]);
}

#[test]
fn labels_find_their_loop() {
    let text = "fn f() { 'a: loop { loop { break 'a; continue; } } }";
    let l = body(text);
    let v = l.view();
    let loops = of_kind(&v, |e| matches!(e, Expr::Loop { .. }));
    assert_eq!(loops.len(), 2, "post-order: the inner loop first");
    let (inner, outer) = (loops[0], loops[1]);
    let breaks: StdVec<_> = of_kind(&v, |e| matches!(e, Expr::Break { .. }));
    let conts: StdVec<_> = of_kind(&v, |e| matches!(e, Expr::Continue { .. }));
    assert!(matches!(v.expr(breaks[0]), Ok(Expr::Break { target: Some(t), .. }) if t == outer));
    assert!(matches!(v.expr(conts[0]), Ok(Expr::Continue { target: Some(t) }) if t == inner));
    // An undeclared label and a continue to a block are refused, as rustc refuses them.
    let l = body("fn f() { 'a: { continue 'a; } break 'b; }");
    let kinds: StdVec<_> = l.view().diags().filter_map(Result::ok).map(|d| d.kind).collect();
    assert!(kinds.contains(&DiagKind::ContinueToBlock), "{kinds:?}");
    assert!(kinds.contains(&DiagKind::UndeclaredLabel), "{kinds:?}");
    // A closure is a barrier to labels.
    let l = body("fn f() { 'a: loop { let c = || { break 'a; }; } }");
    assert!(l.view().diags().filter_map(Result::ok).any(|d| d.kind == DiagKind::UndeclaredLabel));
}

/// A tuple index past `u32::MAX` names no field: a diagnostic at the index, never a hole that
/// says nothing. CONTROL: in machine.rs `FIELD_EXPR`, drop the `self.diag(..)` of the index
/// that does not parse: the first assert fails. The index `0` has none.
#[test]
fn a_tuple_index_that_is_no_u32_is_a_diagnostic() {
    let l = body("fn f(t: (u8,)) { t.4294967296; }");
    let kinds: StdVec<_> = l.view().diags().filter_map(Result::ok).map(|d| d.kind).collect();
    assert_eq!(kinds, [DiagKind::Syntax], "{}", dump_of(&l));
    let l = body("fn f(t: (u8,)) { t.0; }");
    assert!(l.view().diags().next().is_none(), "{}", dump_of(&l));
}

#[test]
fn closures_see_out_and_shadow_in() {
    let text = "fn f(x: u8, y: u8) { let g = |x: u8| x + y; x; }";
    let l = body(text);
    let v = l.view();
    let xs = binds(&v, "x");
    let ys = binds(&v, "y");
    assert_eq!(xs.len(), 2, "the fn's x and the closure's");
    assert_eq!(locals(&v), vec![xs[1], ys[0], xs[0]]);
}

#[test]
fn a_path_that_is_no_local_stays_a_path() {
    let text = "fn f() { fn g() {} g(); }";
    let l = body(text);
    let v = l.view();
    assert!(locals(&v).is_empty());
    assert_eq!(of_kind(&v, |e| matches!(e, Expr::Path(_))).len(), 1);
}

// ---------------------------------------------------------------------------------------------
// Records are functions of their item's text

struct Collect(StdVec<(ContentId, What, StdVec<u8>)>);

impl Sink for Collect {
    fn record(&mut self, _item: &ItemRef<'_>, what: What, key: ContentId, outcome: Outcome<'_, '_>) {
        match outcome {
            Outcome::Record { bytes, .. } => self.0.push((key, what, bytes.to_vec())),
            Outcome::Need(need) => panic!("needs {:?}", need.atoms),
        }
    }

    fn refused(&mut self, item: &ItemRef<'_>, refusal: crate::Refusal<'_>) {
        panic!("{}: {} refused, {}", item.item_text(), refusal.path, refusal.why);
    }
}

struct NoMacros;

impl Expand for NoMacros {
    fn expand(
        &mut self,
        _: &str,
        _: Option<crate::mark_site::TextMark>,
        _: &str,
        _: crate::InputMarks<'_>,
        _: Edition,
        _: &mut dyn crate::Cfg,
        _: &mut crate::BodyOut<'_>,
    ) -> Expansion {
        Expansion::Unsupported
    }
    fn expand_body(&mut self, _: crate::BodyCall<'_>, _: &mut dyn crate::Cfg, _: &mut crate::BodyOut<'_>) -> Expansion {
        Expansion::Unsupported
    }
    fn derive(
        &mut self,
        _: &str,
        _: Option<crate::mark_site::TextMark>,
        _: &blaze_expand::TokenStream<'_>,
        _: blaze_expand::DeriveFacts,
        _: Edition,
        _: &mut crate::BodyOut<'_>,
    ) -> Expansion {
        Expansion::Unsupported
    }
    fn attr(
        &mut self,
        _: &str,
        _: Option<crate::mark_site::TextMark>,
        _: Option<&blaze_expand::TokenStream<'_>>,
        _: &blaze_expand::TokenStream<'_>,
        _: Edition,
        _: &mut crate::BodyOut<'_>,
    ) -> Expansion {
        Expansion::Unsupported
    }
}

const ITEMS: &[&str] = &[
    "fn a(x: u8) -> u8 { let y = x + 1; y * 2 }\n",
    "struct S { a: [u8; 4], b: Option<u8> }\n",
    "enum E { A = 1, B(u8) }\n",
    "impl S { fn m(&self) -> u8 { for x in self.a { if x > 0 { return x; } } 0 } }\n",
    "async fn b(s: &S) -> u8 { c().await? }\n",
    "const C: [u8; 2 + 1] = [0; 3];\n",
    "trait T { fn t(&self) { let _ = 1..=2; } }\n",
    "mod m { pub fn d() { format_args!(\"{}\", 1); } }\n",
];

const NOISE: &[&str] = &["\n", "// a comment\n", "    ", "/* a block */", "fn noise() {}\n", "use x::y;\n"];

fn records(text: &str) -> StdVec<(ContentId, What, StdVec<u8>)> {
    let mut sink = Collect(StdVec::new());
    lower_file(text, Edition::E2024, &mut Unix, &mut crate::NoModule, &mut NoMacros, &mut sink, blaze_own::testing::heap().alloc());
    sink.0
}

#[test]
fn records_are_equal_under_text_above() {
    blaze_sim::check(Config::cases(128), |tape: &Tape| {
        let mut base = String::new();
        while base.is_empty() || tape.more(3, "another item") {
            base.push_str(ITEMS[tape.index(ITEMS.len(), "item")]);
        }
        let mut above = String::new();
        while tape.more(2, "more text above") {
            above.push_str(NOISE[tape.index(NOISE.len(), "noise")]);
        }
        let before = records(&base);
        let after = records(&format!("{above}{base}"));
        for (key, what, bytes) in &before {
            let Some((_, _, moved)) = after.iter().find(|(k, w, _)| k == key && w == what) else {
                panic!("{what:?} of key {key:?} is missing under {above:?}");
            };
            assert_eq!(moved, bytes, "{what:?} of key {key:?} changed under {above:?}");
        }
    });
}

// ---------------------------------------------------------------------------------------------
// No stack growth

/// The parse's steps with no borrowed message (the input has no error), to cross a thread.
fn steps_of(text: &str) -> StdVec<parser::OutlineStep<'static>> {
    use parser::{OutlineStep, Step};
    let pe = crate::parser_edition(Edition::E2024);
    let lexed = parser::LexedStr::new(pe, text);
    let input = lexed.to_input(pe);
    let output = parser::Reparser::top_level_item().parse(input.tokens());
    output
        .steps()
        .map(|s| match s {
            OutlineStep::Step(Step::Token { kind, n_input_tokens }) => OutlineStep::Step(Step::Token { kind, n_input_tokens }),
            OutlineStep::Step(Step::FloatSplit { ends_in_dot }) => OutlineStep::Step(Step::FloatSplit { ends_in_dot }),
            OutlineStep::Step(Step::Enter { kind }) => OutlineStep::Step(Step::Enter { kind }),
            OutlineStep::Step(Step::Exit) => OutlineStep::Step(Step::Exit),
            OutlineStep::Step(Step::Error { msg }) => panic!("a parse error: {msg}"),
            OutlineStep::Lazy { kind, n_input_tokens } => OutlineStep::Lazy { kind, n_input_tokens },
        })
        .collect()
}

/// Lowers and dumps `text` on a thread of 256 KiB of stack from pre-built `steps`.
fn deep_from_steps(text: &str, steps: StdVec<parser::OutlineStep<'static>>) -> usize {
    thread::scope(|s| {
        thread::Builder::new()
            .stack_size(256 << 10)
            .spawn_scoped(s, move || {
                let pe = crate::parser_edition(Edition::E2024);
                let lexed = parser::LexedStr::new(pe, text);
                let mut cfg = Unix;
                let mut module = crate::NoModule;
                let mut m = crate::machine::Machine::new(text, crate::Mode::Body, Edition::E2024, &mut cfg, Some(&mut module), blaze_own::testing::heap().alloc());
                crate::feed::feed_steps(&mut m, &lexed, steps.into_iter(), 0);
                let l = m.finish().unwrap_or_else(|_| panic!("no cfg in it"));
                let mut out = String::new();
                crate::dump::dump(&l.view(), blaze_own::testing::heap().alloc(), &mut out).expect("a String takes every write");
                assert!(l.view().unhandled.is_empty());
                l.view().exprs.len()
            })
            .expect("a thread for the lowering")
            .join()
            .expect("the lowering ran in 256 KiB of stack")
    })
}

/// Lowers and dumps `text` on a thread of 256 KiB of stack, from steps parsed on a thread of
/// enough (the parser recurses on nesting; the lowering and the dump do not).
fn deep(text: &str) -> usize {
    let steps = thread::scope(|s| {
        thread::Builder::new()
            .stack_size(1 << 30)
            .spawn_scoped(s, || steps_of(text))
            .expect("a thread for the parse")
            .join()
            .expect("the parse")
    });
    deep_from_steps(text, steps)
}

#[test]
fn a_hundred_thousand_parens_lower_in_constant_stack() {
    use parser::{OutlineStep, Step, SyntaxKind};
    let n = 100_000;
    let text = format!("fn f() -> u8 {{ {}1{} }}", "(".repeat(n), ")".repeat(n));
    // The parser enforces a bounded recursion limit on source nesting, so synthesize the
    // 100,000-deep `PAREN_EXPR` step stream from a 1-deep parse and feed it directly to the
    // lowering machine + dump on a 256 KiB stack.
    let mut template = steps_of("fn f() -> u8 { (1) }");
    let open = template
        .iter()
        .position(|s| matches!(s, OutlineStep::Step(Step::Enter { kind: SyntaxKind::PAREN_EXPR })))
        .expect("PAREN_EXPR enter");
    let inner = open + 2; // after Enter(PAREN_EXPR), Token(L_PAREN)
    let close = template[inner..]
        .iter()
        .position(|s| matches!(s, OutlineStep::Step(Step::Token { kind: SyntaxKind::R_PAREN, .. })))
        .expect("R_PAREN")
        + inner;
    let tail = template.split_off(close);
    let middle = template.split_off(inner);
    let mut steps = StdVec::with_capacity(template.len() + middle.len() + tail.len() + 4 * (n - 1));
    steps.extend(template);
    for _ in 1..n {
        steps.push(OutlineStep::Step(Step::Enter { kind: SyntaxKind::PAREN_EXPR }));
        steps.push(OutlineStep::Step(Step::Token { kind: SyntaxKind::L_PAREN, n_input_tokens: 1 }));
    }
    steps.extend(middle);
    for _ in 1..n {
        steps.push(OutlineStep::Step(Step::Token { kind: SyntaxKind::R_PAREN, n_input_tokens: 1 }));
        steps.push(OutlineStep::Step(Step::Exit));
    }
    steps.extend(tail);
    assert!(deep_from_steps(&text, steps) > n);
}

#[test]
fn a_hundred_thousand_operators_lower_in_constant_stack() {
    let n = 100_000;
    let text = format!("fn f() -> u8 {{ 1{} }}", " + 1".repeat(n));
    assert!(deep(&text) > 2 * n);
}

// ---------------------------------------------------------------------------------------------
// The planted bug: `for` with no `break` on `None`

/// rustc's invariant of `for`: the `None` arm of the loop's `match` leaves that loop.
fn for_leaves_on_none(v: &View<'_>) -> Result<(), String> {
    for m in 0..v.exprs.len() as u32 {
        let Ok(Expr::Match { arms, source: MatchSource::ForLoop, .. }) = v.expr(ExprId(m)) else { continue };
        if arms.len != 2 {
            continue;
        }
        let rows = v.rows(arms).map_err(|b| format!("{b:?}"))?;
        let none = Arm::decode(rows[0]).map_err(|b| format!("{b:?}"))?;
        let is_none = matches!(v.pat(none.pat), Ok(Pat::Path(p)) if v.path(p).is_ok_and(|p| p.lang == Some(LangItem::OptionNone)));
        if !is_none {
            return Err(format!("e{m}: the first arm is not `None`"));
        }
        let Ok(Expr::Break { value: None, target: Some(t) }) = v.expr(none.body) else {
            return Err(format!("e{m}: the None arm does not leave its loop"));
        };
        let Ok(Expr::Loop { body, source: LoopSource::ForLoop | LoopSource::ForIndices { .. }, .. }) = v.expr(t) else {
            return Err(format!("e{m}: the None arm's break leaves e{}, no `for` loop", t.0));
        };
        let holds = match v.expr(body) {
            Ok(Expr::Block { stmts, .. }) => v
                .ids(stmts)
                .is_ok_and(|s| s.first().is_some_and(|s| matches!(v.stmt(StmtId(*s)), Ok(Stmt::Expr { expr, .. }) if expr.0 == m))),
            _ => false,
        };
        if !holds {
            return Err(format!("e{m}: the None arm's break leaves another loop, e{}", t.0));
        }
    }
    Ok(())
}

const PATS: &[&str] = &["x", "(a, b)", "_", "Some(v)", "&x", "mut x"];
const HEADS: &[&str] = &["xs", "0..n", "v.iter()", "[1, 2, 3]"];
const BODIES: &[&str] = &["{}", "{ g(); }", "{ if c { break; } }", "{ continue; }"];

fn draw_for(tape: &Tape) -> String {
    let mut text = String::from("fn f() { ");
    let mut depth = 0;
    loop {
        if tape.coin("label") {
            text.push_str("'l: ");
        }
        text.push_str(&format!("for {} in {} ", PATS[tape.index(PATS.len(), "pat")], HEADS[tape.index(HEADS.len(), "head")]));
        depth += 1;
        if depth < 3 && tape.coin("nest") {
            text.push_str("{ ");
            continue;
        }
        text.push_str(BODIES[tape.index(BODIES.len(), "body")]);
        break;
    }
    for _ in 1..depth {
        text.push_str(" }");
    }
    text.push_str(" }");
    text
}

#[test]
fn the_oracle_catches_a_for_that_drops_the_break_on_none() {
    blaze_sim::control(Config::cases(64), Plant::Clean, Plant::ForDropsBreak, "does not leave its loop", |tape, p| {
        let text = draw_for(tape);
        plant::with(p, || {
            let l = body(&text);
            for_leaves_on_none(&l.view()).map_err(|why| Broke::Oracle(format!("{text}: {why}")))
        })
    });
}

/// `where const { COND }` is its own predicate, its condition an anonymous constant; never
/// dropped (an item would hold without its condition).
#[test]
fn a_where_const_condition_is_a_predicate() {
    let text = "impl<T> Tr for T where const { false } {}";
    let l = signature(text);
    let v = l.view();
    let rows = v.rows(v.list(crate::columns::head::WHERE)).expect("where rows");
    assert_eq!(rows.len(), 1, "{}", dump_of(&l));
    let Ok(WherePred::Const { cond }) = WherePred::decode(rows[0]) else { panic!("{}", dump_of(&l)) };
    let r = v.const_range(cond).expect("its range");
    assert_eq!(v.text_at(r).expect("its text"), "const { false }");
    assert!(dump_of(&l).contains("(const-pred const { false })"), "{}", dump_of(&l));
}

/// `where for<F in fields(T)> F: FieldCodec + Copy` lowers to `WherePred::ForFields` with exact
/// `param`, `container`, `subject`, and `bounds`.
#[test]
fn a_where_for_fields_predicate_lowers_with_container_subject_and_bounds() {
    let text = "fn to_json<T>(v: &T, out: &mut Buf) where for<F in fields(T)> F: FieldCodec + Copy {}";
    let l = signature(text);
    let v = l.view();
    assert!(v.diags().next().is_none(), "unexpected diagnostics: {}", dump_of(&l));
    let rows = v.rows(v.list(crate::columns::head::WHERE)).expect("where rows");
    assert_eq!(rows.len(), 1, "{}", dump_of(&l));
    let Ok(WherePred::ForFields { param, container, subject, bounds }) = WherePred::decode(rows[0]) else {
        panic!("{}", dump_of(&l))
    };
    assert_eq!(v.text_at(v.name_range(param).expect("param range")).expect("param text"), "F");
    assert_eq!(v.text_at(v.type_range(container).expect("container range")).expect("container text"), "T");
    assert_eq!(v.text_at(v.type_range(subject).expect("subject range")).expect("subject text"), "F");
    let bound_rows = v.rows(bounds).expect("bound rows");
    assert_eq!(bound_rows.len(), 2, "{}", dump_of(&l));
    let Ok(Bound::Trait { ty: b0, .. }) = Bound::decode(bound_rows[0]) else { panic!("{}", dump_of(&l)) };
    let Ok(Bound::Trait { ty: b1, .. }) = Bound::decode(bound_rows[1]) else { panic!("{}", dump_of(&l)) };
    assert_eq!(v.text_at(v.type_range(b0).expect("b0 range")).expect("b0 text"), "FieldCodec");
    assert_eq!(v.text_at(v.type_range(b1).expect("b1 range")).expect("b1 text"), "Copy");
    assert!(dump_of(&l).contains("(for-fields-pred F"), "{}", dump_of(&l));

    // Also works on impl with generic trait args & compound container types,
    // and body lowering skips the where clause cleanly.
    let impl_l = signature("impl<T> FieldCodec for T where for<F in fields(Foo<T>)> F: FieldCodec<Buf> + Copy {}");
    let iv = impl_l.view();
    assert!(iv.diags().next().is_none(), "{}", dump_of(&impl_l));
    let irows = iv.rows(iv.list(crate::columns::head::WHERE)).expect("impl where rows");
    assert_eq!(irows.len(), 1);
    let Ok(WherePred::ForFields { param, container, subject, bounds }) = WherePred::decode(irows[0]) else {
        panic!("{}", dump_of(&impl_l))
    };
    assert_eq!(iv.text_at(iv.name_range(param).expect("param")).expect("text"), "F");
    assert_eq!(iv.text_at(iv.type_range(container).expect("container")).expect("text"), "Foo<T>");
    assert_eq!(iv.text_at(iv.type_range(subject).expect("subject")).expect("text"), "F");
    assert_eq!(iv.rows(bounds).expect("bounds").len(), 2);

    let body_l = body("fn to_json<T>(v: &T) -> u32 where for<F in fields(T)> F: FieldCodec + Copy { 42 }");
    assert!(body_l.view().diags().next().is_none(), "{}", dump_of(&body_l));

    // Unknown binder keyword (not `fields`) records a syntax diagnostic instead of `ForFields`.
    let bad_l = signature("fn f<T>() where for<F in other(T)> F: Copy {}");
    let bv = bad_l.view();
    assert!(bv.diags().next().is_some(), "expected diagnostic for `other(T)`: {}", dump_of(&bad_l));
    for &row in bv.rows(bv.list(crate::columns::head::WHERE)).expect("bad where rows") {
        assert!(!matches!(WherePred::decode(row), Ok(WherePred::ForFields { .. })), "{}", dump_of(&bad_l));
    }
}

/// A format spec's trait and the arguments its width and precision name.
#[test]
fn format_specs_name_their_trait_and_counts() {
    use crate::typeck::{Count, fmt_spec};
    use blaze_typeck::FmtTrait as T;
    let cases: [(&str, T, Option<Count<'_>>, Option<Count<'_>>); 17] = [
        ("", T::Display, None, None),
        ("?", T::Debug, None, None),
        ("#x?", T::Debug, None, None),
        ("08x", T::LowerHex, None, None),
        (">8", T::Display, None, None),
        ("x>8X", T::UpperHex, None, None),
        ("+.3e", T::LowerExp, None, None),
        ("w$", T::Display, Some(Count::Name("w")), None),
        ("1$.prec$b", T::Binary, Some(Count::Index(1)), Some(Count::Name("prec"))),
        ("0$", T::Display, Some(Count::Index(0)), None),
        (".*", T::Display, None, Some(Count::Star)),
        ("-^#010.2p", T::Pointer, None, None),
        (r"\0<pad$", T::Display, Some(Count::Name("pad")), None),
        (r"\t>8", T::Display, None, None),
        (r"\x20^4", T::Display, None, None),
        (r"\u{0020}<10", T::Display, None, None),
        (r"\\<4", T::Display, None, None),
    ];
    for (spec, t, width, precision) in cases {
        let s = fmt_spec(spec).unwrap_or_else(|| panic!("{spec:?} is a spec"));
        assert_eq!((s.trait_, s.width, s.precision), (t, width, precision), "{spec:?}");
    }
    for bad in ["y", ".x", "?x"] {
        assert!(fmt_spec(bad).is_none(), "{bad:?}");
    }
}

/// `format_args!` converts to one node: its arguments, and per placeholder its trait and the
/// `usize` counts its spec names.
#[test]
fn format_args_converts_with_its_uses() {
    use crate::typeck::{Refused, Types, to_typeck};
    use blaze_typeck::{FmtTrait as T, FmtUse};
    struct Infer;
    impl Types for Infer {
        fn ty(&mut self, _: &View<'_>, _: TypeId, tys: &mut blaze_typeck::PortableTys<'_>) -> Result<blaze_typeck::PTy, Refused> {
            tys.intern(blaze_typeck::PNode::Infer).map_err(Refused::Check)
        }
        fn const_arg(&mut self, view: &View<'_>, c: ConstIdx, _: &mut blaze_typeck::PortableTys<'_>) -> Result<blaze_typeck::PTy, Refused> {
            Err(crate::typeck::no_const_arg(view, c))
        }
        fn repeat_len(&mut self, _: &View<'_>, _: ExprId) -> Result<u64, Refused> {
            Ok(0)
        }
    }
    let l = body("fn f(x: u8, w: usize) { format_args!(\"{x:>w$} {:?} {:.*} {0:#x}\", 1, 2, 3); }");
    let mut tys = blaze_typeck::PortableTys::new_in(blaze_own::testing::heap().alloc());
    let b = to_typeck(&l.view(), blaze_typeck::ItemKey(0), &mut tys, &mut Infer, blaze_own::testing::heap().alloc()).expect("it converts");
    // Arguments: 1, 2, 3 written, then w and x captured in the order the template reads them
    // (`w$` before the placeholder's own `x`): w is 3, x is 4.
    let uses: StdVec<FmtUse> = b.fmt_uses.iter().copied().collect();
    let want = [
        FmtUse { arg: 3, trait_: T::Count },
        FmtUse { arg: 4, trait_: T::Display },
        FmtUse { arg: 0, trait_: T::Debug },
        FmtUse { arg: 1, trait_: T::Count },
        FmtUse { arg: 2, trait_: T::Display },
        FmtUse { arg: 0, trait_: T::LowerHex },
    ];
    assert_eq!(uses, want);
    let l = body("fn f(x: u8) { format_args!(\"{x:.*}\", 1, 2); }");
    let mut tys = blaze_typeck::PortableTys::new_in(blaze_own::testing::heap().alloc());
    let refused = to_typeck(&l.view(), blaze_typeck::ItemKey(0), &mut tys, &mut Infer, blaze_own::testing::heap().alloc()).map(|_| ());
    assert!(matches!(refused, Err(Refused::Form { what: "`.*` after a named or numbered argument", .. })), "{refused:?}");
}

/// A doc comment on a field or variant is an attribute, never an anonymous constant (the
/// consteval census found 1118 of them read as one); a real default or discriminant still is.
#[test]
fn a_doc_comment_is_no_anonymous_constant() {
    for text in ["struct S { /// Frames a second.\n rate: u32 }", "enum E { /// doc\n A }"] {
        let l = signature(text);
        assert_eq!(l.view().consts().count(), 0, "{text}");
    }
    for text in ["struct S { /// doc\n rate: u32 = 3 }", "enum E { /// doc\n A = 1 }"] {
        let l = signature(text);
        let v = l.view();
        let consts: StdVec<&str> = v.consts().map(|c| v.text_at(c).expect("the const's text")).collect();
        assert_eq!(consts.len(), 1, "{text}: {consts:?}");
        assert!(!consts[0].contains("doc"), "{text}: {consts:?}");
    }
}

/// `..` in a tuple, tuple-struct or struct pattern is its list's rest, so the conversion takes
/// it (tempo's census: 89 bodies stopped at "a rest pattern" on `S { a, .. }`); a slice's
/// `..` is still refused, by the slice.
#[test]
fn a_rest_in_a_tuple_or_struct_pattern_converts() {
    use crate::typeck::{Refused, Types, to_typeck};
    struct NoTypes;
    impl Types for NoTypes {
        fn ty(&mut self, _: &View<'_>, _: TypeId, _: &mut blaze_typeck::PortableTys<'_>) -> Result<blaze_typeck::PTy, Refused> {
            Err(Refused::Form { what: "a written type", range: Default::default() })
        }
        fn const_arg(&mut self, view: &View<'_>, c: ConstIdx, _: &mut blaze_typeck::PortableTys<'_>) -> Result<blaze_typeck::PTy, Refused> {
            Err(crate::typeck::no_const_arg(view, c))
        }
        fn repeat_len(&mut self, _: &View<'_>, _: ExprId) -> Result<u64, Refused> {
            Err(Refused::Form { what: "a repeat length", range: Default::default() })
        }
    }
    let convert = |text: &str| {
        let l = body(text);
        let mut tys = blaze_typeck::PortableTys::new_in(blaze_own::testing::heap().alloc());
        to_typeck(&l.view(), blaze_typeck::ItemKey(0), &mut tys, &mut NoTypes, blaze_own::testing::heap().alloc()).map(|_| ())
    };
    // A slice's `..` converts too, at its list's `rest` (typeck_tests' `slice_patterns_with_rest`).
    for text in [
        "fn f() { let (a, ..) = g(); }",
        "fn f() { let S(a, ..) = g(); }",
        "fn f() { let S { a, .. } = g(); }",
        "fn f() { let [a, ..] = g(); }",
    ] {
        assert_eq!(convert(text), Ok(()), "{text}");
    }
}

// ---------------------------------------------------------------------------------------------
// Identifier patterns

/// A module around the body: `MCall` a unit struct, `None` and `A`/`B` unit variants (the
/// prelude's, a glob's), `LIMIT` a constant, `ST` a static, `Tup` a tuple struct.
struct Module;

impl crate::ValueNames for Module {
    fn value_name(&mut self, name: &str) -> crate::ValueName {
        use crate::ValueName as V;
        match name {
            "MCall" => V::UnitStruct,
            "None" | "A" | "B" => V::UnitVariant,
            "LIMIT" => V::Const,
            "ST" => V::Static,
            "Tup" => V::TupleCtor,
            _ => V::Nothing,
        }
    }
}

fn body_in<'t>(text: &'t str, values: &mut dyn crate::ValueNames) -> Lowered<'static, 't> {
    match lower_body(text, Edition::E2024, &mut Unix, values, blaze_own::testing::heap().alloc()) {
        Ok(l) => l,
        Err(need) => panic!("{text}: needs {:?}", need.atoms),
    }
}

/// The Reference, "Identifier patterns": "Path patterns take precedence over identifier
/// patterns": an identifier pattern with no `ref`, `mut` or `@` that names a constant, a unit
/// struct or a unit variant in scope is a path pattern, and the arm's use of the name is that
/// path; "It is an error if identifier patterns ... shadow ... statics" and tuple structs or
/// tuple variants (rustc E0530), and a `ref`, `mut` or `@` binding of any of them is one too.
/// Each case: (body, name, binds, uses the binding, PatternShadows errors).
#[test]
fn identifier_patterns_are_paths_where_the_name_is_one() {
    let cases: [(&str, &str, usize, usize, usize); 11] = [
        ("fn f(x: MCall) -> MCall { match x { MCall => MCall } }", "MCall", 0, 0, 0),
        ("fn f(o: Option<u8>) -> u8 { match o { None => 0, Some(v) => v } }", "None", 0, 0, 0),
        ("fn f(e: E) -> u8 { match e { A => 1, B => 2 } }", "B", 0, 0, 0),
        ("fn f(n: u8) -> u8 { match n { LIMIT => 1, _ => 0 } }", "LIMIT", 0, 0, 0),
        ("fn f(n: u8) -> u8 { const LOCAL: u8 = 4; match n { LOCAL => 1, _ => 0 } }", "LOCAL", 0, 0, 0),
        ("fn f(x: &MCall) -> MCall { let MCall = x; MCall }", "MCall", 0, 0, 0),
        ("fn f(MCall: MCall) -> MCall { MCall }", "MCall", 0, 0, 0),
        ("fn f(n: u8) -> u8 { match n { other => other } }", "other", 1, 1, 0),
        ("fn f(x: MCall) -> u8 { match x { ref MCall => 0 } }", "MCall", 1, 0, 1),
        ("fn f(n: u8) -> u8 { match n { ST => 0, _ => 1 } }", "ST", 1, 0, 1),
        ("fn f(t: Tup) -> u8 { match t { Tup => 0 } }", "Tup", 1, 0, 1),
    ];
    let mut wrong = StdVec::new();
    for (text, name, want_binds, want_uses, want_errors) in cases {
        let l = body_in(text, &mut Module);
        let v = l.view();
        let bound = binds(&v, name);
        // A use of a name made a path pattern would point at a non-binding: counted as a use.
        let uses = locals(&v).iter().filter(|p| bound.contains(p) || !matches!(v.pat(**p), Ok(Pat::Bind { .. }))).count();
        let errors = v.diags().filter(|d| matches!(d, Ok(d) if d.kind == DiagKind::PatternShadows)).count();
        let paths = (0..v.pats.len() as u32).filter(|p| matches!(v.pat(PatId(*p)), Ok(Pat::Path(_)))).count();
        let got = (bound.len(), uses, errors);
        std::eprintln!("CASE {text}: binds {}, uses of the binding {uses}, PatternShadows {errors}, path patterns {paths}", bound.len());
        if got != (want_binds, want_uses, want_errors) {
            wrong.push(format!("{text}: got {got:?}, want {:?}", (want_binds, want_uses, want_errors)));
        }
    }
    assert!(wrong.is_empty(), "identifier patterns lowered wrong:\n{}", wrong.join("\n"));
}

/// A module whose `LIMIT` is a constant or not, as a test asks.
struct Limit(bool);

impl crate::ValueNames for Limit {
    fn value_name(&mut self, name: &str) -> crate::ValueName {
        if self.0 && name == "LIMIT" { crate::ValueName::Const } else { crate::ValueName::Nothing }
    }
}

/// Each module answer is in the record's read list: lowered while `LIMIT` names nothing, the
/// body binds it; once `LIMIT` is a constant the read list no longer holds, and the body
/// lowered again holds a path pattern and no binding.
#[test]
fn a_binding_that_becomes_a_constant_is_lowered_again() {
    let text = "fn f(n: u8) -> u8 { match n { LIMIT => LIMIT } }";
    let before = body_in(text, &mut Limit(false));
    let v = before.view();
    assert_eq!(binds(&v, "LIMIT").len(), 1, "no constant: a binding");
    assert_eq!(crate::value_reads_hold(&v, &mut Limit(false)), Ok(true), "the same world: the record holds");
    assert_eq!(crate::value_reads_hold(&v, &mut Limit(true)), Ok(false), "`LIMIT` became a constant: lowered again");
    let after = body_in(text, &mut Limit(true));
    let v = after.view();
    assert_eq!(binds(&v, "LIMIT").len(), 0, "a constant: no binding");
    let paths = (0..v.pats.len() as u32).filter(|p| matches!(v.pat(PatId(*p)), Ok(Pat::Path(_)))).count();
    assert_eq!(paths, 1, "a path pattern");
    // `match n` is the one local left; the arm's `LIMIT` is the constant's path.
    assert!(locals(&v).iter().all(|p| matches!(v.pat(*p), Ok(Pat::Bind { .. }))), "every local is a binding");
    assert_eq!(locals(&v).len(), 1, "`n` alone: the arm's `LIMIT` is no local");
    assert_eq!(crate::value_reads_hold(&v, &mut Limit(true)), Ok(true));
}

#[test]
fn uniq_and_record_named_args_with_defaults_lower_cleanly() {
    let h = blaze_own::testing::heap();
    let alloc = h.alloc();
    let exts = parser::Extensions::UNIQ.with(parser::Extensions::RECORDS);

    // 1. Signature with `&uniq` and record parameter carrying defaults (`= 0`, `= false`).
    let sig_text = "fn obj_row(ui: &uniq UiWorld, p: { name: &str, depth: u32 = 0, open: bool = false }) -> u32;";
    let sig = crate::lower_signature_with_extensions(sig_text, Edition::E2024, exts, &mut Unix, alloc)
        .expect("signature lowers with UNIQ + RECORDS");
    let sv = sig.view();
    assert!(sv.unhandled.is_empty(), "unhandled forms:\n{}", dump_of(&sig));
    assert!(sv.diags.is_empty(), "diagnostics:\n{}", dump_of(&sig));

    // Verify `&uniq UiWorld` lowered to `TypeRef::Ref { mutbl: Mutbl::Mut, .. }`
    let has_mut_ref = (0..sv.types.len() as u32)
        .any(|i| matches!(sv.ty(TypeId(i)), Ok(TypeRef::Ref { mutbl: Mutbl::Mut, .. })));
    assert!(has_mut_ref, "expected &uniq UiWorld to lower as Mutbl::Mut ref:\n{}", dump_of(&sig));

    // Verify `{ name: &str, depth: u32 = 0, open: bool = false }` lowered to `TypeRef::Record` with 3 fields and 2 defaults.
    let rec_fields = (0..sv.types.len() as u32)
        .find_map(|i| match sv.ty(TypeId(i)) {
            Ok(TypeRef::Record(l)) => Some(l),
            _ => None,
        })
        .expect("expected TypeRef::Record");
    assert_eq!(rec_fields.len, 3);
    let rows = sv.rows(rec_fields).expect("record field rows");
    let f0 = Field::decode(rows[0]).expect("field 0");
    let f1 = Field::decode(rows[1]).expect("field 1");
    let f2 = Field::decode(rows[2]).expect("field 2");
    assert!(f0.default.is_none(), "`name` has no default");
    assert!(f1.default.is_some(), "`depth` has default `0`");
    assert!(f2.default.is_some(), "`open` has default `false`");

    // 2. Body with `&uniq self`, `&uniq x`, `ref uniq`, `&uniq pat`, record literal with `..`, and record pattern.
    let body_text = "fn demo(&uniq self, p: { name: &str, depth: u32 = 0, open: bool = false }) { let { name, depth, .. } = p; let mut x = 1; let r = &uniq x; let ref uniq y = x; let &uniq z = r; call(&uniq x, { name: name, depth: depth, .. }); }";
    let lowered = crate::lower_body_with_extensions(body_text, Edition::E2024, exts, &mut Unix, &mut crate::NoModule, alloc)
        .expect("body lowers with UNIQ + RECORDS");
    let bv = lowered.view();
    assert!(bv.unhandled.is_empty(), "unhandled forms:\n{}", dump_of(&lowered));
    assert!(bv.diags.is_empty(), "diagnostics:\n{}", dump_of(&lowered));
    let has_rec_expr = (0..bv.exprs.len() as u32)
        .any(|i| matches!(bv.expr(ExprId(i)), Ok(Expr::Record { base: StructBase::Defaults, .. })));
    assert!(has_rec_expr, "expected Expr::Record with Defaults:\n{}", dump_of(&lowered));
    let has_rec_pat = (0..bv.pats.len() as u32)
        .any(|i| matches!(bv.pat(PatId(i)), Ok(Pat::Record { rest: true, .. })));
    assert!(has_rec_pat, "expected Pat::Record with rest:\n{}", dump_of(&lowered));

    // Also verify all-defaults `{ .. }` literal lowers cleanly as `Expr::Record { fields: empty, base: Defaults }`.
    let all_def_body = "fn call_defaults() { open(\"p\", { .. }); }";
    let lowered_def = crate::lower_body_with_extensions(all_def_body, Edition::E2024, exts, &mut Unix, &mut crate::NoModule, alloc)
        .expect("all-defaults `{ .. }` lowers");
    let dv = lowered_def.view();
    assert!(dv.unhandled.is_empty(), "unhandled:\n{}", dump_of(&lowered_def));
    assert!(dv.diags.is_empty(), "diags:\n{}", dump_of(&lowered_def));
    assert!(
        (0..dv.exprs.len() as u32)
            .any(|i| matches!(dv.expr(ExprId(i)), Ok(Expr::Record { fields, base: StructBase::Defaults }) if fields.len == 0)),
        "expected empty Expr::Record with Defaults:\n{}",
        dump_of(&lowered_def)
    );
}

#[test]
fn inline_for_lowers_without_into_iter_desugaring() {
    let h = blaze_own::testing::heap();
    let alloc = h.alloc();
    let exts = parser::Extensions::RECORDS;
    let src = "fn demo(r: { a: u32, b: i32 }) { inline for f in r { use_field(f); } inline for (k, v) in &r { inspect(k, v); } }";
    let lowered = crate::lower_body_with_extensions(src, Edition::E2024, exts, &mut Unix, &mut crate::NoModule, alloc)
        .expect("inline for lowers");
    let v = lowered.view();
    assert!(v.unhandled.is_empty(), "unhandled:\n{}", dump_of(&lowered));
    assert!(v.diags.is_empty(), "diags:\n{}", dump_of(&lowered));
    assert_eq!(v.langs().count(), 0, "inline for must not desugar to IntoIterator lang items");
    let inline_count = (0..v.exprs.len() as u32)
        .filter(|&i| matches!(v.expr(ExprId(i)), Ok(Expr::InlineFor { .. })))
        .count();
    assert_eq!(inline_count, 2, "expected 2 Expr::InlineFor nodes:\n{}", dump_of(&lowered));
}

#[test]
fn for_const_fields_of_and_reflected_field_lower_distinct_from_index() {
    let h = blaze_own::testing::heap();
    let alloc = h.alloc();
    let src = "fn demo<T>(x: &mut T, y: &(T, u32), arr: &[u32; 2]) {
    for const f in fields_of::<T>() {
        let _ = x.[f];
        let _ = &mut x.[f];
        let _ = y.0.[f];
        let _ = arr[0];
    }
    for const f in bstd::reflect::fields_of::<T>() { let _ = f; }
    for const f in ::core::reflect::fields_of::<T>() { let _ = f; }
    for const f in fields::<T>() { let _ = f; }
}";
    let lowered = crate::lower_body(src, Edition::E2024, &mut Unix, &mut crate::NoModule, alloc)
        .expect("for const + x.[f] lowers");
    let v = lowered.view();
    assert!(v.unhandled.is_empty(), "unhandled:\n{}", dump_of(&lowered));
    assert!(v.diags.is_empty(), "diags:\n{}", dump_of(&lowered));
    assert_eq!(v.langs().count(), 0, "for const must not desugar to IntoIterator");
    let inline_count = (0..v.exprs.len() as u32)
        .filter(|&i| matches!(v.expr(ExprId(i)), Ok(Expr::InlineFor { .. })))
        .count();
    let reflected_count = (0..v.exprs.len() as u32)
        .filter(|&i| matches!(v.expr(ExprId(i)), Ok(Expr::ReflectedField { .. })))
        .count();
    let index_count = (0..v.exprs.len() as u32)
        .filter(|&i| matches!(v.expr(ExprId(i)), Ok(Expr::Index { .. })))
        .count();
    assert_eq!(inline_count, 4, "expected 4 Expr::InlineFor nodes:\n{}", dump_of(&lowered));
    assert_eq!(reflected_count, 3, "expected 3 Expr::ReflectedField nodes (including y.0.[f]):\n{}", dump_of(&lowered));
    assert_eq!(index_count, 1, "expected 1 plain Expr::Index node (`arr[0]`):\n{}", dump_of(&lowered));

    struct DummyTypes;
    impl crate::typeck::Types for DummyTypes {
        fn ty(
            &mut self,
            _view: &View<'_>,
            _t: TypeId,
            tys: &mut blaze_typeck::PortableTys<'_>,
        ) -> Result<blaze_typeck::PTy, crate::typeck::Refused> {
            tys.intern(blaze_typeck::PNode::Param(0)).map_err(crate::typeck::Refused::Check)
        }
        fn repeat_len(&mut self, _view: &View<'_>, _len: ExprId) -> Result<u64, crate::typeck::Refused> {
            Ok(0)
        }
        fn const_arg(
            &mut self,
            view: &View<'_>,
            c: crate::ConstIdx,
            _tys: &mut blaze_typeck::PortableTys<'_>,
        ) -> Result<blaze_typeck::PTy, crate::typeck::Refused> {
            Err(crate::typeck::no_const_arg(view, c))
        }
    }

    let mut tys = blaze_typeck::PortableTys::new_in(alloc);
    let mut dt = DummyTypes;
    let tb = crate::typeck::to_typeck(&v, blaze_typeck::ItemKey(1), &mut tys, &mut dt, alloc)
        .expect("to_typeck accepts for const + fields_of + x.[f]");
    assert_eq!(tb.inline_fors.len(), 4);
    for site in tb.inline_fors.iter() {
        assert!(
            matches!(site.kind, crate::typeck::InlineForKind::Fields { .. }),
            "expected InlineForKind::Fields, got {:?}",
            site.kind
        );
    }

    // Stray `x.[f]` outside any `for const` / `inline for` loop is explicitly refused.
    let bad_src = "fn stray(x: u32, f: u32) { let _ = x.[f]; }";
    let bad_lowered = crate::lower_body(bad_src, Edition::E2024, &mut Unix, &mut crate::NoModule, alloc)
        .expect("stray x.[f] lowers to ReflectedField");
    let bad_v = bad_lowered.view();
    let mut bad_tys = blaze_typeck::PortableTys::new_in(alloc);
    let mut bad_dt = DummyTypes;
    let err = crate::typeck::to_typeck(&bad_v, blaze_typeck::ItemKey(2), &mut bad_tys, &mut bad_dt, alloc);
    assert!(err.is_err(), "stray x.[f] outside for const must be refused");
}

#[test]
fn error_unions_and_typed_binding_patterns_lower_cleanly() {
    let h = blaze_own::testing::heap();
    let alloc = h.alloc();
    let exts = parser::Extensions::ERROR_UNIONS;

    // 1. Signature with union type `OutError | FsError | Stopped` lowers to `TypeRef::Union` with 3 members.
    let sig_text = "fn load() -> Result<(), OutError | FsError | Stopped>;";
    let sig = crate::lower_signature_with_extensions(sig_text, Edition::E2024, exts, &mut Unix, alloc)
        .expect("union signature lowers");
    let sv = sig.view();
    assert!(sv.unhandled.is_empty(), "unhandled:\n{}", dump_of(&sig));
    assert!(sv.diags.is_empty(), "diags:\n{}", dump_of(&sig));
    let union_members = (0..sv.types.len() as u32)
        .find_map(|i| match sv.ty(TypeId(i)) {
            Ok(TypeRef::Union(l)) => Some(l),
            _ => None,
        })
        .expect("expected TypeRef::Union");
    assert_eq!(union_members.len, 3);

    // 2. Typed binding patterns `Err(e: FsError)` and `Err(_: Stopped)` parse and lower cleanly with 0 errors.
    let body_text = "fn handle(res: Result<(), FsError | Stopped>) { let x: u32 = 1; match res { Ok(()) => {} Err(e: FsError) => { let _ = e; } Err(_: Stopped) => {} } }";
    let lowered = crate::lower_body_with_extensions(body_text, Edition::E2024, exts, &mut Unix, &mut crate::NoModule, alloc)
        .expect("typed binding pattern lowers");
    let bv = lowered.view();
    assert!(bv.unhandled.is_empty(), "unhandled:\n{}", dump_of(&lowered));
    assert!(bv.diags.is_empty(), "diags:\n{}", dump_of(&lowered));

    // 3. `Result<Row, FsError | Stopped>` and `Result<Row, _>` lower cleanly with 0 unhandled nodes.
    let result_sig = "fn load(p: &Path) -> Result<Row, FsError | Stopped>;";
    let rsig = crate::lower_signature_with_extensions(result_sig, Edition::E2024, exts, &mut Unix, alloc)
        .expect("Result<T, E1 | E2> signature lowers");
    let rsv = rsig.view();
    assert!(rsv.unhandled.is_empty(), "unhandled:\n{}", dump_of(&rsig));
    assert!(rsv.diags.is_empty(), "diags:\n{}", dump_of(&rsig));
    assert!(
        (0..rsv.types.len() as u32).any(|i| matches!(rsv.ty(TypeId(i)), Ok(TypeRef::Union(l)) if l.len == 2)),
        "expected TypeRef::Union(2) in Result<Row, FsError | Stopped>:\n{}",
        dump_of(&rsig)
    );

    let infer_sig = "fn helper() -> Result<Row, _>;";
    let isig = crate::lower_signature_with_extensions(infer_sig, Edition::E2024, exts, &mut Unix, alloc)
        .expect("Result<T, _> signature lowers");
    let isv = isig.view();
    assert!(isv.unhandled.is_empty(), "unhandled:\n{}", dump_of(&isig));
    assert!(isv.diags.is_empty(), "diags:\n{}", dump_of(&isig));
    assert!(
        (0..isv.types.len() as u32).any(|i| matches!(isv.ty(TypeId(i)), Ok(TypeRef::Infer))),
        "expected TypeRef::Infer in Result<Row, _>:\n{}",
        dump_of(&isig)
    );
}

#[test]
fn record_type_spread_lowers_cleanly() {
    let alloc = blaze_own::testing::heap().alloc();
    let exts = parser::Extensions::RECORDS;

    let actor_src = "type Actor = { ..Transform, hp: u32 = 100 };";
    let actor = crate::lower_signature_with_extensions(actor_src, Edition::E2024, exts, &mut Unix, alloc)
        .expect("Actor spread alias lowers");
    let av = actor.view();
    assert!(av.unhandled.is_empty(), "unhandled:\n{}", dump_of(&actor));
    assert!(av.diags.is_empty(), "diags:\n{}", dump_of(&actor));
    let actor_fields = (0..av.types.len() as u32)
        .find_map(|i| match av.ty(TypeId(i)) {
            Ok(TypeRef::Record(l)) => Some(l),
            _ => None,
        })
        .expect("expected TypeRef::Record for Actor");
    assert_eq!(actor_fields.len, 2);
    let arows = av.rows(actor_fields).expect("Actor field rows");
    let af0 = Field::decode(arows[0]).expect("spread field");
    let af1 = Field::decode(arows[1]).expect("hp field");
    assert!(af0.name.is_none(), "spread `..Transform` must have name: None");
    assert!(af0.default.is_none(), "spread `..Transform` must have default: None");
    assert_eq!(av.text_at(av.type_range(af0.ty).expect("spread ty range")).expect("spread ty text").trim(), "Transform");
    assert_eq!(av.name_text(af1.name.expect("hp name")).expect("hp name text"), "hp");
    assert!(af1.default.is_some(), "`hp` must keep its default `100`");

    let boss_src = "type Boss = { ..Actor, ..Combat, hp: u32 = 500, shield: u32 = 50 };";
    let boss = crate::lower_signature_with_extensions(boss_src, Edition::E2024, exts, &mut Unix, alloc)
        .expect("Boss multi-spread alias lowers");
    let bv = boss.view();
    assert!(bv.unhandled.is_empty(), "unhandled:\n{}", dump_of(&boss));
    assert!(bv.diags.is_empty(), "diags:\n{}", dump_of(&boss));
    let boss_fields = (0..bv.types.len() as u32)
        .find_map(|i| match bv.ty(TypeId(i)) {
            Ok(TypeRef::Record(l)) => Some(l),
            _ => None,
        })
        .expect("expected TypeRef::Record for Boss");
    assert_eq!(boss_fields.len, 4);
    let brows = bv.rows(boss_fields).expect("Boss field rows");
    assert!(Field::decode(brows[0]).expect("f0").name.is_none());
    assert!(Field::decode(brows[1]).expect("f1").name.is_none());
    assert!(Field::decode(brows[2]).expect("f2").name.is_some());
    assert!(Field::decode(brows[3]).expect("f3").name.is_some());

    // Generic argument starting with a spread: `Vec<{ ..Transform, hp: u32 }>`.
    let generic_src = "fn list(xs: Vec<{ ..Transform, hp: u32 }>) -> u32;";
    let generic = crate::lower_signature_with_extensions(generic_src, Edition::E2024, exts, &mut Unix, alloc)
        .expect("generic arg spread lowers");
    let gv = generic.view();
    assert!(gv.unhandled.is_empty(), "unhandled:\n{}", dump_of(&generic));
    assert!(gv.diags.is_empty(), "diags:\n{}", dump_of(&generic));
    assert!(
        (0..gv.types.len() as u32).any(|i| matches!(gv.ty(TypeId(i)), Ok(TypeRef::Record(l)) if l.len == 2)),
        "expected TypeRef::Record(2) inside Vec<...>:\n{}",
        dump_of(&generic)
    );
}

/// Outer attributes attached to a literal expression (such as `zstd-sys`'s
/// `#[cfg(feature = "zdict_builder")] "zstd/lib/dictBuilder"` inside an array) must not be
/// included in `expr_range(e)`: every literal reader takes the token's text at that range.
#[test]
fn attributed_literal_expr_range_excludes_outer_attrs() {
    let text = r#"fn compile_zstd() {
    let _ = &[
        "zstd/lib/common",
        #[cfg(unix)]
        "zstd/lib/dictBuilder",
        #[cfg(windows)]
        "zstd/lib/legacy",
    ];
    let _ = #[allow(dead_code)] 42u32;
}"#;
    let lowered = body(text);
    let v = lowered.view();
    assert!(v.unhandled.is_empty(), "unhandled:\n{}", dump_of(&lowered));
    assert!(v.diags.is_empty(), "diags:\n{}", dump_of(&lowered));
    let mut lits = StdVec::new();
    for i in 0..v.exprs.len() as u32 {
        let id = ExprId(i);
        if matches!(v.expr(id), Ok(Expr::Lit(_))) {
            let r = v.expr_range(id).expect("literal range");
            lits.push(v.text_at(r).expect("literal text"));
        }
    }
    assert_eq!(lits, vec!["\"zstd/lib/common\"", "\"zstd/lib/dictBuilder\"", "42u32"]);
}

/// Rust 2015 anonymous trait method parameters (RFC 1685, e.g. `fxhash 0.2.1`'s
/// `fn hash_word(&mut self, Self);`) lower cleanly with `ty: Some(..), pat: None` in
/// `ItemContext::Trait` under `Edition::E2015`, while Rust 2018+ and `ItemContext::TopLevel`
/// still reject them with `DiagKind::Syntax` and `ty: None`.
#[test]
fn rust_2015_trait_anonymous_params_lower_in_trait_context_only() {
    let alloc = blaze_own::testing::heap().alloc();

    // Positive control: Rust 2015 + ItemContext::Trait on `fxhash` shape.
    let hw = "fn hash_word(&mut self, Self);";
    let low = crate::lower_signature_in_context(hw, Edition::E2015, crate::ItemContext::Trait, &mut Unix, alloc)
        .expect("2015 trait signature lowers");
    let v = low.view();
    assert!(v.unhandled.is_empty(), "unhandled:\n{}", dump_of(&low));
    assert!(v.diags.is_empty(), "diags:\n{}", dump_of(&low));
    let rows = v.rows(v.list(crate::head::PARAMS)).expect("params");
    assert_eq!(rows.len(), 2);
    let p0 = Param::decode(rows[0]).expect("p0");
    let p1 = Param::decode(rows[1]).expect("p1");
    assert_eq!(p0.self_kind, SelfKind::Ref(Mutbl::Mut));
    assert_eq!(p1.self_kind, SelfKind::No);
    assert!(p1.pat.is_none(), "anonymous param has no pattern");
    let ty1 = p1.ty.expect("anonymous param has a type");
    assert_eq!(v.text_at(v.type_range(ty1).expect("ty1 range")).expect("ty1 text").trim(), "Self");

    // Complex anonymous types + pattern parameters in Rust 2015 ItemContext::Trait.
    let complex = "fn more(&self, &[u8], &mut [u8], Option<fn(i32) -> bool>, (u32, u64), [u8; 4], #[allow(unused)] u32, x: u8, _: &u8);";
    let clow = crate::lower_signature_in_context(complex, Edition::E2015, crate::ItemContext::Trait, &mut Unix, alloc)
        .expect("2015 complex trait signature lowers");
    let cv = clow.view();
    assert!(cv.unhandled.is_empty(), "unhandled:\n{}", dump_of(&clow));
    assert!(cv.diags.is_empty(), "diags:\n{}", dump_of(&clow));
    let crows = cv.rows(cv.list(crate::head::PARAMS)).expect("complex params");
    assert_eq!(crows.len(), 9);
    for (i, &row) in crows.iter().enumerate().skip(1) {
        let p = Param::decode(row).expect("param");
        assert!(p.ty.is_some(), "param {i} must have a type");
        if i <= 6 {
            assert!(p.pat.is_none(), "anonymous param {i} must have pat == None");
        } else {
            assert!(p.pat.is_some(), "named param {i} must have pat == Some");
        }
    }

    let pats = "fn pats(&self, (a, b): (u32, u64), ref x: u32) {}";
    let plow = crate::lower_signature_in_context(pats, Edition::E2015, crate::ItemContext::Trait, &mut Unix, alloc)
        .expect("2015 trait pattern params lower");
    let pv = plow.view();
    assert!(pv.diags.is_empty(), "diags:\n{}", dump_of(&plow));
    let prows = pv.rows(pv.list(crate::head::PARAMS)).expect("pat params");
    assert_eq!(prows.len(), 3);
    for &row in &prows[1..] {
        let p = Param::decode(row).expect("pat param");
        assert!(p.pat.is_some() && p.ty.is_some(), "pattern param needs both pat and ty");
    }

    // Negative controls: Rust 2018+ in ItemContext::Trait and Rust 2015 in ItemContext::TopLevel.
    for (edition, ctx) in [
        (Edition::E2018, crate::ItemContext::Trait),
        (Edition::E2021, crate::ItemContext::Trait),
        (Edition::E2024, crate::ItemContext::Trait),
        (Edition::E2015, crate::ItemContext::TopLevel),
    ] {
        let bad = crate::lower_signature_in_context(hw, edition, ctx, &mut Unix, alloc)
            .expect("lowering completes with syntax diag");
        let bv = bad.view();
        assert!(
            bv.diags().any(|d| d.is_ok_and(|d| d.kind == DiagKind::Syntax)),
            "{edition:?} {ctx:?} must emit DiagKind::Syntax",
        );
        let brows = bv.rows(bv.list(crate::head::PARAMS)).expect("bad params");
        let bp1 = Param::decode(brows[1]).expect("bp1");
        assert!(bp1.ty.is_none(), "{edition:?} {ctx:?} must not parse `Self` as a type");
    }

    // Key separation (Rule 21): signature_key and body_key distinguish ItemContext.
    assert_ne!(
        crate::signature_key(hw, Edition::E2015, false, crate::ItemContext::Trait),
        crate::signature_key(hw, Edition::E2015, false, crate::ItemContext::TopLevel),
    );
    assert_ne!(
        crate::body_key(pats, Edition::E2015, crate::ItemContext::Trait),
        crate::body_key(pats, Edition::E2015, crate::ItemContext::TopLevel),
    );
}

/// Regression for `starlark_map-0.14.2/src/vec_map/simd.rs:30-47` (`find_hash_in_array`):
/// RFC 2523 `#[cfg(version("1.76"))]` / `#[cfg(not(version("1.76")))]` predicates lower cleanly
/// against `blaze_pins::RUSTC_RELEASE_TRIPLE` (both when active under `#[cfg(rust_nightly)]` and
/// when stripped inside a disabled `#[cfg(rust_nightly)]` block), while malformed predicates
/// (`version(123)`, `version()`, `version("1.76", "1.77")`, `unknown_call("foo")`) still emit
struct CfgVersionNightly {
    nightly: bool,
    cfg_version: bool,
}

impl Cfg for CfgVersionNightly {
    fn atom(&mut self, name: &str, value: Option<&str>) -> CfgAnswer {
        match (name, value) {
            ("rust_nightly", None) => {
                if self.nightly {
                    CfgAnswer::Yes
                } else {
                    CfgAnswer::No
                }
            }
            _ => CfgAnswer::No,
        }
    }
    fn cfg_version_enabled(&self) -> bool {
        self.cfg_version
    }
}

fn collect_kept_items<'a>(v: &View<'a>, out: &mut blaze_own::cap::Vec<&'a str>) using alloc: blaze_own::Alloc<'_> {
    for s in 0..v.scopes.len() {
        let scope = v.scope(ScopeId(s as u32)).expect("scope");
        for i in scope.items.start..scope.items.start + scope.items.len {
            let row = v.row(RowIdx(i)).expect("local item row");
            let item = v.local_item(row).expect("local item");
            out.push(v.text_at(item.range).expect("item text").trim());
        }
    }
}

fn body_ver(text: &str) -> Lowered<'static, '_> {
    lower_body(
        text,
        Edition::E2024,
        &mut CfgVersionNightly { nightly: true, cfg_version: true },
        &mut crate::NoModule,
        blaze_own::testing::heap().alloc(),
    )
    .expect("lower with cfg_version")
}

fn sig_ver(text: &str) -> Lowered<'static, '_> {
    lower_signature(
        text,
        Edition::E2024,
        &mut CfgVersionNightly { nightly: true, cfg_version: true },
        blaze_own::testing::heap().alloc(),
    )
    .expect("sig with cfg_version")
}

/// `DiagKind::Syntax` when active.
#[test]
fn cfg_version_predicate_and_starlark_map_simd_pattern() {
    let simd_fn = r#"#[inline]
pub(crate) fn find_hash_in_array(array: &[u32], hash: u32) -> Option<usize> {
    #[cfg(rust_nightly)]
    unsafe {
        #[cfg(version("1.76"))]
        use std::simd::cmp::SimdPartialEq;
        use std::simd::*;
        type T = Simd<u32, 4>;
        #[cfg(version("1.76"))]
        const LANES: usize = T::LEN;
        #[cfg(not(version("1.76")))]
        const LANES: usize = T::LANES;
        let _ = (array, hash, LANES);
        None
    }
    #[cfg(not(rust_nightly))]
    {
        let _ = (array, hash);
        None
    }
}"#;

    let test_alloc = blaze_own::testing::heap().alloc();

    // 1. Active `rust_nightly` + `#![feature(cfg_version)]`: `version("1.76")` holds on pinned
    //    nightly, so `SimdPartialEq` and `const LANES: usize = T::LEN;` are kept while
    //    `const LANES: usize = T::LANES;` is stripped.
    let active = lower_body(
        simd_fn,
        Edition::E2021,
        &mut CfgVersionNightly { nightly: true, cfg_version: true },
        &mut crate::NoModule,
        test_alloc,
    )
    .expect("active nightly simd fn lowers");
    let av = active.view();
    assert!(av.diags.is_empty(), "active diags:\n{}", dump_of(&active));
    assert!(av.unhandled.is_empty(), "active unhandled:\n{}", dump_of(&active));
    let mut active_items = blaze_own::LinearGuard::new(
        blaze_own::cap::Vec::new(),
        move |v: blaze_own::cap::Vec<&str>| with alloc = test_alloc { v.free() },
    );
    with alloc = test_alloc { collect_kept_items(&av, &mut active_items) };
    assert!(
        active_items.iter().any(|it| it.contains("use std::simd::cmp::SimdPartialEq;")),
        "expected SimdPartialEq import to be kept: {:?}",
        active_items.as_slice(),
    );
    assert!(
        active_items.iter().any(|it| it.contains("const LANES: usize = T::LEN;")),
        "expected T::LEN const to be kept: {:?}",
        active_items.as_slice(),
    );
    assert!(
        !active_items.iter().any(|it| it.contains("const LANES: usize = T::LANES;")),
        "expected T::LANES const to be stripped: {:?}",
        active_items.as_slice(),
    );

    // 2. Disabled `rust_nightly` (AND `cfg_version: false`, matching stable `starlark_map`):
    //    the entire `unsafe { ... }` block is stripped before inner `version(..)` predicates are
    //    evaluated or feature-gate-checked!
    let disabled = lower_body(
        simd_fn,
        Edition::E2021,
        &mut CfgVersionNightly { nightly: false, cfg_version: false },
        &mut crate::NoModule,
        test_alloc,
    )
    .expect("disabled nightly simd fn lowers");
    let dv = disabled.view();
    assert!(dv.diags.is_empty(), "disabled diags:\n{}", dump_of(&disabled));
    assert!(dv.unhandled.is_empty(), "disabled unhandled:\n{}", dump_of(&disabled));
    let mut disabled_items = blaze_own::LinearGuard::new(
        blaze_own::cap::Vec::new(),
        move |v: blaze_own::cap::Vec<&str>| with alloc = test_alloc { v.free() },
    );
    with alloc = test_alloc { collect_kept_items(&dv, &mut disabled_items) };
    assert!(disabled_items.is_empty(), "disabled block must leave no local items");

    let disabled_with_bad_inner = r#"fn f() -> u32 {
        #[cfg(rust_nightly)]
        unsafe {
            #[cfg(bad_unknown(123))]
            const X: u32 = 1;
            X
        }
        #[cfg(not(rust_nightly))]
        {
            42
        }
    }"#;
    let dbi = lower_body(
        disabled_with_bad_inner,
        Edition::E2021,
        &mut CfgVersionNightly { nightly: false, cfg_version: false },
        &mut crate::NoModule,
        test_alloc,
    )
    .expect("disabled block skips inner bad cfg");
    assert!(dbi.view().diags.is_empty(), "disabled block must not diagnose inner bad cfg:\n{}", dump_of(&dbi));

    // Inactive `cfg_attr` must also skip inner attributes without diagnosing them.
    let inactive_cfg_attr = "fn f() { #[cfg_attr(false, cfg(bad_unknown(123)))] let _x = 1; }";
    let ica = body(inactive_cfg_attr);
    assert!(ica.view().diags.is_empty(), "inactive cfg_attr must not diagnose inner bad cfg:\n{}", dump_of(&ica));

    // 3. Active `version(..)` with `cfg_version: true`: plain, escaped (`\x31`), line-continued,
    //    and raw string literals all decode cleanly + no stray `Expr::Lit` emitted into `exprs`.
    let active_all = body_ver(
        "fn f() -> u32 { #[cfg(version(\"1.76\"))] { return 1; } #[cfg(version(\"99.0\"))] { return 2; } #[cfg(not(version(\"99.0\")))] { return 3; } #[cfg(version(\"1.76.0\"))] { return 4; } #[cfg(version(\"..\"))] { return 5; } #[cfg(version(\"\\x31.76\"))] { return 6; } #[cfg(version(\"1.\\\n  76\"))] { return 7; } #[cfg(version(r#\"1.76\"#))] { return 8; } 0 }",
    );
    let dump_all = dump_of(&active_all);
    assert!(active_all.view().diags.is_empty(), "diags:\n{dump_all}");
    assert!(in_order(&dump_all, &["1", "3", "4", "6", "7", "8", "0"]).is_ok(), "dump:\n{dump_all}");
    assert!(!dump_all.contains("\"1.76\"") && !dump_all.contains("\"99.0\""), "version literal leaked into exprs:\n{dump_all}");
    assert!(!dump_all.contains("return 2") && !dump_all.contains("return 5"), "false branches must be stripped:\n{dump_all}");

    // Signature-level `#[cfg(version(..))]` with `cfg_version: true`:
    assert!(sig_ver("#[cfg(version(\"1.76\"))] fn f() {}").view().diags.is_empty());
    assert!(!sig_ver("#[cfg(version(\"1.76\"))] fn f() {}").view().cfg_out());
    assert!(!sig_ver("#[cfg(version(\"\\x31.76\"))] fn f() {}").view().cfg_out());
    assert!(sig_ver("#[cfg(version(\"99.0\"))] fn f() {}").view().cfg_out());
    assert!(!sig_ver("#[cfg(not(version(\"99.0\")))] fn f() {}").view().cfg_out());

    // 4. Feature gate negative controls: without `cfg_version_enabled()`, active `version(..)`
    //    MUST emit `DiagKind::UnstableCfgVersion` whether the version holds or not!
    for (label, text) in [
        ("true version ungated", "fn f() { #[cfg(version(\"1.76\"))] let _x = 1; }"),
        ("false version ungated", "fn f() { #[cfg(version(\"99.0\"))] let _x = 1; }"),
        ("negated version ungated", "fn f() { #[cfg(not(version(\"99.0\")))] let _x = 1; }"),
        ("all(false, version) ungated", "fn f() { #[cfg(all(false, version(\"99.0\")))] let _x = 1; }"),
    ] {
        let gated = body(text);
        let has_gate = gated.view().diags().any(|d| d.is_ok_and(|d| d.kind == DiagKind::UnstableCfgVersion));
        assert!(has_gate, "{label}: expected DiagKind::UnstableCfgVersion, got:\n{}", dump_of(&gated));
    }

    // 5. Malformed syntax negative controls: MUST emit `DiagKind::Syntax` (even with `cfg_version: true`).
    for (label, text) in [
        ("version(123)", "fn f() { #[cfg(version(123))] let _x = 1; }"),
        ("version()", "fn f() { #[cfg(version())] let _x = 1; }"),
        ("version(two args)", "fn f() { #[cfg(version(\"1.76\", \"1.77\"))] let _x = 1; }"),
        ("version(ident)", "fn f() { #[cfg(version(unix))] let _x = 1; }"),
        ("version(bad escape)", "fn f() { #[cfg(version(\"\\q\"))] let _x = 1; }"),
        ("unknown_call", "fn f() { #[cfg(unknown_call(\"foo\"))] let _x = 1; }"),
        ("any(lit)", "fn f() { #[cfg(any(1, \"a\"))] let _x = 1; }"),
        ("bare string", "fn f() { #[cfg(\"1.76\")] let _x = 1; }"),
    ] {
        let bad = body_ver(text);
        let has_syntax = bad.view().diags().any(|d| d.is_ok_and(|d| d.kind == DiagKind::Syntax));
        assert!(has_syntax, "{label}: expected DiagKind::Syntax, got:\n{}", dump_of(&bad));
    }
}

#[test]
fn for_indices_preserves_pat_and_col_root_in_loop_source() {
    let lowered = body("fn f(nodes: &Nodes) { for i in nodes.indices() { let _ = i; } }");
    let v = lowered.view();
    assert!(v.diags.is_empty(), "for i in nodes.indices() must lower cleanly");
    let mut found = None;
    for idx in 0..v.exprs.len() as u32 {
        if let Ok(Expr::Loop { source: LoopSource::ForIndices { pat, col_root }, .. }) = v.expr(ExprId(idx)) {
            found = Some((ExprId(idx), pat, col_root));
        }
    }
    let Some((loop_e, pat, col_root)) = found else {
        panic!("expected LoopSource::ForIndices in lowered body:\n{}", dump_of(&lowered));
    };
    assert_ne!(pat, col_root, "loop variable `i` and container root `nodes` must be distinct patterns");
    assert!(dump_of(&lowered).contains("loop/for-indices"), "dump should label loop/for-indices");

    // Control: regular `for i in 0..10` stays `LoopSource::ForLoop` (not `ForIndices`).
    let regular = body("fn g() { for i in 0..10 { let _ = i; } }");
    let rv = regular.view();
    let has_for_indices = (0..rv.exprs.len() as u32).any(|idx| {
        matches!(rv.expr(ExprId(idx)), Ok(Expr::Loop { source: LoopSource::ForIndices { .. }, .. }))
    });
    assert!(!has_for_indices, "regular for-range loop must remain LoopSource::ForLoop");
    let _ = loop_e;
}

#[test]
fn out_ref_and_requires_ensures_lower_end_to_end() {
    let init_sig = signature("fn init<'a>(dst: &out u64, buf: &'a out [u8]) {}");
    let init_sig_dump = dump_of(&init_sig);
    assert!(init_sig.view().diags.is_empty(), "init sig diags:\n{init_sig_dump}");
    assert!(init_sig_dump.contains("&out "), "expected `&out ` in signature dump:\n{init_sig_dump}");

    let caller = body("fn caller() { let x: u64; init(&out x); }");
    let caller_dump = dump_of(&caller);
    assert!(caller.view().diags.is_empty(), "caller diags:\n{caller_dump}");
    assert!(caller_dump.contains("(ref-out "), "expected `(ref-out ` expr in caller dump:\n{caller_dump}");

    let get_body = body("fn get(xs: &[u64], i: usize) -> u64 requires(i < xs.len()) { xs[i] }");
    let get_v = get_body.view();
    assert!(get_v.diags.is_empty(), "get diags:\n{}", dump_of(&get_body));
    assert_eq!(get_v.requires().expect("requires").len(), 1, "expected 1 requires clause");
    assert!(get_v.ensures().expect("ensures").is_empty());

    let inc_body = body("fn inc(x: u64) -> (r: u64) requires(x < 100) ensures(r > x) { x + 1 }");
    let inc_v = inc_body.view();
    assert!(inc_v.diags.is_empty(), "inc diags:\n{}", dump_of(&inc_body));
    assert_eq!(inc_v.requires().expect("requires").len(), 1, "expected 1 requires clause");
    assert_eq!(inc_v.ensures().expect("ensures").len(), 1, "expected 1 ensures clause");
    assert!(inc_v.ensures_ret().is_some(), "expected named return binding `r` for ensures");
}

#[test]
fn regions_and_using_lower_cleanly() {
    use crate::columns::head;
    use crate::machine::sig;
    let alloc = blaze_own::testing::heap().alloc();

    // 1. Signature with `using` parameters and `-> Ast in out`.
    let sig_l = signature("fn parse(src: &str) -> Ast in out using out: &Arena, fs: &Fs;");
    let sv = sig_l.view();
    assert!(sv.unhandled.is_empty(), "unhandled:\n{}", dump_of(&sig_l));
    assert!(sv.diags.is_empty(), "diags:\n{}", dump_of(&sig_l));
    assert_eq!(sv.head[head::FLAGS] & sig::EXPLICIT_EMPTY_USING, 0);
    let params = sv.rows(sv.list(head::PARAMS)).expect("params");
    assert_eq!(params.len(), 3, "1 explicit + 2 trailing using params");
    let p0 = Param::decode(params[0]).expect("p0");
    let p1 = Param::decode(params[1]).expect("p1");
    let p2 = Param::decode(params[2]).expect("p2");
    assert!(!p0.is_using);
    assert!(p1.is_using && sv.name_text(p1.using_name.expect("out")).expect("t") == "out");
    assert!(p2.is_using && sv.name_text(p2.using_name.expect("fs")).expect("t") == "fs");
    let ret = TypeId(sv.head_opt(head::TY).expect("ret"));
    assert!(matches!(sv.ty(ret), Ok(TypeRef::InRegion { .. })), "expected TypeRef::InRegion");

    // 2. Signature with explicit empty `using {}`.
    let empty_sig = signature("fn pure(x: u32) -> u32 using {};");
    let esv = empty_sig.view();
    assert!(esv.unhandled.is_empty(), "unhandled:\n{}", dump_of(&empty_sig));
    assert!(esv.diags.is_empty(), "diags:\n{}", dump_of(&empty_sig));
    assert_ne!(esv.head[head::FLAGS] & sig::EXPLICIT_EMPTY_USING, 0);

    // 3. Body with `region`, `T in r`, and `with` (bare + paren).
    let body_l = body(
        "fn demo(a: &Arena) -> u32 using out: &Arena { region tmp = Arena::new(); let v: Vec<u32> in tmp = make(); let r = with alloc = &tmp { let x: u32 = with(alloc = a) { 1 }; x }; r }",
    );
    let bv = body_l.view();
    assert!(bv.unhandled.is_empty(), "unhandled:\n{}", dump_of(&body_l));
    assert!(bv.diags.is_empty(), "diags:\n{}", dump_of(&body_l));
    assert_eq!(crate::super_let::region_stmts(&bv, alloc).len(), 1);
    assert_eq!(crate::super_let::with_stmts(&bv, alloc).len(), 2);
    assert_eq!(crate::super_let::with_blocks(&bv, alloc).len(), 2);
    assert!(
        (0..bv.types.len() as u32).any(|i| matches!(bv.ty(TypeId(i)), Ok(TypeRef::InRegion { .. }))),
        "expected TypeRef::InRegion in body"
    );
}

#[test]
fn with_expr_scope_origin_never_points_at_with_keyword() {
    let text = "fn gather_os(a: u32) -> u32 { const C: u32 = 1; fn helper(x: u32) -> u32 { x + C } with alloc = a { helper(alloc) } }";
    let lowered = body(text);
    let view = lowered.view();
    assert!(view.unhandled.is_empty(), "unhandled:\n{}", dump_of(&lowered));
    assert!(view.diags.is_empty(), "diags:\n{}", dump_of(&lowered));
    let alloc = blaze_own::testing::heap().alloc();
    let with_exprs = crate::super_let::with_blocks(&view, alloc);
    assert_eq!(with_exprs.len(), 1, "expected 1 WITH_EXPR block");
    // Every `ScopeOrigin::Item { open }` must point strictly to a `{` byte so `front2/scope_table`
    // never refuses `ScopeNotScanned` (`statement.item.scope`), and `WITH_EXPR`'s synthetic scope
    // must keep `ScopeOrigin::Unwritten` (inheriting its enclosing block's module).
    for i in 0..view.scopes.len() {
        let id = ScopeId(u32::try_from(i).expect("scope idx"));
        if let Ok(crate::scope_origin::ScopeOrigin::Item { open }) = view.scope_origin(id) {
            assert_eq!(
                text.as_bytes().get(open as usize),
                Some(&b'{'),
                "scope {i} origin {open} must point to `{{`, got {:?}",
                text.get(open as usize..),
            );
        }
    }
    let Expr::Block { scope, .. } = view.expr(with_exprs[0]).expect("with expr") else {
        panic!("expected Expr::Block for WITH_EXPR");
    };
    assert_eq!(view.scope_origin(scope).expect("with scope origin"), crate::scope_origin::ScopeOrigin::Unwritten);
}

#[test]
fn view_types_lower_on_self_and_ref_types() {
    let alloc = blaze_own::testing::heap().alloc();

    // 1. Mixed `&self.{a, mut b}`: outer ref stays `Not`, field `a` is `Default`, `b` is `Mut`.
    let sig1 = crate::lower_signature("fn f(&self.{a, mut b}) {}", Edition::E2024, &mut Unix, alloc).expect("lowers");
    let v1 = sig1.view();
    assert!(v1.diags.is_empty(), "diags:\n{}", dump_of(&sig1));
    let rows1 = v1.rows(v1.list(crate::head::PARAMS)).expect("params");
    let p0 = Param::decode(rows1[0]).expect("p0");
    assert_eq!(p0.self_kind, SelfKind::Ref(Mutbl::Not), "per-field mut must not mark outer &self as &mut");
    let vc1 = v1.view_clause(p0.view.expect("has view")).expect("clause");
    assert!(!vc1.exclude);
    let frows1 = v1.rows(vc1.fields).expect("fields");
    assert_eq!(frows1.len(), 2);
    let vf0 = v1.view_field(frows1[0]).expect("vf0");
    let vf1 = v1.view_field(frows1[1]).expect("vf1");
    assert_eq!((v1.name_text(vf0.name).expect("a"), vf0.kind), ("a", ViewFieldKind::Default));
    assert_eq!((v1.name_text(vf1.name).expect("b"), vf1.kind), ("b", ViewFieldKind::Mut));

    // 2. Complement `&self.{.. - b}` and `&T.{a, mut b}` + `&mut T.{.. - c}`.
    let sig2 = crate::lower_signature(
        "fn g(&self.{.. - b}, x: &S.{a, mut b}, y: &mut S.{.. - c}) {}",
        Edition::E2024,
        &mut Unix,
        alloc,
    )
    .expect("lowers");
    let v2 = sig2.view();
    assert!(v2.diags.is_empty(), "diags:\n{}", dump_of(&sig2));
    let rows2 = v2.rows(v2.list(crate::head::PARAMS)).expect("params");
    let ps = Param::decode(rows2[0]).expect("self");
    let vcs = v2.view_clause(ps.view.expect("self view")).expect("clause");
    assert!(vcs.exclude);
    let fself = v2.rows(vcs.fields).expect("fields");
    assert_eq!(fself.len(), 1);
    let vfs = v2.view_field(fself[0]).expect("vf");
    assert_eq!((v2.name_text(vfs.name).expect("b"), vfs.kind), ("b", ViewFieldKind::Exclude));

    let px = Param::decode(rows2[1]).expect("x");
    let TypeRef::Ref { mutbl: mx, view: vx, .. } = v2.ty(px.ty.expect("ty")).expect("ref") else {
        panic!("expected TypeRef::Ref for x");
    };
    assert_eq!(mx, Mutbl::Not);
    let vcx = v2.view_clause(vx.expect("x view")).expect("clause");
    assert!(!vcx.exclude);
    let fx = v2.rows(vcx.fields).expect("fields");
    assert_eq!(fx.len(), 2);
    assert_eq!(v2.view_field(fx[1]).expect("mut b").kind, ViewFieldKind::Mut);

    let py = Param::decode(rows2[2]).expect("y");
    let TypeRef::Ref { mutbl: my, view: vy, .. } = v2.ty(py.ty.expect("ty")).expect("ref") else {
        panic!("expected TypeRef::Ref for y");
    };
    assert_eq!(my, Mutbl::Mut);
    let vcy = v2.view_clause(vy.expect("y view")).expect("clause");
    assert!(vcy.exclude);
}

#[test]
fn lang_2040_f1_pure_and_effect_rows_lower_and_roundtrip() {
    use crate::columns::head;
    use crate::machine::sig;
    let alloc = blaze_own::testing::heap().alloc();

    let s1 = signature("pub pure fn add(a: u32, b: u32) -> u32 { a + b }");
    let v1 = s1.view();
    assert!(v1.diags.is_empty() && v1.unhandled.is_empty(), "{}", dump_of(&s1));
    assert_ne!(v1.head[head::FLAGS] & sig::PURE, 0);
    assert!(v1.fn_effect_row().expect("eff").is_none());

    let src2 = "fn read_file(p: &str) -> Vec<u8> ! {Alloc, Fs, Net, Panic} { Vec::new() }";
    let s2 = signature(src2);
    let buf2 = s2.to_record(alloc);
    let v2 = crate::open(&buf2, src2).expect("open");
    assert!(v2.diags.is_empty() && v2.unhandled.is_empty(), "{}", dump_of(&s2));
    assert_eq!(v2.head[head::FLAGS] & sig::PURE, 0);
    let er2 = v2.fn_effect_row().expect("eff").expect("has effect row");
    assert!(!er2.is_var);
    let entries2 = v2.rows(er2.entries).expect("entries");
    assert_eq!(entries2.len(), 4);
    let names2: std::vec::Vec<(&str, EffectEntryKind)> = entries2
        .iter()
        .map(|&n| {
            let e = v2.effect_entry(n).expect("entry");
            (v2.name_text(e.name).expect("name"), e.kind)
        })
        .collect();
    assert_eq!(
        names2,
        std::vec![
            ("Alloc", EffectEntryKind::Concrete),
            ("Fs", EffectEntryKind::Concrete),
            ("Net", EffectEntryKind::Concrete),
            ("Panic", EffectEntryKind::Concrete),
        ]
    );

    let src3 = "fn map<E>(f: pure fn(u32) -> u32 ! E) -> u32 ! {Alloc | E} { f(1) }";
    let s3 = signature(src3);
    let buf3 = s3.to_record(alloc);
    let v3 = crate::open(&buf3, src3).expect("open");
    assert!(v3.diags.is_empty() && v3.unhandled.is_empty(), "{}", dump_of(&s3));
    let er3 = v3.fn_effect_row().expect("eff").expect("open row");
    assert!(!er3.is_var);
    let rows3 = v3.rows(er3.entries).expect("entries");
    assert_eq!(rows3.len(), 2);
    let e30 = v3.effect_entry(rows3[0]).expect("e0");
    let e31 = v3.effect_entry(rows3[1]).expect("e1");
    assert_eq!((v3.name_text(e30.name).expect("a"), e30.kind), ("Alloc", EffectEntryKind::Concrete));
    assert_eq!((v3.name_text(e31.name).expect("e"), e31.kind), ("E", EffectEntryKind::RowVar));

    let p0 = Param::decode(v3.rows(v3.list(head::PARAMS)).expect("params")[0]).expect("p0");
    let TypeRef::FnPtr { pure, effects, .. } = v3.ty(p0.ty.expect("ty")).expect("fn ptr") else {
        panic!("expected TypeRef::FnPtr");
    };
    assert!(pure);
    let fp_eff = v3.effect_row(effects.expect("fn ptr eff")).expect("row");
    assert!(fp_eff.is_var);
    let fp_entries = v3.rows(fp_eff.entries).expect("entries");
    assert_eq!(fp_entries.len(), 1);
    let fe0 = v3.effect_entry(fp_entries[0]).expect("fe0");
    assert_eq!((v3.name_text(fe0.name).expect("E"), fe0.kind), ("E", EffectEntryKind::RowVar));
}

#[test]
fn lang_2040_f2_inline_refinement_types_lower_and_roundtrip() {
    use crate::columns::head;
    let alloc = blaze_own::testing::heap().alloc();

    let src = "fn get(i: usize where i < len, len: usize) -> (r: u8 where r > 0) { 0 }";
    let s = signature(src);
    let buf = s.to_record(alloc);
    let v = crate::open(&buf, src).expect("open");
    assert!(v.diags.is_empty() && v.unhandled.is_empty(), "{}", dump_of(&s));

    let params = v.rows(v.list(head::PARAMS)).expect("params");
    assert_eq!(params.len(), 2);
    let p0 = Param::decode(params[0]).expect("p0");
    let TypeRef::Refined { base: p0_base, pred: p0_pred } = v.ty(p0.ty.expect("ty")).expect("p0 ty") else {
        panic!("expected TypeRef::Refined for param 0, got {:?}", v.ty(p0.ty.unwrap()));
    };
    assert!(matches!(v.ty(p0_base), Ok(TypeRef::Path(_))));
    let rp0 = v.refinement_pred(p0_pred).expect("rp0");
    assert_eq!(v.text_at(rp0.pred).expect("pred text"), "i < len");

    let ret_ty = TypeId(v.head_opt(head::TY).expect("ret"));
    let TypeRef::Refined { base: r_base, pred: r_pred } = v.ty(ret_ty).expect("ret ty") else {
        panic!("expected TypeRef::Refined for return type");
    };
    assert!(matches!(v.ty(r_base), Ok(TypeRef::Path(_))));
    let rpr = v.refinement_pred(r_pred).expect("rpr");
    assert_eq!(v.text_at(rpr.pred).expect("ret pred"), "r > 0");

    // Struct field refinement + paren refinement + `T is where expr`.
    let st_src = "struct Bounded { idx: usize where idx < 100, val: u8 }";
    let st = signature(st_src);
    let sv = st.view();
    assert!(sv.diags.is_empty() && sv.unhandled.is_empty(), "{}", dump_of(&st));
    let f0 = Field::decode(sv.rows(sv.list(head::FIELDS)).expect("fields")[0]).expect("f0");
    let TypeRef::Refined { pred: f0_pred, .. } = sv.ty(f0.ty).expect("f0 ty") else {
        panic!("expected TypeRef::Refined on struct field");
    };
    assert_eq!(sv.text_at(sv.refinement_pred(f0_pred).expect("fp").pred).expect("t"), "idx < 100");

    let ta1 = signature("type Pos = (u32 where self > 0);");
    let tv1 = ta1.view();
    assert!(tv1.diags.is_empty() && tv1.unhandled.is_empty(), "{}", dump_of(&ta1));
    let TypeRef::Refined { pred: tp1, .. } = tv1.ty(TypeId(tv1.head_opt(head::TY).expect("ty"))).expect("ty") else {
        panic!("expected TypeRef::Refined on paren type alias");
    };
    assert_eq!(tv1.text_at(tv1.refinement_pred(tp1).expect("p").pred).expect("t"), "self > 0");

    let ta2 = signature("type NonZero = u32 is where self != 0;");
    let tv2 = ta2.view();
    assert!(tv2.diags.is_empty() && tv2.unhandled.is_empty(), "{}", dump_of(&ta2));
    let TypeRef::Refined { pred: tp2, .. } = tv2.ty(TypeId(tv2.head_opt(head::TY).expect("ty"))).expect("ty") else {
        panic!("expected TypeRef::Refined on `is where` type alias");
    };
    assert_eq!(tv2.text_at(tv2.refinement_pred(tp2).expect("p").pred).expect("t"), "self != 0");

    // Generic `where` clause remains completely unaffected.
    let generic_sig = signature("fn f<T>(x: T) -> T where T: Copy { x }");
    let gv = generic_sig.view();
    assert!(gv.diags.is_empty() && gv.unhandled.is_empty(), "{}", dump_of(&generic_sig));
    assert_eq!(gv.rows(gv.list(head::WHERE)).expect("where").len(), 1);
    let gp0 = Param::decode(gv.rows(gv.list(head::PARAMS)).expect("params")[0]).expect("gp0");
    assert!(matches!(gv.ty(gp0.ty.expect("ty")), Ok(TypeRef::Path(_))));
}

#[test]
fn lang_2040_f3_prefix_views_lower_identically_to_postfix() {
    use crate::columns::head;

    let s = signature("fn step<'a>(&mut {pos} self, &{vel} other: &Body, z: &'a mut {pos, vel} Body) {}");
    let v = s.view();
    assert!(v.diags.is_empty() && v.unhandled.is_empty(), "{}", dump_of(&s));

    let params = v.rows(v.list(head::PARAMS)).expect("params");
    assert_eq!(params.len(), 3);

    // 1. `&mut {pos} self`
    let p0 = Param::decode(params[0]).expect("p0");
    assert_eq!(p0.self_kind, SelfKind::Ref(Mutbl::Mut));
    let vc0 = v.view_clause(p0.view.expect("self view")).expect("vc0");
    assert!(!vc0.exclude);
    let f0 = v.rows(vc0.fields).expect("f0");
    assert_eq!(f0.len(), 1);
    let vf0 = v.view_field(f0[0]).expect("vf0");
    assert_eq!((v.name_text(vf0.name).expect("pos"), vf0.kind), ("pos", ViewFieldKind::Default));

    // 2. `&{vel} other: &Body` -> `TypeRef::Ref { mutbl: Not, view: Some(..) }`
    let p1 = Param::decode(params[1]).expect("p1");
    let TypeRef::Ref { mutbl: m1, view: v1, .. } = v.ty(p1.ty.expect("p1 ty")).expect("ref") else {
        panic!("expected TypeRef::Ref for other");
    };
    assert_eq!(m1, Mutbl::Not);
    let vc1 = v.view_clause(v1.expect("other view")).expect("vc1");
    let f1 = v.rows(vc1.fields).expect("f1");
    assert_eq!(f1.len(), 1);
    assert_eq!(v.name_text(v.view_field(f1[0]).expect("vf1").name).expect("vel"), "vel");

    // 3. `z: &'a mut {pos, vel} Body` -> `TypeRef::Ref { mutbl: Mut, lifetime: Some('a), view: Some(..) }`
    let p2 = Param::decode(params[2]).expect("p2");
    let TypeRef::Ref { mutbl: m2, lifetime: l2, view: v2, .. } = v.ty(p2.ty.expect("p2 ty")).expect("ref") else {
        panic!("expected TypeRef::Ref for z");
    };
    assert_eq!(m2, Mutbl::Mut);
    assert_eq!(v.name_text(l2.expect("lifetime")).expect("'a"), "'a");
    let vc2 = v.view_clause(v2.expect("z view")).expect("vc2");
    let f2 = v.rows(vc2.fields).expect("f2");
    assert_eq!(f2.len(), 2);
    assert_eq!(v.name_text(v.view_field(f2[0]).expect("pos").name).expect("n"), "pos");
    assert_eq!(v.name_text(v.view_field(f2[1]).expect("vel").name).expect("n"), "vel");

    // 4. Mixed `&{pos, mut vel} self` keeps outer ref immutable.
    let sm = signature("fn mixed(&{pos, mut vel} self) {}");
    let vm = sm.view();
    assert!(vm.diags.is_empty(), "{}", dump_of(&sm));
    let pm = Param::decode(vm.rows(vm.list(head::PARAMS)).expect("params")[0]).expect("pm");
    assert_eq!(pm.self_kind, SelfKind::Ref(Mutbl::Not));
    let vcm = vm.view_clause(pm.view.expect("view")).expect("vcm");
    let fm = vm.rows(vcm.fields).expect("fm");
    assert_eq!(vm.view_field(fm[0]).expect("pos").kind, ViewFieldKind::Default);
    assert_eq!(vm.view_field(fm[1]).expect("vel").kind, ViewFieldKind::Mut);
}

#[test]
fn lang_2040_f6_comptime_fns_and_params_lower_and_roundtrip() {
    use crate::columns::head;
    use crate::machine::sig;
    let alloc = blaze_own::testing::heap().alloc();

    let src = "pub pure comptime fn layout_of(comptime T: Type, align: usize) -> usize { align }";
    let s = signature(src);
    let buf = s.to_record(alloc);
    let v = crate::open(&buf, src).expect("open");
    assert!(v.diags.is_empty() && v.unhandled.is_empty(), "{}", dump_of(&s));
    assert_ne!(v.head[head::FLAGS] & sig::PURE, 0);
    assert_ne!(v.head[head::FLAGS] & sig::COMPTIME, 0);

    let params = v.rows(v.list(head::PARAMS)).expect("params");
    assert_eq!(params.len(), 2);
    let p0 = Param::decode(params[0]).expect("p0");
    let p1 = Param::decode(params[1]).expect("p1");
    assert!(p0.flags.is_comptime());
    assert!(!p1.flags.is_comptime());

    let b = body(src);
    let bv = b.view();
    assert!(bv.diags.is_empty() && bv.unhandled.is_empty(), "{}", dump_of(&b));
    assert_ne!(bv.head[head::FLAGS] & sig::COMPTIME, 0);
    assert_ne!(bv.head[head::FLAGS] & sig::PURE, 0);
}

#[test]
fn lang_2040_f7_machine_item_lowers_and_roundtrips() {
    let alloc = blaze_own::testing::heap().alloc();
    let src = "pub machine Conn { \
        #[entry] \
        state Idle { \
            on Connect => Open, \
            on Abort => Closed, \
        } \
        state Open(fd: u32) { \
            #[cancel] \
            on Close if ready => Closed { cleanup(); } \
            on Send -> Open, \
        } \
        state Closed; \
        fn helper(&self) {} \
    }";
    let s = signature(src);
    let buf = s.to_record(alloc);
    let v = crate::open(&buf, src).expect("open");
    assert!(v.diags.is_empty() && v.unhandled.is_empty(), "{}", dump_of(&s));

    let mi = v.machine_item().expect("decode").expect("machine item");
    assert_eq!(v.name_text(mi.name.expect("name")).expect("t"), "Conn");
    let states = v.rows(mi.states).expect("states");
    assert_eq!(states.len(), 3);

    let st0 = v.machine_state(states[0]).expect("st0");
    assert_eq!(v.name_text(st0.name).expect("Idle"), "Idle");
    assert!(!st0.is_terminal);
    assert_eq!(v.rows(st0.attrs).expect("attrs").len(), 1);
    let tr0 = v.rows(st0.transitions).expect("tr0");
    assert_eq!(tr0.len(), 2);
    let t00 = v.machine_transition(tr0[0]).expect("t00");
    assert_eq!(v.name_text(t00.event).expect("ev"), "Connect");
    assert_eq!(v.name_text(t00.target).expect("tgt"), "Open");
    assert!(!t00.has_guard && !t00.has_body);

    let st1 = v.machine_state(states[1]).expect("st1");
    assert_eq!(v.name_text(st1.name).expect("Open"), "Open");
    let tr1 = v.rows(st1.transitions).expect("tr1");
    assert_eq!(tr1.len(), 2);
    let t10 = v.machine_transition(tr1[0]).expect("t10");
    assert_eq!(v.name_text(t10.event).expect("ev"), "Close");
    assert_eq!(v.name_text(t10.target).expect("tgt"), "Closed");
    assert!(t10.has_guard && t10.has_body);
    assert_eq!(v.rows(t10.attrs).expect("attrs").len(), 1);

    let st2 = v.machine_state(states[2]).expect("st2");
    assert_eq!(v.name_text(st2.name).expect("Closed"), "Closed");
    assert!(st2.is_terminal);
    assert!(v.rows(st2.transitions).expect("tr2").is_empty());

    let helpers = v.rows(mi.items).expect("helpers");
    assert_eq!(helpers.len(), 1);
    let h0 = v.local_item(helpers[0]).expect("h0");
    assert_eq!(v.name_text(h0.name.expect("helper")).expect("t"), "helper");
}

#[test]
fn lang_2040_rule4_contextual_keywords_backwards_compat() {
    use crate::columns::head;
    use crate::machine::sig;

    let src = "fn pure(comptime: u32, machine: u32) -> u32 { let pure = comptime + machine; pure }";
    let s = signature(src);
    let v = s.view();
    assert!(v.diags.is_empty() && v.unhandled.is_empty(), "{}", dump_of(&s));
    assert_eq!(v.head[head::FLAGS] & (sig::PURE | sig::COMPTIME), 0);
    for &row in v.rows(v.list(head::PARAMS)).expect("params") {
        let p = Param::decode(row).expect("param");
        assert!(!p.flags.is_comptime());
    }
    let b = body(src);
    let bv = b.view();
    assert!(bv.diags.is_empty() && bv.unhandled.is_empty(), "{}", dump_of(&b));
}
