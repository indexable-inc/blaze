//! A value of type `!` read in live code and coerced (walk.rs `adjust`, `NeverToAny`): the
//! block ends `unreachable` there.
//!
//! Found on the hello-world path (walk list-AJ, P15 (a)): core's
//! ```text
//! impl Debug for ! {
//!     fn fmt(&self, _: &mut Formatter<'_>) -> Result {
//!         *self
//!     }
//! }
//! ```
//! (library/core/src/fmt/mod.rs; `Display for !` the same, and `Infallible` is `!`:
//! library/core/src/convert/mod.rs `pub type Infallible = !;`) was refused with "an expression
//! with no value where its type has one": `*self` reads a `!` place, which has no value
//! (`Repr::None`), while nothing had ended the block, so the coercion to `Result` asked a
//! scalar of a live `V::None`.

use super::{BodyBuf, Expr, I32, IntSuffix, IntTy, Lit, Mutbl, PNode, Pat, Stmt, TestWorld, Val, build, one};

/// `fn fmt(p: &!) -> i32 { *p }`, the shape of core's `impl Debug for !`. The rule, from the
/// pinned library's own source (library/core/src/primitive_docs.rs, the `!` type): "`!`
/// represents the type of diverging computations -- computations which never resolve to any
/// value." and "since `!` has no values (since it is uninhabited), it is a marker for
/// unreachable code." So control never passes the read of `*p`: what follows it, the coercion
/// to `i32` and the return, is unreachable code, and the built function ends its live block in
/// `unreachable`.
///
/// Expected: the build succeeds, verifies, is emitted by the baseline tier, and its text holds
/// `unreachable`. Prints nothing; `test tests::never_reads::a_read_of_never_coerced_ends_the_block ... ok`.
/// PLANTED BUG this catches: without the `NeverToAny` arm ending a live block, the build fails
/// with "an expression with no value where its type has one" (the `expect` below panics with it).
#[test]
fn a_read_of_never_coerced_ends_the_block() {
    let mut w = TestWorld::new();
    let r_never = w.ref_(Mutbl::Not, PNode::Never);
    w.func(1, "fmt", &[r_never], I32);
    let mut b = BodyBuf::new();
    let p = b.bind("p");
    with alloc = blaze_own::testing::heap().alloc() {
        b.params.0.push(p);
    }
    let p_e = b.local(p);
    let star = b.e(Expr::Unary { op: blaze_typeck::UnOp::Deref, operand: p_e });
    let root = b.block(&[], Some(star));
    let built = build(&w, &b, root).unwrap_or_else(|e| panic!("`*p` of `p: &!` as an `i32`: {e}"));
    let text = blaze_lir::print(built.func.view());
    assert!(text.contains("unreachable"), "the read of a `!` place ends its block:\n{text}");
}

/// Issue #2895: reborrowing a wide reference (`&str`) in unreachable code (`!self.live`, after an
/// early `return` or inside an unreachable match arm) produces `V::None` from the dead `if`/`match`
/// join. `Task::DerefPlace` and `Task::Ref` must preserve `V::None` instead of turning it into a
/// thin `V::Scalar` that fails `self.place(..., Repr::Agg)` with "a scalar where a place was
/// expected".
#[test]
fn dead_wide_ref_reborrow_preserves_none_instead_of_thin_scalar() {
    let mut w = TestWorld::new();
    w.func(1, "dead_wide_reborrow", &[PNode::Bool], I32);
    let mut b = BodyBuf::new();
    let c = b.bind("c");
    with alloc = blaze_own::testing::heap().alloc() {
        b.params.0.push(c);
    }

    // `return 7;`
    let seven = b.int(7, Some(IntSuffix::Int(IntTy::I32)));
    let ret7 = b.e(Expr::Return { value: Some(seven) });
    let s1 = Stmt::Expr { expr: ret7, semi: true };

    // Dead code: `let s: &str = if c { "hi" } else { return 0 };`
    let c_e = b.local(c);
    let hi = b.e(Expr::Lit(Lit::Str));
    with alloc = blaze_own::testing::heap().alloc() {
        b.strs.0.push((hi, "hi"));
    }
    let zero = b.int(0, Some(IntSuffix::Int(IntTy::I32)));
    let ret0 = b.e(Expr::Return { value: Some(zero) });
    let if_expr = b.e(Expr::If { cond: c_e, then: hi, else_: Some(ret0) });
    let Ok(str_ty) = b.types.intern(PNode::Str) else { panic!("str") };
    let Ok(ref_str) = b.types.intern(PNode::Ref(Mutbl::Not, str_ty)) else { panic!("&str") };
    let s_pat = b.bind("s");
    let s2 = Stmt::Let { pat: s_pat, ty: Some(ref_str), init: Some(if_expr), else_: None };

    // Also test explicit `&*s` in dead code (`Task::DerefPlace` + `Task::Ref`).
    let s_e = b.local(s_pat);
    let deref_s = b.e(Expr::Unary { op: blaze_typeck::UnOp::Deref, operand: s_e });
    let reborrow_s = b.e(Expr::Ref { mutbl: Mutbl::Not, operand: deref_s });
    let s3 = Stmt::Let { pat: b.pat(Pat::Wild), ty: Some(ref_str), init: Some(reborrow_s), else_: None };

    let tail = b.int(0, Some(IntSuffix::Int(IntTy::I32)));
    let root = b.block(&[s1, s2, s3], Some(tail));
    let built = build(&w, &b, root).unwrap_or_else(|e| panic!("dead wide-ref reborrow failed to build: {e}"));
    assert_eq!(one(&built, &[Val::Int(1)]), 7);
}
