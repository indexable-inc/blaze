//! `become` (RFC 3407) built by the walk (walk/tail_call.rs): a call it can make a real tail
//! call of emits `tail_call`; any other is refused by name as `BuildError::Become`, never built
//! as a call and a return (which keeps the caller's frame across the call).

use super::*;
use crate::BecomeRefusal;

/// Checks and builds `body` of `MAIN`, returning the build's own error (not its text).
fn built_or_refused(w: &TestWorld, b: &BodyBuf, root: ExprId) -> Result<Built<Global>, BuildError> {
    let heap = blaze_own::testing::heap().alloc();
    let view = b.view(MAIN, root);
    let mut cx = InferCtx::new_in(heap);
    let checked = match blaze_typeck::check(&view, w, &mut cx, &Needs::new_in(heap), heap) {
        Ok(Outcome::Done(c)) => c,
        other => panic!("the check did not finish: {:?}", other.err()),
    };
    assert!(checked.diags.is_empty(), "the fixture checks clean: {:?}", checked.diags);
    let sig = w.sig(MAIN).expect("a signature for main");
    let mut ground = PortableTys::new_in(heap);
    let mut subst = Subst { args: &[], ground: &mut ground, scratch: heap };
    crate::build(&view, &checked, &sig, &mut subst, &TestAdts { world: w, body: b }, Global)
}

/// `fn f(x: i32) -> i32;` `fn main() -> i32 { become f(41) }`: one register argument and the
/// caller's own return, so the walk emits a real tail call.
#[test]
fn an_eligible_become_is_a_tail_call() {
    let mut w = TestWorld::new();
    w.func(1, "main", &[], I32);
    w.func(7, "f", &[I32], I32);
    let mut b = BodyBuf::new();
    let arg = b.int(41, None);
    let call = b.call("f", &[arg]);
    let root = b.e(Expr::Become { value: call });
    let built = built_or_refused(&w, &b, root).unwrap_or_else(|e| panic!("{e}"));
    let text = blaze_lir::print(built.func.view());
    assert!(text.contains("tail_call "), "become f(41) must be a real tail call:\n{text}");
}

/// `fn main() -> i32 { become 41 }`: no call, so no tail call: refused with
/// `BecomeRefusal::NotACall` at the operand. Removing the `_ => refuse(BecomeRefusal::NotACall)`
/// arm of `eval_become` (back to `Task::Return` + `Task::Eval`) makes this build and fail.
#[test]
fn a_become_of_no_call_is_refused_by_shape() {
    let mut w = TestWorld::new();
    w.func(1, "main", &[], I32);
    let mut b = BodyBuf::new();
    let value = b.int(41, None);
    let root = b.e(Expr::Become { value });
    match built_or_refused(&w, &b, root) {
        Err(BuildError::Become { expr, why: BecomeRefusal::NotACall }) => assert_eq!(expr, value),
        Err(other) => panic!("refused, but not as a `become` of no call: {other}"),
        Ok(built) => panic!("built a `become` of no call:\n{}", blaze_lir::print(built.func.view())),
    }
}

/// `fn f9(i32 x 9) -> i32;` `fn main() -> i32 { become f9(1, .., 9) }`: nine integer
/// arguments, more than either target passes in registers (8 on aarch64, 6 on x86_64), so the
/// callee could not reuse the caller's frame: refused with `BecomeRefusal::Registers` naming
/// the count. Removing the `gpr > max_gpr` refusal of `emit_tail_call` makes this emit a tail
/// call with stacked arguments; restoring the old call + return path makes it build and fail.
#[test]
fn a_become_past_the_argument_registers_is_refused_by_abi() {
    let mut w = TestWorld::new();
    w.func(1, "main", &[], I32);
    w.func(9, "f9", &[I32; 9], I32);
    let mut b = BodyBuf::new();
    let mut args = [ExprId(0); 9];
    for (a, v) in args.iter_mut().zip(1u128..) {
        *a = b.int(v, None);
    }
    let call = b.call("f9", &args);
    let root = b.e(Expr::Become { value: call });
    match built_or_refused(&w, &b, root) {
        Err(BuildError::Become { expr, why: BecomeRefusal::Registers { gpr: 9, fpr: 0 } }) => assert_eq!(expr, call),
        Err(other) => panic!("refused, but not by its argument registers: {other}"),
        Ok(built) => panic!("built a `become` past the argument registers:\n{}", blaze_lir::print(built.func.view())),
    }
}
