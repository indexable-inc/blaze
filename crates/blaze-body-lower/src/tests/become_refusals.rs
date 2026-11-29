//! `become` (RFC 3407) shapes expr.rs `become_` does not make a `StmtKind::TailCall` of are
//! refused by name as `Construct::Become`, never lowered as `return value` (which drops the
//! caller's locals after the call). The eligible shape, `become g(x)` lowering to
//! `tail_call fn`, is `become_and_inline_asm_lower_and_verify` in tests.rs.

use super::*;
use crate::{At, BecomeShape, Construct, LowerError};

/// `fn f() -> i32 { become 41 }`: the operand is no call. Refused at the `become` with
/// `BecomeShape::NotACall`. Restoring the `_ => self.return_(e, Some(value))` arm of `become_`
/// makes this lower as a plain return and fail.
#[test]
fn a_become_of_no_call_is_refused_by_shape() {
    use blaze_typeck::{IntTy, Lit, PNode, PortableTys, Range};

    let mut fx = Fx::new();
    let i32_t = fx.ty(PNode::Int(IntTy::I32));
    let f_key = fx.func("f", 0, &[], i32_t, Default::default());
    fx.finish();
    let bt = PortableTys::new_in(heap());
    let exprs = [
        Expr::Lit(Lit::Int(None)),         // 0: 41
        Expr::Become { value: ExprId(0) }, // 1: become 41
    ];
    let expr_ranges = [Range { start: 0, end: 1 }, Range { start: 1, end: 2 }];
    let mut bv = empty_body_view(f_key, bt.view(), ExprId(1));
    bv.exprs = &exprs;
    bv.expr_ranges = &expr_ranges;
    let mut cx = InferCtx::new_in(heap());
    let ck = match blaze_typeck::check(&bv, &fx, &mut cx, &Needs::new_in(heap()), heap()) {
        Ok(Outcome::Done(c)) => {
            assert!(c.diags.is_empty(), "the fixture checks clean: {:?}", c.diags);
            c
        }
        Ok(Outcome::Need(n)) => panic!("the fixture world missed {:?}", n.questions),
        Err(e) => panic!("{e:?}"),
    };
    match lower(&bv, &ck, &Plain, heap()) {
        Err(LowerError { construct: Construct::Become(BecomeShape::NotACall), at, range }) => {
            assert_eq!(at, At::Expr(ExprId(1)));
            assert_eq!(range, Range { start: 1, end: 2 }, "the refusal names the `become`'s item-relative range");
        }
        Err(other) => panic!("refused, but not as a `become` of no call: {other:?}"),
        Ok(_) => panic!("lowered a `become` of no call"),
    }
}
