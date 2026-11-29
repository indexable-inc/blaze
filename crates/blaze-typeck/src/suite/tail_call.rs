//! `become` (RFC 3407 explicit tail calls; rules/tail_call.rs): the operand must be a call, and
//! the callee's signature the caller's. Before, `become v` was checked as `return v`: any value
//! of the return type was accepted.
//!
//! The world:
//! ```text
//! fn same(x: u32) -> u32;   fn narrow(x: u8) -> u32;
//! fn f(x: u32) -> u32 { become <operand> }
//! ```

use std::vec::Vec;

use super::check_body;
use crate::body::IntSuffix;
use crate::diag::{DiagCode, Node};
use crate::fixture::{Bb, Fx};
use crate::ids::{ExprId, LangItem, UintTy};
use crate::infer::InferPlant;
use crate::machine::Plant;

/// What the `become`'s operand is.
#[derive(Clone, Copy)]
enum Operand {
    /// `41`
    Literal,
    /// `narrow(1)`: the call checks (`1` is `u8`), the signatures differ.
    Narrow,
    /// `same(x)`
    Same,
}

/// `fn f(x: u32) -> u32 { become <operand> }`: the findings (code and node), the `become`
/// and the operand.
fn case(operand: Operand) -> (Vec<(DiagCode, Option<Node>)>, ExprId, ExprId) {
    let mut fx = Fx::new();
    let sized = fx.tr("Sized", 1, Vec::new(), &[]);
    fx.lang(LangItem::Sized, sized);
    let (u8_, u32_) = (fx.u8(), fx.u32());
    fx.func("same", 0, &[u32_], u32_, Vec::new());
    fx.func("narrow", 0, &[u8_], u32_, Vec::new());
    let f = fx.func("f", 0, &[u32_], u32_, Vec::new());
    fx.finish();

    let mut b = Bb::new();
    let x = b.param("x");
    let value = match operand {
        Operand::Literal => b.int(None),
        Operand::Narrow => {
            let callee = b.path(&["narrow"]);
            let one = b.int(Some(IntSuffix::Uint(UintTy::U8)));
            b.call(callee, &[one])
        }
        Operand::Same => {
            let callee = b.path(&["same"]);
            let arg = b.local(x);
            b.call(callee, &[arg])
        }
    };
    let become_ = b.become_(value);
    let root = b.block(&[], Some(become_));
    let c = check_body(&fx, &b, f, root, Plant::None, InferPlant::None);
    (c.diags.iter().map(|d| (d.code, d.node)).collect(), become_, value)
}

/// `become 41`: one `BecomeNotACall` at the operand. Restoring
/// `Expr::Become { value } => self.expr_return(f, e, Some(value))` in rules/mod.rs leaves no
/// finding and fails this test.
///
/// Prints: `test suite::tail_call::become_of_a_literal_is_refused ... ok`
#[test]
fn become_of_a_literal_is_refused() {
    let (diags, _, value) = case(Operand::Literal);
    assert_eq!(diags, std::vec![(DiagCode::BecomeNotACall, Some(Node::Expr(value)))]);
}

/// `become narrow(1)` in `fn f(x: u32) -> u32`: the call is well typed and its `u32` is the
/// return type, but `fn(u8) -> u32` is not `fn(u32) -> u32`: one `BecomeSignature` at the
/// `become`. Removing `m.tail_call_signatures()?` from lib.rs `walk` leaves no finding and
/// fails this test.
///
/// Prints: `test suite::tail_call::become_of_a_callee_with_another_signature_is_refused ... ok`
#[test]
fn become_of_a_callee_with_another_signature_is_refused() {
    let (diags, become_, _) = case(Operand::Narrow);
    assert_eq!(diags, std::vec![(DiagCode::BecomeSignature, Some(Node::Expr(become_)))]);
}

/// The near miss: `become same(x)`, the callee's signature the caller's, has no finding.
///
/// Prints: `test suite::tail_call::become_of_a_callee_with_the_same_signature_is_accepted ... ok`
#[test]
fn become_of_a_callee_with_the_same_signature_is_accepted() {
    let (diags, _, _) = case(Operand::Same);
    assert!(diags.is_empty(), "{diags:?}");
}
