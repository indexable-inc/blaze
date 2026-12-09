//! Closure ordinals in the checked owner body.

use blaze_typeck::{BodyView, Expr, ExprId};

/// The closures of `body` with their ORDINALS: a closure's position among its owner body's
/// closures in expression order (typeck.md, "A closure's identity"). The one place the builder
/// derives an ordinal, as the checker will record it; the expression id is a fact local to one
/// body and never leaves it (no key, no ground type holds it).
pub(crate) fn closures_in<'b>(body: &'b BodyView<'_>) -> impl Iterator<Item = (u32, ExprId)> + 'b {
    // An `ExprId` is a `u32`, so every index of `exprs` fits one.
    let ids = body
        .exprs
        .iter()
        .enumerate()
        .filter(|(_, x)| matches!(x, Expr::Closure { .. }))
        .map(|(i, _)| ExprId(i as u32));
    (0u32..).zip(ids)
}
