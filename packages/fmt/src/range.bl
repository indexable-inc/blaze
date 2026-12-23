// Follows `src/tools/rustfmt/src/range.rs` at rust-lang/rust 12433c307 (MIT or Apache-2.0).

use crate::expr::{lit_ends_in_dot, rewrite_unary_prefix, rewrite_unary_suffix};
use crate::pairs::{PairParts, rewrite_pair};
use crate::rewrite::{RewriteContext, RewriteResult};
use crate::shape::Shape;

use crate::ast::ExprKind as E;
use crate::ast;

fn needs_space_before_range(context: &RewriteContext<'_>, lhs: &ast::Expr) -> bool {
    match lhs.kind {
        ast::ExprKind::Lit(token_lit) => lit_ends_in_dot(&token_lit, context),
        ast::ExprKind::Unary(_, ref expr) => needs_space_before_range(context, expr),
        ast::ExprKind::Binary(_, _, ref rhs_expr) => needs_space_before_range(context, rhs_expr),
        E::Array(..) | E::ConstBlock(..) | E::Call(..) | E::MethodCall(..) | E::Tup(..)
        | E::Move(..) | E::Cast(..) | E::Type(..) | E::Let(..) | E::If(..) | E::While(..)
        | E::ForLoop(..) | E::Loop(..) | E::Match(..) | E::Closure(..) | E::Block(..)
        | E::Gen(..) | E::Await(..) | E::Use(..) | E::TryBlock(..) | E::Assign(..)
        | E::AssignOp(..) | E::Field(..) | E::Index(..) | E::Range(..) | E::Underscore
        | E::Path(..) | E::AddrOf(..) | E::Break(..) | E::Continue(..) | E::Ret(..)
        | E::InlineAsm(..) | E::OffsetOf(..) | E::MacCall(..) | E::Struct(..) | E::Repeat(..)
        | E::Paren(..) | E::Try(..) | E::Yield(..) | E::Yeet(..) | E::Become(..)
        | E::IncludedBytes(..) | E::FormatArgs(..) | E::UnsafeBinderCast(..) | E::GcaMacro(..)
        | E::Err(..) | E::Dummy => false,
    }
}

fn needs_space_after_range(rhs: &ast::Expr) -> bool {
    // Don't format `.. ..` into `....`, which is invalid.
    //
    // This check is unnecessary for `lhs`, because a range
    // starting from another range needs parentheses as `(x ..) ..`
    // (`x .. ..` is a range from `x` to `..`).
    matches!(rhs.kind, ast::ExprKind::Range(None, _, _))
}

pub(crate) fn rewrite_range(
    context: &RewriteContext<'_>,
    shape: Shape,
    lhs: Option<&ast::Expr>,
    rhs: Option<&ast::Expr>,
    delim: &str,
) -> RewriteResult {
    let spaced = (lhs.is_some() || rhs.is_some()) && context.config.spaces_around_ranges();
    let before = lhs.is_some_and(|expr| spaced || needs_space_before_range(context, expr));
    let after = rhs.is_some_and(|expr| spaced || needs_space_after_range(expr));
    let space = |needed| if needed { " " } else { "" };
    let sp_delim = format!("{}{delim}{}", space(before), space(after));

    match (lhs, rhs) {
        (Some(lhs), Some(rhs)) => rewrite_pair(
            lhs,
            rhs,
            PairParts::infix(&sp_delim),
            context,
            shape,
            context.config.binop_separator(),
        ),
        (None, Some(rhs)) => rewrite_unary_prefix(context, &sp_delim, rhs, shape),
        (Some(lhs), None) => rewrite_unary_suffix(context, &sp_delim, lhs, shape),
        (None, None) => Ok(sp_delim),
    }
}
