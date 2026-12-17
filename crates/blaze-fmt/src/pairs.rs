// Follows `src/tools/rustfmt/src/pairs.rs` at rust-lang/rust 12433c307 (MIT or Apache-2.0).

use crate::ast::ExprKind as E;
use crate::ast::{self, token};
use crate::comment::{CharClasses, contains_comment, recover_missing_comment_in_span};
use crate::span::Span;

use crate::config::IndentStyle;
use crate::config::lists::*;
use crate::rewrite::{Rewrite, RewriteContext, RewriteError, RewriteErrorExt, RewriteResult};
use crate::shape::Shape;
use crate::spanned::Spanned;
use crate::utils::{
    first_line_width, is_single_line, last_line_width, trimmed_last_line_width, wrap_str,
};

/// Sigils that decorate a binop pair.
#[derive(Clone, Copy)]
pub(crate) struct PairParts<'a> {
    prefix: &'a str,
    infix: &'a str,
    suffix: &'a str,
}

impl<'a> PairParts<'a> {
    pub(crate) const fn new(prefix: &'a str, infix: &'a str, suffix: &'a str) -> Self {
        Self {
            prefix,
            infix,
            suffix,
        }
    }
    pub(crate) fn infix(infix: &'a str) -> PairParts<'a> {
        Self::new("", infix, "")
    }
}

// Flatten only runs of the same operator. Mixed precedence and explicit
// parentheses stay in the operand subtrees.
pub(crate) fn rewrite_all_pairs(
    expr: &ast::Expr,
    shape: Shape,
    context: &RewriteContext<'_>,
) -> RewriteResult {
    let list = PairList::flatten(expr, context, shape).unknown_error()?;
    if list.contains_let() && !list.can_rewrite_let_chain_single_line() {
        return rewrite_pairs_multiline(&list, shape, context);
    }
    rewrite_pairs_one_line(&list, shape, context)
        .unknown_error()
        .or_else(|_| rewrite_pairs_multiline(&list, shape, context))
}

// This may return a multi-line result since we allow the last expression to go
// multiline in a 'single line' formatting.
fn rewrite_pairs_one_line(
    list: &PairList<'_>,
    shape: Shape,
    context: &RewriteContext<'_>,
) -> Option<String> {
    let mut result = String::new();
    let base_shape = shape.block();

    let ((last, _, _), prefix) = list.list.split_last()?;
    let s = list.op.as_str();
    for (_, rewrite, comments) in prefix {
        if let Ok(rewrite) = rewrite {
            if !is_single_line(rewrite) || result.len() > shape.width {
                return None;
            }

            result.push_str(rewrite);
            if let Some(comments) = comments {
                let Ok(()) = comments.append(&mut result, context, shape, None) else {
                    return None;
                };
            } else {
                result.push(' ');
                result.push_str(s);
                result.push(' ');
            }
        } else {
            return None;
        }
    }

    let prefix_len = result.len();
    let cur_shape =
        base_shape.offset_left_opt(last_line_width(&result, context.config.tab_spaces()))?;
    let last_rewrite = last.rewrite(context, cur_shape)?;
    result.push_str(&last_rewrite);

    if first_line_width(&result) > shape.width {
        return None;
    }

    // Check the last expression in the list. We sometimes let this expression
    // go over multiple lines, but we check for some ugly conditions.
    if !(is_single_line(&result) || last_rewrite.starts_with('{'))
        && (last_rewrite.starts_with('(') || prefix_len > context.config.tab_spaces())
    {
        return None;
    }

    wrap_str(
        result,
        context.config.max_width(),
        context.config.tab_spaces(),
        shape,
    )
}

fn nested_pair_shape(
    context: &RewriteContext<'_>,
    shape: Shape,
    span: Span,
) -> Result<Shape, crate::rewrite::ExceedsMaxWidthError> {
    match context.config.indent_style() {
        IndentStyle::Visual => shape.visual_indent(0),
        IndentStyle::Block => shape.block_indent(context.config.tab_spaces()),
    }
    .with_max_width(context.config)
    .sub_width(shape.rhs_overhead(context.config), span)
}

fn rewrite_pairs_multiline(
    list: &PairList<'_>,
    shape: Shape,
    context: &RewriteContext<'_>,
) -> RewriteResult {
    let nested_shape = nested_pair_shape(context, shape, list.span)?;
    let indent_str = nested_shape.indent.to_string_with_newline(context.config);
    let mut result = String::new();

    let (first, rest) = list.list.split_first().unknown_error()?;
    result.push_str(first.1.as_ref().map_err(|&err| err)?);

    let s = list.op.as_str();
    for ((_, _, comments), (e, default_rw, _)) in list.list.iter().zip(rest) {
        if let Some(comments) = comments {
            let rhs = default_rw.as_ref().map_err(|&err| err)?;
            comments.append(&mut result, context, nested_shape, Some((&indent_str, rhs)))?;
            result.push_str(rhs);
            continue;
        }
        // Keep each pipeline stage aligned even after a short receiver.
        if list.op != ast::BinOpKind::Pipe
            && crate::utils::last_line_used_width(
                &result, shape.used_width(), context.config.tab_spaces(),
            ) <= nested_shape.used_width()
        {
            // We must snuggle the next line onto the previous line to avoid an orphan.
            if let Some(line_shape) =
                shape.offset_left_opt(s.len() + 2 + trimmed_last_line_width(&result))
            {
                if let Ok(rewrite) = e.rewrite_result(context, line_shape) {
                    result.push(' ');
                    result.push_str(s);
                    result.push(' ');
                    result.push_str(&rewrite);
                    continue;
                }
            }
        }

        match context.config.binop_separator() {
            SeparatorPlace::Back => {
                result.push(' ');
                result.push_str(s);
                result.push_str(&indent_str);
            }
            SeparatorPlace::Front => {
                result.push_str(&indent_str);
                result.push_str(s);
                result.push(' ');
            }
        }

        result.push_str(default_rw.as_ref().map_err(|&err| err)?);
    }
    Ok(result)
}

// Rewrites a single pair.
pub(crate) fn rewrite_pair<LHS, RHS>(
    lhs: &LHS,
    rhs: &RHS,
    pp: PairParts<'_>,
    context: &RewriteContext<'_>,
    shape: Shape,
    separator_place: SeparatorPlace,
) -> RewriteResult
where
    LHS: Rewrite + Spanned,
    RHS: Rewrite + Spanned,
{
    let tab_spaces = context.config.tab_spaces();
    let lhs_overhead = match separator_place {
        SeparatorPlace::Back => shape.used_width()
            .saturating_add(pp.prefix.len())
            .saturating_add(pp.infix.trim_end().len()),
        SeparatorPlace::Front => shape.used_width(),
    };
    let lhs_shape = Shape {
        width: context.budget(lhs_overhead),
        ..shape
    };
    let lhs_result = lhs
        .rewrite_result(context, lhs_shape)
        .map(|lhs_str| format!("{}{}", pp.prefix, lhs_str))?;

    // Try to put both lhs and rhs on the same line.
    let rhs_orig_result = shape
        .offset_left_opt(last_line_width(&lhs_result, tab_spaces).saturating_add(pp.infix.len()))
        .and_then(|s| s.sub_width_opt(pp.suffix.len()))
        .and_then(|rhs_shape| rhs.rewrite_result(context, rhs_shape).ok());

    if let Some(ref rhs_result) = rhs_orig_result {
        // If the length of the lhs is equal to or shorter than the tab width or
        // the rhs looks like block expression, we put the rhs on the same
        // line with the lhs even if the rhs is multi-lined.
        let allow_same_line = lhs_result.len() <= tab_spaces
            || rhs_result
                .lines()
                .next()
                .map(|first_line| first_line.ends_with('{'))
                .unwrap_or(false);
        if !rhs_result.contains('\n') || allow_same_line {
            let one_line_width = last_line_width(&lhs_result, tab_spaces)
                .saturating_add(pp.infix.len())
                .saturating_add(first_line_width(rhs_result))
                .saturating_add(pp.suffix.len());
            if one_line_width <= shape.width {
                return Ok(format!(
                    "{}{}{}{}",
                    lhs_result, pp.infix, rhs_result, pp.suffix
                ));
            }
        }
    }

    // We have to use multiple lines.
    // Re-evaluate the rhs because we have more space now:
    let mut rhs_shape = match context.config.indent_style() {
        IndentStyle::Visual => shape
            .sub_width(pp.suffix.len() + pp.prefix.len(), rhs.span())?
            .visual_indent(pp.prefix.len()),
        IndentStyle::Block => {
            // Try to calculate the initial constraint on the right hand side.
            let rhs_overhead = shape.rhs_overhead(context.config);
            Shape::indented(shape.indent.block_indent(context.config), context.config)
                .sub_width(rhs_overhead, rhs.span())?
        }
    };
    let infix = match separator_place {
        SeparatorPlace::Back => pp.infix.trim_end(),
        SeparatorPlace::Front => pp.infix.trim_start(),
    };
    if separator_place == SeparatorPlace::Front {
        rhs_shape = rhs_shape.offset_left(infix.len(), rhs.span())?;
    }
    let rhs_result = rhs.rewrite_result(context, rhs_shape)?;
    let indent_str = rhs_shape.indent.to_string_with_newline(context.config);
    let infix_with_sep = match separator_place {
        SeparatorPlace::Back => format!("{infix}{indent_str}"),
        SeparatorPlace::Front => format!("{indent_str}{infix}"),
    };
    Ok(format!(
        "{}{}{}{}",
        lhs_result, infix_with_sep, rhs_result, pp.suffix
    ))
}

// The gaps belong to the outgoing pipe of the operand on its left.
struct PipeComments {
    before: Span,
    after: Span,
}

impl PipeComments {
    fn append(
        &self,
        result: &mut String,
        context: &RewriteContext<'_>,
        shape: Shape,
        multiline: Option<(&str, &str)>,
    ) -> Result<(), RewriteError> {
        let gap = |result: &mut String, span, place| -> Result<(), RewriteError> {
            let used = crate::utils::last_line_used_width(
                result, shape.used_width(), context.config.tab_spaces(),
            );
            let comment = recover_missing_comment_in_span(span, shape, context, used)?;
            result.push_str(&comment);
            // A block comment can be followed by a line comment in the same gap.
            let must_break = comment.contains('\n')
                || CharClasses::new(comment.chars())
                    .last()
                    .is_some_and(|(kind, _)| kind.inside_comment());
            if let Some((indent, rhs)) = multiline {
                let next = match place {
                    SeparatorPlace::Front => "|>",
                    SeparatorPlace::Back => rhs,
                };
                let width = used
                    .saturating_add(comment.len())
                    .saturating_add(1)
                    .saturating_add(first_line_width(next));
                if must_break
                    || context.config.binop_separator() == place
                    || width > shape.used_width().saturating_add(shape.width)
                {
                    result.push_str(indent);
                    return Ok(());
                }
            } else if must_break {
                return Err(RewriteError::Unknown);
            }
            result.push(' ');
            Ok(())
        };
        gap(result, self.before, SeparatorPlace::Front)?;
        result.push_str("|>");
        gap(result, self.after, SeparatorPlace::Back)
    }
}

struct PairList<'a> {
    list: Vec<(&'a ast::Expr, RewriteResult, Option<PipeComments>)>,
    op: ast::BinOpKind,
    span: Span,
}

fn is_ident_or_bool_lit(expr: &ast::Expr) -> bool {
    match &expr.kind {
        ast::ExprKind::Path(None, path) if path.segments.len() == 1 => true,
        ast::ExprKind::Lit(token::Lit {
            kind: token::LitKind::Bool,
            ..
        }) => true,
        ast::ExprKind::Unary(_, expr)
        | ast::ExprKind::AddrOf(_, _, expr)
        | ast::ExprKind::Paren(expr)
        | ast::ExprKind::Try(expr) => is_ident_or_bool_lit(expr),
        E::Array(..) | E::ConstBlock(..) | E::Call(..) | E::MethodCall(..) | E::Tup(..)
        | E::Binary(..) | E::Move(..) | E::Lit(..) | E::Cast(..) | E::Type(..) | E::Let(..)
        | E::If(..) | E::While(..) | E::ForLoop(..) | E::Loop(..) | E::Match(..)
        | E::Closure(..) | E::Block(..) | E::Gen(..) | E::Await(..) | E::Use(..)
        | E::TryBlock(..) | E::Assign(..) | E::AssignOp(..) | E::Field(..) | E::Index(..)
        | E::Range(..) | E::Underscore | E::Path(..) | E::Break(..) | E::Continue(..)
        | E::Ret(..) | E::InlineAsm(..) | E::OffsetOf(..) | E::MacCall(..) | E::Struct(..)
        | E::Repeat(..) | E::Yield(..) | E::Yeet(..) | E::Become(..) | E::IncludedBytes(..)
        | E::FormatArgs(..) | E::UnsafeBinderCast(..) | E::GcaMacro(..) | E::Err(..) | E::Dummy => false,
    }
}

impl<'a> PairList<'a> {
    fn contains_let(&self) -> bool {
        self.list.iter().any(|(expr, _, _)| matches!(expr.kind, ast::ExprKind::Let(..)))
    }

    fn can_rewrite_let_chain_single_line(&self) -> bool {
        let [lhs, rhs] = self.list.as_slice() else {
            return false;
        };
        is_ident_or_bool_lit(lhs.0) && matches!(rhs.0.kind, ast::ExprKind::Let(..))
    }

    fn flatten(expr: &'a ast::Expr, context: &RewriteContext<'_>, shape: Shape) -> Option<Self> {
        let ast::ExprKind::Binary(op, _, _) = expr.kind else {
            return None;
        };
        let top_op = op.node;
        let default_rewrite = |node: &ast::Expr, is_first: bool| {
            if is_first {
                return node.rewrite_result(context, shape);
            }
            let nested_overhead = top_op.as_str().len() + 1;
            let nested_shape = nested_pair_shape(context, shape, node.span)?;
            let default_shape = match context.config.binop_separator() {
                SeparatorPlace::Back => nested_shape.sub_width(nested_overhead, node.span)?,
                SeparatorPlace::Front => nested_shape.offset_left(nested_overhead, node.span)?,
            };
            node.rewrite_result(context, default_shape)
        };

        // Turn a tree of binop expressions into a list using a depth-first,
        // in-order traversal.
        let mut stack = vec![];
        let mut list = vec![];
        let mut node = expr;
        let span = expr.span();
        loop {
            match node.kind {
                ast::ExprKind::Binary(op, ref lhs, ref rhs) if op.node == top_op => {
                    let comments = if top_op == ast::BinOpKind::Pipe
                        && contains_comment(context.snippet(lhs.span.between(rhs.span())))
                    {
                        Some(PipeComments {
                            before: lhs.span.between(op.span),
                            after: op.span.between(rhs.span()),
                        })
                    } else {
                        None
                    };
                    stack.push((rhs.as_ref(), comments));
                    node = lhs;
                }
                E::Array(..) | E::ConstBlock(..) | E::Call(..) | E::MethodCall(..) | E::Tup(..)
                | E::Binary(..) | E::Unary(..) | E::Move(..) | E::Lit(..) | E::Cast(..)
                | E::Type(..) | E::Let(..) | E::If(..) | E::While(..) | E::ForLoop(..)
                | E::Loop(..) | E::Match(..) | E::Closure(..) | E::Block(..) | E::Gen(..)
                | E::Await(..) | E::Use(..) | E::TryBlock(..) | E::Assign(..) | E::AssignOp(..)
                | E::Field(..) | E::Index(..) | E::Range(..) | E::Underscore | E::Path(..)
                | E::AddrOf(..) | E::Break(..) | E::Continue(..) | E::Ret(..) | E::InlineAsm(..)
                | E::OffsetOf(..) | E::MacCall(..) | E::Struct(..) | E::Repeat(..)
                | E::Paren(..) | E::Try(..) | E::Yield(..) | E::Yeet(..) | E::Become(..)
                | E::IncludedBytes(..) | E::FormatArgs(..) | E::UnsafeBinderCast(..)
                | E::GcaMacro(..) | E::Err(..) | E::Dummy => {
                    let rw = default_rewrite(node, list.is_empty());
                    let Some((rhs, comments)) = stack.pop() else {
                        list.push((node, rw, None));
                        break;
                    };
                    list.push((node, rw, comments));
                    node = rhs;
                }
            }
        }

        if list.len() < 2 {
            return None;
        }
        Some(PairList {
            list,
            op: top_op,
            span,
        })
    }
}
