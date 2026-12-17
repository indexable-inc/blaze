// Follows `src/tools/rustfmt/src/chains.rs` at rust-lang/rust 12433c307 (MIT or Apache-2.0).

//! Formatting of chained expressions, i.e., expressions that are chained by
//! dots: struct and enum field access, method calls, and try shorthand (`?`).
//!
//! Instead of walking these subexpressions one-by-one, as is our usual strategy
//! for expression formatting, we collect maximal sequences of these expressions
//! and handle them simultaneously.
//!
//! Whenever possible, the entire chain is put on a single line. If that fails,
//! we put each subexpression on a separate, much like the (default) function
//! argument function argument strategy.
//!
//! Depends on config options: `chain_indent` is the indent to use for
//! blocks in the parent/root/base of the chain (and the rest of the chain's
//! alignment).
//! E.g., `let foo = { aaaa; bbb; ccc }.bar.baz();`, we would layout for the
//! following values of `chain_indent`:
//! Block:
//!
//! ```text
//! let foo = {
//!     aaaa;
//!     bbb;
//!     ccc
//! }.bar
//!     .baz();
//! ```
//!
//! Visual:
//!
//! ```text
//! let foo = {
//!               aaaa;
//!               bbb;
//!               ccc
//!           }
//!           .bar
//!           .baz();
//! ```
//!
//! If the first item in the chain is a block expression, we align the dots with
//! the braces.
//! Block:
//!
//! ```text
//! let a = foo.bar
//!     .baz()
//!     .qux
//! ```
//!
//! Visual:
//!
//! ```text
//! let a = foo.bar
//!            .baz()
//!            .qux
//! ```

use std::borrow::Cow;
use core::cmp::min;

use crate::ast::ExprKind as E;
use crate::ast;
use crate::span::{BytePos, Span, symbol};
use blaze_trace::debug;

use crate::comment::{CharClasses, FullCodeCharKind, RichChar, rewrite_comment};
use crate::config::{IndentStyle, StyleEdition};
use crate::expr::rewrite_call;
use crate::lists::extract_pre_comment;
use crate::macros::convert_try_mac;
use crate::rewrite::{
    Rewrite, RewriteContext, RewriteError, RewriteErrorExt, RewriteResult,
};
use crate::shape::Shape;
use crate::source_map::SpanUtils;
use crate::utils::{
    self, filtered_str_fits, first_line_width, last_line_extendable, last_line_width, mk_sp,
    rewrite_ident, trimmed_last_line_width, wrap_str,
};

pub(crate) fn rewrite_chain(
    expr: &ast::Expr,
    context: &RewriteContext<'_>,
    shape: Shape,
) -> RewriteResult {
    let chain = Chain::from_ast(expr, context).unknown_error()?;
    debug!("rewrite_chain {:?} {:?}", chain, shape);

    // If this is just an expression with some `?`s, then format it trivially and
    // return early.
    if chain.children.is_empty() {
        return chain.parent.rewrite_result(context, shape);
    }

    chain.rewrite_result(context, shape)
}

#[derive(Debug)]
enum CommentPosition {
    SameLine,
    DifferentLine,
}

/// Information about an expression in a chain.
struct SubExpr<'a> {
    expr: Cow<'a, ast::Expr>,
    is_postfix_receiver: bool,
}

/// An expression plus trailing `?`s to be formatted together.
#[derive(Debug)]
struct ChainItem<'a> {
    kind: ChainItemKind<'a>,
    tries: usize,
    // The entire span of the chain item, including the leading dot and any comments, e.g.
    // `.some_method(arg, arg)`, or  `. /* a comment */ my_attribute`.
    span: Span,
}

#[derive(Debug)]
enum ChainItemKind<'a> {
    Parent {
        expr: Cow<'a, ast::Expr>,
        parens: bool,
    },
    MethodCall(symbol::Ident, Vec<Cow<'a, ast::GenericArg>>, Cow<'a, [Box<ast::Expr>]>),
    StructField(symbol::Ident),
    /// Tuple field access like `foo.1`.
    TupleField {
        field: symbol::Ident,
        /// Whether this is a nested tuple access, like `.2` in `foo.1.2`.
        is_nested: bool,
    },
    Await,
    Use,
    Yield,
    /// A comment within a chain, e.g. `parent. item /* comment */.rest`.
    Comment(String, CommentPosition),
}

impl<'a> ChainItemKind<'a> {
    fn is_block_like(&self, context: &RewriteContext<'_>, reps: &str) -> bool {
        match self {
            ChainItemKind::Parent { expr, .. } => utils::is_block_expr(context, expr, reps),
            ChainItemKind::MethodCall(..)
            | ChainItemKind::StructField(..)
            | ChainItemKind::TupleField { .. }
            | ChainItemKind::Await
            | ChainItemKind::Use
            | ChainItemKind::Yield
            | ChainItemKind::Comment(..) => false,
        }
    }

    fn is_tup_field_access_expr(expr: &ast::Expr) -> bool {
        match &expr.kind {
            ast::ExprKind::Field(_, right) => Self::is_tup_field_ident(right),
            E::Array(..) | E::ConstBlock(..) | E::Call(..) | E::MethodCall(..) | E::Tup(..)
            | E::Binary(..) | E::Unary(..) | E::Move(..) | E::Lit(..) | E::Cast(..)
            | E::Type(..) | E::Let(..) | E::If(..) | E::While(..) | E::ForLoop(..) | E::Loop(..)
            | E::Match(..) | E::Closure(..) | E::Block(..) | E::Gen(..) | E::Await(..)
            | E::Use(..) | E::TryBlock(..) | E::Assign(..) | E::AssignOp(..) | E::Index(..)
            | E::Range(..) | E::Underscore | E::Path(..) | E::AddrOf(..) | E::Break(..)
            | E::Continue(..) | E::Ret(..) | E::InlineAsm(..) | E::OffsetOf(..) | E::MacCall(..)
            | E::Struct(..) | E::Repeat(..) | E::Paren(..) | E::Try(..) | E::Yield(..)
            | E::Yeet(..) | E::Become(..) | E::IncludedBytes(..) | E::FormatArgs(..)
            | E::UnsafeBinderCast(..) | E::GcaMacro(..) | E::Err(..) | E::Dummy => false,
        }
    }

    fn is_tup_field_ident(field: &symbol::Ident) -> bool {
        field.name.as_str().chars().all(|c| c.is_ascii_digit())
    }

    fn field(nested: &ast::Expr, field: symbol::Ident) -> Self {
        if Self::is_tup_field_ident(&field) {
            Self::TupleField {
                field,
                is_nested: Self::is_tup_field_access_expr(nested),
            }
        } else {
            Self::StructField(field)
        }
    }

    fn from_ast(
        context: &RewriteContext<'_>,
        expr: Cow<'a, ast::Expr>,
        is_postfix_receiver: bool,
    ) -> (ChainItemKind<'a>, Span, Option<SubExpr<'a>>) {
        let expr_span = expr.span;
        let (kind, nested, end): (Self, Cow<'a, ast::Expr>, _) = match expr {
            Cow::Borrowed(expr) => match &expr.kind {
                ast::ExprKind::MethodCall(call) => {
                    let types = match call.seg.args.as_deref() {
                        Some(ast::GenericArgs::AngleBracketed(data)) => data
                            .args
                            .iter()
                            .filter_map(|x| match x {
                                ast::AngleBracketedArg::Arg(generic_arg) => {
                                    Some(Cow::Borrowed(generic_arg))
                                }
                                ast::AngleBracketedArg::Constraint(_) => None,
                            })
                            .collect(),
                        Some(ast::GenericArgs::Parenthesized(_))
                        | Some(ast::GenericArgs::ParenthesizedElided(_))
                        | None => Default::default(),
                    };
                    let kind = ChainItemKind::MethodCall(
                        call.seg.ident,
                        types,
                        Cow::Borrowed(call.args.as_slice()),
                    );
                    (kind, Cow::Borrowed(&call.receiver), expr_span.hi())
                }
                ast::ExprKind::Field(nested, field) => {
                    let kind = Self::field(nested, *field);
                    (kind, Cow::Borrowed(nested), field.span.hi())
                }
                ast::ExprKind::Await(nested, _) => {
                    (Self::Await, Cow::Borrowed(nested), expr_span.hi())
                }
                ast::ExprKind::Use(nested, _) => {
                    (Self::Use, Cow::Borrowed(nested), expr_span.hi())
                }
                ast::ExprKind::Yield(ast::YieldKind::Postfix(nested)) => {
                    (Self::Yield, Cow::Borrowed(nested), expr_span.hi())
                }
                E::Array(..) | E::ConstBlock(..) | E::Call(..) | E::Tup(..) | E::Binary(..)
                | E::Unary(..) | E::Move(..) | E::Lit(..) | E::Cast(..) | E::Type(..)
                | E::Let(..) | E::If(..) | E::While(..) | E::ForLoop(..) | E::Loop(..)
                | E::Match(..) | E::Closure(..) | E::Block(..) | E::Gen(..) | E::TryBlock(..)
                | E::Assign(..) | E::AssignOp(..) | E::Index(..) | E::Range(..) | E::Underscore
                | E::Path(..) | E::AddrOf(..) | E::Break(..) | E::Continue(..) | E::Ret(..)
                | E::InlineAsm(..) | E::OffsetOf(..) | E::MacCall(..) | E::Struct(..)
                | E::Repeat(..) | E::Paren(..) | E::Try(..)
                | E::Yield(ast::YieldKind::Prefix(_)) | E::Yeet(..)
                | E::Become(..) | E::IncludedBytes(..) | E::FormatArgs(..)
                | E::UnsafeBinderCast(..) | E::GcaMacro(..) | E::Err(..) | E::Dummy => {
                    let parens = is_postfix_receiver && should_add_parens(expr, context);
                    return (
                        ChainItemKind::Parent {
                            expr: Cow::Borrowed(expr),
                            parens,
                        },
                        expr_span,
                        None,
                    );
                }
            },
            Cow::Owned(expr) => match expr.kind {
                ast::ExprKind::MethodCall(call) => {
                    let call = *call;
                    let types = match call.seg.args.map(|a| *a) {
                        Some(ast::GenericArgs::AngleBracketed(data)) => data
                            .args
                            .into_iter()
                            .filter_map(|x| match x {
                                ast::AngleBracketedArg::Arg(generic_arg) => {
                                    Some(Cow::Owned(generic_arg))
                                }
                                ast::AngleBracketedArg::Constraint(_) => None,
                            })
                            .collect(),
                        Some(ast::GenericArgs::Parenthesized(_))
                        | Some(ast::GenericArgs::ParenthesizedElided(_))
                        | None => Default::default(),
                    };
                    let kind = ChainItemKind::MethodCall(
                        call.seg.ident,
                        types,
                        Cow::Owned(call.args.into_iter().collect()),
                    );
                    (kind, Cow::Owned(*call.receiver), expr_span.hi())
                }
                ast::ExprKind::Field(nested, field) => {
                    let kind = Self::field(&nested, field);
                    (kind, Cow::Owned(*nested), field.span.hi())
                }
                ast::ExprKind::Await(nested, _) => {
                    (Self::Await, Cow::Owned(*nested), expr_span.hi())
                }
                ast::ExprKind::Use(nested, _) => {
                    (Self::Use, Cow::Owned(*nested), expr_span.hi())
                }
                ast::ExprKind::Yield(ast::YieldKind::Postfix(nested)) => {
                    (Self::Yield, Cow::Owned(*nested), expr_span.hi())
                }
                E::Array(..) | E::ConstBlock(..) | E::Call(..) | E::Tup(..) | E::Binary(..)
                | E::Unary(..) | E::Move(..) | E::Lit(..) | E::Cast(..) | E::Type(..)
                | E::Let(..) | E::If(..) | E::While(..) | E::ForLoop(..) | E::Loop(..)
                | E::Match(..) | E::Closure(..) | E::Block(..) | E::Gen(..) | E::TryBlock(..)
                | E::Assign(..) | E::AssignOp(..) | E::Index(..) | E::Range(..) | E::Underscore
                | E::Path(..) | E::AddrOf(..) | E::Break(..) | E::Continue(..) | E::Ret(..)
                | E::InlineAsm(..) | E::OffsetOf(..) | E::MacCall(..) | E::Struct(..)
                | E::Repeat(..) | E::Paren(..) | E::Try(..)
                | E::Yield(ast::YieldKind::Prefix(_)) | E::Yeet(..)
                | E::Become(..) | E::IncludedBytes(..) | E::FormatArgs(..)
                | E::UnsafeBinderCast(..) | E::GcaMacro(..) | E::Err(..) | E::Dummy => {
                    let parens = is_postfix_receiver && should_add_parens(&expr, context);
                    return (
                        ChainItemKind::Parent {
                            expr: Cow::Owned(expr),
                            parens,
                        },
                        expr_span,
                        None,
                    );
                }
            },
        };

        let span = mk_sp(nested.span.hi(), end);
        let next = SubExpr {
            expr: Chain::convert_try(nested, context),
            is_postfix_receiver: true,
        };
        // Remove comments from the span.
        let lo = context.snippet_provider.span_before(span, ".");
        (kind, mk_sp(lo, span.hi()), Some(next))
    }
}

impl Rewrite for ChainItem<'_> {
    fn rewrite_result(&self, context: &RewriteContext<'_>, shape: Shape) -> RewriteResult {
        let shape = shape.sub_width(self.tries, self.span)?;
        let rewrite = match self.kind {
            ChainItemKind::Parent {
                ref expr,
                parens: true,
            } => crate::expr::rewrite_paren(context, expr, shape, expr.span)?,
            ChainItemKind::Parent {
                ref expr,
                parens: false,
            } => expr.rewrite_result(context, shape)?,
            ChainItemKind::MethodCall(ident, ref types, ref exprs) => {
                Self::rewrite_method_call(ident, types, exprs, self.span, context, shape)?
            }
            ChainItemKind::StructField(ident) => format!(".{}", rewrite_ident(context, ident)),
            ChainItemKind::TupleField { field, is_nested } => format!(
                "{}.{}",
                if is_nested && context.config.style_edition() <= StyleEdition::Edition2021 {
                    " "
                } else {
                    ""
                },
                rewrite_ident(context, field)
            ),
            ChainItemKind::Await => ".await".to_owned(),
            ChainItemKind::Use => ".use".to_owned(),
            ChainItemKind::Yield => ".yield".to_owned(),
            ChainItemKind::Comment(ref comment, _) => {
                rewrite_comment(comment, false, shape, context.config)?
            }
        };
        Ok(format!("{rewrite}{}", "?".repeat(self.tries)))
    }
}

impl<'a> ChainItem<'a> {
    fn comment(span: Span, comment: String, pos: CommentPosition) -> ChainItem<'a> {
        ChainItem {
            kind: ChainItemKind::Comment(comment, pos),
            tries: 0,
            span,
        }
    }

    fn is_comment(&self) -> bool {
        matches!(self.kind, ChainItemKind::Comment(..))
    }

    fn rewrite_method_call(
        method_name: symbol::Ident,
        types: &[Cow<'_, ast::GenericArg>],
        args: &[Box<ast::Expr>],
        span: Span,
        context: &RewriteContext<'_>,
        shape: Shape,
    ) -> RewriteResult {
        let type_str = if types.is_empty() {
            String::new()
        } else {
            let type_list = types
                .iter()
                .map(|ty| ty.rewrite_result(context, shape))
                .collect::<Result<Vec<_>, RewriteError>>()?;

            format!("::<{}>", type_list.join(", "))
        };
        let callee_str = format!(".{}{}", rewrite_ident(context, method_name), type_str);
        rewrite_call(context, &callee_str, &args, span, shape)
    }
}

#[derive(Debug)]
struct Chain<'a> {
    parent: ChainItem<'a>,
    children: Vec<ChainItem<'a>>,
}

impl<'a> Chain<'a> {
    fn from_ast(expr: &'a ast::Expr, context: &RewriteContext<'_>) -> Option<Chain<'a>> {
        // Un-parse the expression tree into ChainItems
        let mut rev_children = vec![];
        let mut sub_tries = 0;
        let mut cur = Some(SubExpr {
            expr: Cow::Borrowed(expr),
            is_postfix_receiver: false,
        });
        while let Some(subexpr) = cur {
            let next = match subexpr.expr {
                Cow::Borrowed(ast::Expr {
                    kind: ast::ExprKind::Try(inner),
                    ..
                }) => {
                    sub_tries += 1;
                    Some(SubExpr {
                        expr: Self::convert_try(Cow::Borrowed(inner), context),
                        is_postfix_receiver: false,
                    })
                }
                Cow::Owned(ast::Expr {
                    kind: ast::ExprKind::Try(inner),
                    ..
                }) => {
                    sub_tries += 1;
                    Some(SubExpr {
                        expr: Self::convert_try(Cow::Owned(*inner), context),
                        is_postfix_receiver: false,
                    })
                }
                other => {
                    let (kind, span, next) =
                        ChainItemKind::from_ast(context, other, subexpr.is_postfix_receiver);
                    rev_children.push(ChainItem {
                        kind,
                        tries: sub_tries,
                        span,
                    });
                    sub_tries = 0;
                    next
                }
            };
            cur = next;
        }

        fn is_tries(s: &str) -> bool {
            s.chars().all(|c| c == '?')
        }

        fn is_post_comment(s: &str) -> bool {
            s.split('\n').next().is_some_and(|line| line.contains('/'))
        }

        fn handle_post_comment<'a>(
            post_comment_span: Span,
            post_comment_snippet: &str,
            prev_span_end: &mut BytePos,
            children: &mut Vec<ChainItem<'a>>,
        ) {
            let white_spaces = &[' ', '\t'];
            if post_comment_snippet
                .trim_matches(white_spaces)
                .starts_with('\n')
            {
                // No post comment.
                return;
            }
            let trimmed_snippet = trim_tries(post_comment_snippet);
            if is_post_comment(&trimmed_snippet) {
                children.push(ChainItem::comment(
                    post_comment_span,
                    trimmed_snippet.trim().to_owned(),
                    CommentPosition::SameLine,
                ));
                *prev_span_end = post_comment_span.hi();
            }
        }

        let parent = rev_children.pop()?;
        let mut children = vec![];
        let mut prev_span_end = parent.span.hi();
        let mut iter = rev_children.into_iter().rev().peekable();
        if let Some(first_chain_item) = iter.peek() {
            // `parent? /* maybe comment */ . /* maybe comment */ first_child`
            //        ^------------------- ^ comment_span
            let comment_span = mk_sp(prev_span_end, first_chain_item.span.lo());
            let comment_snippet = context.snippet(comment_span);
            if !is_tries(comment_snippet.trim()) {
                handle_post_comment(
                    comment_span,
                    comment_snippet,
                    &mut prev_span_end,
                    &mut children,
                );
            }
        }
        while let Some(chain_item) = iter.next() {
            let comment_snippet = context.snippet(chain_item.span);
            let handle_comment = !is_tries(comment_snippet.trim());

            // Pre-comment
            if handle_comment {
                let pre_comment_span = mk_sp(prev_span_end, chain_item.span.lo());
                let pre_comment_snippet = trim_tries(context.snippet(pre_comment_span));
                if let (Some(pre_comment), _) = extract_pre_comment(&pre_comment_snippet) {
                    if !pre_comment.is_empty() {
                        children.push(ChainItem::comment(
                            pre_comment_span,
                            pre_comment.to_owned(),
                            CommentPosition::DifferentLine,
                        ));
                    }
                }
            }

            prev_span_end = chain_item.span.hi();
            children.push(chain_item);

            // Post-comment
            if !handle_comment {
                continue;
            }

            let Some(next) = iter.peek() else { break };
            let post_comment_span = mk_sp(prev_span_end, next.span.lo());
            let post_comment_snippet = context.snippet(post_comment_span);
            handle_post_comment(
                post_comment_span,
                post_comment_snippet,
                &mut prev_span_end,
                &mut children,
            );
        }

        Some(Chain { parent, children })
    }

    fn convert_try(expr: Cow<'a, ast::Expr>, context: &RewriteContext<'_>) -> Cow<'a, ast::Expr> {
        if let ast::ExprKind::MacCall(mac) = &expr.kind {
            if context.config.use_try_shorthand() {
                if let Some(converted) = convert_try_mac(mac, context) {
                    return Cow::Owned(converted);
                }
            }
        }
        expr
    }
}

impl Rewrite for Chain<'_> {
    fn rewrite_result(&self, context: &RewriteContext<'_>, shape: Shape) -> RewriteResult {
        debug!("rewrite chain {:?} {:?}", self, shape);

        let mut formatter = ChainFormatter::new(self);
        let root = match context.config.indent_style() {
            IndentStyle::Block => formatter.format_block_root(&self.parent, context, shape)?,
            IndentStyle::Visual => formatter.format_visual_root(&self.parent, context, shape)?,
        };
        if let Some(result) = formatter.pure_root() {
            return wrap_str(
                result,
                context.config.max_width(),
                context.config.tab_spaces(),
                shape,
            )
            .max_width_error(shape.width, self.parent.span);
        }

        let first = self.children.first().unwrap_or(&self.parent);
        let last = self.children.last().unwrap_or(&self.parent);
        let children_span = mk_sp(first.span.lo(), last.span.hi());
        let full_span = self.parent.span.with_hi(children_span.hi());

        // Decide how to layout the rest of the chain.
        let child_shape = match root {
            RootLayout::Block { ends_with_block } => shape
                .block_indent(if ends_with_block { 0 } else { context.config.tab_spaces() })
                .with_max_width(context.config),
            RootLayout::Visual { offset } => shape
                .with_max_width(context.config)
                .offset_left(offset, children_span)?
                .visual_indent(0),
        };

        formatter.format_children(context, child_shape)?;
        let may_extend = matches!(root, RootLayout::Block { .. });
        formatter.format_last_child(may_extend, context, shape, child_shape)?;

        let result = formatter.join_rewrites(context, child_shape)?;
        wrap_str(
            result,
            context.config.max_width(),
            context.config.tab_spaces(),
            shape,
        )
        .max_width_error(shape.width, full_span)
    }
}

// The root includes the parent and any children kept on the first line to
// avoid an orphan. Its layout determines how the remaining children indent.
enum RootLayout {
    Block { ends_with_block: bool },
    Visual { offset: usize },
}

struct ChainFormatter<'a> {
    // The current working set of child items.
    children: &'a [ChainItem<'a>],
    // The current rewrites of items (includes trailing `?`s, but not any way to
    // connect the rewrites together).
    rewrites: Vec<String>,
    // Whether the chain can fit on one line.
    fits_single_line: bool,
    // The number of children in the chain. This is not equal to `self.children.len()`
    // because `self.children` will change size as we process the chain.
    child_count: usize,
}

impl<'a> ChainFormatter<'a> {
    fn new(chain: &'a Chain<'a>) -> Self {
        Self {
            children: &chain.children,
            rewrites: Vec::with_capacity(chain.children.len().min(crate::MAX_INITIAL_CAPACITY)),
            fits_single_line: false,
            child_count: chain.children.len(),
        }
    }

    fn pure_root(&mut self) -> Option<String> {
        if self.children.is_empty() && self.rewrites.len() == 1 {
            self.rewrites.pop()
        } else {
            None
        }
    }

    fn format_children(
        &mut self,
        context: &RewriteContext<'_>,
        child_shape: Shape,
    ) -> Result<(), RewriteError> {
        let (_, preceding) = self.children.split_last().unknown_error()?;
        for item in preceding {
            let rewrite = item.rewrite_result(context, child_shape)?;
            self.rewrites.push(rewrite);
        }
        Ok(())
    }

    // Rewrite the last child. The last child of a chain requires special treatment. We need to
    // know whether 'overflowing' the last child make a better formatting:
    //
    // A chain with overflowing the last child:
    // ```text
    // parent.child1.child2.last_child(
    //     a,
    //     b,
    //     c,
    // )
    // ```
    //
    // A chain without overflowing the last child (in vertical layout):
    // ```text
    // parent
    //     .child1
    //     .child2
    //     .last_child(a, b, c)
    // ```
    //
    // In particular, overflowing is effective when the last child is a method with a multi-lined
    // block-like argument (e.g., closure):
    // ```text
    // parent.child1.child2.last_child(|a, b, c| {
    //     let x = foo(a, b, c);
    //     let y = bar(a, b, c);
    //
    //     // ...
    //
    //     result
    // })
    // ```
    fn format_last_child(
        &mut self,
        may_extend: bool,
        context: &RewriteContext<'_>,
        shape: Shape,
        child_shape: Shape,
    ) -> Result<(), RewriteError> {
        let last = self.children.last().unknown_error()?;
        let root = self.rewrites.first().unknown_error()?;
        let extendable = may_extend && last_line_extendable(root);
        let prev_last_line_width = last_line_width(root, context.config.tab_spaces());

        // ChainItem reserves and prints its own trailing '?'s. The last
        // rewrite's measured width therefore already includes them.
        let almost_total = if extendable {
            prev_last_line_width
        } else {
            self.rewrites
                .iter()
                .map(|rw| utils::unicode_str_width(rw))
                .sum()
        };
        let one_line_budget = if self.child_count == 1 {
            shape.width
        } else {
            min(shape.width, context.config.chain_width())
        }
        .saturating_sub(almost_total);

        let all_in_one_line = !self.children.iter().any(ChainItem::is_comment)
            && self.rewrites.iter().all(|s| !s.contains('\n'))
            && one_line_budget > 0;
        let overhead = shape.rhs_overhead(context.config);
        let last_shape = if all_in_one_line {
            shape
        } else if extendable {
            child_shape
        } else {
            child_shape.sub_width(overhead, last.span)?
        };

        let mut last_subexpr_str = None;
        if all_in_one_line || extendable {
            // First we try to 'overflow' the last child and see if it looks better than using
            // vertical layout.
            let one_line_shape = if context.use_block_indent() {
                last_shape.offset_left_opt(almost_total)
            } else {
                last_shape
                    .visual_indent(almost_total)
                    .sub_width_opt(almost_total)
            };

            if let Some(one_line_shape) = one_line_shape {
                if let Ok(rw) = last.rewrite_result(context, one_line_shape) {
                    // We allow overflowing here only if both of the following conditions match:
                    // 1. The entire chain fits in a single line except the last child.
                    // 2. `last_child_str.lines().count() >= 5`.
                    let line_count = rw.lines().count();
                    let could_fit_single_line = first_line_width(&rw) <= one_line_budget;
                    // A vertical retry cannot improve a one-line child. Repeating
                    // it at every nested method argument multiplies the work.
                    if could_fit_single_line && (line_count == 1 || line_count >= 5) {
                        last_subexpr_str = Some(rw);
                        self.fits_single_line = all_in_one_line;
                    } else {
                        // We could not know whether overflowing is better than using vertical
                        // layout, just by looking at the overflowed rewrite. Now we rewrite the
                        // last child on its own line, and compare two rewrites to choose which is
                        // better.
                        let last_shape = child_shape.sub_width(overhead, last.span)?;
                        match last.rewrite_result(context, last_shape) {
                            Ok(new_rw) if !could_fit_single_line => {
                                last_subexpr_str = Some(new_rw);
                            }
                            Ok(ref new_rw) if new_rw.lines().count() >= line_count => {
                                last_subexpr_str = Some(rw);
                                self.fits_single_line = could_fit_single_line && all_in_one_line;
                            }
                            Ok(new_rw) => {
                                last_subexpr_str = Some(new_rw);
                            }
                            Err(_) => {
                                last_subexpr_str = Some(rw);
                                self.fits_single_line = could_fit_single_line && all_in_one_line;
                            }
                        }
                    }
                }
            }
        }

        let last_subexpr_str = match last_subexpr_str {
            Some(rewrite) => rewrite,
            None => {
                let fallback = if context.use_block_indent() {
                    last_shape
                } else {
                    child_shape.sub_width(overhead, last.span)?
                };
                last.rewrite_result(context, fallback)?
            }
        };
        self.rewrites.push(last_subexpr_str);
        Ok(())
    }

    fn join_rewrites(&self, context: &RewriteContext<'_>, child_shape: Shape) -> RewriteResult {
        let connector = if self.fits_single_line {
            // Yay, we can put everything on one line.
            Cow::from("")
        } else {
            // Use new lines.
            if context.force_one_line_chain.get() {
                return Err(RewriteError::ExceedsMaxWidth {
                    configured_width: child_shape.width,
                    span: self.children.last().unknown_error()?.span,
                });
            }
            child_shape.to_string_with_newline(context.config)
        };

        let mut rewrite_iter = self.rewrites.iter();
        let mut result = rewrite_iter.next().unknown_error()?.as_str().to_owned();
        let children_iter = self.children.iter();
        let iter = rewrite_iter.zip(children_iter);

        for (rewrite, chain_item) in iter {
            match chain_item.kind {
                ChainItemKind::Comment(_, CommentPosition::SameLine) => result.push(' '),
                ChainItemKind::Comment(_, CommentPosition::DifferentLine)
                | ChainItemKind::Parent { .. }
                | ChainItemKind::MethodCall(..)
                | ChainItemKind::StructField(_)
                | ChainItemKind::TupleField { .. }
                | ChainItemKind::Await
                | ChainItemKind::Use
                | ChainItemKind::Yield => result.push_str(&connector),
            }
            result.push_str(rewrite);
        }

        Ok(result)
    }

    fn format_block_root(
        &mut self,
        parent: &ChainItem<'_>,
        context: &RewriteContext<'_>,
        shape: Shape,
    ) -> Result<RootLayout, RewriteError> {
        let mut root_rewrite: String = parent.rewrite_result(context, shape)?;

        let mut root_ends_with_block = parent.kind.is_block_like(context, &root_rewrite);
        let tab_width = context.config.tab_spaces().saturating_sub(shape.offset);

        let mut root_width = first_line_width(&root_rewrite);
        while root_width <= tab_width && !root_rewrite.contains('\n') {
            let Some((item, rest)) = self.children.split_first() else { break };
            if let ChainItemKind::Comment(..) = item.kind {
                break;
            }
            let shape = shape.offset_left(root_width, item.span)?;
            match &item.rewrite_result(context, shape) {
                Ok(rewrite) => {
                    root_width = root_width.saturating_add(first_line_width(rewrite));
                    root_rewrite.push_str(rewrite);
                }
                Err(_) => break,
            }

            root_ends_with_block = last_line_extendable(&root_rewrite);

            self.children = rest;
        }
        self.rewrites.push(root_rewrite);
        Ok(RootLayout::Block { ends_with_block: root_ends_with_block })
    }

    fn format_visual_root(
        &mut self,
        parent: &ChainItem<'_>,
        context: &RewriteContext<'_>,
        shape: Shape,
    ) -> Result<RootLayout, RewriteError> {
        let parent_shape = shape.visual_indent(0);
        let mut root_rewrite = parent.rewrite_result(context, parent_shape)?;
        let multiline = root_rewrite.contains('\n');
        let mut offset = if multiline {
            last_line_width(&root_rewrite, context.config.tab_spaces())
                .saturating_sub(shape.used_width())
        } else {
            trimmed_last_line_width(&root_rewrite)
        };

        if !multiline || parent.kind.is_block_like(context, &root_rewrite) {
            let (item, rest) = self.children.split_first().unknown_error()?;
            if let ChainItemKind::Comment(..) = item.kind {
                self.rewrites.push(root_rewrite);
                return Ok(RootLayout::Visual { offset });
            }
            let child_shape = parent_shape
                .visual_indent(offset)
                .sub_width(offset, item.span)?;
            let rewrite = item.rewrite_result(context, child_shape)?;
            if filtered_str_fits(
                &rewrite,
                context.config.max_width(),
                context.config.tab_spaces(),
                shape,
            ) {
                root_rewrite.push_str(&rewrite);
            } else {
                // We couldn't fit in at the visual indent, try the last
                // indent.
                let rewrite = item.rewrite_result(context, parent_shape)?;
                root_rewrite.push_str(&rewrite);
                offset = 0;
            }

            self.children = rest;
        }

        self.rewrites.push(root_rewrite);
        Ok(RootLayout::Visual { offset })
    }
}

#[test]
fn chain_width_and_nested_method_arguments_are_stable() {
    let exact = "receiver.result?";
    for (src, width, want) in [
        // The enclosing function adds four columns.
        (exact, exact.len() + 4, exact),
        ("ééé.data.processing_result", 26, "ééé.data\n    .processing_result"),
        (
            "outer.call(outer.call(outer.call(outer.call(outer.call(x)))))",
            100,
            "outer.call(outer.call(outer.call(outer.call(outer.call(x)))))",
        ),
    ] {
        let mut config = crate::Config::default();
        config.set().max_width(width);
        for input in [src, want] {
            let Some(formatted) = crate::format_code_block(input, &config, false) else {
                panic!("the chain parses and fits");
            };
            assert_eq!(formatted.snippet, want);
        }
    }
}

/// Removes try operators (`?`s) that appear in the given string. If removing
/// them leaves an empty line, remove that line as well unless it is the first
/// line (we need the first newline for detecting pre/post comment).
fn trim_tries(s: &str) -> String {
    let mut result = String::with_capacity(s.len().min(crate::MAX_INITIAL_CAPACITY));
    let mut line_buffer = String::with_capacity(s.len().min(crate::MAX_INITIAL_CAPACITY));
    for (kind, rich_char) in CharClasses::new(s.chars()) {
        match rich_char.get_char() {
            '\n' => {
                if result.is_empty() || !line_buffer.trim().is_empty() {
                    result.push_str(&line_buffer);
                    result.push('\n')
                }
                line_buffer.clear();
            }
            '?' if kind == FullCodeCharKind::Normal => continue,
            c => line_buffer.push(c),
        }
    }
    if !line_buffer.trim().is_empty() {
        result.push_str(&line_buffer);
    }
    result
}

/// Whether a method call's receiver needs parenthesis, like
/// ```rust,ignore
/// || .. .method();
/// || 1.. .method();
/// 1. .method();
/// ```
/// Which all need parenthesis or a space before `.method()`.
pub(crate) fn should_add_parens(expr: &ast::Expr, context: &RewriteContext<'_>) -> bool {
    match expr.kind {
        ast::ExprKind::Lit(ref lit) => crate::expr::lit_ends_in_dot(lit, context),
        ast::ExprKind::Closure(ref cl) => match cl.body.kind {
            ast::ExprKind::Range(_, _, ast::RangeLimits::HalfOpen) => true,
            ast::ExprKind::Lit(ref lit) => crate::expr::lit_ends_in_dot(lit, context),
            E::Array(..) | E::ConstBlock(..) | E::Call(..) | E::MethodCall(..) | E::Tup(..)
            | E::Binary(..) | E::Unary(..) | E::Move(..) | E::Cast(..) | E::Type(..)
            | E::Let(..) | E::If(..) | E::While(..) | E::ForLoop(..) | E::Loop(..)
            | E::Match(..) | E::Closure(..) | E::Block(..) | E::Gen(..) | E::Await(..)
            | E::Use(..) | E::TryBlock(..) | E::Assign(..) | E::AssignOp(..) | E::Field(..)
            | E::Index(..) | E::Range(_, _, ast::RangeLimits::Closed)
            | E::Underscore | E::Path(..) | E::AddrOf(..)
            | E::Break(..) | E::Continue(..) | E::Ret(..) | E::InlineAsm(..) | E::OffsetOf(..)
            | E::MacCall(..) | E::Struct(..) | E::Repeat(..) | E::Paren(..) | E::Try(..)
            | E::Yield(..) | E::Yeet(..) | E::Become(..) | E::IncludedBytes(..)
            | E::FormatArgs(..) | E::UnsafeBinderCast(..) | E::GcaMacro(..) | E::Err(..)
            | E::Dummy => false,
        },
        E::Array(..) | E::ConstBlock(..) | E::Call(..) | E::MethodCall(..) | E::Tup(..)
        | E::Binary(..) | E::Unary(..) | E::Move(..) | E::Cast(..) | E::Type(..) | E::Let(..)
        | E::If(..) | E::While(..) | E::ForLoop(..) | E::Loop(..) | E::Match(..) | E::Block(..)
        | E::Gen(..) | E::Await(..) | E::Use(..) | E::TryBlock(..) | E::Assign(..)
        | E::AssignOp(..) | E::Field(..) | E::Index(..) | E::Range(..) | E::Underscore
        | E::Path(..) | E::AddrOf(..) | E::Break(..) | E::Continue(..) | E::Ret(..)
        | E::InlineAsm(..) | E::OffsetOf(..) | E::MacCall(..) | E::Struct(..) | E::Repeat(..)
        | E::Paren(..) | E::Try(..) | E::Yield(..) | E::Yeet(..) | E::Become(..)
        | E::IncludedBytes(..) | E::FormatArgs(..) | E::UnsafeBinderCast(..) | E::GcaMacro(..)
        | E::Err(..) | E::Dummy => false,
    }
}
