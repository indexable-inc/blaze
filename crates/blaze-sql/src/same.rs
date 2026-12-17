//! Tree equality that ignores spans: what a round trip through the printer and the parser
//! keeps.
//!
//! Two names are the same when both are quoted and their text is equal, or both are unquoted
//! and their text is equal without regard to ASCII case. Parameter names compare exactly.
//! Reals compare by their bits, blobs' hex digits without regard to case. A tree deeper than
//! [`MAX_DEPTH`] is the same as nothing: the parser makes no such tree, and the bound keeps
//! the walk off the end of the stack.

#![blaze::sans_io]

use core::alloc::Allocator;
use core::cell::Cell;
use core::cmp::Ordering;

use crate::ast::{CallArgs, Expr, ExprKind, From, Name, ResultColumn, Statement, TableRef, UnaryOp};
use crate::infer::{chain_text, compare_text};
use crate::parse::MAX_DEPTH;

/// Whether two trees are one statement: equal but for spans, with unquoted names compared
/// without regard to ASCII case.
#[blaze::noalloc]
#[blaze::nonblocking]
pub fn same<A: Allocator, B: Allocator>(a: &Statement<'_, A>, b: &Statement<'_, B>) -> bool {
    match a {
        Statement::Select(a) => {
            let Statement::Select(b) = b else {
                return false;
            };
            a.distinct == b.distinct
                && result_columns(&a.columns, &b.columns)
                && option(a.from.as_ref(), b.from.as_ref(), from)
                && option(a.filter.as_ref(), b.filter.as_ref(), same_expr)
                && list(&a.group_by, &b.group_by, same_expr)
                && option(a.having.as_ref(), b.having.as_ref(), same_expr)
                && list(&a.order_by, &b.order_by, |a, b| {
                    a.descending == b.descending && same_expr(&a.expr, &b.expr)
                })
                && option(a.limit.as_ref(), b.limit.as_ref(), same_expr)
                && option(a.offset.as_ref(), b.offset.as_ref(), same_expr)
        }
        Statement::Insert(a) => {
            let Statement::Insert(b) = b else {
                return false;
            };
            name(&a.table, &b.table)
                && list(&a.columns, &b.columns, name)
                && list(&a.rows, &b.rows, |a, b| list(a, b, same_expr))
                && result_columns(&a.returning, &b.returning)
        }
        Statement::Update(a) => {
            let Statement::Update(b) = b else {
                return false;
            };
            name(&a.table, &b.table)
                && list(&a.sets, &b.sets, |a, b| {
                    name(&a.column, &b.column) && same_expr(&a.value, &b.value)
                })
                && option(a.filter.as_ref(), b.filter.as_ref(), same_expr)
                && result_columns(&a.returning, &b.returning)
        }
        Statement::Delete(a) => {
            let Statement::Delete(b) = b else {
                return false;
            };
            name(&a.table, &b.table)
                && option(a.filter.as_ref(), b.filter.as_ref(), same_expr)
                && result_columns(&a.returning, &b.returning)
        }
    }
}

/// [`same`] for two expressions.
#[blaze::noalloc]
#[blaze::nonblocking]
pub fn same_expr<A: Allocator, B: Allocator>(a: &Expr<'_, A>, b: &Expr<'_, B>) -> bool {
    let complete = Cell::new(true);
    expr(a, b, 1, &complete).is_eq() && complete.get()
}

/// Structural order for the already typed subset. Truncated subtrees tie for
/// sorting, but can never establish public equality (see the completion flag).
pub(crate) fn compare_expr<A: Allocator, B: Allocator>(
    a: &Expr<'_, A>,
    b: &Expr<'_, B>,
) -> Ordering {
    expr(a, b, 1, &Cell::new(true))
}

fn folded(a: &str, b: &str) -> Ordering {
    a.bytes().map(|c| c.to_ascii_lowercase()).cmp(b.bytes().map(|c| c.to_ascii_lowercase()))
}

fn compare_name(a: &Name<'_>, b: &Name<'_>) -> Ordering {
    a.quoted.cmp(&b.quoted).then_with(|| {
        if a.quoted { a.text.cmp(b.text) } else { folded(a.text, b.text) }
    })
}

fn name(a: &Name<'_>, b: &Name<'_>) -> bool {
    compare_name(a, b).is_eq()
}

fn param(a: &Name<'_>, b: &Name<'_>) -> Ordering {
    (a.quoted, a.text).cmp(&(b.quoted, b.text))
}

fn compare_option<T, U>(
    a: Option<&T>,
    b: Option<&U>,
    compare: impl Fn(&T, &U) -> Ordering,
) -> Ordering {
    match (a, b) {
        (Some(a), Some(b)) => compare(a, b),
        (None, None) => Ordering::Equal,
        (None, Some(_)) => Ordering::Less,
        (Some(_), None) => Ordering::Greater,
    }
}

fn compare_list<T, U>(a: &[T], b: &[U], compare: impl Fn(&T, &U) -> Ordering) -> Ordering {
    let len = a.len().cmp(&b.len());
    if !len.is_eq() {
        return len;
    }
    for (left, right) in a.iter().zip(b) {
        let order = compare(left, right);
        if !order.is_eq() {
            return order;
        }
    }
    Ordering::Equal
}

fn option<T, U>(a: Option<&T>, b: Option<&U>, same: impl Fn(&T, &U) -> bool) -> bool {
    #[cfg(all(test, target_thread_local))]
    crate::tests::stack::touch();
    match (a, b) {
        (Some(a), Some(b)) => same(a, b),
        (None, None) => true,
        (Some(_), None) | (None, Some(_)) => false,
    }
}

fn list<T, U>(a: &[T], b: &[U], same: impl Fn(&T, &U) -> bool) -> bool {
    #[cfg(all(test, target_thread_local))]
    crate::tests::stack::touch();
    a.len() == b.len() && a.iter().zip(b).all(|(a, b)| same(a, b))
}

fn table_ref(a: &TableRef<'_>, b: &TableRef<'_>) -> bool {
    name(&a.table, &b.table) && option(a.alias.as_ref(), b.alias.as_ref(), name)
}

fn from<A: Allocator, B: Allocator>(a: &From<'_, A>, b: &From<'_, B>) -> bool {
    table_ref(&a.first, &b.first)
        && list(&a.joins, &b.joins, |a, b| {
            a.kind == b.kind && table_ref(&a.table, &b.table) && same_expr(&a.on, &b.on)
        })
}

fn result_columns<A: Allocator, B: Allocator>(
    a: &[ResultColumn<'_, A>],
    b: &[ResultColumn<'_, B>],
) -> bool {
    list(a, b, |a, b| match a {
        ResultColumn::Star { .. } => matches!(b, ResultColumn::Star { .. }),
        ResultColumn::TableStar { table: a } => {
            let ResultColumn::TableStar { table: b } = b else {
                return false;
            };
            name(a, b)
        }
        ResultColumn::Expr { expr: a, alias: a_alias } => {
            let ResultColumn::Expr { expr: b, alias: b_alias } = b else {
                return false;
            };
            same_expr(a, b) && option(a_alias.as_ref(), b_alias.as_ref(), name)
        }
    })
}

fn rank<A: Allocator>(kind: &ExprKind<'_, A>) -> u8 {
    match kind {
        ExprKind::Null => 0,
        ExprKind::Boolean(_) => 1,
        ExprKind::Integer(_) => 2,
        ExprKind::Real(_) => 3,
        ExprKind::Text(_) => 4,
        ExprKind::Blob(_) => 5,
        ExprKind::Column { .. } => 6,
        ExprKind::Param(_) => 7,
        ExprKind::Unary { .. } => 8,
        ExprKind::Chain { .. } => 9,
        ExprKind::Compare { .. } => 10,
        ExprKind::IsNull { .. } => 11,
        ExprKind::InList { .. } => 12,
        ExprKind::InParam { .. } => 13,
        ExprKind::Between { .. } => 14,
        ExprKind::Like { .. } => 15,
        ExprKind::Case { .. } => 16,
        ExprKind::Cast { .. } => 17,
        ExprKind::Call { .. } => 18,
        ExprKind::Analytic(_) => 19,
    }
}

fn unary_rank(op: UnaryOp) -> u8 {
    match op {
        UnaryOp::Neg => 0,
        UnaryOp::Not => 1,
    }
}

/// `a` and `b`, `depth` levels down their expressions (the top is 1).
fn expr<A: Allocator, B: Allocator>(
    a: &Expr<'_, A>,
    b: &Expr<'_, B>,
    depth: u32,
    complete: &Cell<bool>,
) -> Ordering {
    #[cfg(all(test, target_thread_local))]
    crate::tests::stack::touch();
    if depth > MAX_DEPTH {
        complete.set(false);
        return Ordering::Equal;
    }
    let below = depth + 1;
    let sub = |a: &Expr<'_, A>, b: &Expr<'_, B>| expr(a, b, below, complete);
    let different = || rank(&a.kind).cmp(&rank(&b.kind));
    // Each arm names `a`'s variant and takes `b`'s fields with a `let`: a `b` of another
    // variant is not the same.
    let pair = (&a.kind, &b.kind);
    match &a.kind {
        ExprKind::Null => different(),
        ExprKind::Boolean(_) => {
            let (ExprKind::Boolean(a), ExprKind::Boolean(b)) = pair else {
                return different();
            };
            a.cmp(b)
        }
        ExprKind::Integer(_) => {
            let (ExprKind::Integer(a), ExprKind::Integer(b)) = pair else {
                return different();
            };
            a.cmp(b)
        }
        ExprKind::Real(_) => {
            let (ExprKind::Real(a), ExprKind::Real(b)) = pair else {
                return different();
            };
            a.to_bits().cmp(&b.to_bits())
        }
        ExprKind::Text(_) => {
            let (ExprKind::Text(a), ExprKind::Text(b)) = pair else {
                return different();
            };
            a.cmp(b)
        }
        ExprKind::Blob(_) => {
            let (ExprKind::Blob(a), ExprKind::Blob(b)) = pair else {
                return different();
            };
            folded(a, b)
        }
        ExprKind::Column { .. } => {
            let (
                ExprKind::Column { table: a_table, column: a_column },
                ExprKind::Column { table: b_table, column: b_column },
            ) = pair
            else {
                return different();
            };
            compare_option(a_table.as_ref(), b_table.as_ref(), compare_name)
                .then_with(|| compare_name(a_column, b_column))
        }
        ExprKind::Param(_) => {
            let (ExprKind::Param(a), ExprKind::Param(b)) = pair else {
                return different();
            };
            param(a, b)
        }
        ExprKind::Unary { .. } => {
            let (
                ExprKind::Unary { op: a_op, operand: a },
                ExprKind::Unary { op: b_op, operand: b },
            ) = pair
            else {
                return different();
            };
            unary_rank(*a_op).cmp(&unary_rank(*b_op)).then_with(|| sub(a, b))
        }
        ExprKind::Chain { .. } => {
            let (
                ExprKind::Chain { first: a_first, rest: a_rest },
                ExprKind::Chain { first: b_first, rest: b_rest },
            ) = pair
            else {
                return different();
            };
            sub(a_first, b_first).then_with(|| {
                compare_list(a_rest, b_rest, |a, b| {
                    chain_text(a.op).cmp(chain_text(b.op)).then_with(|| sub(&a.operand, &b.operand))
                })
            })
        }
        ExprKind::Compare { .. } => {
            let (
                ExprKind::Compare { op: a_op, left: a_left, right: a_right },
                ExprKind::Compare { op: b_op, left: b_left, right: b_right },
            ) = pair
            else {
                return different();
            };
            compare_text(*a_op).cmp(compare_text(*b_op))
                .then_with(|| sub(a_left, b_left))
                .then_with(|| sub(a_right, b_right))
        }
        ExprKind::IsNull { .. } => {
            let (
                ExprKind::IsNull { operand: a, negated: a_negated },
                ExprKind::IsNull { operand: b, negated: b_negated },
            ) = pair
            else {
                return different();
            };
            a_negated.cmp(b_negated).then_with(|| sub(a, b))
        }
        ExprKind::InList { .. } => {
            let (
                ExprKind::InList { operand: a, list: a_list, negated: a_negated },
                ExprKind::InList { operand: b, list: b_list, negated: b_negated },
            ) = pair
            else {
                return different();
            };
            a_negated.cmp(b_negated).then_with(|| sub(a, b))
                .then_with(|| compare_list(a_list, b_list, sub))
        }
        ExprKind::InParam { .. } => {
            let (
                ExprKind::InParam { operand: a, list: a_list, negated: a_negated },
                ExprKind::InParam { operand: b, list: b_list, negated: b_negated },
            ) = pair
            else {
                return different();
            };
            a_negated.cmp(b_negated).then_with(|| sub(a, b))
                .then_with(|| param(a_list, b_list))
        }
        ExprKind::Between { .. } => {
            let (
                ExprKind::Between { operand: a, low: a_low, high: a_high, negated: a_negated },
                ExprKind::Between { operand: b, low: b_low, high: b_high, negated: b_negated },
            ) = pair
            else {
                return different();
            };
            a_negated.cmp(b_negated).then_with(|| sub(a, b))
                .then_with(|| sub(a_low, b_low))
                .then_with(|| sub(a_high, b_high))
        }
        ExprKind::Like { .. } => {
            let (
                ExprKind::Like { operand: a, pattern: a_pattern, negated: a_negated },
                ExprKind::Like { operand: b, pattern: b_pattern, negated: b_negated },
            ) = pair
            else {
                return different();
            };
            a_negated.cmp(b_negated).then_with(|| sub(a, b))
                .then_with(|| sub(a_pattern, b_pattern))
        }
        ExprKind::Case { .. } => {
            let (
                ExprKind::Case { operand: a_operand, arms: a_arms, otherwise: a_otherwise },
                ExprKind::Case { operand: b_operand, arms: b_arms, otherwise: b_otherwise },
            ) = pair
            else {
                return different();
            };
            compare_option(a_operand.as_deref(), b_operand.as_deref(), sub)
                .then_with(|| compare_list(a_arms, b_arms, |a, b| {
                    sub(&a.when, &b.when).then_with(|| sub(&a.then, &b.then))
                }))
                .then_with(|| compare_option(a_otherwise.as_deref(), b_otherwise.as_deref(), sub))
        }
        ExprKind::Cast { .. } => {
            let (ExprKind::Cast { operand: a, to: a_to }, ExprKind::Cast { operand: b, to: b_to }) =
                pair
            else {
                return different();
            };
            a_to.name().cmp(&b_to.name()).then_with(|| sub(a, b))
        }
        ExprKind::Call { .. } => {
            let (
                ExprKind::Call { function: a_function, args: a_args },
                ExprKind::Call { function: b_function, args: b_args },
            ) = pair
            else {
                return different();
            };
            compare_name(a_function, b_function)
                .then_with(|| call_args(a_args, b_args, below, complete))
        }
        // The subset's comparison: a query-grammar form is never the same as anything, itself
        // included, so no subset rule (`group by` cover, `distinct` order) ever matches one.
        ExprKind::Analytic(_) => {
            complete.set(false);
            different()
        }
    }
}

/// The arguments of two calls, each argument `depth` levels down its expression.
fn call_args<A: Allocator, B: Allocator>(
    a: &CallArgs<'_, A>,
    b: &CallArgs<'_, B>,
    depth: u32,
    complete: &Cell<bool>,
) -> Ordering {
    match (a, b) {
        (CallArgs::Star, CallArgs::Star) => Ordering::Equal,
        (CallArgs::Star, CallArgs::List { .. }) => Ordering::Less,
        (CallArgs::List { .. }, CallArgs::Star) => Ordering::Greater,
        (
            CallArgs::List { distinct: a_distinct, args: a_args },
            CallArgs::List { distinct: b_distinct, args: b_args },
        ) => a_distinct.cmp(b_distinct).then_with(|| {
            compare_list(a_args, b_args, |a, b| expr(a, b, depth, complete))
        }),
    }
}
