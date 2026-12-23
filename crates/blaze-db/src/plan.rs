//! Cost-aware physical query planner over [`blaze_sql::ast::Statement`].
//!
//! Analyzes `WHERE` predicates (conjunctions of `=`, `<`, `<=`, `>`, `>=`, `BETWEEN`) against the
//! [`Catalog`]'s primary key and secondary indexes to choose the cheapest access path:
//! 1. `PkPointGet` (O(log N) single primary B+Tree seek)
//! 2. `IndexPointGet` (O(log N) secondary-index seek -> PK fetch)
//! 3. `PkRangeScan` (O(log N + K) primary B+Tree range scan)
//! 4. `IndexRangeScan` (O(log N + K) secondary-index range scan -> PK fetch)
//! 5. `SeqScan` (full primary B+Tree scan with pushed-down filter predicate)
//!
//! Also inspects `JOIN ... ON` predicates to select Hash Join (`JoinStrategy::HashJoin`) when an
//! equi-join column pair is present, falling back to Nested-Loop Join for non-equi predicates.

#![blaze::sans_io]

use core::alloc::Allocator;

use blaze_sql::ast::{CallArgs, ChainOp, CompareOp, Expr, ExprKind, Join};

use crate::catalog::{Catalog, CatalogTable};

/// High-level access path chosen by the physical query planner.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AccessKind {
    /// Statement reads no table (e.g., `SELECT 1 + 2`, `INSERT`).
    NoTable,
    /// O(log N) point lookup on the table's primary key B+Tree.
    PkPointGet,
    /// O(log N + K) range scan on the table's primary key B+Tree.
    PkRangeScan,
    /// O(log N) point lookup on a secondary index B+Tree followed by primary B+Tree fetch.
    IndexPointGet,
    /// O(log N + K) range scan on a secondary index B+Tree followed by primary B+Tree fetch.
    IndexRangeScan,
    /// Full primary B+Tree sequential scan with pushed-down `WHERE` filter.
    SeqScan,
}

/// Physical join execution strategy selected for a query.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum JoinStrategy {
    None,
    HashJoin,
    NestedLoop,
}

/// Observable physical plan metadata returned with every [`crate::ResultSet`] (Rule 23 causal
/// verification of index usage!).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct QueryPlan {
    pub uses_index: bool,
    pub uses_pk: bool,
    pub access: AccessKind,
    pub index_id: Option<usize>,
    pub join_strategy: JoinStrategy,
}

impl QueryPlan {
    #[must_use]
    pub const fn no_table() -> Self {
        Self {
            uses_index: false,
            uses_pk: false,
            access: AccessKind::NoTable,
            index_id: None,
            join_strategy: JoinStrategy::None,
        }
    }
}

/// Execution telemetry counters returned alongside [`QueryPlan`].
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct ExecStats {
    pub rows_scanned: u64,
    pub index_entries_scanned: u64,
    pub pages_read: u64,
}

/// One range bound extracted from a `WHERE` predicate.
#[derive(Clone, Copy)]
pub enum BoundExpr<'a, 's, A: Allocator> {
    None,
    Included(&'a Expr<'s, A>),
    Excluded(&'a Expr<'s, A>),
}

/// Concrete physical access plan referencing AST expressions for bound evaluation.
pub enum PhysicalAccess<'a, 's, A: Allocator> {
    PkPointGet {
        table_idx: usize,
        key_expr: &'a Expr<'s, A>,
    },
    PkRangeScan {
        table_idx: usize,
        lower: BoundExpr<'a, 's, A>,
        upper: BoundExpr<'a, 's, A>,
    },
    IndexPointGet {
        table_idx: usize,
        index_idx: usize,
        key_expr: &'a Expr<'s, A>,
    },
    IndexRangeScan {
        table_idx: usize,
        index_idx: usize,
        lower: BoundExpr<'a, 's, A>,
        upper: BoundExpr<'a, 's, A>,
    },
    SeqScan {
        table_idx: usize,
    },
}

impl<'a, 's, A: Allocator> PhysicalAccess<'a, 's, A> {
    /// Summarizes this physical access path as observable [`QueryPlan`] metadata.
    #[must_use]
    pub fn to_plan(&self, join_strategy: JoinStrategy) -> QueryPlan {
        match self {
            PhysicalAccess::PkPointGet { .. } => QueryPlan {
                uses_index: true,
                uses_pk: true,
                access: AccessKind::PkPointGet,
                index_id: None,
                join_strategy,
            },
            PhysicalAccess::PkRangeScan { .. } => QueryPlan {
                uses_index: true,
                uses_pk: true,
                access: AccessKind::PkRangeScan,
                index_id: None,
                join_strategy,
            },
            PhysicalAccess::IndexPointGet { index_idx, .. } => QueryPlan {
                uses_index: true,
                uses_pk: false,
                access: AccessKind::IndexPointGet,
                index_id: Some(*index_idx),
                join_strategy,
            },
            PhysicalAccess::IndexRangeScan { index_idx, .. } => QueryPlan {
                uses_index: true,
                uses_pk: false,
                access: AccessKind::IndexRangeScan,
                index_id: Some(*index_idx),
                join_strategy,
            },
            PhysicalAccess::SeqScan { .. } => QueryPlan {
                uses_index: false,
                uses_pk: false,
                access: AccessKind::SeqScan,
                index_id: None,
                join_strategy,
            },
        }
    }
}

/// Extracted equi-join key pair `(left_expr, right_expr)` from a `JOIN ... ON` expression.
pub struct EquiJoinKeys<'a, 's, A: Allocator> {
    pub left_expr: &'a Expr<'s, A>,
    pub right_expr: &'a Expr<'s, A>,
}

/// Extracted column constraint from one conjunctive predicate.
struct ColBounds<'a, 's, A: Allocator> {
    eq: Option<&'a Expr<'s, A>>,
    lower: BoundExpr<'a, 's, A>,
    upper: BoundExpr<'a, 's, A>,
}

impl<'a, 's, A: Allocator> ColBounds<'a, 's, A> {
    const fn empty() -> Self {
        Self { eq: None, lower: BoundExpr::None, upper: BoundExpr::None }
    }

    const fn has_range(&self) -> bool {
        !matches!(self.lower, BoundExpr::None) || !matches!(self.upper, BoundExpr::None)
    }
}

/// Plans the optimal physical access path for scanning `table_idx` (with optional SQL `alias`)
/// under optional `WHERE` expression `filter`.
pub fn plan_table_access<'a, 's, A: Allocator, B: Allocator + Copy>(
    catalog: &Catalog<B>,
    table_idx: usize,
    alias: Option<&str>,
    filter: Option<&'a Expr<'s, A>>,
    _alloc: B,
) -> PhysicalAccess<'a, 's, A> {
    let Some(table) = catalog.tables.get(table_idx) else {
        return PhysicalAccess::SeqScan { table_idx };
    };
    let Some(filter_expr) = filter else {
        return PhysicalAccess::SeqScan { table_idx };
    };

    // 1. Check primary key column first (cheapest: no secondary-to-primary indirection).
    if let Some(pk_col) = table.pk_col_index {
        let bounds = extract_bounds_for_col(table, alias, pk_col, filter_expr);
        if let Some(key_expr) = bounds.eq {
            return PhysicalAccess::PkPointGet { table_idx, key_expr };
        }
        // Keep PK range candidate in case no secondary index offers an exact point get.
        if bounds.has_range() {
            // Check if a secondary index has an exact equality predicate (cost 2 < PK range cost 3).
            if let Some((idx_id, key_expr)) =
                find_best_index_eq(catalog, table, alias, filter_expr)
            {
                return PhysicalAccess::IndexPointGet { table_idx, index_idx: idx_id, key_expr };
            }
            return PhysicalAccess::PkRangeScan {
                table_idx,
                lower: bounds.lower,
                upper: bounds.upper,
            };
        }
    }

    // 2. Check secondary indexes for exact equality lookup (cost 2).
    if let Some((idx_id, key_expr)) = find_best_index_eq(catalog, table, alias, filter_expr)
    {
        return PhysicalAccess::IndexPointGet { table_idx, index_idx: idx_id, key_expr };
    }

    // 3. Check secondary indexes for range scan (cost 4).
    for (idx_id, ix) in catalog.indexes.as_slice().iter().enumerate() {
        if !ix.table_name.as_str().eq_ignore_ascii_case(table.name.as_str()) {
            continue;
        }
        let bounds = extract_bounds_for_col(table, alias, ix.column_index, filter_expr);
        if bounds.has_range() {
            return PhysicalAccess::IndexRangeScan {
                table_idx,
                index_idx: idx_id,
                lower: bounds.lower,
                upper: bounds.upper,
            };
        }
    }

    // 4. Fallback: full primary B+Tree scan with pushed-down filter.
    PhysicalAccess::SeqScan { table_idx }
}

/// Attempts to extract an equi-join pair `(left_expr, right_expr)` from a `JOIN ... ON` clause
/// where `left_expr` references only tables in `left_names` and `right_expr` references only
/// `right_name`.
pub fn extract_equi_join<'a, 's, A: Allocator, B: Allocator + Copy>(
    join: &'a Join<'s, A>,
    left_names: &[&str],
    right_name: &str,
    _alloc: B,
) -> Option<EquiJoinKeys<'a, 's, A>> {
    extract_equi_join_with_columns::<A, B>(
        join,
        |q| left_names.iter().any(|a| q.eq_ignore_ascii_case(a)),
        right_name,
        None,
    )
}

pub(crate) fn extract_equi_join_with_columns<'a, 's, A: Allocator, B: Allocator + Copy>(
    join: &'a Join<'s, A>,
    matches_left: impl Fn(&str) -> bool,
    right_name: &str,
    right_table: Option<&CatalogTable<B>>,
) -> Option<EquiJoinKeys<'a, 's, A>> {
    // Checked ON clauses reject unknown and ambiguous columns. An unqualified
    // column absent from the right table therefore belongs to the left input.
    let on_left = |qual: Option<&str>, name: &str| match qual {
        Some(q) => matches_left(q),
        None => right_table.is_some_and(|t| t.find_column(name).is_none()),
    };
    let on_right = |qual: Option<&str>, name: &str| match qual {
        Some(q) => q.eq_ignore_ascii_case(right_name),
        None => right_table.is_some_and(|t| t.find_column(name).is_some()),
    };
    find_conjunct(&join.on, &mut |expr| {
        if let ExprKind::Compare { op: CompareOp::Eq, left, right } = &expr.kind {
            if expr_uses_only_tables(left, &on_left)
                && expr_uses_only_tables(right, &on_right)
                && expr_references_any_column(left)
                && expr_references_any_column(right)
            {
                return Some(EquiJoinKeys { left_expr: left, right_expr: right });
            }
            if expr_uses_only_tables(right, &on_left)
                && expr_uses_only_tables(left, &on_right)
                && expr_references_any_column(right)
                && expr_references_any_column(left)
            {
                return Some(EquiJoinKeys { left_expr: right, right_expr: left });
            }
        }
        None
    })
}

fn find_best_index_eq<'a, 's, A: Allocator, B: Allocator>(
    catalog: &Catalog<B>,
    table: &CatalogTable<B>,
    alias: Option<&str>,
    filter: &'a Expr<'s, A>,
) -> Option<(usize, &'a Expr<'s, A>)> {
    let mut best: Option<(usize, bool, &'a Expr<'s, A>)> = None;
    for (idx_id, ix) in catalog.indexes.as_slice().iter().enumerate() {
        if !ix.table_name.as_str().eq_ignore_ascii_case(table.name.as_str()) {
            continue;
        }
        let bounds = extract_bounds_for_col(table, alias, ix.column_index, filter);
        if let Some(key_expr) = bounds.eq {
            match best {
                None => best = Some((idx_id, ix.unique, key_expr)),
                Some((_, best_unique, _)) if !best_unique && ix.unique => {
                    best = Some((idx_id, ix.unique, key_expr));
                }
                Some(_) => {}
            }
        }
    }
    best.map(|(id, _, e)| (id, e))
}

// Visit AND leaves directly. Mixed chains are indivisible, and a successful
// search can stop before examining the rest of a long predicate.
fn find_conjunct<'a, 's, A: Allocator, R>(
    expr: &'a Expr<'s, A>,
    visit: &mut impl FnMut(&'a Expr<'s, A>) -> Option<R>,
) -> Option<R> {
    if let ExprKind::Chain { first, rest } = &expr.kind {
        if rest.iter().all(|link| link.op == ChainOp::And) {
            if let Some(found) = find_conjunct(first, visit) {
                return Some(found);
            }
            for link in rest.iter() {
                if let Some(found) = find_conjunct(&link.operand, visit) {
                    return Some(found);
                }
            }
            return None;
        }
    }
    visit(expr)
}

fn extract_bounds_for_col<'a, 's, A: Allocator, B: Allocator>(
    table: &CatalogTable<B>,
    alias: Option<&str>,
    target_col: u32,
    filter: &'a Expr<'s, A>,
) -> ColBounds<'a, 's, A> {
    let mut bounds = ColBounds::empty();
    let target_col_usize = usize::try_from(target_col).unwrap_or(usize::MAX);
    let Some(col_desc) = table.columns.get(target_col_usize) else {
        return bounds;
    };
    let col_name = col_desc.name.as_str();
    let table_qual = alias.unwrap_or(table.name.as_str());

    let equality = find_conjunct(filter, &mut |expr| {
        match &expr.kind {
            ExprKind::Compare { op, left, right } => {
                if is_target_column(left, table_qual, col_name)
                    && !expr_references_any_column(right)
                {
                    apply_compare_bound(&mut bounds, *op, right);
                } else if is_target_column(right, table_qual, col_name)
                    && !expr_references_any_column(left)
                {
                    if let Some(flipped) = flip_compare_op(*op) {
                        apply_compare_bound(&mut bounds, flipped, left);
                    }
                }
            }
            ExprKind::Between { operand, low, high, negated } if !*negated => {
                if is_target_column(operand, table_qual, col_name)
                    && !expr_references_any_column(low)
                    && !expr_references_any_column(high)
                {
                    if matches!(bounds.lower, BoundExpr::None) {
                        bounds.lower = BoundExpr::Included(low);
                    }
                    if matches!(bounds.upper, BoundExpr::None) {
                        bounds.upper = BoundExpr::Included(high);
                    }
                }
            }
            ExprKind::Null
            | ExprKind::Boolean(_)
            | ExprKind::Integer(_)
            | ExprKind::Real(_)
            | ExprKind::Text(_)
            | ExprKind::Blob(_)
            | ExprKind::Column { .. }
            | ExprKind::Param(_)
            | ExprKind::Unary { .. }
            | ExprKind::Chain { .. }
            | ExprKind::IsNull { .. }
            | ExprKind::InList { .. }
            | ExprKind::InParam { .. }
            | ExprKind::Between { .. }
            | ExprKind::Like { .. }
            | ExprKind::Case { .. }
            | ExprKind::Cast { .. }
            | ExprKind::Call { .. }
            | ExprKind::Analytic(_) => {}
        }
        bounds.eq
    });
    bounds.eq = equality;
    bounds
}

fn apply_compare_bound<'a, 's, A: Allocator>(
    bounds: &mut ColBounds<'a, 's, A>,
    op: CompareOp,
    rhs: &'a Expr<'s, A>,
) {
    match op {
        CompareOp::Eq => {
            if bounds.eq.is_none() {
                bounds.eq = Some(rhs);
            }
        }
        CompareOp::Gt => {
            if matches!(bounds.lower, BoundExpr::None) {
                bounds.lower = BoundExpr::Excluded(rhs);
            }
        }
        CompareOp::Ge => {
            if matches!(bounds.lower, BoundExpr::None) {
                bounds.lower = BoundExpr::Included(rhs);
            }
        }
        CompareOp::Lt => {
            if matches!(bounds.upper, BoundExpr::None) {
                bounds.upper = BoundExpr::Excluded(rhs);
            }
        }
        CompareOp::Le => {
            if matches!(bounds.upper, BoundExpr::None) {
                bounds.upper = BoundExpr::Included(rhs);
            }
        }
        CompareOp::Ne | CompareOp::Is | CompareOp::IsNot => {}
    }
}

fn flip_compare_op(op: CompareOp) -> Option<CompareOp> {
    match op {
        CompareOp::Eq => Some(CompareOp::Eq),
        CompareOp::Lt => Some(CompareOp::Gt),
        CompareOp::Le => Some(CompareOp::Ge),
        CompareOp::Gt => Some(CompareOp::Lt),
        CompareOp::Ge => Some(CompareOp::Le),
        CompareOp::Ne | CompareOp::Is | CompareOp::IsNot => None,
    }
}

fn is_target_column<A: Allocator>(
    expr: &Expr<'_, A>,
    qual_name: &str,
    col_name: &str,
) -> bool {
    match &expr.kind {
        ExprKind::Column { table, column } => {
            if !column.text.eq_ignore_ascii_case(col_name) {
                return false;
            }
            match table {
                None => true,
                Some(t) => t.text.eq_ignore_ascii_case(qual_name),
            }
        }
        ExprKind::Null
        | ExprKind::Boolean(_)
        | ExprKind::Integer(_)
        | ExprKind::Real(_)
        | ExprKind::Text(_)
        | ExprKind::Blob(_)
        | ExprKind::Param(_)
        | ExprKind::Unary { .. }
        | ExprKind::Chain { .. }
        | ExprKind::Compare { .. }
        | ExprKind::IsNull { .. }
        | ExprKind::InList { .. }
        | ExprKind::InParam { .. }
        | ExprKind::Between { .. }
        | ExprKind::Like { .. }
        | ExprKind::Case { .. }
        | ExprKind::Cast { .. }
        | ExprKind::Call { .. }
        | ExprKind::Analytic(_) => false,
    }
}

/// Returns `true` if `expr` references any table column (i.e. is NOT a constant/param expression).
pub fn expr_references_any_column<A: Allocator>(expr: &Expr<'_, A>) -> bool {
    match &expr.kind {
        ExprKind::Null
        | ExprKind::Boolean(_)
        | ExprKind::Integer(_)
        | ExprKind::Real(_)
        | ExprKind::Text(_)
        | ExprKind::Blob(_)
        | ExprKind::Param(_) => false,
        ExprKind::Column { .. } => true,
        ExprKind::Unary { operand, .. }
        | ExprKind::IsNull { operand, .. }
        | ExprKind::InParam { operand, .. }
        | ExprKind::Cast { operand, .. } => expr_references_any_column(operand),
        ExprKind::Chain { first, rest } => {
            expr_references_any_column(first)
                || rest.iter().any(|l| expr_references_any_column(&l.operand))
        }
        ExprKind::Compare { left, right, .. } => {
            expr_references_any_column(left) || expr_references_any_column(right)
        }
        ExprKind::InList { operand, list, .. } => {
            expr_references_any_column(operand)
                || list.iter().any(expr_references_any_column)
        }
        ExprKind::Between { operand, low, high, .. } => {
            expr_references_any_column(operand)
                || expr_references_any_column(low)
                || expr_references_any_column(high)
        }
        ExprKind::Like { operand, pattern, .. } => {
            expr_references_any_column(operand) || expr_references_any_column(pattern)
        }
        ExprKind::Case { operand, arms, otherwise } => {
            operand.as_deref().is_some_and(expr_references_any_column)
                || arms.iter().any(|a| {
                    expr_references_any_column(&a.when) || expr_references_any_column(&a.then)
                })
                || otherwise.as_deref().is_some_and(expr_references_any_column)
        }
        ExprKind::Call { args, .. } => match args {
            CallArgs::Star => true,
            CallArgs::List { args, .. } => args.iter().any(expr_references_any_column),
        },
        ExprKind::Analytic(_) => true,
    }
}

fn expr_uses_only_tables<A: Allocator>(
    expr: &Expr<'_, A>,
    allowed: &impl Fn(Option<&str>, &str) -> bool,
) -> bool {
    match &expr.kind {
        ExprKind::Null
        | ExprKind::Boolean(_)
        | ExprKind::Integer(_)
        | ExprKind::Real(_)
        | ExprKind::Text(_)
        | ExprKind::Blob(_)
        | ExprKind::Param(_) => true,
        ExprKind::Column { table, column } => allowed(table.map(|t| t.text), column.text),
        ExprKind::Unary { operand, .. }
        | ExprKind::IsNull { operand, .. }
        | ExprKind::InParam { operand, .. }
        | ExprKind::Cast { operand, .. } => expr_uses_only_tables(operand, allowed),
        ExprKind::Chain { first, rest } => {
            expr_uses_only_tables(first, allowed)
                && rest.iter().all(|l| expr_uses_only_tables(&l.operand, allowed))
        }
        ExprKind::Compare { left, right, .. } => {
            expr_uses_only_tables(left, allowed) && expr_uses_only_tables(right, allowed)
        }
        ExprKind::InList { operand, list, .. } => {
            expr_uses_only_tables(operand, allowed)
                && list.iter().all(|e| expr_uses_only_tables(e, allowed))
        }
        ExprKind::Between { operand, low, high, .. } => {
            expr_uses_only_tables(operand, allowed)
                && expr_uses_only_tables(low, allowed)
                && expr_uses_only_tables(high, allowed)
        }
        ExprKind::Like { operand, pattern, .. } => {
            expr_uses_only_tables(operand, allowed) && expr_uses_only_tables(pattern, allowed)
        }
        ExprKind::Case { operand, arms, otherwise } => {
            operand.as_deref().map_or(true, |e| expr_uses_only_tables(e, allowed))
                && arms.iter().all(|a| {
                    expr_uses_only_tables(&a.when, allowed)
                        && expr_uses_only_tables(&a.then, allowed)
                })
                && otherwise.as_deref().map_or(true, |e| expr_uses_only_tables(e, allowed))
        }
        ExprKind::Call { args, .. } => match args {
            CallArgs::Star => false,
            CallArgs::List { args, .. } => args.iter().all(|e| expr_uses_only_tables(e, allowed)),
        },
        ExprKind::Analytic(_) => false,
    }
}
