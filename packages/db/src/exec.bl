//! Typed SQL executor directly over [`blaze_sql::Checked`] and [`blaze_sql::ast::Statement`].
//!
//! Executes `SELECT`, `INSERT`, `UPDATE`, and `DELETE` without re-parsing, using the cost-aware
//! [`crate::plan`] access paths (`PkPointGet`, `PkRangeScan`, `IndexPointGet`, `IndexRangeScan`,
//! `SeqScan`, `HashJoin`, `NestedLoop`), strict `BZRW01` schema validation, 3-valued SQL logic,
//! `GROUP BY`/`HAVING`, `DISTINCT`, `ORDER BY` (`ASC`/`DESC`, `NULLS FIRST`/`LAST`),
//! `LIMIT`/`OFFSET`, and `RETURNING`.

#![blaze::sans_io]

use core::alloc::Allocator;
use core::cmp::Ordering;
use core::fmt::Write as _;
use core::str;

use blaze_own::{Alloc, DropWith, Erased, FixedString, LinearGuard, String, ThinArcSlice, cap::Vec as CapVec, replace_linear};
use blaze_sql::Checked;
use blaze_sql::ast::{
    CallArgs, ChainOp, CompareOp, Delete, Expr, ExprKind, Insert, JoinKind, OrderTerm,
    ResultColumn, Select, Statement, UnaryOp, Update,
};
use blaze_sql::desc::{Description, Returns, Storage, ValueRef};
use blaze_sql::funcs;
use bstd::map::HashMap;
use bstd::safety::ScopeGuard;
use bstd::set::HashSet;
use bstd::storage::BlockDriver;

use crate::btree::{self, KeyBound};
use crate::catalog::{Catalog, CatalogTable};
use crate::error::DbError;
use crate::pager::{PageRef, Pager};
use crate::plan::{
    self, BoundExpr, ExecStats, JoinStrategy, PhysicalAccess, QueryPlan,
};
use crate::record::{
    self, Value, cmp_value_ref_total, encode_index_with_pk, encode_row,
    encode_sort_key, f64_to_i64, i64_to_f64, next_prefix_upper_bound, normalize_f64,
    split_composite_index_key, validate_value_for_column,
};

// Join buckets and ORDER BY keys move into containers whose element cleanup
// only runs ordinary Drop. Keep the allocator with each nested buffer.
fn nested_buffer<'a, T: 'a>(alloc: Alloc<'a>) -> LinearGuard<CapVec<T>, impl FnOnce(CapVec<T>) + 'a> {
    LinearGuard::new(CapVec::new(), move |v: CapVec<T>| v.drop_with(alloc))
}

/// Bound SQL parameter value (scalar or list for `IN $list`).
#[derive(Clone, Copy, Debug)]
pub enum ParamValue<'a> {
    Scalar(ValueRef<'a>),
    List(&'a [ValueRef<'a>]),
}

/// One named SQL parameter binding (`name` without leading `$`).
#[derive(Clone, Copy, Debug)]
pub struct ParamBind<'a> {
    pub name: &'a str,
    pub value: ParamValue<'a>,
}

impl<'a> ParamBind<'a> {
    /// Creates a scalar named parameter binding.
    #[inline]
    #[must_use]
    pub const fn scalar(name: &'a str, value: ValueRef<'a>) -> Self {
        Self { name, value: ParamValue::Scalar(value) }
    }

    /// Creates a list named parameter binding (for `col IN $name`).
    #[inline]
    #[must_use]
    pub const fn list(name: &'a str, values: &'a [ValueRef<'a>]) -> Self {
        Self { name, value: ParamValue::List(values) }
    }
}

/// Null ordering policy for `ORDER BY` terms.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum NullsOrder {
    /// Default SQLite order: `NULL` sorts smallest (`NULLS FIRST` for `ASC`, `NULLS LAST` for `DESC`).
    Default,
    NullsFirst,
    NullsLast,
}

/// One returned SQL result row.
#[derive(Debug)]
pub struct Row<A: Allocator> {
    pub(crate) values: CapVec<Value<A>>,
    alloc: A,
}

impl<A: Allocator> Drop for Row<A> {
    #[blaze::consumes]
    fn drop(&mut self) {
        let owner = Erased::new(&self.alloc);
        replace_linear(&mut self.values, CapVec::new()).drop_with(owner.handle());
    }
}

impl<A: Allocator> Row<A> {
    pub(crate) fn new(alloc: A) -> Self {
        Self { values: CapVec::new(), alloc }
    }

    pub(crate) fn try_push(&mut self, value: Value<A>) -> Result<(), DbError> {
        let owner = Erased::new(&self.alloc);
        with (alloc = owner.handle()) { self.values.try_push(value)?; }
        Ok(())
    }

    /// Borrows the values of this row in projection order.
    pub fn as_slice(&self) -> &[Value<A>] {
        self.values.as_slice()
    }

    /// Borrows column `index`.
    #[inline]
    #[must_use]
    pub fn get(&self, index: usize) -> Option<&Value<A>> {
        self.values.get(index)
    }

    /// Number of columns in this row.
    #[inline]
    #[must_use]
    pub fn len(&self) -> usize {
        self.values.len()
    }

    /// Returns `true` if this row has zero columns.
    #[inline]
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.values.is_empty()
    }
}

impl<A: Allocator, B: Allocator> PartialEq<Row<B>> for Row<A> {
    fn eq(&self, other: &Row<B>) -> bool {
        self.values.len() == other.values.len()
            && self.values.iter().zip(other.values.iter()).all(|(a, b)| a == b)
    }
}

impl<A: Allocator> Eq for Row<A> {}

/// Typed result of executing a SQL statement.
#[derive(Debug)]
pub struct ResultSet<A: Allocator> {
    columns: CapVec<String<A>>,
    pub(crate) rows: CapVec<Row<A>>,
    alloc: A,
    pub changed_rows: u64,
    pub plan: QueryPlan,
    pub stats: ExecStats,
}

impl<A: Allocator> Drop for ResultSet<A> {
    #[blaze::consumes]
    fn drop(&mut self) {
        let owner = Erased::new(&self.alloc);
        replace_linear(&mut self.rows, CapVec::new()).drop_with(owner.handle());
        replace_linear(&mut self.columns, CapVec::new()).drop_with(owner.handle());
    }
}

impl<A: Allocator> ResultSet<A> {
    /// Projected column names in result order.
    pub fn columns(&self) -> &[String<A>] {
        self.columns.as_slice()
    }

    /// Returned rows in result order.
    pub fn rows(&self) -> &[Row<A>] {
        self.rows.as_slice()
    }
}

/// Table slot in the combined row schema during `SELECT` / `JOIN` evaluation.
struct ScopeTable<A: Allocator> {
    /// Table alias if specified, otherwise the table name.
    qualifier: String<A>,
    /// Column names in order.
    col_names: CapVec<String<A>>,
    /// Starting offset of this table's columns in the combined row vector.
    offset: usize,
}

struct RowScope<A: Allocator> {
    tables: CapVec<ScopeTable<A>>,
    alloc: A,
}

#[cfg(target_pointer_width = "64")]
const _: () = assert!(core::mem::size_of::<RowScope<Alloc<'static>>>() == 32);

impl<A: Allocator> Drop for ScopeTable<A> {
    #[blaze::consumes]
    fn drop(&mut self) {
        let owner = Erased::new(self.qualifier.allocator());
        replace_linear(&mut self.col_names, CapVec::new()).drop_with(owner.handle());
    }
}

impl<A: Allocator> Drop for RowScope<A> {
    #[blaze::consumes]
    fn drop(&mut self) {
        let owner = Erased::new(&self.alloc);
        replace_linear(&mut self.tables, CapVec::new()).drop_with(owner.handle());
    }
}

impl<A: Allocator + Copy> RowScope<A> {
    fn empty(alloc: A) -> Self {
        Self { tables: CapVec::new(), alloc }
    }

    fn push_table(
        &mut self,
        table: &CatalogTable<A>,
        alias: Option<&str>,
    ) -> Result<(), DbError> {
        // Each table's end is checked before insertion, including the final table.
        let offset = self.tables.as_slice().last().map_or(0, |st| st.offset + st.col_names.len());
        offset.checked_add(table.columns.len()).ok_or(DbError::IntegerOverflow)?;
        let qual = alias.unwrap_or(table.name.as_str());
        let mut slot = ScopeTable {
            qualifier: String::try_from_str_in(qual, self.alloc)?,
            col_names: CapVec::new(),
            offset,
        };
        let owner = Erased::new(&self.alloc);
        with (alloc = owner.handle()) {
            slot.col_names.try_reserve_exact(table.columns.len())?;
            for c in table.columns.as_slice() {
                slot.col_names.try_push(String::try_from_str_in(c.name.as_str(), self.alloc)?)?;
            }
            self.tables.try_push(slot)?;
        }
        Ok(())
    }

    fn resolve_column(&self, table: Option<&str>, column: &str) -> Result<usize, DbError> {
        match table {
            Some(t_name) => {
                for st in self.tables.as_slice() {
                    if st.qualifier.as_str().eq_ignore_ascii_case(t_name) {
                        for (ci, cn) in st.col_names.as_slice().iter().enumerate() {
                            if cn.as_str().eq_ignore_ascii_case(column) {
                                return Ok(st.offset + ci);
                            }
                        }
                        return Err(DbError::ColumnNotFound);
                    }
                }
                Err(DbError::TableNotFound)
            }
            None => {
                for st in self.tables.as_slice() {
                    for (ci, cn) in st.col_names.as_slice().iter().enumerate() {
                        if cn.as_str().eq_ignore_ascii_case(column) {
                            return Ok(st.offset + ci);
                        }
                    }
                }
                Err(DbError::ColumnNotFound)
            }
        }
    }
}

/// Validates bound parameters against [`blaze_sql::desc::Description::params`].
fn validate_params<A: Allocator>(
    desc: &Description<'_, A>,
    params: &[ParamBind<'_>],
) -> Result<(), DbError> {
    for (idx, p) in desc.params.iter().enumerate() {
        let Some(bound) = params.iter().find(|b| b.name == p.name) else {
            return Err(DbError::MissingParameter { index: idx });
        };
        match (p.list, bound.value) {
            (false, ParamValue::Scalar(v)) => {
                validate_value_for_column(v, p.ty.storage, p.ty.nullable, 0).map_err(|err| {
                    match err {
                        DbError::TypeMismatch { expected, found } => {
                            DbError::ParameterTypeMismatch { expected, found }
                        }
                        DbError::NullConstraintViolation { .. } => {
                            DbError::ParameterTypeMismatch { expected: p.ty.storage, found: None }
                        }
                        other => other,
                    }
                })?;
            }
            (true, ParamValue::List(list)) => {
                for &v in list {
                    validate_value_for_column(v, p.ty.storage, p.ty.nullable, 0).map_err(|err| {
                        match err {
                            DbError::TypeMismatch { expected, found } => {
                                DbError::ParameterTypeMismatch { expected, found }
                            }
                            DbError::NullConstraintViolation { .. } => {
                                DbError::ParameterTypeMismatch {
                                    expected: p.ty.storage,
                                    found: None,
                                }
                            }
                            other => other,
                        }
                    })?;
                }
            }
            (false, ParamValue::List(_)) | (true, ParamValue::Scalar(_)) => {
                return Err(DbError::ParameterTypeMismatch {
                    expected: p.ty.storage,
                    found: None,
                });
            }
        }
    }
    Ok(())
}

/// Executes a pre-checked [`blaze_sql::Checked`] statement against `pager` and `catalog`.
///
/// The caller owns transaction boundaries (`begin_tx` / `commit_tx` / `rollback_tx`).
/// DML statements (`INSERT`, `UPDATE`, `DELETE`) require an active transaction on `pager` and
/// persist the updated catalog root into the active transaction before returning. A failed DML
/// statement rolls back the whole transaction and reloads the committed catalog.
pub fn execute_checked<D: BlockDriver, A: Allocator + Copy, B: Allocator>(
    pager: &mut Pager<D, A>,
    catalog: &mut Catalog<A>,
    checked: &Checked<'_, B>,
    params: &[ParamBind<'_>],
) -> Result<ResultSet<A>, DbError> {
    let result = execute_statement(pager, catalog, checked, params);
    if result.is_err() && pager.can_rollback() && !matches!(checked.statement(), Statement::Select(_)) {
        pager.rollback_tx()?;
        let alloc = pager.allocator();
        let root = pager.catalog_root_pba();
        // Never leave tentative roots accessible if the recovery read itself fails.
        *catalog = Catalog::empty(alloc);
        match Catalog::load(pager, root, alloc) {
            Ok(committed) => *catalog = committed,
            Err(error) => {
                // An empty placeholder must never become the base of a later write.
                pager.require_reopen();
                return Err(error);
            }
        }
    }
    result
}

// Database already holds the committed catalog and restores it without recovery I/O.
pub(crate) fn execute_statement<D: BlockDriver, A: Allocator + Copy, B: Allocator>(
    pager: &mut Pager<D, A>,
    catalog: &mut Catalog<A>,
    checked: &Checked<'_, B>,
    params: &[ParamBind<'_>],
) -> Result<ResultSet<A>, DbError> {
    match checked.statement() {
        Statement::Select(_) => pager.require_readable()?,
        Statement::Insert(_) | Statement::Update(_) | Statement::Delete(_) => pager.require_active()?,
    }
    catalog.verify_schema(checked.schema())?;
    validate_params(checked.description(), params)?;
    let provider = pager.allocator();
    let owner = Erased::new(provider);
    let reads_before = pager.stats().disk_reads;

    let mut result = with alloc = owner.handle() {
        match checked.statement() {
            Statement::Select(select) => {
                exec_select(pager, catalog, select, checked.description(), params, provider)?
            }
            Statement::Insert(insert) => {
                exec_insert(pager, catalog, insert, checked.description(), params, provider)?
            }
            Statement::Update(update) => {
                exec_update(pager, catalog, update, checked.description(), params, provider)?
            }
            Statement::Delete(delete) => {
                exec_delete(pager, catalog, delete, checked.description(), params, provider)?
            }
        }
    };

    let reads_after = pager.stats().disk_reads;
    result.stats.pages_read = reads_after.saturating_sub(reads_before);
    Ok(result)
}

// ============================================================================
// Table Scan & Index Access Helpers
// ============================================================================

struct ScannedRow<A: Allocator> {
    pk_key: ThinArcSlice<u8, A>,
    values: Row<A>,
}

// Only mutations retain primary keys past the scan. SELECT streams rows
// straight into the join input while the borrowed page keys are still live.
enum ScanOutput<'a, A: Allocator> {
    Read(&'a mut CapVec<Row<A>>),
    Edit(&'a mut CapVec<ScannedRow<A>>),
}

impl<A: Allocator + Copy> ScanOutput<'_, A> {
    fn push(&mut self, key: &[u8], values: Row<A>) -> Result<(), DbError> using alloc: Alloc<'_> {
        match self {
            Self::Read(rows) => rows.try_push(values)?,
            Self::Edit(rows) => {
                let pk_key = ThinArcSlice::try_from_slice_in(key, values.alloc)?;
                rows.try_push(ScannedRow { pk_key, values })?;
            }
        }
        Ok(())
    }
}

fn decode_table_row<A: Allocator + Copy>(
    table: &CatalogTable<A>,
    key: &[u8],
    raw: &[u8],
    provider: A,
) -> Result<Row<A>, DbError> using alloc: Alloc<'_> {
    let values = record::VerifiedRecord::parse(raw, provider, Some(table))?;
    if let Some(column) = table.pk_col_index {
        let pk = values.as_slice().get(usize::try_from(column)?)
            .ok_or(DbError::CorruptCatalog { reason: "primary key column out of range" })?;
        let encoded = encode_sort_key(pk.as_value_ref())?;
        if encoded.as_slice() != key {
            return Err(DbError::CorruptRecord { reason: "primary key disagrees with row" });
        }
    } else if !matches!(
        record::decode_sort_key(key, provider)?,
        Value::Int(id) if id > 0 && id.saturating_add(1) <= table.next_rowid
    ) {
        return Err(DbError::CorruptRecord { reason: "invalid implicit rowid" });
    }
    Ok(values.into_row())
}

fn primary_key_exists<D: BlockDriver, A: Allocator + Copy>(
    pager: &mut Pager<D, A>,
    table: &CatalogTable<A>,
    key: &[u8],
    provider: A,
) -> Result<bool, DbError> using alloc: Alloc<'_> {
    let Some(raw) = btree::get(pager, table.root_pba, key)? else {
        return Ok(false);
    };
    decode_table_row(table, key, raw.as_slice(), provider)?;
    Ok(true)
}

fn validate_index_payload(payload: &[u8]) -> Result<(), DbError> {
    if !payload.is_empty() {
        return Err(DbError::CorruptRecord { reason: "unexpected secondary index payload" });
    }
    Ok(())
}

fn fetch_index_row<'k, D: BlockDriver, A: Allocator + Copy>(
    pager: &mut Pager<D, A>,
    table: &CatalogTable<A>,
    ix: &crate::catalog::CatalogIndex<A>,
    key: &'k [u8],
    payload: &[u8],
    previous_unique: &mut Option<&'k [u8]>,
    provider: A,
) -> Result<(&'k [u8], Row<A>), DbError> using alloc: Alloc<'_> {
    validate_index_payload(payload)?;
    let (prefix, suffix) = split_composite_index_key(key)?;
    let raw = btree::get(pager, table.root_pba, suffix)?.ok_or(DbError::CorruptRecord {
        reason: "secondary index references a missing primary key",
    })?;
    let values = decode_table_row(table, suffix, raw.as_slice(), provider)?;
    let indexed = values.get(usize::try_from(ix.column_index)?)
        .ok_or(DbError::CorruptRecord { reason: "indexed column missing from row" })?;
    let encoded = encode_sort_key(indexed.as_value_ref())?;
    if encoded.as_slice() != prefix {
        return Err(DbError::CorruptRecord { reason: "secondary index disagrees with row" });
    }
    // Equal prefix-free keys are adjacent. SQL permits repeated NULLs.
    if ix.unique && !indexed.is_null() {
        if *previous_unique == Some(prefix) {
            return Err(DbError::CorruptRecord { reason: "duplicate unique index prefix" });
        }
        *previous_unique = Some(prefix);
    }
    Ok((suffix, values))
}

fn scan_with_access<D: BlockDriver, A: Allocator + Copy, B: Allocator>(
    pager: &mut Pager<D, A>,
    catalog: &Catalog<A>,
    access: &PhysicalAccess<'_, '_, B>,
    params: &[ParamBind<'_>],
    stats: &mut ExecStats,
    provider: A,
    mut out: ScanOutput<'_, A>,
) -> Result<(), DbError> using alloc: Alloc<'_> {
    let empty_scope = RowScope::empty(provider);
    let empty_row: [Value<A>; 0] = [];

    match access {
        PhysicalAccess::PkPointGet { table_idx, key_expr } => {
            let table = catalog.tables.get(*table_idx).ok_or(DbError::TableNotFound)?;
            let key_val = eval_expr(key_expr, &empty_scope, &empty_row, params, provider)?;
            if key_val.is_null() {
                return Ok(());
            }
            let pk_bytes = encode_sort_key(key_val.as_value_ref())?;
            if let Some(raw_row) = btree::get(pager, table.root_pba, pk_bytes.as_slice())? {
                stats.rows_scanned = stats.rows_scanned.saturating_add(1);
                let values = decode_table_row(table, pk_bytes.as_slice(), raw_row.as_slice(), provider)?;
                out.push(pk_bytes.as_slice(), values)?;
            }
            Ok(())
        }
        PhysicalAccess::PkRangeScan { table_idx, lower, upper } => {
            let table = catalog.tables.get(*table_idx).ok_or(DbError::TableNotFound)?;
            let Some((lo_key, lo_inc, hi_key, hi_inc)) =
                eval_range_bounds(lower, upper, &empty_scope, &empty_row, params, provider)?
            else {
                return Ok(());
            };
            let start = match (&lo_key, lo_inc) {
                (None, _) => KeyBound::Unbounded,
                (Some(k), true) => KeyBound::Included(k.as_slice()),
                (Some(k), false) => KeyBound::Excluded(k.as_slice()),
            };
            let end = match (&hi_key, hi_inc) {
                (None, _) => KeyBound::Unbounded,
                (Some(k), true) => KeyBound::Included(k.as_slice()),
                (Some(k), false) => KeyBound::Excluded(k.as_slice()),
            };
            let entries = btree::scan_range(pager, table.root_pba, start, end)?;
            for (k, raw_row) in entries.as_slice() {
                stats.rows_scanned = stats.rows_scanned.saturating_add(1);
                let values = decode_table_row(table, k.as_slice(), raw_row.as_slice(), provider)?;
                out.push(k.as_slice(), values)?;
            }
            Ok(())
        }
        PhysicalAccess::IndexPointGet { table_idx, index_idx, key_expr } => {
            let table = catalog.tables.get(*table_idx).ok_or(DbError::TableNotFound)?;
            let ix = catalog.indexes.get(*index_idx).ok_or(DbError::IndexNotFound)?;
            let key_val = eval_expr(key_expr, &empty_scope, &empty_row, params, provider)?;
            if key_val.is_null() {
                return Ok(());
            }
            let prefix = encode_sort_key(key_val.as_value_ref())?;
            let upper = next_prefix_upper_bound(prefix.as_slice())?;
            let end = match &upper {
                Some(u) => KeyBound::Excluded(u.as_slice()),
                None => KeyBound::Unbounded,
            };
            let mut idx_entries = btree::scan_buffer(pager.allocator());
            btree::scan_into(
                pager, ix.root_pba, KeyBound::Included(prefix.as_slice()), end, &mut idx_entries,
            )?;
            let mut previous_unique = None;
            for (idx_key, payload) in idx_entries.as_slice() {
                stats.index_entries_scanned = stats.index_entries_scanned.saturating_add(1);
                let (key, row) = fetch_index_row(
                    pager, table, ix, idx_key.as_slice(), payload.as_slice(),
                    &mut previous_unique, provider,
                )?;
                stats.rows_scanned = stats.rows_scanned.saturating_add(1);
                out.push(key, row)?;
            }
            Ok(())
        }
        PhysicalAccess::IndexRangeScan { table_idx, index_idx, lower, upper } => {
            let table = catalog.tables.get(*table_idx).ok_or(DbError::TableNotFound)?;
            let ix = catalog.indexes.get(*index_idx).ok_or(DbError::IndexNotFound)?;
            let Some((lo_key, lo_inc, hi_key, hi_inc)) =
                eval_range_bounds(lower, upper, &empty_scope, &empty_row, params, provider)?
            else {
                return Ok(());
            };
            // Convert single-column bounds to composite (col_key, pk_key) bounds:
            // - Included(lo): Included(lo)
            // - Excluded(lo): Included(next_prefix(lo)) — skips all (lo, *)
            // - Unbounded lower with upper bound: skip TAG_NULL (0x00) by starting at [hi_tag]
            let lo_next = match (&lo_key, lo_inc) {
                (Some(k), false) => match next_prefix_upper_bound(k.as_slice())? {
                    Some(nk) => Some(nk),
                    None => return Ok(()),
                },
                (None, _) | (Some(_), true) => None,
            };
            let tag_floor: [u8; 1] = [hi_key.as_ref().and_then(|k| k.first().copied()).unwrap_or(1)];
            let start = match (&lo_key, lo_inc, &lo_next) {
                (Some(k), true, _) => KeyBound::Included(k.as_slice()),
                (Some(_), false, Some(nk)) => KeyBound::Included(nk.as_slice()),
                (Some(_), false, None) => return Ok(()),
                (None, _, _) => KeyBound::Included(&tag_floor),
            };
            // - Included(hi): Excluded(next_prefix(hi)) — includes all (hi, *)
            // - Excluded(hi): Excluded(hi) — excludes all (hi, *)
            let hi_next = match (&hi_key, hi_inc) {
                (Some(k), true) => next_prefix_upper_bound(k.as_slice())?,
                (None, _) | (Some(_), false) => None,
            };
            let end = match (&hi_key, hi_inc, &hi_next) {
                (Some(_), true, Some(nk)) => KeyBound::Excluded(nk.as_slice()),
                (Some(_), true, None) => KeyBound::Unbounded,
                (Some(k), false, _) => KeyBound::Excluded(k.as_slice()),
                (None, _, _) => KeyBound::Unbounded,
            };
            let mut idx_entries = btree::scan_buffer(pager.allocator());
            btree::scan_into(
                pager, ix.root_pba, start, end, &mut idx_entries,
            )?;
            let mut previous_unique = None;
            for (idx_key, payload) in idx_entries.as_slice() {
                stats.index_entries_scanned = stats.index_entries_scanned.saturating_add(1);
                let (key, row) = fetch_index_row(
                    pager, table, ix, idx_key.as_slice(), payload.as_slice(),
                    &mut previous_unique, provider,
                )?;
                stats.rows_scanned = stats.rows_scanned.saturating_add(1);
                out.push(key, row)?;
            }
            Ok(())
        }
        PhysicalAccess::SeqScan { table_idx } => {
            let table = catalog.tables.get(*table_idx).ok_or(DbError::TableNotFound)?;
            let entries = btree::scan_all(pager, table.root_pba)?;
            for (k, raw_row) in entries.as_slice() {
                stats.rows_scanned = stats.rows_scanned.saturating_add(1);
                let values = decode_table_row(table, k.as_slice(), raw_row.as_slice(), provider)?;
                out.push(k.as_slice(), values)?;
            }
            Ok(())
        }
    }
}

type RangeKeys = (Option<CapVec<u8>>, bool, Option<CapVec<u8>>, bool);

/// Evaluates `lower` and `upper` bound expressions; returns `Ok(None)` if either bound is `NULL`
/// (meaning no row can satisfy the range predicate in SQL 3-valued logic).
fn eval_range_bounds<A: Allocator + Copy, B: Allocator>(
    lower: &BoundExpr<'_, '_, B>,
    upper: &BoundExpr<'_, '_, B>,
    scope: &RowScope<A>,
    row: &[Value<A>],
    params: &[ParamBind<'_>],
    provider: A,
) -> Result<Option<RangeKeys>, DbError> using alloc: Alloc<'_> {
    let (lo_key, lo_inc) = match lower {
        BoundExpr::None => (None, true),
        BoundExpr::Included(e) => {
            let v = eval_expr(e, scope, row, params, provider)?;
            if v.is_null() {
                return Ok(None);
            }
            (Some(encode_sort_key(v.as_value_ref())?), true)
        }
        BoundExpr::Excluded(e) => {
            let v = eval_expr(e, scope, row, params, provider)?;
            if v.is_null() {
                return Ok(None);
            }
            (Some(encode_sort_key(v.as_value_ref())?), false)
        }
    };
    let (hi_key, hi_inc) = match upper {
        BoundExpr::None => (None, true),
        BoundExpr::Included(e) => {
            let v = eval_expr(e, scope, row, params, provider)?;
            if v.is_null() {
                return Ok(None);
            }
            (Some(encode_sort_key(v.as_value_ref())?), true)
        }
        BoundExpr::Excluded(e) => {
            let v = eval_expr(e, scope, row, params, provider)?;
            if v.is_null() {
                return Ok(None);
            }
            (Some(encode_sort_key(v.as_value_ref())?), false)
        }
    };
    Ok(Some((lo_key, lo_inc, hi_key, hi_inc)))
}

// ============================================================================
// SELECT Execution (FROM, JOIN, WHERE, GROUP BY, HAVING, DISTINCT, ORDER BY, LIMIT/OFFSET)
// ============================================================================

fn exec_select<D: BlockDriver, A: Allocator + Copy, B: Allocator>(
    pager: &mut Pager<D, A>,
    catalog: &Catalog<A>,
    select: &Select<'_, B>,
    desc: &Description<'_, B>,
    params: &[ParamBind<'_>],
    provider: A,
) -> Result<ResultSet<A>, DbError> using alloc: Alloc<'_> {
    let mut stats = ExecStats::default();
    let mut scope = RowScope::empty(provider);
    let mut combined_rows = CapVec::new();
    let mut plan = QueryPlan::no_table();

    if let Some(from) = &select.from {
        let (first_idx, first_table) =
            catalog.find_table(from.first.table.text).ok_or(DbError::TableNotFound)?;
        let first_alias = from.first.alias.map(|n| n.text);
        let access =
            plan::plan_table_access(catalog, first_idx, first_alias, select.filter.as_ref(), provider);
        scope.push_table(first_table, first_alias)?;

        scan_with_access(
            pager, catalog, &access, params, &mut stats, provider,
            ScanOutput::Read(&mut combined_rows),
        )?;

        let mut join_strategy = JoinStrategy::None;
        for join in from.joins.iter() {
            let (_, right_table) =
                catalog.find_table(join.table.table.text).ok_or(DbError::TableNotFound)?;
            let right_alias = join.table.alias.map(|n| n.text);
            let right_qual = right_alias.unwrap_or(right_table.name.as_str());

            let mut left_quals = CapVec::new();
            left_quals.try_reserve_exact(scope.tables.len())?;
            for st in scope.tables.as_slice() {
                left_quals.try_push(st.qualifier.as_str())?;
            }

            let right_col_count = right_table.columns.len();
            let right_entries = btree::scan_all(pager, right_table.root_pba)?;
            let mut right_rows = CapVec::new();
            right_rows.try_reserve_exact(right_entries.len())?;
            for (key, raw_row) in right_entries.as_slice() {
                stats.rows_scanned = stats.rows_scanned.saturating_add(1);
                let row = decode_table_row(right_table, key.as_slice(), raw_row.as_slice(), provider)?;
                right_rows.try_push(row)?;
            }

            let equi = plan::extract_equi_join_with_columns(
                join, left_quals.as_slice(), right_qual, Some(right_table), provider,
            );
            left_quals.drop_with(alloc);
            let mut right_scope = RowScope::empty(provider);
            right_scope.push_table(right_table, right_alias)?;

            scope.push_table(right_table, right_alias)?;

            let mut next_rows = CapVec::new();

            if let Some(equi_keys) = equi {
                join_strategy = JoinStrategy::HashJoin;
                // A join expression need not fit in a persisted B+Tree key.
                let mut buckets: HashMap<Value<A>, _, A> = HashMap::new_in(provider);
                for rrow in right_rows.as_slice() {
                    let rkey_val = eval_expr(
                        equi_keys.right_expr,
                        &right_scope,
                        rrow.as_slice(),
                        params,
                        provider,
                    )?;
                    if rkey_val.is_null() {
                        continue;
                    }
                    buckets.try_reserve(1)?;
                    let bucket = buckets.entry(rkey_val).or_insert_with(|| nested_buffer(alloc));
                    bucket.try_push(rrow.as_slice())?;
                }

                for lrow in combined_rows.as_slice() {
                    let mut matched_any = false;
                    let lkey_val =
                        eval_expr(equi_keys.left_expr, &scope, lrow.as_slice(), params, provider)?;
                    if !lkey_val.is_null() {
                        if let Some(bucket) = buckets.get(&lkey_val) {
                            for &rrow in bucket.as_slice() {
                                let merged = concat_rows(lrow.as_slice(), rrow, provider)?;
                                if eval_predicate(&join.on, &scope, merged.as_slice(), params, provider)?
                                {
                                    matched_any = true;
                                    next_rows.try_push(merged)?;
                                }
                            }
                        }
                    }
                    if !matched_any && join.kind == JoinKind::Left {
                        let padded = pad_null_row(lrow.as_slice(), right_col_count, provider)?;
                        next_rows.try_push(padded)?;
                    }
                }
            } else {
                if join_strategy == JoinStrategy::None {
                    join_strategy = JoinStrategy::NestedLoop;
                }
                for lrow in combined_rows.as_slice() {
                    let mut matched_any = false;
                    for rrow in right_rows.as_slice() {
                        let merged = concat_rows(lrow.as_slice(), rrow.as_slice(), provider)?;
                        if eval_predicate(&join.on, &scope, merged.as_slice(), params, provider)? {
                            matched_any = true;
                            next_rows.try_push(merged)?;
                        }
                    }
                    if !matched_any && join.kind == JoinKind::Left {
                        let padded = pad_null_row(lrow.as_slice(), right_col_count, provider)?;
                        next_rows.try_push(padded)?;
                    }
                }
            }
            replace_linear(&mut combined_rows, next_rows).drop_with(alloc);
        }

        plan = access.to_plan(join_strategy);
    } else {
        // Constant SELECT without FROM (`SELECT 1 + 2`): evaluate once over one empty row.
        let row = Row::new(provider);
        combined_rows.try_push(row)?;
    }

    let mut filtered_rows = combined_rows;
    if let Some(filter) = &select.filter {
        retain_matching(&mut filtered_rows, |row| {
            eval_predicate(filter, &scope, row.as_slice(), params, provider)
        })?;
    }

    // Determine whether this query performs aggregation (`GROUP BY`, `HAVING`, or aggregate call).
    let has_aggregates = !select.group_by.is_empty()
        || select.having.is_some()
        || select.columns.iter().any(result_col_has_aggregate)
        || select.order_by.iter().any(|o| expr_has_aggregate(&o.expr));

    let mut result = result_set(desc, plan, stats, provider)?;

    let mut order_aliases = CapVec::new();
    order_aliases.try_reserve_exact(select.order_by.len())?;
    for term in select.order_by.iter() {
        let pos = order_alias_position(term, select.columns.as_slice(), result.columns());
        order_aliases.try_push(pos)?;
    }

    // Keep the original position alongside the projected row for stable ORDER BY ties.
    let mut output_items = CapVec::new();

    if has_aggregates {
        let mut groups = LinearGuard::new(CapVec::new(), |v: CapVec<CapVec<usize>>| {
            v.drop_with_alloc_elems(alloc)
        });
        build_groups(
            &filtered_rows,
            select.group_by.as_slice(),
            &scope,
            params,
            &mut groups,
            provider,
        )?;
        for group_indices in groups.as_slice() {
            if let Some(having) = &select.having {
                let hv = eval_group_expr(
                    having,
                    &scope,
                    filtered_rows.as_slice(),
                    group_indices.as_slice(),
                    params,
                    provider,
                )?;
                if !value_is_truthy(&hv) {
                    continue;
                }
            }
            let projected = project_group_row(
                select.columns.as_slice(),
                &scope,
                filtered_rows.as_slice(),
                group_indices.as_slice(),
                params,
                provider,
            )?;
            let mut order_keys = nested_buffer(alloc);
            order_keys.try_reserve_exact(select.order_by.len())?;
            for (term, alias) in select.order_by.iter().zip(order_aliases.iter()) {
                let kv = match *alias {
                    Some(pos) => Value::from_value_ref(
                        projected.get(pos).ok_or(DbError::ColumnNotFound)?.as_value_ref(), provider,
                    )?,
                    None => eval_group_expr(
                        &term.expr, &scope, filtered_rows.as_slice(), group_indices.as_slice(),
                        params, provider,
                    )?,
                };
                order_keys.try_push(kv)?;
            }
            let index = output_items.len();
            output_items.try_push((index, projected, order_keys))?;
        }
    } else {
        for row in filtered_rows.as_slice() {
            let projected =
                project_row(select.columns.as_slice(), &scope, row.as_slice(), params, provider)?;
            let mut order_keys = nested_buffer(alloc);
            order_keys.try_reserve_exact(select.order_by.len())?;
            for (term, alias) in select.order_by.iter().zip(order_aliases.iter()) {
                let kv = match *alias {
                    Some(pos) => Value::from_value_ref(
                        projected.get(pos).ok_or(DbError::ColumnNotFound)?.as_value_ref(), provider,
                    )?,
                    None => eval_expr(&term.expr, &scope, row.as_slice(), params, provider)?,
                };
                order_keys.try_push(kv)?;
            }
            let index = output_items.len();
            output_items.try_push((index, projected, order_keys))?;
        }
    }

    // Apply DISTINCT before ORDER BY / LIMIT (deduping identical projected rows).
    if select.distinct {
        retain_distinct(&mut output_items, |item| item.1.as_slice(), provider)?;
    }

    // Apply deterministic ORDER BY (breaking ties by original index for stable ordering).
    if !select.order_by.is_empty() {
        let terms = select.order_by.as_slice();
        output_items.as_mut_slice().sort_unstable_by(|a, b| {
            for (ti, term) in terms.iter().enumerate() {
                let va = a.2.get(ti).map_or(ValueRef::Null, Value::as_value_ref);
                let vb = b.2.get(ti).map_or(ValueRef::Null, Value::as_value_ref);
                let ord = compare_for_order_by(va, vb, term.descending, NullsOrder::Default);
                if ord != Ordering::Equal {
                    return ord;
                }
            }
            a.0.cmp(&b.0)
        });
    }

    // Apply OFFSET and LIMIT.
    let empty_scope = RowScope::empty(provider);
    let empty_row: [Value<A>; 0] = [];
    let offset_usize = match &select.offset {
        Some(expr) => eval_non_neg_limit(expr, &empty_scope, &empty_row, params, provider)?,
        None => 0,
    };
    let limit_opt = match &select.limit {
        Some(expr) => Some(eval_non_neg_limit(expr, &empty_scope, &empty_row, params, provider)?),
        None => None,
    };

    output_items.as_mut_slice().reverse();
    let mut skip = offset_usize;
    while let Some((_, proj, _)) = output_items.pop() {
        if skip != 0 {
            skip -= 1;
            continue;
        }
        if limit_opt.is_some_and(|lim| result.rows.len() >= lim) {
            break;
        }
        result.rows.try_push(proj)?;
    }

    Ok(result)
}

// ============================================================================
// INSERT / UPDATE / DELETE Execution (Primary B+Tree + Secondary Indexes + RETURNING)
// ============================================================================

fn exec_insert<D: BlockDriver, A: Allocator + Copy, B: Allocator>(
    pager: &mut Pager<D, A>,
    catalog: &mut Catalog<A>,
    insert: &Insert<'_, B>,
    desc: &Description<'_, B>,
    params: &[ParamBind<'_>],
    provider: A,
) -> Result<ResultSet<A>, DbError> using alloc: Alloc<'_> {
    let (table_idx, _) = catalog.find_table(insert.table.text).ok_or(DbError::TableNotFound)?;
    let empty_scope = RowScope::empty(provider);
    let empty_row: [Value<A>; 0] = [];

    // Resolve target column indices once.
    let mut target_col_indices = CapVec::new();
    target_col_indices.try_reserve_exact(insert.columns.len())?;
    let (table_col_count, pk_idx, table_name_owned) = {
        let table = catalog.tables.get(table_idx).ok_or(DbError::TableNotFound)?;
        for col_name in insert.columns.iter() {
            let (ci, _) = table.find_column(col_name.text).ok_or(DbError::ColumnNotFound)?;
            target_col_indices.try_push(ci)?;
        }
        let pk_idx = table.pk_col_index.map(usize::try_from).transpose()?;
        (table.columns.len(), pk_idx, String::try_from_str_in(table.name.as_str(), provider)?)
    };

    let mut ret_scope = RowScope::empty(provider);
    let supplied_key = {
        let table = catalog.tables.get(table_idx).ok_or(DbError::TableNotFound)?;
        ret_scope.push_table(table, None)?;
        match pk_idx {
            Some(idx) => {
                let col = table.columns.get(idx).ok_or(DbError::ColumnNotFound)?;
                if col.storage == Storage::Integer && !target_col_indices.as_slice().contains(&idx) {
                    None
                } else {
                    Some(idx)
                }
            }
            None => None,
        }
    };

    let mut result = result_set(desc, QueryPlan::no_table(), ExecStats::default(), provider)?;
    let mut changed = 0u64;

    for row_exprs in insert.rows.iter() {
        let mut row_vals = CapVec::new();
        row_vals.try_reserve_exact(table_col_count)?;
        for _ in 0..table_col_count {
            row_vals.try_push(Value::Null)?;
        }
        for (expr, &col_idx) in row_exprs.iter().zip(target_col_indices.as_slice().iter()) {
            let val = eval_expr(expr, &empty_scope, &empty_row, params, provider)?;
            *row_vals.get_mut(col_idx).ok_or(DbError::ColumnNotFound)? = val;
        }

        // blaze_sql permits omitting a single integer PK. Assign it before validation
        // and RETURNING, distinguishing omission from an explicitly supplied NULL.
        let table = catalog.tables.get(table_idx).ok_or(DbError::TableNotFound)?;
        let current_root = table.root_pba;
        let mut next = table.next_rowid;
        let (pk, pk_key) = if let Some(idx) = supplied_key {
            let value = row_vals.get(idx).ok_or(DbError::ColumnNotFound)?.as_value_ref();
            let key = encode_sort_key(value)?;
            if primary_key_exists(pager, table, key.as_slice(), provider)? {
                return Err(DbError::DuplicatePrimaryKey);
            }
            (value, key)
        } else {
            // Older catalogs did not advance next_rowid for explicit integer keys.
            let key = loop {
                let candidate = encode_sort_key(ValueRef::Integer(next))?;
                if !primary_key_exists(pager, table, candidate.as_slice(), provider)? {
                    break candidate;
                }
                next = next.checked_add(1).ok_or(DbError::IntegerOverflow)?;
            };
            if let Some(idx) = pk_idx {
                *row_vals.get_mut(idx).ok_or(DbError::ColumnNotFound)? = Value::Int(next);
            }
            (ValueRef::Integer(next), key)
        };
        if let ValueRef::Integer(id) = pk {
            next = next.max(id.saturating_add(1));
        }
        validate_row_against_catalog(table, row_vals.as_slice())?;

        // Check unique secondary index constraints BEFORE mutating.
        check_unique_indexes(
            pager,
            catalog,
            table_name_owned.as_str(),
            row_vals.as_slice(),
            None,
            provider,
        )?;

        // Encode packed row & insert into primary B+Tree.
        let encoded_row = encode_row(row_vals.as_slice())?;
        let ins_out = btree::insert(pager, current_root, pk_key.as_slice(), encoded_row.as_slice())?;
        if ins_out.replaced {
            return Err(DbError::CorruptRecord { reason: "unexpected primary key during insert" });
        }
        let table = catalog.tables.get_mut(table_idx).ok_or(DbError::TableNotFound)?;
        table.root_pba = ins_out.root_pba;
        table.next_rowid = next;

        // Insert into every secondary index for this table.
        insert_secondary_indexes(
            pager,
            catalog,
            table_name_owned.as_str(),
            row_vals.as_slice(),
            pk_key.as_slice(),
        )?;

        changed = changed.saturating_add(1);

        if !insert.returning.is_empty() {
            let proj =
                project_row(insert.returning.as_slice(), &ret_scope, row_vals.as_slice(), params, provider)?;
            result.rows.try_push(proj)?;
        }
    }

    // Persist the updated table and index root references in the active transaction.
    let old_cat_root = pager.catalog_root_pba();
    catalog.save(pager, old_cat_root)?;

    result.changed_rows = changed;
    Ok(result)
}

fn exec_update<D: BlockDriver, A: Allocator + Copy, B: Allocator>(
    pager: &mut Pager<D, A>,
    catalog: &mut Catalog<A>,
    update: &Update<'_, B>,
    desc: &Description<'_, B>,
    params: &[ParamBind<'_>],
    provider: A,
) -> Result<ResultSet<A>, DbError> using alloc: Alloc<'_> {
    let mut stats = ExecStats::default();
    let (table_idx, _) = catalog.find_table(update.table.text).ok_or(DbError::TableNotFound)?;
    let access = plan::plan_table_access(catalog, table_idx, None, update.filter.as_ref(), provider);
    let plan = access.to_plan(JoinStrategy::None);

    let mut scope = RowScope::empty(provider);
    let mut set_targets = CapVec::new();
    set_targets.try_reserve_exact(update.sets.len())?;
    let table_name_owned = {
        let table = catalog.tables.get(table_idx).ok_or(DbError::TableNotFound)?;
        scope.push_table(table, None)?;
        for assign in update.sets.iter() {
            let (ci, _) = table.find_column(assign.column.text).ok_or(DbError::ColumnNotFound)?;
            set_targets.try_push(ci)?;
        }
        String::try_from_str_in(table.name.as_str(), provider)?
    };

    let mut candidates = CapVec::new();
    scan_with_access(
        pager, catalog, &access, params, &mut stats, provider,
        ScanOutput::Edit(&mut candidates),
    )?;
    if let Some(filter) = &update.filter {
        retain_matching(&mut candidates, |cand| {
            eval_predicate(filter, &scope, cand.values.as_slice(), params, provider)
        })?;
    }

    let mut result = result_set(desc, plan, stats, provider)?;
    let mut changed = 0u64;

    for old in candidates.as_slice() {
        let mut new_vals = CapVec::new();
        new_vals.try_reserve_exact(old.values.len())?;
        for v in old.values.as_slice() {
            let copy = Value::from_value_ref(v.as_value_ref(), provider)?;
            new_vals.try_push(copy)?;
        }
        for (assign, &ci) in update.sets.iter().zip(set_targets.as_slice().iter()) {
            let v = eval_expr(&assign.value, &scope, old.values.as_slice(), params, provider)?;
            *new_vals.get_mut(ci).ok_or(DbError::ColumnNotFound)? = v;
        }

        // Strict schema validation on the new row.
        let pk_col_opt = {
            let table = catalog.tables.get(table_idx).ok_or(DbError::TableNotFound)?;
            validate_row_against_catalog(table, new_vals.as_slice())?;
            table.pk_col_index
        };

        // Implicit rowids cannot be assigned by UPDATE. Keep their verified bytes.
        let mut key = CapVec::new();
        let mut next_id = None;
        let new_pk_key = if let Some(pk_ci) = pk_col_opt {
            let pk = new_vals.get(usize::try_from(pk_ci)?).ok_or(DbError::ColumnNotFound)?;
            if let Value::Int(id) = pk {
                next_id = Some(id.saturating_add(1));
            }
            record::append_sort_key(pk.as_value_ref(), &mut key)?;
            key.as_slice()
        } else {
            old.pk_key.slice()
        };
        let pk_changed = new_pk_key != old.pk_key.slice();

        let table = catalog.tables.get(table_idx).ok_or(DbError::TableNotFound)?;
        let current_root = table.root_pba;
        if pk_changed && primary_key_exists(pager, table, new_pk_key, provider)? {
            return Err(DbError::DuplicatePrimaryKey);
        }

        // Check unique secondary indexes (ignoring our own old PK).
        check_unique_indexes(
            pager,
            catalog,
            table_name_owned.as_str(),
            new_vals.as_slice(),
            Some(old.pk_key.slice()),
            provider,
        )?;

        // Delete old secondary index entries.
        delete_secondary_indexes(
            pager,
            catalog,
            table_name_owned.as_str(),
            old.values.as_slice(),
            old.pk_key.slice(),
        )?;

        // Update primary B+Tree.
        let mut root = current_root;
        if pk_changed {
            let del = btree::delete(pager, root, old.pk_key.slice())?;
            if !del.deleted {
                return Err(DbError::CorruptRecord { reason: "missing primary key during update" });
            }
            root = del.root_pba;
        }
        let encoded_new = encode_row(new_vals.as_slice())?;
        let ins = btree::insert(pager, root, new_pk_key, encoded_new.as_slice())?;
        if ins.replaced == pk_changed {
            return Err(DbError::CorruptRecord { reason: "unexpected primary key during update" });
        }
        let table = catalog.tables.get_mut(table_idx).ok_or(DbError::TableNotFound)?;
        table.root_pba = ins.root_pba;
        if let Some(next) = next_id {
            table.next_rowid = table.next_rowid.max(next);
        }

        // Insert new secondary index entries.
        insert_secondary_indexes(
            pager,
            catalog,
            table_name_owned.as_str(),
            new_vals.as_slice(),
            new_pk_key,
        )?;

        changed = changed.saturating_add(1);

        if !update.returning.is_empty() {
            let proj =
                project_row(update.returning.as_slice(), &scope, new_vals.as_slice(), params, provider)?;
            result.rows.try_push(proj)?;
        }
    }

    if changed > 0 {
        let old_cat_root = pager.catalog_root_pba();
        catalog.save(pager, old_cat_root)?;
    }

    result.changed_rows = changed;
    Ok(result)
}

fn exec_delete<D: BlockDriver, A: Allocator + Copy, B: Allocator>(
    pager: &mut Pager<D, A>,
    catalog: &mut Catalog<A>,
    delete: &Delete<'_, B>,
    desc: &Description<'_, B>,
    params: &[ParamBind<'_>],
    provider: A,
) -> Result<ResultSet<A>, DbError> using alloc: Alloc<'_> {
    let mut stats = ExecStats::default();
    let (table_idx, _) = catalog.find_table(delete.table.text).ok_or(DbError::TableNotFound)?;
    let access = plan::plan_table_access(catalog, table_idx, None, delete.filter.as_ref(), provider);
    let plan = access.to_plan(JoinStrategy::None);

    let mut scope = RowScope::empty(provider);
    let table_name_owned = {
        let table = catalog.tables.get(table_idx).ok_or(DbError::TableNotFound)?;
        scope.push_table(table, None)?;
        String::try_from_str_in(table.name.as_str(), provider)?
    };

    let mut candidates = CapVec::new();
    scan_with_access(
        pager, catalog, &access, params, &mut stats, provider,
        ScanOutput::Edit(&mut candidates),
    )?;
    if let Some(filter) = &delete.filter {
        retain_matching(&mut candidates, |cand| {
            eval_predicate(filter, &scope, cand.values.as_slice(), params, provider)
        })?;
    }

    let mut result = result_set(desc, plan, stats, provider)?;
    let mut changed = 0u64;

    for old in candidates.as_slice() {
        delete_secondary_indexes(
            pager,
            catalog,
            table_name_owned.as_str(),
            old.values.as_slice(),
            old.pk_key.slice(),
        )?;
        let current_root = catalog.tables.get(table_idx).ok_or(DbError::TableNotFound)?.root_pba;
        let del = btree::delete(pager, current_root, old.pk_key.slice())?;
        if !del.deleted {
            return Err(DbError::CorruptRecord { reason: "missing primary key during delete" });
        }
        catalog.tables.get_mut(table_idx).ok_or(DbError::TableNotFound)?.root_pba = del.root_pba;
        changed = changed.saturating_add(1);

        if !delete.returning.is_empty() {
            let proj = project_row(
                delete.returning.as_slice(),
                &scope,
                old.values.as_slice(),
                params,
                provider,
            )?;
            result.rows.try_push(proj)?;
        }
    }

    if changed > 0 {
        let old_cat_root = pager.catalog_root_pba();
        catalog.save(pager, old_cat_root)?;
    }

    result.changed_rows = changed;
    Ok(result)
}

// ============================================================================
// Secondary Index Maintenance
// ============================================================================

fn validate_row_against_catalog<A: Allocator>(
    table: &CatalogTable<A>,
    values: &[Value<A>],
) -> Result<(), DbError> {
    if values.len() != table.columns.len() {
        return Err(DbError::SchemaMismatch { reason: "row column count mismatch" });
    }
    for (idx, (col, val)) in table.columns.as_slice().iter().zip(values.iter()).enumerate() {
        let col_idx = u32::try_from(idx)?;
        validate_value_for_column(
            val.as_value_ref(),
            col.storage,
            col.nullable && !col.primary_key,
            col_idx,
        )?;
    }
    Ok(())
}

fn with_unique_entry<D: BlockDriver, A: Allocator + Copy, R>(
    pager: &mut Pager<D, A>,
    root: PageRef,
    prefix: &[u8],
    visit: impl FnOnce(&mut Pager<D, A>, &[u8], &[u8]) -> Result<R, DbError>,
) -> Result<Option<R>, DbError> using alloc: Alloc<'_> {
    let upper = next_prefix_upper_bound(prefix)?;
    let end = match &upper {
        Some(u) => KeyBound::Excluded(u.as_slice()),
        None => KeyBound::Unbounded,
    };
    let mut matches = btree::scan_buffer(pager.allocator());
    btree::scan_into(
        pager, root, KeyBound::Included(prefix), end, &mut matches,
    )?;
    if matches.len() > 1 {
        return Err(DbError::CorruptRecord { reason: "duplicate unique index prefix" });
    }
    match matches.first() {
        Some((key, payload)) => visit(pager, key.as_slice(), payload.as_slice()).map(Some),
        None => Ok(None),
    }
}

fn check_unique_indexes<D: BlockDriver, A: Allocator + Copy>(
    pager: &mut Pager<D, A>,
    catalog: &Catalog<A>,
    table_name: &str,
    row: &[Value<A>],
    ignore_pk_key: Option<&[u8]>,
    provider: A,
) -> Result<(), DbError> using alloc: Alloc<'_> {
    for ix in catalog.indexes.as_slice() {
        if !ix.unique || !ix.table_name.as_str().eq_ignore_ascii_case(table_name) {
            continue;
        }
        let col_idx = usize::try_from(ix.column_index)?;
        let Some(val) = row.get(col_idx) else {
            return Err(DbError::ColumnNotFound);
        };
        if val.is_null() {
            continue;
        }
        let prefix = encode_sort_key(val.as_value_ref())?;
        let duplicate = with_unique_entry(
            pager, ix.root_pba, prefix.as_slice(),
            |pager, existing_key, payload| with alloc = alloc {
                let (_, table) = catalog.find_table(table_name).ok_or(DbError::TableNotFound)?;
                let (pk, _) = fetch_index_row(
                    pager, table, ix, existing_key, payload, &mut None, provider,
                )?;
                Ok(ignore_pk_key != Some(pk))
            },
        )?;
        if duplicate == Some(true) {
            return Err(DbError::DuplicateUniqueIndex);
        }
    }
    Ok(())
}

fn insert_secondary_indexes<D: BlockDriver, A: Allocator + Copy>(
    pager: &mut Pager<D, A>,
    catalog: &mut Catalog<A>,
    table_name: &str,
    row: &[Value<A>],
    pk_key: &[u8],
) -> Result<(), DbError> using alloc: Alloc<'_> {
    for ix in catalog.indexes.as_mut_slice() {
        if !ix.table_name.as_str().eq_ignore_ascii_case(table_name) {
            continue;
        }
        let col_idx = usize::try_from(ix.column_index)?;
        let Some(val) = row.get(col_idx) else {
            return Err(DbError::ColumnNotFound);
        };
        let key = encode_index_with_pk(val.as_value_ref(), pk_key)?;
        let ins = btree::insert(pager, ix.root_pba, key.as_slice(), &[])?;
        if ins.replaced {
            return Err(DbError::CorruptRecord { reason: "duplicate secondary index entry" });
        }
        ix.root_pba = ins.root_pba;
    }
    Ok(())
}

fn delete_secondary_indexes<D: BlockDriver, A: Allocator + Copy>(
    pager: &mut Pager<D, A>,
    catalog: &mut Catalog<A>,
    table_name: &str,
    row: &[Value<A>],
    pk_key: &[u8],
) -> Result<(), DbError> using alloc: Alloc<'_> {
    for ix in catalog.indexes.as_mut_slice() {
        if !ix.table_name.as_str().eq_ignore_ascii_case(table_name) {
            continue;
        }
        let col_idx = usize::try_from(ix.column_index)?;
        let Some(val) = row.get(col_idx) else {
            return Err(DbError::ColumnNotFound);
        };
        let key = encode_index_with_pk(val.as_value_ref(), pk_key)?;
        // A primary-key mutation can bypass the index scan entirely.
        let missing = DbError::CorruptRecord { reason: "missing secondary index entry" };
        if ix.unique && !val.is_null() {
            let (prefix, _) = split_composite_index_key(key.as_slice())?;
            with_unique_entry(pager, ix.root_pba, prefix, |_, stored, payload| {
                if stored != key.as_slice() {
                    return Err(missing);
                }
                validate_index_payload(payload)
            })?.ok_or(missing)?;
        } else {
            let payload = btree::get(pager, ix.root_pba, key.as_slice())?.ok_or(missing)?;
            validate_index_payload(payload.as_slice())?;
        }
        let del = btree::delete(pager, ix.root_pba, key.as_slice())?;
        if !del.deleted {
            return Err(DbError::CorruptRecord { reason: "missing secondary index entry" });
        }
        ix.root_pba = del.root_pba;
    }
    Ok(())
}

/// Backfills a freshly registered secondary index `index_idx` from all existing rows of its table.
/// A failed backfill requires rollback because staged pages may lack a catalog root.
pub fn backfill_index<D: BlockDriver, A: Allocator + Copy>(
    pager: &mut Pager<D, A>,
    catalog: &mut Catalog<A>,
    index_idx: usize,
) -> Result<(), DbError> {
    pager.require_active()?;
    let owner = Erased::new(pager.allocator());
    let result = with alloc = owner.handle() { backfill_active(pager, catalog, index_idx) };
    if let Err(err) = result {
        pager.mark_rollback_only(err);
    }
    result
}

fn backfill_active<D: BlockDriver, A: Allocator + Copy>(
    pager: &mut Pager<D, A>,
    catalog: &mut Catalog<A>,
    index_idx: usize,
) -> Result<(), DbError> using alloc: Alloc<'_> {
    let provider = pager.allocator();
    let (table_name, col_idx, unique) = {
        let ix = catalog.indexes.get(index_idx).ok_or(DbError::IndexNotFound)?;
        if ix.root_pba != PageRef::EMPTY {
            return Err(DbError::IndexAlreadyExists);
        }
        (
            String::try_from_str_in(ix.table_name.as_str(), provider)?,
            usize::try_from(ix.column_index)?,
            ix.unique,
        )
    };
    let (_, table) = catalog.find_table(table_name.as_str()).ok_or(DbError::TableNotFound)?;
    let mut rows = btree::scan_buffer(pager.allocator());
    btree::scan_into(
        pager, table.root_pba, KeyBound::Unbounded, KeyBound::Unbounded, &mut rows,
    )?;
    let mut ix_root = PageRef::EMPTY;
    for (pk_bytes, raw_row) in rows.as_slice() {
        let vals = decode_table_row(table, pk_bytes.as_slice(), raw_row.as_slice(), provider)?;
        let col_val = vals.get(col_idx).ok_or(DbError::ColumnNotFound)?;
        if unique && !col_val.is_null() {
            let prefix = encode_sort_key(col_val.as_value_ref())?;
            let upper = next_prefix_upper_bound(prefix.as_slice())?;
            let end = match &upper {
                Some(u) => KeyBound::Excluded(u.as_slice()),
                None => KeyBound::Unbounded,
            };
            if !btree::scan_range(pager, ix_root, KeyBound::Included(prefix.as_slice()), end)?
                .is_empty()
            {
                return Err(DbError::DuplicateUniqueIndex);
            }
        }
        let key = encode_index_with_pk(col_val.as_value_ref(), pk_bytes.as_slice())?;
        let ins = btree::insert(pager, ix_root, key.as_slice(), &[])?;
        if ins.replaced {
            return Err(DbError::CorruptRecord { reason: "duplicate secondary index entry" });
        }
        ix_root = ins.root_pba;
    }
    catalog.indexes.get_mut(index_idx).ok_or(DbError::IndexNotFound)?.root_pba = ix_root;
    Ok(())
}

// ============================================================================
// Grouping, Projection, and Ordering Helpers
// ============================================================================

// Apply the entire predicate before mutating the database. Compact in scan order.
fn retain_matching<T>(
    rows: &mut CapVec<T>,
    mut keep: impl FnMut(&T) -> Result<bool, DbError>,
) -> Result<(), DbError> {
    let mut kept = 0;
    for i in 0..rows.len() {
        let row = rows.get(i).ok_or(DbError::CorruptRecord { reason: "missing input row" })?;
        if keep(row)? {
            rows.as_mut_slice().swap(kept, i);
            kept += 1;
        }
    }
    rows.truncate(kept);
    Ok(())
}

// Preserve encounter order for LIMIT and aggregate accumulation. Borrow the keys until
// the first-occurrence indices are known, then compact without cloning row payloads.
fn retain_distinct<T, K: core::hash::Hash + Eq + ?Sized, A: Allocator + Copy>(
    items: &mut CapVec<T>,
    key: impl Fn(&T) -> &K,
    provider: A,
) -> Result<(), DbError> using alloc: Alloc<'_> {
    let mut seen = HashSet::new_in(provider);
    let mut first = CapVec::new();
    for (i, item) in items.iter().enumerate() {
        seen.try_reserve(1)?;
        if seen.insert(key(item)) {
            first.try_push(i)?;
        }
    }
    drop(seen);
    for (dst, &src) in first.iter().enumerate() {
        items.as_mut_slice().swap(dst, src);
    }
    items.truncate(first.len());
    Ok(())
}

fn build_groups<A: Allocator + Copy, B: Allocator>(
    rows: &[Row<A>],
    group_by: &[Expr<'_, B>],
    scope: &RowScope<A>,
    params: &[ParamBind<'_>],
    groups: &mut CapVec<CapVec<usize>>,
    provider: A,
) -> Result<(), DbError> using alloc: Alloc<'_> {
    if group_by.is_empty() {
        groups.try_reserve_exact(1)?;
        groups.push(CapVec::new());
        let group = groups.first_mut().ok_or(DbError::CorruptRecord {
            reason: "missing implicit group",
        })?;
        group.try_extend_from_iter(0..rows.len())?;
        return Ok(());
    }

    // The map owns each distinct key. Retain the reusable probe on hits and
    // transfer it only after both allocations for a new group have succeeded.
    let positions: HashMap<CapVec<Value<A>>, usize, A> = HashMap::new_in(provider);
    let mut positions = ScopeGuard::new(positions, |map| {
        for key in map.into_keys() {
            key.drop_with(alloc);
        }
    });
    let mut probe = CapVec::new();
    for (ri, row) in rows.iter().enumerate() {
        probe.clear();
        probe.try_reserve_exact(group_by.len())?;
        for expr in group_by {
            let v = eval_expr(expr, scope, row.as_slice(), params, provider)?;
            probe.try_push(v)?;
        }
        let pos = if let Some(&pos) = positions.get(&probe) {
            pos
        } else {
            let next = groups.len();
            positions.try_reserve(1)?;
            groups.try_reserve(1)?;
            groups.push(CapVec::new());
            let key = replace_linear(&mut probe, CapVec::new());
            if positions.insert(key, next).is_some() {
                return Err(DbError::CorruptRecord { reason: "duplicate group key" });
            }
            next
        };
        let group = groups.get_mut(pos).ok_or(DbError::CorruptRecord {
            reason: "group position out of range",
        })?;
        group.try_push(ri)?;
    }

    Ok(())
}

fn project_row<A: Allocator + Copy, B: Allocator>(
    cols: &[ResultColumn<'_, B>],
    scope: &RowScope<A>,
    row: &[Value<A>],
    params: &[ParamBind<'_>],
    alloc: A,
) -> Result<Row<A>, DbError> {
    let mut out = Row::new(alloc);
    for col in cols {
        match col {
            ResultColumn::Star { .. } => {
                for v in row {
                    out.try_push(Value::from_value_ref(v.as_value_ref(), alloc)?)?;
                }
            }
            ResultColumn::TableStar { table } => {
                let st = scope
                    .tables
                    .as_slice()
                    .iter()
                    .find(|t| t.qualifier.as_str().eq_ignore_ascii_case(table.text))
                    .ok_or(DbError::TableNotFound)?;
                for i in st.offset..st.offset + st.col_names.len() {
                    let v = row.get(i).ok_or(DbError::ColumnNotFound)?;
                    out.try_push(Value::from_value_ref(v.as_value_ref(), alloc)?)?;
                }
            }
            ResultColumn::Expr { expr, .. } => {
                let v = eval_expr(expr, scope, row, params, alloc)?;
                out.try_push(v)?;
            }
        }
    }
    Ok(out)
}

fn project_group_row<A: Allocator + Copy, B: Allocator>(
    cols: &[ResultColumn<'_, B>],
    scope: &RowScope<A>,
    rows: &[Row<A>],
    group_indices: &[usize],
    params: &[ParamBind<'_>],
    alloc: A,
) -> Result<Row<A>, DbError> {
    let mut out = Row::new(alloc);
    let rep_row = group_indices
        .first()
        .and_then(|&i| rows.get(i))
        .map(Row::as_slice)
        .unwrap_or(&[]);
    for col in cols {
        match col {
            ResultColumn::Star { .. } => {
                for v in rep_row {
                    out.try_push(Value::from_value_ref(v.as_value_ref(), alloc)?)?;
                }
            }
            ResultColumn::TableStar { table } => {
                let st = scope
                    .tables
                    .as_slice()
                    .iter()
                    .find(|t| t.qualifier.as_str().eq_ignore_ascii_case(table.text))
                    .ok_or(DbError::TableNotFound)?;
                for i in st.offset..st.offset + st.col_names.len() {
                    let v = rep_row.get(i).ok_or(DbError::ColumnNotFound)?;
                    out.try_push(Value::from_value_ref(v.as_value_ref(), alloc)?)?;
                }
            }
            ResultColumn::Expr { expr, .. } => {
                let v = eval_group_expr(expr, scope, rows, group_indices, params, alloc)?;
                out.try_push(v)?;
            }
        }
    }
    Ok(out)
}

// A bare ORDER BY name binds to an explicit result alias before an input column.
fn order_alias_position<A: Allocator, B: Allocator>(
    term: &OrderTerm<'_, B>,
    columns: &[ResultColumn<'_, B>],
    col_names: &[String<A>],
) -> Option<usize> {
    let ExprKind::Column { table: None, column } = &term.expr.kind else {
        return None;
    };
    for result in columns {
        if let ResultColumn::Expr { alias: Some(alias), .. } = result {
            let same = match (alias.quoted, column.quoted) {
                (false, false) => alias.text.eq_ignore_ascii_case(column.text),
                (true, true) => alias.text == column.text,
                (true, false) => alias.text.bytes().eq(column.text.bytes().map(|b| b.to_ascii_lowercase())),
                (false, true) => column.text.bytes().eq(alias.text.bytes().map(|b| b.to_ascii_lowercase())),
            };
            if same {
                return col_names.iter().position(|c| c.as_str() == alias.text);
            }
        }
    }
    None
}

/// Compares two values for `ORDER BY` respecting `ASC`/`DESC` and `NullsOrder`.
#[must_use]
pub fn compare_for_order_by(
    a: ValueRef<'_>,
    b: ValueRef<'_>,
    descending: bool,
    nulls: NullsOrder,
) -> Ordering {
    let a_null = matches!(a, ValueRef::Null);
    let b_null = matches!(b, ValueRef::Null);
    if a_null && b_null {
        return Ordering::Equal;
    }
    if a_null || b_null {
        let null_first = match nulls {
            NullsOrder::Default => !descending,
            NullsOrder::NullsFirst => true,
            NullsOrder::NullsLast => false,
        };
        return match (a_null, null_first) {
            (true, true) | (false, false) => Ordering::Less,
            (true, false) | (false, true) => Ordering::Greater,
        };
    }
    let ord = cmp_value_ref_total(a, b);
    if descending { ord.reverse() } else { ord }
}

// ============================================================================
// Expression & Aggregate Evaluators (Exhaustive Over `blaze_sql::ast::ExprKind`)
// ============================================================================

fn eval_predicate<A: Allocator + Copy, B: Allocator>(
    expr: &Expr<'_, B>,
    scope: &RowScope<A>,
    row: &[Value<A>],
    params: &[ParamBind<'_>],
    alloc: A,
) -> Result<bool, DbError> {
    let v = eval_expr(expr, scope, row, params, alloc)?;
    Ok(value_is_truthy(&v))
}

#[inline]
fn value_is_truthy<A: Allocator>(v: &Value<A>) -> bool {
    match v {
        Value::Bool(b) => *b,
        Value::Int(i) => *i != 0,
        Value::Null | Value::Real(_) | Value::Text(_) | Value::Blob(_) => false,
    }
}

fn eval_non_neg_limit<A: Allocator + Copy, B: Allocator>(
    expr: &Expr<'_, B>,
    scope: &RowScope<A>,
    row: &[Value<A>],
    params: &[ParamBind<'_>],
    alloc: A,
) -> Result<usize, DbError> {
    match eval_expr(expr, scope, row, params, alloc)? {
        Value::Int(n) => {
            if n < 0 {
                return Err(DbError::LimitNegative { value: n });
            }
            Ok(usize::try_from(n).unwrap_or(usize::MAX))
        }
        other => Err(DbError::TypeMismatch { expected: Storage::Integer, found: other.storage() }),
    }
}

fn eval_in_param<A: Allocator + Copy>(
    lv: &Value<A>,
    name: &str,
    negated: bool,
    params: &[ParamBind<'_>],
    alloc: A,
) -> Result<Value<A>, DbError> {
    let bound = params
        .iter()
        .find(|b| b.name == name)
        .ok_or(DbError::MissingParameter { index: 0 })?;
    let ParamValue::List(items) = bound.value else {
        return Err(DbError::ParameterTypeMismatch {
            expected: Storage::Integer,
            found: None,
        });
    };
    if items.is_empty() {
        return Ok(Value::Bool(negated));
    }
    if lv.is_null() {
        return Ok(Value::Null);
    }
    let mut saw_null = false;
    for &vr in items {
        let rv = Value::from_value_ref(vr, alloc)?;
        if rv.is_null() {
            saw_null = true;
        } else if values_sql_equal(lv, &rv) {
            return Ok(Value::Bool(!negated));
        }
    }
    if saw_null {
        Ok(Value::Null)
    } else {
        Ok(Value::Bool(negated))
    }
}

fn eval_expr<A: Allocator + Copy, B: Allocator>(
    expr: &Expr<'_, B>,
    scope: &RowScope<A>,
    row: &[Value<A>],
    params: &[ParamBind<'_>],
    alloc: A,
) -> Result<Value<A>, DbError> {
    match &expr.kind {
        ExprKind::Null => Ok(Value::Null),
        ExprKind::Boolean(b) => Ok(Value::Bool(*b)),
        ExprKind::Integer(n) => {
            let signed = i64::try_from(*n)?;
            Ok(Value::Int(signed))
        }
        ExprKind::Real(r) => {
            if !r.is_finite() {
                return Err(DbError::NonFiniteReal);
            }
            Ok(Value::Real(normalize_f64(*r)))
        }
        ExprKind::Text(raw) => Ok(Value::Text(unescape_sql_text(raw, alloc)?)),
        ExprKind::Blob(hex) => {
            let provider = alloc;
            let owner = Erased::new(provider);
            with alloc = owner.handle() { Ok(Value::Blob(decode_hex_blob(hex, provider)?)) }
        }
        ExprKind::Column { table, column } => {
            let idx = scope.resolve_column(table.map(|t| t.text), column.text)?;
            let val = row.get(idx).ok_or(DbError::ColumnNotFound)?;
            Value::from_value_ref(val.as_value_ref(), alloc)
        }
        ExprKind::Param(name) => {
            let bound = params
                .iter()
                .find(|b| b.name == name.text)
                .ok_or(DbError::MissingParameter { index: 0 })?;
            match bound.value {
                ParamValue::Scalar(vr) => Value::from_value_ref(vr, alloc),
                ParamValue::List(_) => Err(DbError::ParameterTypeMismatch {
                    expected: Storage::Integer,
                    found: None,
                }),
            }
        }
        ExprKind::Unary { op, operand } => {
            // Special case: `-9223372036854775808` (`i64::MIN`).
            if *op == UnaryOp::Neg
                && matches!(operand.kind, ExprKind::Integer(9_223_372_036_854_775_808u64))
            {
                return Ok(Value::Int(i64::MIN));
            }
            let v = eval_expr(operand, scope, row, params, alloc)?;
            eval_unary_op(*op, v)
        }
        ExprKind::Chain { first, rest } => {
            let mut acc = eval_expr(first, scope, row, params, alloc)?;
            for link in rest.iter() {
                let rhs = eval_expr(&link.operand, scope, row, params, alloc)?;
                acc = eval_chain_op(link.op, acc, rhs)?;
            }
            Ok(acc)
        }
        ExprKind::Compare { op, left, right } => {
            let lv = eval_expr(left, scope, row, params, alloc)?;
            let rv = eval_expr(right, scope, row, params, alloc)?;
            eval_compare_op(*op, &lv, &rv)
        }
        ExprKind::IsNull { operand, negated } => {
            let v = eval_expr(operand, scope, row, params, alloc)?;
            let res = if *negated { !v.is_null() } else { v.is_null() };
            Ok(Value::Bool(res))
        }
        ExprKind::InList { operand, list, negated } => {
            let lv = eval_expr(operand, scope, row, params, alloc)?;
            if lv.is_null() {
                return Ok(Value::Null);
            }
            let mut saw_null = false;
            for item in list.iter() {
                let rv = eval_expr(item, scope, row, params, alloc)?;
                if rv.is_null() {
                    saw_null = true;
                } else if values_sql_equal(&lv, &rv) {
                    return Ok(Value::Bool(!*negated));
                }
            }
            if saw_null {
                Ok(Value::Null)
            } else {
                Ok(Value::Bool(*negated))
            }
        }
        ExprKind::InParam { operand, list, negated } => {
            let lv = eval_expr(operand, scope, row, params, alloc)?;
            eval_in_param(&lv, list.text, *negated, params, alloc)
        }
        ExprKind::Between { operand, low, high, negated } => {
            let v = eval_expr(operand, scope, row, params, alloc)?;
            let lo = eval_expr(low, scope, row, params, alloc)?;
            let hi = eval_expr(high, scope, row, params, alloc)?;
            let ge_lo = eval_compare_op(CompareOp::Ge, &v, &lo)?;
            let le_hi = eval_compare_op(CompareOp::Le, &v, &hi)?;
            let in_range = eval_chain_op(ChainOp::And, ge_lo, le_hi)?;
            if *negated {
                eval_unary_op(UnaryOp::Not, in_range)
            } else {
                Ok(in_range)
            }
        }
        ExprKind::Like { operand, pattern, negated } => {
            let v = eval_expr(operand, scope, row, params, alloc)?;
            let p = eval_expr(pattern, scope, row, params, alloc)?;
            match (v, p) {
                (Value::Null, _) | (_, Value::Null) => Ok(Value::Null),
                (Value::Text(s), Value::Text(pat)) => {
                    let matched = sql_like_match(s.as_str(), pat.as_str());
                    Ok(Value::Bool(if *negated { !matched } else { matched }))
                }
                (other, _) => {
                    Err(DbError::TypeMismatch { expected: Storage::Text, found: other.storage() })
                }
            }
        }
        ExprKind::Case { operand, arms, otherwise } => {
            if let Some(op_expr) = operand {
                let target = eval_expr(op_expr, scope, row, params, alloc)?;
                for arm in arms.iter() {
                    let when_v = eval_expr(&arm.when, scope, row, params, alloc)?;
                    if !target.is_null() && !when_v.is_null() && values_sql_equal(&target, &when_v) {
                        return eval_expr(&arm.then, scope, row, params, alloc);
                    }
                }
            } else {
                for arm in arms.iter() {
                    let cond = eval_expr(&arm.when, scope, row, params, alloc)?;
                    if value_is_truthy(&cond) {
                        return eval_expr(&arm.then, scope, row, params, alloc);
                    }
                }
            }
            match otherwise {
                Some(e) => eval_expr(e, scope, row, params, alloc),
                None => Ok(Value::Null),
            }
        }
        ExprKind::Cast { operand, to } => {
            let v = eval_expr(operand, scope, row, params, alloc)?;
            eval_cast(v, *to, alloc)
        }
        ExprKind::Call { function, args } => {
            let func = funcs::lookup(function).ok_or(DbError::UnsupportedSql {
                feature: "unknown SQL function",
            })?;
            if func.aggregate {
                return Err(DbError::UnsupportedSql {
                    feature: "aggregate function in scalar context",
                });
            }
            let CallArgs::List { args: arg_exprs, .. } = args else {
                return Err(DbError::UnsupportedSql { feature: "star argument in scalar function" });
            };
            // Evaluate `coalesce` lazily so `COALESCE(1, 1 / 0)` does not evaluate dead arms.
            if func.name == "coalesce" {
                for a in arg_exprs.iter() {
                    let v = eval_expr(a, scope, row, params, alloc)?;
                    if !v.is_null() {
                        return Ok(v);
                    }
                }
                return Ok(Value::Null);
            }
            let mut arg = None;
            for a in arg_exprs.iter() {
                let value = eval_expr(a, scope, row, params, alloc)?;
                if arg.is_none() {
                    arg = Some(value);
                }
            }
            eval_scalar_function(func.name, arg, alloc)
        }
        ExprKind::Analytic(_) => {
            Err(DbError::UnsupportedSql { feature: "analytic query grammar" })
        }
    }
}

/// Evaluates an expression over a group of rows (supporting aggregates nested inside arithmetic,
/// comparisons, `COALESCE`, `CASE`, `CAST`, etc.).
fn eval_group_expr<A: Allocator + Copy, B: Allocator>(
    expr: &Expr<'_, B>,
    scope: &RowScope<A>,
    rows: &[Row<A>],
    group_indices: &[usize],
    params: &[ParamBind<'_>],
    alloc: A,
) -> Result<Value<A>, DbError> {
    match &expr.kind {
        ExprKind::Call { function, args } => {
            let func = funcs::lookup(function).ok_or(DbError::UnsupportedSql {
                feature: "unknown SQL function",
            })?;
            if func.aggregate {
                let provider = alloc;
                let owner = Erased::new(provider);
                return with alloc = owner.handle() {
                    eval_aggregate(func.name, args, scope, rows, group_indices, params, provider)
                };
            }
            let CallArgs::List { args: arg_exprs, .. } = args else {
                return Err(DbError::UnsupportedSql { feature: "star argument in scalar function" });
            };
            if func.name == "coalesce" {
                for a in arg_exprs.iter() {
                    let v = eval_group_expr(a, scope, rows, group_indices, params, alloc)?;
                    if !v.is_null() {
                        return Ok(v);
                    }
                }
                return Ok(Value::Null);
            }
            let mut arg = None;
            for a in arg_exprs.iter() {
                let value = eval_group_expr(a, scope, rows, group_indices, params, alloc)?;
                if arg.is_none() {
                    arg = Some(value);
                }
            }
            eval_scalar_function(func.name, arg, alloc)
        }
        ExprKind::Unary { op, operand } => {
            if *op == UnaryOp::Neg
                && matches!(operand.kind, ExprKind::Integer(9_223_372_036_854_775_808u64))
            {
                return Ok(Value::Int(i64::MIN));
            }
            let v = eval_group_expr(operand, scope, rows, group_indices, params, alloc)?;
            eval_unary_op(*op, v)
        }
        ExprKind::Chain { first, rest } => {
            let mut acc = eval_group_expr(first, scope, rows, group_indices, params, alloc)?;
            for link in rest.iter() {
                let rhs = eval_group_expr(&link.operand, scope, rows, group_indices, params, alloc)?;
                acc = eval_chain_op(link.op, acc, rhs)?;
            }
            Ok(acc)
        }
        ExprKind::Compare { op, left, right } => {
            let lv = eval_group_expr(left, scope, rows, group_indices, params, alloc)?;
            let rv = eval_group_expr(right, scope, rows, group_indices, params, alloc)?;
            eval_compare_op(*op, &lv, &rv)
        }
        ExprKind::IsNull { operand, negated } => {
            let v = eval_group_expr(operand, scope, rows, group_indices, params, alloc)?;
            let res = if *negated { !v.is_null() } else { v.is_null() };
            Ok(Value::Bool(res))
        }
        ExprKind::Between { operand, low, high, negated } => {
            let v = eval_group_expr(operand, scope, rows, group_indices, params, alloc)?;
            let lo = eval_group_expr(low, scope, rows, group_indices, params, alloc)?;
            let hi = eval_group_expr(high, scope, rows, group_indices, params, alloc)?;
            let ge_lo = eval_compare_op(CompareOp::Ge, &v, &lo)?;
            let le_hi = eval_compare_op(CompareOp::Le, &v, &hi)?;
            let in_range = eval_chain_op(ChainOp::And, ge_lo, le_hi)?;
            if *negated {
                eval_unary_op(UnaryOp::Not, in_range)
            } else {
                Ok(in_range)
            }
        }
        ExprKind::Cast { operand, to } => {
            let v = eval_group_expr(operand, scope, rows, group_indices, params, alloc)?;
            eval_cast(v, *to, alloc)
        }
        ExprKind::Case { operand, arms, otherwise } => {
            if let Some(op_expr) = operand {
                let target = eval_group_expr(op_expr, scope, rows, group_indices, params, alloc)?;
                for arm in arms.iter() {
                    let wv = eval_group_expr(&arm.when, scope, rows, group_indices, params, alloc)?;
                    if !target.is_null() && !wv.is_null() && values_sql_equal(&target, &wv) {
                        return eval_group_expr(&arm.then, scope, rows, group_indices, params, alloc);
                    }
                }
            } else {
                for arm in arms.iter() {
                    let cond =
                        eval_group_expr(&arm.when, scope, rows, group_indices, params, alloc)?;
                    if value_is_truthy(&cond) {
                        return eval_group_expr(&arm.then, scope, rows, group_indices, params, alloc);
                    }
                }
            }
            match otherwise {
                Some(e) => eval_group_expr(e, scope, rows, group_indices, params, alloc),
                None => Ok(Value::Null),
            }
        }
        ExprKind::InList { operand, list, negated } => {
            let lv = eval_group_expr(operand, scope, rows, group_indices, params, alloc)?;
            if lv.is_null() {
                return Ok(Value::Null);
            }
            let mut saw_null = false;
            for item in list.iter() {
                let rv = eval_group_expr(item, scope, rows, group_indices, params, alloc)?;
                if rv.is_null() {
                    saw_null = true;
                } else if values_sql_equal(&lv, &rv) {
                    return Ok(Value::Bool(!*negated));
                }
            }
            if saw_null {
                Ok(Value::Null)
            } else {
                Ok(Value::Bool(*negated))
            }
        }
        ExprKind::InParam { operand, list, negated } => {
            let lv = eval_group_expr(operand, scope, rows, group_indices, params, alloc)?;
            eval_in_param(&lv, list.text, *negated, params, alloc)
        }
        ExprKind::Like { operand, pattern, negated } => {
            let v = eval_group_expr(operand, scope, rows, group_indices, params, alloc)?;
            let p = eval_group_expr(pattern, scope, rows, group_indices, params, alloc)?;
            match (v, p) {
                (Value::Null, _) | (_, Value::Null) => Ok(Value::Null),
                (Value::Text(s), Value::Text(pat)) => {
                    let matched = sql_like_match(s.as_str(), pat.as_str());
                    Ok(Value::Bool(if *negated { !matched } else { matched }))
                }
                (other, _) => {
                    Err(DbError::TypeMismatch { expected: Storage::Text, found: other.storage() })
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
        | ExprKind::Analytic(_) => {
            let rep = group_indices
                .first()
                .and_then(|&i| rows.get(i))
                .map(Row::as_slice)
                .unwrap_or(&[]);
            eval_expr(expr, scope, rep, params, alloc)
        }
    }
}

fn eval_aggregate<A: Allocator + Copy, B: Allocator>(
    func_name: &str,
    args: &CallArgs<'_, B>,
    scope: &RowScope<A>,
    rows: &[Row<A>],
    group_indices: &[usize],
    params: &[ParamBind<'_>],
    provider: A,
) -> Result<Value<A>, DbError> using alloc: Alloc<'_> {
    if func_name == "count" && matches!(args, CallArgs::Star) {
        let cnt = i64::try_from(group_indices.len())?;
        return Ok(Value::Int(cnt));
    }

    let CallArgs::List { distinct, args: arg_exprs } = args else {
        return Err(DbError::UnsupportedSql { feature: "star argument on non-count aggregate" });
    };
    let Some(arg_expr) = arg_exprs.first() else {
        return Err(DbError::UnsupportedSql { feature: "missing aggregate argument" });
    };

    let mut non_null = CapVec::new();
    for &ri in group_indices {
        let r = rows.get(ri).ok_or(DbError::CorruptRecord { reason: "group row out of range" })?;
        let v = eval_expr(arg_expr, scope, r.as_slice(), params, provider)?;
        if v.is_null() {
            continue;
        }
        non_null.try_push(v)?;
    }
    if *distinct {
        retain_distinct(&mut non_null, |v| v, provider)?;
    }

    match func_name {
        "count" => Ok(Value::Int(i64::try_from(non_null.len())?)),
        "sum" => {
            if non_null.is_empty() {
                return Ok(Value::Null);
            }
            let first_is_real = matches!(non_null.first(), Some(Value::Real(_)));
            if first_is_real {
                let mut acc = 0.0f64;
                for v in non_null.as_slice() {
                    let x = match v {
                        Value::Real(r) => *r,
                        Value::Int(i) => i64_to_f64(*i),
                        Value::Null | Value::Bool(_) | Value::Text(_) | Value::Blob(_) => {
                            return Err(DbError::TypeMismatch {
                                expected: Storage::Real,
                                found: v.storage(),
                            });
                        }
                    };
                    acc += x;
                }
                if !acc.is_finite() {
                    return Err(DbError::NonFiniteReal);
                }
                Ok(Value::Real(normalize_f64(acc)))
            } else {
                let mut acc = 0i64;
                for v in non_null.as_slice() {
                    match v {
                        Value::Int(i) => {
                            acc = acc.checked_add(*i).ok_or(DbError::IntegerOverflow)?;
                        }
                        Value::Null
                        | Value::Bool(_)
                        | Value::Real(_)
                        | Value::Text(_)
                        | Value::Blob(_) => {
                            return Err(DbError::TypeMismatch {
                                expected: Storage::Integer,
                                found: v.storage(),
                            });
                        }
                    }
                }
                Ok(Value::Int(acc))
            }
        }
        "avg" => {
            if non_null.is_empty() {
                return Ok(Value::Null);
            }
            let mut sum = 0.0f64;
            for v in non_null.as_slice() {
                let x = match v {
                    Value::Real(r) => *r,
                    Value::Int(i) => i64_to_f64(*i),
                    Value::Null | Value::Bool(_) | Value::Text(_) | Value::Blob(_) => {
                        return Err(DbError::TypeMismatch {
                            expected: Storage::Real,
                            found: v.storage(),
                        });
                    }
                };
                sum += x;
            }
            let cnt = i64::try_from(non_null.len())?;
            let avg = sum / i64_to_f64(cnt);
            if !avg.is_finite() {
                return Err(DbError::NonFiniteReal);
            }
            Ok(Value::Real(normalize_f64(avg)))
        }
        "min" => {
            let mut best: Option<Value<A>> = None;
            non_null.as_mut_slice().reverse();
            while let Some(v) = non_null.pop() {
                best = match best {
                    None => Some(v),
                    Some(cur) => {
                        if v.cmp_total(&cur) == Ordering::Less {
                            Some(v)
                        } else {
                            Some(cur)
                        }
                    }
                };
            }
            Ok(best.unwrap_or(Value::Null))
        }
        "max" => {
            let mut best: Option<Value<A>> = None;
            non_null.as_mut_slice().reverse();
            while let Some(v) = non_null.pop() {
                best = match best {
                    None => Some(v),
                    Some(cur) => {
                        if v.cmp_total(&cur) == Ordering::Greater {
                            Some(v)
                        } else {
                            Some(cur)
                        }
                    }
                };
            }
            Ok(best.unwrap_or(Value::Null))
        }
        _ => Err(DbError::UnsupportedSql { feature: "unknown aggregate function" }),
    }
}

// ============================================================================
// Operators, Casts, Scalar Functions, LIKE, and Literal Decoders
// ============================================================================

fn eval_unary_op<A: Allocator>(op: UnaryOp, v: Value<A>) -> Result<Value<A>, DbError> {
    match op {
        UnaryOp::Neg => match v {
            Value::Null => Ok(Value::Null),
            Value::Int(i) => Ok(Value::Int(i.checked_neg().ok_or(DbError::IntegerOverflow)?)),
            Value::Real(r) => Ok(Value::Real(normalize_f64(-r))),
            other => {
                Err(DbError::TypeMismatch { expected: Storage::Integer, found: other.storage() })
            }
        },
        UnaryOp::Not => match v {
            Value::Null => Ok(Value::Null),
            Value::Bool(b) => Ok(Value::Bool(!b)),
            other => {
                Err(DbError::TypeMismatch { expected: Storage::Boolean, found: other.storage() })
            }
        },
    }
}

fn eval_chain_op<A: Allocator + Copy>(
    op: ChainOp,
    lhs: Value<A>,
    rhs: Value<A>,
) -> Result<Value<A>, DbError> {
    match op {
        ChainOp::And => match (lhs, rhs) {
            (Value::Bool(false), _) | (_, Value::Bool(false)) => Ok(Value::Bool(false)),
            (Value::Bool(true), Value::Bool(true)) => Ok(Value::Bool(true)),
            (Value::Null, Value::Bool(true))
            | (Value::Bool(true), Value::Null)
            | (Value::Null, Value::Null) => Ok(Value::Null),
            (a, b) => Err(DbError::TypeMismatch {
                expected: Storage::Boolean,
                found: a.storage().or(b.storage()),
            }),
        },
        ChainOp::Or => match (lhs, rhs) {
            (Value::Bool(true), _) | (_, Value::Bool(true)) => Ok(Value::Bool(true)),
            (Value::Bool(false), Value::Bool(false)) => Ok(Value::Bool(false)),
            (Value::Null, Value::Bool(false))
            | (Value::Bool(false), Value::Null)
            | (Value::Null, Value::Null) => Ok(Value::Null),
            (a, b) => Err(DbError::TypeMismatch {
                expected: Storage::Boolean,
                found: a.storage().or(b.storage()),
            }),
        },
        ChainOp::Concat => match (lhs, rhs) {
            (Value::Null, _) | (_, Value::Null) => Ok(Value::Null),
            (Value::Text(mut a), Value::Text(b)) => {
                a.try_push_str(b.as_str())?;
                Ok(Value::Text(a))
            }
            (a, b) => Err(DbError::TypeMismatch {
                expected: Storage::Text,
                found: a.storage().or(b.storage()),
            }),
        },
        ChainOp::Add | ChainOp::Sub | ChainOp::Mul | ChainOp::Div | ChainOp::Rem => {
            if lhs.is_null() || rhs.is_null() {
                return Ok(Value::Null);
            }
            match (lhs, rhs) {
                (Value::Int(a), Value::Int(b)) => {
                    let res = match op {
                        ChainOp::Add => a.checked_add(b).ok_or(DbError::IntegerOverflow)?,
                        ChainOp::Sub => a.checked_sub(b).ok_or(DbError::IntegerOverflow)?,
                        ChainOp::Mul => a.checked_mul(b).ok_or(DbError::IntegerOverflow)?,
                        ChainOp::Div => {
                            if b == 0 {
                                return Err(DbError::DivisionByZero);
                            }
                            a.checked_div(b).ok_or(DbError::IntegerOverflow)?
                        }
                        ChainOp::Rem => {
                            if b == 0 {
                                return Err(DbError::DivisionByZero);
                            }
                            a.checked_rem(b).ok_or(DbError::IntegerOverflow)?
                        }
                        ChainOp::Or | ChainOp::And | ChainOp::Concat => 0,
                    };
                    Ok(Value::Int(res))
                }
                (Value::Real(a), Value::Real(b)) => eval_float_arith(op, a, b),
                (Value::Int(a), Value::Real(b)) => eval_float_arith(op, i64_to_f64(a), b),
                (Value::Real(a), Value::Int(b)) => eval_float_arith(op, a, i64_to_f64(b)),
                (a, _) => {
                    Err(DbError::TypeMismatch { expected: Storage::Integer, found: a.storage() })
                }
            }
        }
    }
}

fn eval_float_arith<A: Allocator>(op: ChainOp, a: f64, b: f64) -> Result<Value<A>, DbError> {
    let res = match op {
        ChainOp::Add => a + b,
        ChainOp::Sub => a - b,
        ChainOp::Mul => a * b,
        ChainOp::Div => {
            if b == 0.0 {
                return Err(DbError::DivisionByZero);
            }
            a / b
        }
        ChainOp::Rem => {
            if b == 0.0 {
                return Err(DbError::DivisionByZero);
            }
            a % b
        }
        ChainOp::Or | ChainOp::And | ChainOp::Concat => 0.0,
    };
    if !res.is_finite() {
        return Err(DbError::NonFiniteReal);
    }
    Ok(Value::Real(normalize_f64(res)))
}

fn eval_compare_op<A: Allocator>(
    op: CompareOp,
    lhs: &Value<A>,
    rhs: &Value<A>,
) -> Result<Value<A>, DbError> {
    match op {
        CompareOp::Is => Ok(Value::Bool(values_is_equal(lhs, rhs))),
        CompareOp::IsNot => Ok(Value::Bool(!values_is_equal(lhs, rhs))),
        CompareOp::Eq
        | CompareOp::Ne
        | CompareOp::Lt
        | CompareOp::Le
        | CompareOp::Gt
        | CompareOp::Ge => {
            if lhs.is_null() || rhs.is_null() {
                return Ok(Value::Null);
            }
            let ord = cmp_values_sql(lhs, rhs);
            let res = match op {
                CompareOp::Eq => ord == Ordering::Equal,
                CompareOp::Ne => ord != Ordering::Equal,
                CompareOp::Lt => ord == Ordering::Less,
                CompareOp::Le => ord != Ordering::Greater,
                CompareOp::Gt => ord == Ordering::Greater,
                CompareOp::Ge => ord != Ordering::Less,
                CompareOp::Is | CompareOp::IsNot => false,
            };
            Ok(Value::Bool(res))
        }
    }
}

fn values_is_equal<A: Allocator>(a: &Value<A>, b: &Value<A>) -> bool {
    if a.is_null() && b.is_null() {
        true
    } else if a.is_null() || b.is_null() {
        false
    } else {
        values_sql_equal(a, b)
    }
}

fn values_sql_equal<A: Allocator>(a: &Value<A>, b: &Value<A>) -> bool {
    cmp_values_sql(a, b) == Ordering::Equal
}

fn cmp_i64_f64_exact(i: i64, r: f64) -> Ordering {
    const TWO_POW_63: f64 = 9_223_372_036_854_775_808.0;
    let nr = normalize_f64(r);
    if nr < -TWO_POW_63 {
        return Ordering::Greater;
    }
    if nr >= TWO_POW_63 {
        return Ordering::Less;
    }
    let Ok(trunc) = f64_to_i64(nr) else {
        return Ordering::Less;
    };
    match i.cmp(&trunc) {
        Ordering::Less => Ordering::Less,
        Ordering::Greater => Ordering::Greater,
        Ordering::Equal => {
            let frac = nr - i64_to_f64(trunc);
            if frac > 0.0 {
                Ordering::Less
            } else if frac < 0.0 {
                Ordering::Greater
            } else {
                Ordering::Equal
            }
        }
    }
}

fn cmp_values_sql<A: Allocator>(a: &Value<A>, b: &Value<A>) -> Ordering {
    if let (Value::Int(x), Value::Real(y)) = (a, b) {
        return cmp_i64_f64_exact(*x, *y);
    }
    if let (Value::Real(x), Value::Int(y)) = (a, b) {
        return cmp_i64_f64_exact(*y, *x).reverse();
    }
    a.cmp_total(b)
}

fn eval_cast<A: Allocator + Copy>(
    v: Value<A>,
    to: Storage,
    alloc: A,
) -> Result<Value<A>, DbError> {
    if v.is_null() {
        return Ok(Value::Null);
    }
    match (v, to) {
        (Value::Bool(b), Storage::Boolean) => Ok(Value::Bool(b)),
        (Value::Int(i), Storage::Integer) => Ok(Value::Int(i)),
        (Value::Real(r), Storage::Real) => Ok(Value::Real(normalize_f64(r))),
        (Value::Text(s), Storage::Text) => Ok(Value::Text(s)),
        (Value::Blob(b), Storage::Blob) => Ok(Value::Blob(b)),

        (Value::Bool(b), Storage::Integer) => Ok(Value::Int(i64::from(b))),
        (Value::Bool(b), Storage::Real) => Ok(Value::Real(if b { 1.0 } else { 0.0 })),
        (Value::Bool(b), Storage::Text) => {
            Ok(Value::Text(String::try_from_str_in(if b { "true" } else { "false" }, alloc)?))
        }
        (Value::Bool(_), Storage::Blob) => {
            Err(DbError::InvalidCast { from: Storage::Boolean, to: Storage::Blob })
        }

        (Value::Int(i), Storage::Boolean) => Ok(Value::Bool(i != 0)),
        (Value::Int(i), Storage::Real) => Ok(Value::Real(i64_to_f64(i))),
        (Value::Int(i), Storage::Text) => {
            let mut s = String::try_with_capacity_in(24, alloc)?;
            write!(s, "{i}")?;
            Ok(Value::Text(s))
        }
        (Value::Int(_), Storage::Blob) => {
            Err(DbError::InvalidCast { from: Storage::Integer, to: Storage::Blob })
        }

        (Value::Real(r), Storage::Boolean) => Ok(Value::Bool(r != 0.0)),
        (Value::Real(r), Storage::Integer) => Ok(Value::Int(f64_to_i64(r)?)),
        (Value::Real(r), Storage::Text) => {
            // A signed shortest decimal f64 can include 323 leading fractional zeros.
            let mut s = FixedString::<344>::new();
            write!(s, "{r}")?;
            Ok(Value::Text(String::try_from_str_in(s.as_str(), alloc)?))
        }
        (Value::Real(_), Storage::Blob) => {
            Err(DbError::InvalidCast { from: Storage::Real, to: Storage::Blob })
        }

        (Value::Text(s), Storage::Boolean) => match s.as_str().trim() {
            "true" | "TRUE" | "1" => Ok(Value::Bool(true)),
            "false" | "FALSE" | "0" => Ok(Value::Bool(false)),
            _ => Err(DbError::InvalidCast { from: Storage::Text, to: Storage::Boolean }),
        },
        (Value::Text(s), Storage::Integer) => {
            let i = s
                .as_str()
                .trim()
                .parse::<i64>()
                .map_err(|source| DbError::ParseInteger(*source.kind()))?;
            Ok(Value::Int(i))
        }
        (Value::Text(s), Storage::Real) => {
            let text = s.as_str().trim();
            // ParseFloatError distinguishes only empty input from an invalid literal.
            let r = match text.parse::<f64>() {
                Ok(real) => real,
                Err(_) => return Err(DbError::ParseReal { empty: text.is_empty() }),
            };
            if !r.is_finite() {
                return Err(DbError::NonFiniteReal);
            }
            Ok(Value::Real(normalize_f64(r)))
        }
        (Value::Text(s), Storage::Blob) => {
            Ok(Value::Blob(ThinArcSlice::try_from_slice_in(s.as_str().as_bytes(), alloc)?))
        }

        (Value::Blob(b), Storage::Text) => {
            let s = str::from_utf8(b.slice())
                .map_err(DbError::BlobUtf8)?;
            Ok(Value::Text(String::try_from_str_in(s, alloc)?))
        }
        (Value::Blob(_), to @ (Storage::Boolean | Storage::Integer | Storage::Real)) => {
            Err(DbError::InvalidCast { from: Storage::Blob, to })
        }
        (Value::Null, _) => Ok(Value::Null),
    }
}

fn eval_scalar_function<A: Allocator + Copy>(
    name: &str,
    arg: Option<Value<A>>,
    alloc: A,
) -> Result<Value<A>, DbError> {
    match name {
        "lower" => match arg {
            Some(Value::Null) | None => Ok(Value::Null),
            Some(Value::Text(s)) => {
                let mut out = String::try_with_capacity_in(s.len(), alloc)?;
                for ch in s.as_str().chars() {
                    for lc in ch.to_lowercase() {
                        out.try_push(lc)?;
                    }
                }
                Ok(Value::Text(out))
            }
            Some(other) => {
                Err(DbError::TypeMismatch { expected: Storage::Text, found: other.storage() })
            }
        },
        "upper" => match arg {
            Some(Value::Null) | None => Ok(Value::Null),
            Some(Value::Text(s)) => {
                let mut out = String::try_with_capacity_in(s.len(), alloc)?;
                for ch in s.as_str().chars() {
                    for uc in ch.to_uppercase() {
                        out.try_push(uc)?;
                    }
                }
                Ok(Value::Text(out))
            }
            Some(other) => {
                Err(DbError::TypeMismatch { expected: Storage::Text, found: other.storage() })
            }
        },
        "length" => match arg {
            Some(Value::Null) | None => Ok(Value::Null),
            Some(Value::Text(s)) => {
                let len = i64::try_from(s.as_str().chars().count())?;
                Ok(Value::Int(len))
            }
            Some(Value::Blob(b)) => {
                let len = i64::try_from(b.len())?;
                Ok(Value::Int(len))
            }
            Some(other) => {
                Err(DbError::TypeMismatch { expected: Storage::Text, found: other.storage() })
            }
        },
        "abs" => match arg {
            Some(Value::Null) | None => Ok(Value::Null),
            Some(Value::Int(i)) => {
                Ok(Value::Int(i.checked_abs().ok_or(DbError::IntegerOverflow)?))
            }
            Some(Value::Real(r)) => Ok(Value::Real(normalize_f64(r.abs()))),
            Some(other) => {
                Err(DbError::TypeMismatch { expected: Storage::Integer, found: other.storage() })
            }
        },
        _ => Err(DbError::UnsupportedSql { feature: "unknown scalar function" }),
    }
}

/// Case-sensitive SQL LIKE. Retry the suffix after the latest '%' one Unicode
/// scalar later on mismatch. Iterator snapshots keep scratch space constant.
fn sql_like_match(text: &str, pattern: &str) -> bool {
    let mut input = text.chars();
    let mut tokens = pattern.chars();
    let mut retry = None;
    while !input.as_str().is_empty() {
        match tokens.next() {
            Some('%') => retry = Some((input.clone(), tokens.clone())),
            Some('_') => {
                let _ = input.next();
            }
            token => {
                if token == input.next() {
                    continue;
                }
                let Some((start, suffix)) = &mut retry else {
                    return false;
                };
                if start.next().is_none() {
                    return false;
                }
                input = start.clone();
                tokens = suffix.clone();
            }
        }
    }
    tokens.all(|token| token == '%')
}

/// Unescapes `''` inside a `blaze-sql` text literal slice.
fn unescape_sql_text<A: Allocator + Copy>(raw: &str, alloc: A) -> Result<String<A>, DbError> {
    let mut out = String::try_with_capacity_in(raw.len(), alloc)?;
    let mut chars = raw.chars();
    while let Some(ch) = chars.next() {
        if ch == '\'' {
            let _ = chars.next();
            out.try_push('\'')?;
        } else {
            out.try_push(ch)?;
        }
    }
    Ok(out)
}

/// Decodes even-length hex digits from a `blaze-sql` `x'..'` blob literal.
fn decode_hex_blob<A: Allocator + Copy>(hex: &str, provider: A) -> Result<ThinArcSlice<u8, A>, DbError> using alloc: Alloc<'_> {
    let mut bytes = hex.as_bytes();
    if bytes.len() % 2 != 0 {
        return Err(DbError::CorruptRecord { reason: "odd-length hex blob literal" });
    }
    let mut out = CapVec::new();
    out.try_reserve_exact(bytes.len() / 2)?;
    while let [high, low, rest @ ..] = bytes {
        let hi = hex_nibble(*high)?;
        let lo = hex_nibble(*low)?;
        out.try_push((hi << 4) | lo)?;
        bytes = rest;
    }
    Ok(ThinArcSlice::try_from_slice_in(out.as_slice(), provider)?)
}

fn hex_nibble(b: u8) -> Result<u8, DbError> {
    match b {
        b'0'..=b'9' => Ok(b - b'0'),
        b'a'..=b'f' => Ok(10 + (b - b'a')),
        b'A'..=b'F' => Ok(10 + (b - b'A')),
        _ => Err(DbError::CorruptRecord { reason: "invalid hex digit in blob literal" }),
    }
}

fn result_set<A: Allocator + Copy, B: Allocator>(
    desc: &Description<'_, B>,
    plan: QueryPlan,
    stats: ExecStats,
    alloc: A,
) -> Result<ResultSet<A>, DbError> {
    let mut result = ResultSet {
        columns: CapVec::new(),
        rows: CapVec::new(),
        alloc,
        changed_rows: 0,
        plan,
        stats,
    };
    if let Returns::Rows(cols) = &desc.returns {
        let owner = Erased::new(alloc);
        with (alloc = owner.handle()) {
            result.columns.try_reserve_exact(cols.len())?;
            for c in cols.iter() {
                result.columns.try_push(String::try_from_str_in(c.name, result.alloc)?)?;
            }
        }
    }
    Ok(result)
}

fn result_col_has_aggregate<A: Allocator>(col: &ResultColumn<'_, A>) -> bool {
    match col {
        ResultColumn::Star { .. } | ResultColumn::TableStar { .. } => false,
        ResultColumn::Expr { expr, .. } => expr_has_aggregate(expr),
    }
}

fn expr_has_aggregate<A: Allocator>(expr: &Expr<'_, A>) -> bool {
    match &expr.kind {
        ExprKind::Null
        | ExprKind::Boolean(_)
        | ExprKind::Integer(_)
        | ExprKind::Real(_)
        | ExprKind::Text(_)
        | ExprKind::Blob(_)
        | ExprKind::Column { .. }
        | ExprKind::Param(_) => false,
        ExprKind::Unary { operand, .. }
        | ExprKind::IsNull { operand, .. }
        | ExprKind::InParam { operand, .. }
        | ExprKind::Cast { operand, .. } => expr_has_aggregate(operand),
        ExprKind::Chain { first, rest } => {
            expr_has_aggregate(first) || rest.iter().any(|l| expr_has_aggregate(&l.operand))
        }
        ExprKind::Compare { left, right, .. } => {
            expr_has_aggregate(left) || expr_has_aggregate(right)
        }
        ExprKind::InList { operand, list, .. } => {
            expr_has_aggregate(operand) || list.iter().any(expr_has_aggregate)
        }
        ExprKind::Between { operand, low, high, .. } => {
            expr_has_aggregate(operand) || expr_has_aggregate(low) || expr_has_aggregate(high)
        }
        ExprKind::Like { operand, pattern, .. } => {
            expr_has_aggregate(operand) || expr_has_aggregate(pattern)
        }
        ExprKind::Case { operand, arms, otherwise } => {
            operand.as_deref().is_some_and(expr_has_aggregate)
                || arms
                    .iter()
                    .any(|a| expr_has_aggregate(&a.when) || expr_has_aggregate(&a.then))
                || otherwise.as_deref().is_some_and(expr_has_aggregate)
        }
        ExprKind::Call { function, args } => {
            if funcs::lookup(function).is_some_and(|f| f.aggregate) {
                return true;
            }
            match args {
                CallArgs::Star => false,
                CallArgs::List { args, .. } => args.iter().any(expr_has_aggregate),
            }
        }
        ExprKind::Analytic(_) => false,
    }
}

fn concat_rows<A: Allocator + Copy>(
    left: &[Value<A>],
    right: &[Value<A>],
    alloc: A,
) -> Result<Row<A>, DbError> {
    let width = left.len().checked_add(right.len()).ok_or(DbError::IntegerOverflow)?;
    let mut out = Row::new(alloc);
    let owner = Erased::new(alloc);
    with (alloc = owner.handle()) { out.values.try_reserve_exact(width)?; }
    for v in left {
        out.try_push(Value::from_value_ref(v.as_value_ref(), alloc)?)?;
    }
    for v in right {
        out.try_push(Value::from_value_ref(v.as_value_ref(), alloc)?)?;
    }
    Ok(out)
}

fn pad_null_row<A: Allocator + Copy>(
    left: &[Value<A>],
    nulls: usize,
    alloc: A,
) -> Result<Row<A>, DbError> {
    let width = left.len().checked_add(nulls).ok_or(DbError::IntegerOverflow)?;
    let mut out = Row::new(alloc);
    let owner = Erased::new(alloc);
    with (alloc = owner.handle()) { out.values.try_reserve_exact(width)?; }
    for v in left {
        out.try_push(Value::from_value_ref(v.as_value_ref(), alloc)?)?;
    }
    for _ in 0..nulls {
        out.try_push(Value::Null)?;
    }
    Ok(out)
}
