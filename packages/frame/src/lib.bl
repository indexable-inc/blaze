//! Query-planned columnar DataFrame engine (`bstd::frame`).
//!
//! Pure `#![no_std]`, zero `unsafe`, zero external crates, zero stored allocators:
//! - Flat SoA columnar storage ([`DataFrame`], [`Column`], [`ColumnData`]: `Int64`, `Float64`,
//!   `Bool`, contiguous UTF-8 byte slab `Str`, zero-byte `Null`) using capability-threaded
//!   containers ([`Vec`], [`String`], [`Alloc`], [`DropWith`]).
//! - Typed relational [`LogicalPlan`] over flat arena-indexed [`PlanOp`] and [`ExprNode`] nodes
//!   with explicit predicate purity ([`Purity::Pure`] vs [`Purity::Opaque`] barriers).
//! - Real 4-pass relational query optimizer ([`optimize_plan`]):
//!   1. **Constant Folding & Filter Fusion**: folds constant expressions, eliminates `true`
//!      filters, collapses constant-`false` subtrees into zero-scan `Empty` plans, and fuses
//!      stacked pure `Filter(Filter(x, p1), p2)` into a single-pass `Filter(x, p1 && p2)`.
//!   2. **Predicate Pushdown**: splits pure conjunctive predicates and pushes them down past
//!      `Project`, `Sort`, and to the matching side of `HashJoin` (filtering rows *before*
//!      joining/sorting) while strictly respecting [`Purity::Opaque`] and `Limit` barriers.
//!   3. **Cost-Based Join Build-Side Ordering**: estimates cardinalities bottom-up and picks the
//!      smaller side for hash-table build ([`JoinBuildSide::Left`] vs [`JoinBuildSide::Right`]).
//!   4. **Projection Pushdown**: computes exact required columns top-down into every `Scan` so
//!      untouched columns are never scanned or copied, then remaps all physical column indices.
//! - Vectorized columnar physical executor ([`execute`]) returning [`ExecResult`] with causal
//!   [`ExecStats`] (`columns_scanned`, `rows_scanned`, `rows_entering_join`, `fused_passes`, ...).

#![cfg_attr(not(test), no_std)]
#![forbid(unsafe_code)]
#![warn(blaze::default_policy)]
#![cfg_attr(blaze, feature(blaze_comptime, blaze_const_exprs, blaze_verify, lang_items))]
#![feature(custom_inner_attributes, register_tool)]
#![register_tool(blaze)]

use blaze_int::Int;
use core::cmp::Ordering;
use core::fmt::{self, Write as _};

use blaze_hash::Fnv1a64;
use blaze_own::cap::{String, Vec};
use blaze_own::{Alloc, DropWith};

// ---------------------------------------------------------------------------
// Core Identifiers, Scalar Values & Errors
// ---------------------------------------------------------------------------

/// Dense arena index of an expression node inside [`LogicalPlan`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct ExprId(pub usize);

/// Dense arena index of a relational operator node inside [`LogicalPlan`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct PlanId(pub usize);

/// Predicate purity: distinguishes legally reorderable/pushable pure predicates from
/// side-effecting or order-dependent opaque barriers.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Purity {
    /// Pure (`#[blaze::pure]`): deterministic, side-effect-free, legally fusible and pushable
    /// past `Project`, `Sort`, and matching `HashJoin` inputs.
    Pure,
    /// Opaque barrier: NEVER pushed past `Project`, `HashJoin`, `Sort`, `Limit`, or `GroupAgg`,
    /// and never fused across another filter.
    Opaque,
}

/// Typed predicate pairing an [`ExprId`] with its [`Purity`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct PurePred {
    pub expr: ExprId,
    pub purity: Purity,
}

impl PurePred {
    #[inline]
    #[must_use]
    pub const fn pure(expr: ExprId) -> Self {
        Self { expr, purity: Purity::Pure }
    }

    #[inline]
    #[must_use]
    pub const fn opaque(expr: ExprId) -> Self {
        Self { expr, purity: Purity::Opaque }
    }
}

/// Binary comparison operator.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum CmpOp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

impl CmpOp {
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Eq => "==",
            Self::Ne => "!=",
            Self::Lt => "<",
            Self::Le => "<=",
            Self::Gt => ">",
            Self::Ge => ">=",
        }
    }
}

/// Binary arithmetic operator.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum ArithOp {
    Add,
    Sub,
    Mul,
    Div,
}

impl ArithOp {
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Add => "+",
            Self::Sub => "-",
            Self::Mul => "*",
            Self::Div => "/",
        }
    }
}

/// Aggregate operator for [`PlanOp::GroupAgg`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum AggOp {
    Count,
    Sum,
    Min,
    Max,
    Mean,
}

impl AggOp {
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Count => "count",
            Self::Sum => "sum",
            Self::Min => "min",
            Self::Max => "max",
            Self::Mean => "mean",
        }
    }
}

/// Cost-selected hash-table build side for [`PlanOp::HashJoin`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum JoinBuildSide {
    Left,
    Right,
}

impl JoinBuildSide {
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Left => "left",
            Self::Right => "right",
        }
    }
}

/// Zero-copy borrowed scalar view over one cell in a [`DataFrame`].
#[derive(Clone, Copy, Debug)]
pub enum ScalarRef<'a> {
    Int64(i64),
    Float64(f64),
    Bool(bool),
    Str(&'a str),
    Null,
}

impl<'a> ScalarRef<'a> {
    #[must_use]
    pub const fn type_rank(self) -> u8 {
        match self {
            Self::Null => 0,
            Self::Bool(_) => 1,
            Self::Int64(_) => 2,
            Self::Float64(_) => 3,
            Self::Str(_) => 4,
        }
    }

    #[must_use]
    pub fn as_f64(self) -> Option<f64> {
        match self {
            Self::Int64(v) => Some(v as f64),
            Self::Float64(v) => Some(v),
            Self::Bool(_) | Self::Str(_) | Self::Null => None,
        }
    }

    /// Deterministic total ordering across all scalar types (exact per-variant so `Eq` is
    /// strictly transitive and `a == b => hash_u64(a) == hash_u64(b)` always holds).
    #[must_use]
    pub fn cmp_total(self, other: Self) -> Ordering {
        match (self, other) {
            (Self::Null, Self::Null) => Ordering::Equal,
            (Self::Null, _) => Ordering::Less,
            (_, Self::Null) => Ordering::Greater,
            (Self::Bool(a), Self::Bool(b)) => a.cmp(&b),
            (Self::Int64(a), Self::Int64(b)) => a.cmp(&b),
            (Self::Float64(a), Self::Float64(b)) => canonical_f64(a).total_cmp(&canonical_f64(b)),
            (Self::Str(a), Self::Str(b)) => a.cmp(b),
            (a, b) => a.type_rank().cmp(&b.type_rank()),
        }
    }

    /// Deterministic equality (numeric Int64/Float64 compare by value; `-0.0 == 0.0`).
    #[must_use]
    pub fn eq_total(self, other: Self) -> bool {
        self.cmp_total(other) == Ordering::Equal
    }

    /// Deterministic 64-bit FNV-1a hash suitable for hash-join and group-by tables.
    #[must_use]
    pub fn hash_u64(self) -> u64 {
        let h = Fnv1a64::new().byte(self.type_rank());
        match self {
            Self::Null => h,
            Self::Bool(b) => h.byte(u8::from(b)),
            Self::Int64(v) => h.bytes(&v.to_le_bytes()),
            Self::Float64(v) => h.u64_le(canonical_f64(v).to_bits()),
            Self::Str(s) => h.str(s),
        }
        .get()
    }
}

impl PartialEq for ScalarRef<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.eq_total(*other)
    }
}

impl Eq for ScalarRef<'_> {}

#[inline]
fn canonical_f64(v: f64) -> f64 {
    if v == 0.0 {
        0.0
    } else if v.is_nan() {
        f64::NAN
    } else {
        v
    }
}

/// Typed frame error (zero stored allocator).
#[blaze::linear]
pub struct FrameError {
    pub message: String,
}

impl FrameError {
    pub fn new_in(msg: &str) -> Self using alloc: Alloc<'_> {
        Self { message: String::from_str(msg) }
    }

    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.message.free();
    }
}

impl<'a> DropWith<Alloc<'a>> for FrameError {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        with alloc = cx { self.free() }
    }
}

impl fmt::Debug for FrameError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("FrameError").field("message", &self.message.as_str()).finish()
    }
}

impl fmt::Display for FrameError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.message.as_str())
    }
}

// ---------------------------------------------------------------------------
// Columnar SoA Storage: ColumnData, Column, DataFrame
// ---------------------------------------------------------------------------

/// Contiguous columnar storage for one [`Column`] (zero per-row object heap allocations).
/// Structurally linear through its [`Vec`] payloads (unmarked so matching `Null` proves empty).
pub enum ColumnData {
    Int64(Vec<i64>),
    Float64(Vec<f64>),
    Bool(Vec<bool>),
    /// Flat UTF-8 byte slab with `len + 1` monotonically non-decreasing `u32` offsets.
    Str {
        offsets: Vec<u32>,
        data: Vec<u8>,
    },
    /// All-null column storing only its logical row length (0 bytes allocated).
    Null(usize),
}

fn gather_values<T: Copy>(
    values: &[T],
    indices: &[usize],
    missing: T,
) -> Vec<T> using alloc: Alloc<'_> {
    let mut out = Vec::with_capacity(indices.len());
    for &idx in indices {
        out.push(values.get(idx).copied().unwrap_or(missing));
    }
    out
}

impl ColumnData {
    #[must_use]
    pub fn len(&self) -> usize {
        match self {
            Self::Int64(v) => v.len(),
            Self::Float64(v) => v.len(),
            Self::Bool(v) => v.len(),
            Self::Str { offsets, .. } => offsets.len().saturating_sub(1),
            Self::Null(n) => *n,
        }
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    #[must_use]
    pub fn from_i64_slice(vals: &[i64]) -> Self using alloc: Alloc<'_> {
        Self::Int64(Vec::from_slice(vals))
    }

    #[must_use]
    pub fn from_f64_slice(vals: &[f64]) -> Self using alloc: Alloc<'_> {
        Self::Float64(Vec::from_slice(vals))
    }

    #[must_use]
    pub fn from_bool_slice(vals: &[bool]) -> Self using alloc: Alloc<'_> {
        Self::Bool(Vec::from_slice(vals))
    }

    #[must_use]
    pub fn from_str_slice(vals: &[&str]) -> Self using alloc: Alloc<'_> {
        let total_bytes = vals.iter().fold(0usize, |total, s| total.saturating_add(s.len()));
        let mut offsets = Vec::with_capacity(vals.len() + 1);
        let mut data = Vec::with_capacity(total_bytes);
        offsets.push(0u32);
        for &s in vals {
            for &b in s.as_bytes() {
                data.push(b);
            }
            let end = u32::try_from(data.len()).unwrap_or(u32::MAX);
            offsets.push(end);
        }
        Self::Str { offsets, data }
    }

    fn str_bytes<'a>(offsets: &[u32], data: &'a [u8], row: usize) -> Option<&'a [u8]> {
        let start = usize::try_from(*offsets.get(row)?).ok()?;
        let end = usize::try_from(*offsets.get(row.checked_add(1)?)?).ok()?;
        data.get(start..end)
    }

    #[must_use]
    pub fn get(&self, row: usize) -> Option<ScalarRef<'_>> {
        match self {
            Self::Int64(v) => v.as_slice().get(row).copied().map(ScalarRef::Int64),
            Self::Float64(v) => v.as_slice().get(row).copied().map(ScalarRef::Float64),
            Self::Bool(v) => v.as_slice().get(row).copied().map(ScalarRef::Bool),
            Self::Str { offsets, data } => {
                let slice = Self::str_bytes(offsets.as_slice(), data.as_slice(), row)?;
                let s = core::str::from_utf8(slice).ok()?;
                Some(ScalarRef::Str(s))
            }
            Self::Null(n) => (row < *n).then_some(ScalarRef::Null),
        }
    }

    #[must_use]
    pub fn clone_in(&self) -> Self using alloc: Alloc<'_> {
        match self {
            Self::Int64(v) => Self::from_i64_slice(v.as_slice()),
            Self::Float64(v) => Self::from_f64_slice(v.as_slice()),
            Self::Bool(v) => Self::from_bool_slice(v.as_slice()),
            Self::Str { offsets, data } => {
                Self::Str { offsets: offsets.clone_in(), data: data.clone_in() }
            }
            Self::Null(n) => Self::Null(*n),
        }
    }

    /// Vectorized gather by row index slice (single pass over contiguous column slab).
    #[must_use]
    pub fn gather_in(&self, indices: &[usize]) -> Self using alloc: Alloc<'_> {
        match self {
            Self::Int64(v) => Self::Int64(gather_values(v.as_slice(), indices, 0)),
            Self::Float64(v) => Self::Float64(gather_values(v.as_slice(), indices, 0.0)),
            Self::Bool(v) => Self::Bool(gather_values(v.as_slice(), indices, false)),
            Self::Str { offsets, data } => {
                let mut out_offs = Vec::with_capacity(indices.len() + 1);
                let mut out_data = Vec::new();
                out_offs.push(0u32);
                for &idx in indices {
                    if let Some(seg) = Self::str_bytes(offsets.as_slice(), data.as_slice(), idx) {
                        for &b in seg {
                            out_data.push(b);
                        }
                    }
                    let end = u32::try_from(out_data.len()).unwrap_or(u32::MAX);
                    out_offs.push(end);
                }
                Self::Str { offsets: out_offs, data: out_data }
            }
            Self::Null(_) => Self::Null(indices.len()),
        }
    }

    /// Take prefix `0..limit.min(self.len())` into a new columnar buffer.
    #[must_use]
    pub fn slice_prefix_in(&self, limit: usize) -> Self using alloc: Alloc<'_> {
        let take = limit.min(self.len());
        match self {
            Self::Int64(v) => Self::from_i64_slice(&v.as_slice()[..take]),
            Self::Float64(v) => Self::from_f64_slice(&v.as_slice()[..take]),
            Self::Bool(v) => Self::from_bool_slice(&v.as_slice()[..take]),
            Self::Str { offsets, data } => {
                let Some(&end) = offsets.as_slice().get(take) else {
                    // An empty offset vector lacks even the zero-row sentinel.
                    return Self::from_str_slice(&[]);
                };
                let out_offs = Vec::from_slice(&offsets.as_slice()[..=take]);
                let byte_end = usize::try_from(end).unwrap_or(0).min(data.len());
                let out_data = Vec::from_slice(&data.as_slice()[..byte_end]);
                Self::Str { offsets: out_offs, data: out_data }
            }
            Self::Null(_) => Self::Null(take),
        }
    }

    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        match self {
            Self::Int64(v) => v.free(),
            Self::Float64(v) => v.free(),
            Self::Bool(v) => v.free(),
            Self::Str { offsets, data } => {
                offsets.free();
                data.free();
            }
            Self::Null(_) => {}
        }
    }
}

impl<'a> DropWith<Alloc<'a>> for ColumnData {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        with alloc = cx { self.free() }
    }
}

/// Named columnar series inside a [`DataFrame`].
#[blaze::linear]
pub struct Column {
    pub name: String,
    pub data: ColumnData,
}

impl Column {
    pub fn new_in(name: &str, data: ColumnData) -> Self using alloc: Alloc<'_> {
        Self { name: String::from_str(name), data }
    }

    pub fn clone_in(&self) -> Self using alloc: Alloc<'_> {
        Self { name: String::from_str(self.name.as_str()), data: self.data.clone_in() }
    }

    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.name.free();
        self.data.free();
    }
}

impl<'a> DropWith<Alloc<'a>> for Column {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        with alloc = cx { self.free() }
    }
}

/// Columnar SoA DataFrame with zero row-object heap allocations and zero stored allocators.
#[blaze::linear]
pub struct DataFrame {
    columns: Vec<Column>,
    row_count: usize,
}

impl DataFrame {
    #[must_use]
    pub const fn new() -> Self {
        Self { columns: Vec::new(), row_count: 0 }
    }

    #[must_use]
    pub const fn row_count(&self) -> usize {
        self.row_count
    }

    #[must_use]
    pub fn col_count(&self) -> usize {
        self.columns.len()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.row_count == 0
    }

    #[must_use]
    pub fn columns(&self) -> &[Column] {
        self.columns.as_slice()
    }

    #[must_use]
    pub fn col_index(&self, name: &str) -> Option<usize> {
        self.columns.iter().position(|c| c.name.as_str() == name)
    }

    #[must_use]
    pub fn column(&self, idx: usize) -> Option<&Column> {
        self.columns.as_slice().get(idx)
    }

    #[must_use]
    pub fn get(&self, col: usize, row: usize) -> Option<ScalarRef<'_>> {
        self.columns.as_slice().get(col)?.data.get(row)
    }

    /// Append a typed column, enforcing uniform row length across all columns.
    pub fn add_column(&mut self, col: Column) -> Result<(), FrameError> using alloc: Alloc<'_> {
        let len = col.data.len();
        if self.columns.is_empty() {
            self.row_count = len;
        } else if len != self.row_count {
            col.free();
            return Err(FrameError::new_in("column length mismatch in DataFrame"));
        }
        self.columns.push(col);
        Ok(())
    }

    pub fn add_i64_col(
        &mut self,
        name: &str,
        vals: &[i64],
    ) -> Result<(), FrameError> using alloc: Alloc<'_> {
        let col = Column::new_in(name, ColumnData::from_i64_slice(vals));
        self.add_column(col)
    }

    pub fn add_f64_col(
        &mut self,
        name: &str,
        vals: &[f64],
    ) -> Result<(), FrameError> using alloc: Alloc<'_> {
        let col = Column::new_in(name, ColumnData::from_f64_slice(vals));
        self.add_column(col)
    }

    pub fn add_bool_col(
        &mut self,
        name: &str,
        vals: &[bool],
    ) -> Result<(), FrameError> using alloc: Alloc<'_> {
        let col = Column::new_in(name, ColumnData::from_bool_slice(vals));
        self.add_column(col)
    }

    pub fn add_str_col(
        &mut self,
        name: &str,
        vals: &[&str],
    ) -> Result<(), FrameError> using alloc: Alloc<'_> {
        let col = Column::new_in(name, ColumnData::from_str_slice(vals));
        self.add_column(col)
    }

    pub fn add_null_col(
        &mut self,
        name: &str,
        len: usize,
    ) -> Result<(), FrameError> using alloc: Alloc<'_> {
        let col = Column::new_in(name, ColumnData::Null(len));
        self.add_column(col)
    }

    /// Build a zero-row DataFrame preserving schema column names.
    pub fn empty_with_schema(names: &[String]) -> Self using alloc: Alloc<'_> {
        let mut columns = Vec::with_capacity(names.len());
        for name in names {
            columns.push(
                Column { name: String::from_str(name.as_str()), data: ColumnData::Null(0) },
            );
        }
        Self { columns, row_count: 0 }
    }

    /// Deep-clone this DataFrame into `alloc`.
    pub fn clone_in(&self) -> Self using alloc: Alloc<'_> {
        let mut columns = Vec::with_capacity(self.columns.len());
        for c in self.columns.iter() {
            columns.push(c.clone_in());
        }
        Self { columns, row_count: self.row_count }
    }

    /// Vectorized gather across all columns by row index slice.
    pub fn gather_rows_in(&self, indices: &[usize]) -> Self using alloc: Alloc<'_> {
        let mut columns = Vec::with_capacity(self.columns.len());
        for c in self.columns.iter() {
            columns.push(
                Column {
                    name: String::from_str(c.name.as_str()),
                    data: c.data.gather_in(indices),
                },
            );
        }
        Self { columns, row_count: indices.len() }
    }

    /// Compact `blaze-tab` representation of this DataFrame.
    pub fn render_tab_in(&self) -> String using alloc: Alloc<'_> {
        let mut out = String::from_str("[[");
        for (i, c) in self.columns.iter().enumerate() {
            if i > 0 {
                out.push(' ');
            }
            push_tab_ident(&mut out, c.name.as_str());
        }
        out.push_str("];");
        for row in 0..self.row_count {
            out.push_str("\n  [");
            for col in 0..self.columns.len() {
                if col > 0 {
                    out.push(' ');
                }
                match self.get(col, row).unwrap_or(ScalarRef::Null) {
                    ScalarRef::Null => out.push_str("null"),
                    ScalarRef::Bool(true) => out.push_str("true"),
                    ScalarRef::Bool(false) => out.push_str("false"),
                    ScalarRef::Int64(v) => push_i64(&mut out, v),
                    ScalarRef::Float64(v) => push_f64(&mut out, v),
                    ScalarRef::Str(s) => push_tab_str(&mut out, s),
                }
            }
            out.push(']');
        }
        out.push(']');
        out
    }

    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.columns.drop_with_alloc_elems(alloc);
    }
}

impl<'a> DropWith<Alloc<'a>> for DataFrame {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        with alloc = cx { self.free() }
    }
}

// ---------------------------------------------------------------------------
// Typed Expression & Relational LogicalPlan IR
// ---------------------------------------------------------------------------

/// Typed expression node stored in [`LogicalPlan`]'s flat expression arena.
/// Structurally linear through its [`String`] payloads (unmarked so matching `Copy` variants proves empty).
pub enum ExprNode {
    Col(usize),
    LitInt(i64),
    LitFloat(f64),
    LitBool(bool),
    LitStr(String),
    LitNull,
    Cmp {
        op: CmpOp,
        lhs: ExprId,
        rhs: ExprId,
    },
    And(ExprId, ExprId),
    Or(ExprId, ExprId),
    Not(ExprId),
    Arith {
        op: ArithOp,
        lhs: ExprId,
        rhs: ExprId,
    },
    IsNull(ExprId),
    StrContains {
        haystack: ExprId,
        needle: String,
    },
    StrStartsWith {
        haystack: ExprId,
        prefix: String,
    },
}

impl ExprNode {
    pub fn clone_in(&self) -> Self using alloc: Alloc<'_> {
        match self {
            Self::Col(c) => Self::Col(*c),
            Self::LitInt(v) => Self::LitInt(*v),
            Self::LitFloat(v) => Self::LitFloat(*v),
            Self::LitBool(b) => Self::LitBool(*b),
            Self::LitStr(s) => Self::LitStr(String::from_str(s.as_str())),
            Self::LitNull => Self::LitNull,
            Self::Cmp { op, lhs, rhs } => Self::Cmp { op: *op, lhs: *lhs, rhs: *rhs },
            Self::And(a, b) => Self::And(*a, *b),
            Self::Or(a, b) => Self::Or(*a, *b),
            Self::Not(a) => Self::Not(*a),
            Self::Arith { op, lhs, rhs } => Self::Arith { op: *op, lhs: *lhs, rhs: *rhs },
            Self::IsNull(a) => Self::IsNull(*a),
            Self::StrContains { haystack, needle } => {
                Self::StrContains { haystack: *haystack, needle: String::from_str(needle.as_str()) }
            }
            Self::StrStartsWith { haystack, prefix } => {
                Self::StrStartsWith { haystack: *haystack, prefix: String::from_str(prefix.as_str()) }
            }
        }
    }

    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        match self {
            Self::LitStr(s) => s.free(),
            Self::StrContains { needle, .. } => needle.free(),
            Self::StrStartsWith { prefix, .. } => prefix.free(),
            Self::Col(_)
            | Self::LitInt(_)
            | Self::LitFloat(_)
            | Self::LitBool(_)
            | Self::LitNull
            | Self::Cmp { .. }
            | Self::And(_, _)
            | Self::Or(_, _)
            | Self::Not(_)
            | Self::Arith { .. }
            | Self::IsNull(_) => {}
        }
    }
}

impl<'a> DropWith<Alloc<'a>> for ExprNode {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        with alloc = cx { self.free() }
    }
}

/// One aggregate column specification in [`PlanOp::GroupAgg`].
#[blaze::linear]
pub struct AggSpec {
    pub op: AggOp,
    pub col: usize,
    pub alias: String,
}

impl AggSpec {
    pub fn new_in(op: AggOp, col: usize, alias: &str) -> Self using alloc: Alloc<'_> {
        Self { op, col, alias: String::from_str(alias) }
    }

    pub fn clone_in(&self) -> Self using alloc: Alloc<'_> {
        Self { op: self.op, col: self.col, alias: String::from_str(self.alias.as_str()) }
    }

    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.alias.free();
    }
}

impl<'a> DropWith<Alloc<'a>> for AggSpec {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        with alloc = cx { self.free() }
    }
}

/// Relational operator node in [`LogicalPlan`].
/// Structurally linear through its [`Vec`]/[`String`]/[`AggSpec`] payloads
/// (unmarked so matching `Copy` variants proves empty).
pub enum PlanOp {
    /// Constant-false folded empty relation (0 columns scanned, 0 rows scanned).
    Empty {
        schema: Vec<String>,
    },
    Scan {
        table: String,
        total_cols: usize,
        projected_cols: Option<Vec<usize>>,
        est_rows: usize,
        schema: Vec<String>,
    },
    Filter {
        input: PlanId,
        pred: PurePred,
    },
    Project {
        input: PlanId,
        cols: Vec<usize>,
    },
    GroupAgg {
        input: PlanId,
        keys: Vec<usize>,
        aggs: Vec<AggSpec>,
    },
    HashJoin {
        left: PlanId,
        right: PlanId,
        left_key: usize,
        right_key: usize,
        build_side: JoinBuildSide,
    },
    Sort {
        input: PlanId,
        col: usize,
        desc: bool,
    },
    Limit {
        input: PlanId,
        n: usize,
    },
}

impl PlanOp {
    pub fn clone_in(&self) -> Self using alloc: Alloc<'_> {
        match self {
            Self::Empty { schema } => Self::Empty { schema: clone_schema(schema) },
            Self::Scan { table, total_cols, projected_cols, est_rows, schema } => Self::Scan {
                table: String::from_str(table.as_str()),
                total_cols: *total_cols,
                projected_cols: projected_cols.as_ref().map(|v| v.clone_in()),
                est_rows: *est_rows,
                schema: clone_schema(schema),
            },
            Self::Filter { input, pred } => Self::Filter { input: *input, pred: *pred },
            Self::Project { input, cols } => {
                Self::Project { input: *input, cols: cols.clone_in() }
            }
            Self::GroupAgg { input, keys, aggs } => {
                let mut a = Vec::with_capacity(aggs.len());
                for spec in aggs.iter() {
                    a.push(spec.clone_in());
                }
                Self::GroupAgg { input: *input, keys: keys.clone_in(), aggs: a }
            }
            Self::HashJoin { left, right, left_key, right_key, build_side } => Self::HashJoin {
                left: *left,
                right: *right,
                left_key: *left_key,
                right_key: *right_key,
                build_side: *build_side,
            },
            Self::Sort { input, col, desc } => Self::Sort { input: *input, col: *col, desc: *desc },
            Self::Limit { input, n } => Self::Limit { input: *input, n: *n },
        }
    }

    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        match self {
            Self::Empty { schema } => schema.drop_with_alloc_elems(alloc),
            Self::Scan { table, projected_cols, schema, .. } => {
                table.free();
                if let Some(p) = projected_cols {
                    p.free();
                }
                schema.drop_with_alloc_elems(alloc);
            }
            Self::Project { cols, .. } => cols.free(),
            Self::GroupAgg { keys, aggs, .. } => {
                keys.free();
                aggs.drop_with_alloc_elems(alloc);
            }
            Self::Filter { .. } | Self::HashJoin { .. } | Self::Sort { .. } | Self::Limit { .. } => {
            }
        }
    }
}

impl<'a> DropWith<Alloc<'a>> for PlanOp {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        with alloc = cx { self.free() }
    }
}

/// Arena-backed relational logical query plan (zero recursive heap pointers, zero stored allocator).
#[blaze::linear]
pub struct LogicalPlan {
    nodes: Vec<PlanOp>,
    exprs: Vec<ExprNode>,
    root: Option<PlanId>,
}

impl LogicalPlan {
    #[must_use]
    pub const fn new() -> Self {
        Self { nodes: Vec::new(), exprs: Vec::new(), root: None }
    }

    #[must_use]
    pub const fn root(&self) -> Option<PlanId> {
        self.root
    }

    pub fn set_root(&mut self, id: PlanId) {
        self.root = Some(id);
    }

    #[must_use]
    pub fn node(&self, id: PlanId) -> Option<&PlanOp> {
        self.nodes.as_slice().get(id.0)
    }

    #[must_use]
    pub fn expr(&self, id: ExprId) -> Option<&ExprNode> {
        self.exprs.as_slice().get(id.0)
    }

    fn push_expr(&mut self, e: ExprNode) -> ExprId using alloc: Alloc<'_> {
        let id = ExprId(self.exprs.len());
        self.exprs.push(e);
        id
    }

    fn push_node(&mut self, op: PlanOp) -> PlanId using alloc: Alloc<'_> {
        let id = PlanId(self.nodes.len());
        self.nodes.push(op);
        self.root = Some(id);
        id
    }

    // --- Expression builders ---

    pub fn col(&mut self, idx: usize) -> ExprId using alloc: Alloc<'_> {
        self.push_expr(ExprNode::Col(idx))
    }

    pub fn lit_int(&mut self, v: i64) -> ExprId using alloc: Alloc<'_> {
        self.push_expr(ExprNode::LitInt(v))
    }

    pub fn lit_float(&mut self, v: f64) -> ExprId using alloc: Alloc<'_> {
        self.push_expr(ExprNode::LitFloat(v))
    }

    pub fn lit_bool(&mut self, b: bool) -> ExprId using alloc: Alloc<'_> {
        self.push_expr(ExprNode::LitBool(b))
    }

    pub fn lit_str(&mut self, s: &str) -> ExprId using alloc: Alloc<'_> {
        let owned = String::from_str(s);
        self.push_expr(ExprNode::LitStr(owned))
    }

    pub fn lit_null(&mut self) -> ExprId using alloc: Alloc<'_> {
        self.push_expr(ExprNode::LitNull)
    }

    pub fn cmp(&mut self, op: CmpOp, lhs: ExprId, rhs: ExprId) -> ExprId using alloc: Alloc<'_> {
        self.push_expr(ExprNode::Cmp { op, lhs, rhs })
    }

    pub fn and(&mut self, lhs: ExprId, rhs: ExprId) -> ExprId using alloc: Alloc<'_> {
        self.push_expr(ExprNode::And(lhs, rhs))
    }

    pub fn or(&mut self, lhs: ExprId, rhs: ExprId) -> ExprId using alloc: Alloc<'_> {
        self.push_expr(ExprNode::Or(lhs, rhs))
    }

    pub fn not(&mut self, inner: ExprId) -> ExprId using alloc: Alloc<'_> {
        self.push_expr(ExprNode::Not(inner))
    }

    pub fn arith(&mut self, op: ArithOp, lhs: ExprId, rhs: ExprId) -> ExprId using alloc: Alloc<'_> {
        self.push_expr(ExprNode::Arith { op, lhs, rhs })
    }

    pub fn is_null(&mut self, inner: ExprId) -> ExprId using alloc: Alloc<'_> {
        self.push_expr(ExprNode::IsNull(inner))
    }

    pub fn str_contains(&mut self, haystack: ExprId, needle: &str) -> ExprId using alloc: Alloc<'_> {
        let owned = String::from_str(needle);
        self.push_expr(ExprNode::StrContains { haystack, needle: owned })
    }

    pub fn str_starts_with(&mut self, haystack: ExprId, prefix: &str) -> ExprId using alloc: Alloc<'_> {
        let owned = String::from_str(prefix);
        self.push_expr(ExprNode::StrStartsWith { haystack, prefix: owned })
    }

    // --- Plan operator builders ---

    pub fn scan(&mut self, table: &str, df: &DataFrame) -> PlanId using alloc: Alloc<'_> {
        let mut schema = Vec::with_capacity(df.col_count());
        for c in df.columns() {
            schema.push(String::from_str(c.name.as_str()));
        }
        self.push_node(
            PlanOp::Scan {
                table: String::from_str(table),
                total_cols: df.col_count(),
                projected_cols: None,
                est_rows: df.row_count(),
                schema,
            },
        )
    }

    pub fn filter(&mut self, input: PlanId, pred: PurePred) -> PlanId using alloc: Alloc<'_> {
        self.push_node(PlanOp::Filter { input, pred })
    }

    pub fn project(&mut self, input: PlanId, cols: &[usize]) -> PlanId using alloc: Alloc<'_> {
        let out = Vec::from_slice(cols);
        self.push_node(PlanOp::Project { input, cols: out })
    }

    pub fn group_agg(
        &mut self,
        input: PlanId,
        keys: &[usize],
        aggs: &[(AggOp, usize, &str)],
    ) -> PlanId using alloc: Alloc<'_> {
        let k = Vec::from_slice(keys);
        let mut a = Vec::with_capacity(aggs.len());
        for &(op, col, alias) in aggs {
            a.push(AggSpec::new_in(op, col, alias));
        }
        self.push_node(PlanOp::GroupAgg { input, keys: k, aggs: a })
    }

    pub fn hash_join(
        &mut self,
        left: PlanId,
        right: PlanId,
        left_key: usize,
        right_key: usize,
    ) -> PlanId using alloc: Alloc<'_> {
        self.push_node(
            PlanOp::HashJoin {
                left,
                right,
                left_key,
                right_key,
                build_side: JoinBuildSide::Left,
            },
        )
    }

    pub fn sort(&mut self, input: PlanId, col: usize, desc: bool) -> PlanId using alloc: Alloc<'_> {
        self.push_node(PlanOp::Sort { input, col, desc })
    }

    pub fn limit(&mut self, input: PlanId, n: usize) -> PlanId using alloc: Alloc<'_> {
        self.push_node(PlanOp::Limit { input, n })
    }

    /// Output column count of `id` in the current plan.
    #[must_use]
    pub fn output_width(&self, id: PlanId) -> usize {
        let Some(node) = self.node(id) else {
            return 0;
        };
        match node {
            PlanOp::Empty { schema } => schema.len(),
            PlanOp::Scan { total_cols, projected_cols, .. } => {
                projected_cols.as_ref().map_or(*total_cols, |p| p.len())
            }
            PlanOp::Filter { input, .. }
            | PlanOp::Sort { input, .. }
            | PlanOp::Limit { input, .. } => self.output_width(*input),
            PlanOp::Project { cols, .. } => cols.len(),
            PlanOp::GroupAgg { keys, aggs, .. } => keys.len() + aggs.len(),
            PlanOp::HashJoin { left, right, .. } => {
                self.output_width(*left) + self.output_width(*right)
            }
        }
    }

    /// Output column names of `id`.
    pub fn output_schema_in(&self, id: PlanId) -> Vec<String> using alloc: Alloc<'_> {
        let Some(node) = self.node(id) else {
            return Vec::new();
        };
        match node {
            PlanOp::Empty { schema } => clone_schema(schema),
            PlanOp::Scan { projected_cols, schema, .. } => match projected_cols {
                None => clone_schema(schema),
                Some(cols) => {
                    let mut out = Vec::with_capacity(cols.len());
                    for &c in cols.iter() {
                        let name = schema
                            .as_slice()
                            .get(c)
                            .map_or("?", String::as_str);
                        out.push(String::from_str(name));
                    }
                    out
                }
            },
            PlanOp::Filter { input, .. }
            | PlanOp::Sort { input, .. }
            | PlanOp::Limit { input, .. } => self.output_schema_in(*input),
            PlanOp::Project { input, cols } => {
                let child = self.output_schema_in(*input);
                let mut out = Vec::with_capacity(cols.len());
                for &c in cols.iter() {
                    let name = child
                        .as_slice()
                        .get(c)
                        .map_or("?", String::as_str);
                    out.push(String::from_str(name));
                }
                child.drop_with_alloc_elems(alloc);
                out
            }
            PlanOp::GroupAgg { input, keys, aggs } => {
                let child = self.output_schema_in(*input);
                let mut out = Vec::with_capacity(keys.len() + aggs.len());
                for &k in keys.iter() {
                    let name = child
                        .as_slice()
                        .get(k)
                        .map_or("?", String::as_str);
                    out.push(String::from_str(name));
                }
                for a in aggs.iter() {
                    out.push(String::from_str(a.alias.as_str()));
                }
                child.drop_with_alloc_elems(alloc);
                out
            }
            PlanOp::HashJoin { left, right, .. } => {
                let l = self.output_schema_in(*left);
                let r = self.output_schema_in(*right);
                let mut out = Vec::with_capacity(l.len() + r.len());
                for s in l.iter() {
                    out.push(String::from_str(s.as_str()));
                }
                for s in r.iter() {
                    out.push(String::from_str(s.as_str()));
                }
                l.drop_with_alloc_elems(alloc);
                r.drop_with_alloc_elems(alloc);
                out
            }
        }
    }

    pub fn clone_in(&self) -> Self using alloc: Alloc<'_> {
        let mut nodes = Vec::with_capacity(self.nodes.len());
        for n in self.nodes.iter() {
            nodes.push(n.clone_in());
        }
        let mut exprs = Vec::with_capacity(self.exprs.len());
        for e in self.exprs.iter() {
            exprs.push(e.clone_in());
        }
        Self { nodes, exprs, root: self.root }
    }

    /// Format a crisp indented textual tree of this plan.
    pub fn format_tree_in(&self) -> String using alloc: Alloc<'_> {
        let mut out = String::new();
        if let Some(root) = self.root {
            self.fmt_node(root, 0, &mut out);
        } else {
            out.push_str("<empty plan>");
        }
        out
    }

    fn fmt_node(&self, id: PlanId, depth: usize, out: &mut String) using alloc: Alloc<'_> {
        for _ in 0..depth {
            out.push_str("  ");
        }
        let Some(node) = self.node(id) else {
            out.push_str("<invalid node>\n");
            return;
        };
        match node {
            PlanOp::Empty { schema } => {
                out.push_str("Empty(cols=");
                push_usize(out, schema.len());
                out.push_str(")\n");
            }
            PlanOp::Scan { table, total_cols, projected_cols, est_rows, .. } => {
                out.push_str("Scan(");
                out.push_str(table.as_str());
                out.push_str(", cols=");
                match projected_cols {
                    None => {
                        push_usize(out, *total_cols);
                        out.push('/');
                        push_usize(out, *total_cols);
                    }
                    Some(p) => {
                        push_usize(out, p.len());
                        out.push('/');
                        push_usize(out, *total_cols);
                        out.push_str(" [");
                        for (i, &c) in p.iter().enumerate() {
                            if i > 0 {
                                out.push(',');
                            }
                            push_usize(out, c);
                        }
                        out.push(']');
                    }
                }
                out.push_str(", est_rows=");
                push_usize(out, *est_rows);
                out.push_str(")\n");
            }
            PlanOp::Filter { input, pred } => {
                out.push_str("Filter(");
                out.push_str(
                    match pred.purity {
                        Purity::Pure => "pure: ",
                        Purity::Opaque => "opaque: ",
                    },
                );
                self.fmt_expr(pred.expr, out);
                out.push_str(")\n");
                self.fmt_node(*input, depth + 1, out);
            }
            PlanOp::Project { input, cols } => {
                out.push_str("Project([");
                for (i, &c) in cols.iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    push_usize(out, c);
                }
                out.push_str("])\n");
                self.fmt_node(*input, depth + 1, out);
            }
            PlanOp::GroupAgg { input, keys, aggs } => {
                out.push_str("GroupAgg(keys=[");
                for (i, &k) in keys.iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    push_usize(out, k);
                }
                out.push_str("], aggs=[");
                for (i, a) in aggs.iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    out.push_str(a.op.as_str());
                    out.push('(');
                    push_usize(out, a.col);
                    out.push_str(") as ");
                    out.push_str(a.alias.as_str());
                }
                out.push_str("])\n");
                self.fmt_node(*input, depth + 1, out);
            }
            PlanOp::HashJoin { left, right, left_key, right_key, build_side } => {
                out.push_str("HashJoin(left[");
                push_usize(out, *left_key);
                out.push_str("] == right[");
                push_usize(out, *right_key);
                out.push_str("], build=");
                out.push_str(build_side.as_str());
                out.push_str(")\n");
                self.fmt_node(*left, depth + 1, out);
                self.fmt_node(*right, depth + 1, out);
            }
            PlanOp::Sort { input, col, desc } => {
                out.push_str("Sort(col=");
                push_usize(out, *col);
                out.push_str(if *desc { ", DESC)\n" } else { ", ASC)\n" });
                self.fmt_node(*input, depth + 1, out);
            }
            PlanOp::Limit { input, n } => {
                out.push_str("Limit(");
                push_usize(out, *n);
                out.push_str(")\n");
                self.fmt_node(*input, depth + 1, out);
            }
        }
    }

    fn fmt_expr(&self, id: ExprId, out: &mut String) using alloc: Alloc<'_> {
        let Some(e) = self.expr(id) else {
            out.push_str("?");
            return;
        };
        match e {
            ExprNode::Col(c) => {
                out.push('#');
                push_usize(out, *c);
            }
            ExprNode::LitInt(v) => push_i64(out, *v),
            ExprNode::LitFloat(v) => push_f64(out, *v),
            ExprNode::LitBool(b) => out.push_str(if *b { "true" } else { "false" }),
            ExprNode::LitStr(s) => {
                out.push('"');
                out.push_str(s.as_str());
                out.push('"');
            }
            ExprNode::LitNull => out.push_str("null"),
            ExprNode::Cmp { op, lhs, rhs } => {
                self.fmt_expr(*lhs, out);
                out.push(' ');
                out.push_str(op.as_str());
                out.push(' ');
                self.fmt_expr(*rhs, out);
            }
            ExprNode::And(a, b) => {
                out.push('(');
                self.fmt_expr(*a, out);
                out.push_str(" && ");
                self.fmt_expr(*b, out);
                out.push(')');
            }
            ExprNode::Or(a, b) => {
                out.push('(');
                self.fmt_expr(*a, out);
                out.push_str(" || ");
                self.fmt_expr(*b, out);
                out.push(')');
            }
            ExprNode::Not(a) => {
                out.push('!');
                self.fmt_expr(*a, out);
            }
            ExprNode::Arith { op, lhs, rhs } => {
                out.push('(');
                self.fmt_expr(*lhs, out);
                out.push(' ');
                out.push_str(op.as_str());
                out.push(' ');
                self.fmt_expr(*rhs, out);
                out.push(')');
            }
            ExprNode::IsNull(a) => {
                self.fmt_expr(*a, out);
                out.push_str(" IS NULL");
            }
            ExprNode::StrContains { haystack, needle } => {
                self.fmt_expr(*haystack, out);
                out.push_str(".contains(\"");
                out.push_str(needle.as_str());
                out.push_str("\")");
            }
            ExprNode::StrStartsWith { haystack, prefix } => {
                self.fmt_expr(*haystack, out);
                out.push_str(".starts_with(\"");
                out.push_str(prefix.as_str());
                out.push_str("\")");
            }
        }
    }

    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.nodes.drop_with_alloc_elems(alloc);
        self.exprs.drop_with_alloc_elems(alloc);
    }
}

impl<'a> DropWith<Alloc<'a>> for LogicalPlan {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        with alloc = cx { self.free() }
    }
}

// ---------------------------------------------------------------------------
// 4-Pass Relational Query Optimizer
// ---------------------------------------------------------------------------

/// Summary counters recorded by [`optimize_plan`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct OptStats {
    pub projections_pruned: usize,
    pub predicates_pushed: usize,
    pub fused_passes: usize,
    pub constant_folded: usize,
    pub join_build_swaps: usize,
}

/// Optimized physical-ready query plan retaining logical plan snapshot for [`OptimizedPlan::explain`].
#[blaze::linear]
pub struct OptimizedPlan {
    logical_text: String,
    plan: LogicalPlan,
    pub opt_stats: OptStats,
}

impl OptimizedPlan {
    #[must_use]
    pub const fn plan(&self) -> &LogicalPlan {
        &self.plan
    }

    /// Render a crisp logical-vs-optimized plan diff and rewrite summary.
    pub fn explain(&self) -> String using alloc: Alloc<'_> {
        let mut out = String::from_str("== Logical Plan ==\n");
        out.push_str(self.logical_text.as_str());
        out.push_str("\n== Optimized Plan ==\n");
        let opt_text = self.plan.format_tree_in();
        out.push_str(opt_text.as_str());
        opt_text.free();
        out.push_str("\n== Optimizer Summary ==\n");
        out.push_str(
            "[[projections_pruned predicates_pushed fused_passes constant_folded join_build_swaps];\n  [",
        );
        push_usize(&mut out, self.opt_stats.projections_pruned);
        out.push(' ');
        push_usize(&mut out, self.opt_stats.predicates_pushed);
        out.push(' ');
        push_usize(&mut out, self.opt_stats.fused_passes);
        out.push(' ');
        push_usize(&mut out, self.opt_stats.constant_folded);
        out.push(' ');
        push_usize(&mut out, self.opt_stats.join_build_swaps);
        out.push_str("]]");
        out
    }

    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.logical_text.free();
        self.plan.free();
    }
}

impl<'a> DropWith<Alloc<'a>> for OptimizedPlan {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        with alloc = cx { self.free() }
    }
}

/// Optimize a [`LogicalPlan`] through all 4 relational passes:
/// 1. Constant folding & pure filter fusion
/// 2. Pure predicate pushdown (respecting [`Purity::Opaque`] and `Limit` barriers)
/// 3. Cost-based join build-side ordering
/// 4. Top-down projection pushdown with bottom-up physical column index remapping
pub fn optimize_plan(logical: &LogicalPlan) -> OptimizedPlan using alloc: Alloc<'_> {
    let logical_text = logical.format_tree_in();
    let mut plan = logical.clone_in();
    let mut stats = OptStats::default();

    if let Some(root) = plan.root {
        // Pass 1: Constant folding & pure filter fusion.
        let r1 = fold_and_fuse(&mut plan, root, &mut stats);
        plan.set_root(r1);

        // Pass 2: Predicate pushdown for `Purity::Pure` predicates + post-pushdown fusion.
        let r2 = push_predicates(&mut plan, r1, &mut stats);
        let r2_fused = fold_and_fuse(&mut plan, r2, &mut stats);
        plan.set_root(r2_fused);

        // Pass 3: Cost-based join build-side ordering.
        let _ = order_join_build_sides(&mut plan, r2_fused, &mut stats);

        // Pass 4: Projection pushdown + physical column index remapping.
        let root_w = plan.output_width(r2_fused);
        let mut req = Vec::with_capacity(root_w);
        for c in 0..root_w {
            req.push(c);
        }
        let (r4, remap) = push_projections(&mut plan, r2_fused, req.as_slice(), &mut stats);
        req.free();
        remap.free();
        plan.set_root(r4);
    }

    OptimizedPlan { logical_text, plan, opt_stats: stats }
}

// --- Optimizer Pass 1: Constant Folding & Filter Fusion ---

fn const_fold_expr(
    plan: &mut LogicalPlan,
    id: ExprId,
    stats: &mut OptStats,
) -> ExprId using alloc: Alloc<'_> {
    let node = match plan.expr(id) {
        Some(n) => n.clone_in(),
        None => return id,
    };
    let folded = match node {
        ExprNode::Not(a) => {
            let fa = const_fold_expr(plan, a, stats);
            if let Some(ExprNode::LitBool(b)) = plan.expr(fa) {
                stats.constant_folded += 1;
                plan.lit_bool(!*b)
            } else {
                plan.not(fa)
            }
        }
        ExprNode::And(a, b) => {
            let fa = const_fold_expr(plan, a, stats);
            let fb = const_fold_expr(plan, b, stats);
            let left = plan.expr(fa);
            let right = plan.expr(fb);
            if matches!(left, Some(ExprNode::LitBool(false)))
                || matches!(right, Some(ExprNode::LitBool(false)))
            {
                stats.constant_folded += 1;
                plan.lit_bool(false)
            } else if matches!(left, Some(ExprNode::LitBool(true))) {
                stats.constant_folded += 1;
                fb
            } else if matches!(right, Some(ExprNode::LitBool(true))) {
                stats.constant_folded += 1;
                fa
            } else {
                plan.and(fa, fb)
            }
        }
        ExprNode::Or(a, b) => {
            let fa = const_fold_expr(plan, a, stats);
            let fb = const_fold_expr(plan, b, stats);
            let left = plan.expr(fa);
            let right = plan.expr(fb);
            if matches!(left, Some(ExprNode::LitBool(true)))
                || matches!(right, Some(ExprNode::LitBool(true)))
            {
                stats.constant_folded += 1;
                plan.lit_bool(true)
            } else if matches!(left, Some(ExprNode::LitBool(false))) {
                stats.constant_folded += 1;
                fb
            } else if matches!(right, Some(ExprNode::LitBool(false))) {
                stats.constant_folded += 1;
                fa
            } else {
                plan.or(fa, fb)
            }
        }
        ExprNode::Cmp { op, lhs, rhs } => {
            let fl = const_fold_expr(plan, lhs, stats);
            let fr = const_fold_expr(plan, rhs, stats);
            if let (Some(lv), Some(rv)) = (expr_as_const_scalar(plan, fl), expr_as_const_scalar(plan, fr)) {
                stats.constant_folded += 1;
                plan.lit_bool(eval_cmp_op(op, lv, rv))
            } else {
                plan.cmp(op, fl, fr)
            }
        }
        ExprNode::Arith { op, lhs, rhs } => {
            let fl = const_fold_expr(plan, lhs, stats);
            let fr = const_fold_expr(plan, rhs, stats);
            match (expr_as_const_scalar(plan, fl), expr_as_const_scalar(plan, fr)) {
                (Some(ScalarRef::Int64(a)), Some(ScalarRef::Int64(b))) => {
                    let res = match op {
                        ArithOp::Add => a.checked_add(b),
                        ArithOp::Sub => a.checked_sub(b),
                        ArithOp::Mul => a.checked_mul(b),
                        ArithOp::Div => if b == 0 { None } else { a.checked_div(b) },
                    };
                    if let Some(v) = res {
                        stats.constant_folded += 1;
                        plan.lit_int(v)
                    } else {
                        plan.arith(op, fl, fr)
                    }
                }
                (Some(lv), Some(rv)) if lv.as_f64().is_some() && rv.as_f64().is_some() => {
                    let a = lv.as_f64().unwrap_or(0.0);
                    let b = rv.as_f64().unwrap_or(0.0);
                    let res = match op {
                        ArithOp::Add => a + b,
                        ArithOp::Sub => a - b,
                        ArithOp::Mul => a * b,
                        ArithOp::Div => if b == 0.0 { f64::NAN } else { a / b },
                    };
                    stats.constant_folded += 1;
                    plan.lit_float(res)
                }
                (None, _) | (Some(_), None) | (Some(_), Some(_)) => plan.arith(op, fl, fr),
            }
        }
        ExprNode::IsNull(a) => {
            let fa = const_fold_expr(plan, a, stats);
            if let Some(sv) = expr_as_const_scalar(plan, fa) {
                stats.constant_folded += 1;
                plan.lit_bool(matches!(sv, ScalarRef::Null))
            } else {
                plan.is_null(fa)
            }
        }
        ExprNode::StrContains { haystack, needle } => {
            let fh = const_fold_expr(plan, haystack, stats);
            let res = if let Some(ScalarRef::Str(s)) = expr_as_const_scalar(plan, fh) {
                let matched = s.contains(needle.as_str());
                stats.constant_folded += 1;
                plan.lit_bool(matched)
            } else {
                plan.str_contains(fh, needle.as_str())
            };
            needle.free();
            res
        }
        ExprNode::StrStartsWith { haystack, prefix } => {
            let fh = const_fold_expr(plan, haystack, stats);
            let res = if let Some(ScalarRef::Str(s)) = expr_as_const_scalar(plan, fh) {
                let matched = s.starts_with(prefix.as_str());
                stats.constant_folded += 1;
                plan.lit_bool(matched)
            } else {
                plan.str_starts_with(fh, prefix.as_str())
            };
            prefix.free();
            res
        }
        ExprNode::LitStr(text) => {
            text.free();
            id
        }
        ExprNode::Col(_)
        | ExprNode::LitInt(_)
        | ExprNode::LitFloat(_)
        | ExprNode::LitBool(_)
        | ExprNode::LitNull => id,
    };
    folded
}

fn expr_as_const_scalar<'a>(plan: &'a LogicalPlan, id: ExprId) -> Option<ScalarRef<'a>> {
    match plan.expr(id)? {
        ExprNode::LitInt(v) => Some(ScalarRef::Int64(*v)),
        ExprNode::LitFloat(v) => Some(ScalarRef::Float64(*v)),
        ExprNode::LitBool(b) => Some(ScalarRef::Bool(*b)),
        ExprNode::LitStr(s) => Some(ScalarRef::Str(s.as_str())),
        ExprNode::LitNull => Some(ScalarRef::Null),
        ExprNode::Col(_)
        | ExprNode::Cmp { .. }
        | ExprNode::And(..)
        | ExprNode::Or(..)
        | ExprNode::Not(_)
        | ExprNode::Arith { .. }
        | ExprNode::IsNull(_)
        | ExprNode::StrContains { .. }
        | ExprNode::StrStartsWith { .. } => None,
    }
}

fn fold_and_fuse(
    plan: &mut LogicalPlan,
    id: PlanId,
    stats: &mut OptStats,
) -> PlanId using alloc: Alloc<'_> {
    let op = match plan.node(id) {
        Some(n) => n.clone_in(),
        None => return id,
    };
    match op {
        PlanOp::Empty { schema } => {
            schema.drop_with_alloc_elems(alloc);
            id
        }
        PlanOp::Scan { table, projected_cols, schema, .. } => {
            table.free();
            if let Some(p) = projected_cols {
                p.free();
            }
            schema.drop_with_alloc_elems(alloc);
            id
        }
        PlanOp::Filter { input, pred } => {
            let child = fold_and_fuse(plan, input, stats);
            if matches!(plan.node(child), Some(PlanOp::Empty { .. })) {
                return child;
            }
            if pred.purity == Purity::Opaque {
                return plan.push_node(PlanOp::Filter { input: child, pred });
            }
            let folded_expr = const_fold_expr(plan, pred.expr, stats);
            if let Some(ExprNode::LitBool(true)) = plan.expr(folded_expr) {
                return child;
            }
            if let Some(ExprNode::LitBool(false)) = plan.expr(folded_expr) {
                let schema = plan.output_schema_in(child);
                return plan.push_node(PlanOp::Empty { schema });
            }
            // Fuse stacked Pure Filter(Filter(inner, p1), p2) into Filter(inner, p1 && p2).
            if let Some(PlanOp::Filter { input: grand, pred: inner_pred }) = plan.node(child) {
                if inner_pred.purity == Purity::Pure {
                    let grand_id = *grand;
                    let inner_expr = inner_pred.expr;
                    let fused = plan.and(inner_expr, folded_expr);
                    let fused = const_fold_expr(plan, fused, stats);
                    stats.fused_passes += 1;
                    return plan.push_node(
                        PlanOp::Filter { input: grand_id, pred: PurePred::pure(fused) },
                    );
                }
            }
            plan.push_node(
                PlanOp::Filter { input: child, pred: PurePred::pure(folded_expr) },
            )
        }
        PlanOp::Project { input, cols } => {
            let child = fold_and_fuse(plan, input, stats);
            if matches!(plan.node(child), Some(PlanOp::Empty { .. })) {
                let child_schema = plan.output_schema_in(child);
                let mut proj_schema = Vec::with_capacity(cols.len());
                for &c in cols.iter() {
                    let name = child_schema.as_slice().get(c).map_or("?", String::as_str);
                    proj_schema.push(String::from_str(name));
                }
                child_schema.drop_with_alloc_elems(alloc);
                cols.free();
                return plan.push_node(PlanOp::Empty { schema: proj_schema });
            }
            plan.push_node(PlanOp::Project { input: child, cols })
        }
        PlanOp::GroupAgg { input, keys, aggs } => {
            let child = fold_and_fuse(plan, input, stats);
            plan.push_node(PlanOp::GroupAgg { input: child, keys, aggs })
        }
        PlanOp::HashJoin { left, right, left_key, right_key, build_side } => {
            let nl = fold_and_fuse(plan, left, stats);
            let nr = fold_and_fuse(plan, right, stats);
            if matches!(plan.node(nl), Some(PlanOp::Empty { .. }))
                || matches!(plan.node(nr), Some(PlanOp::Empty { .. }))
            {
                let ls = plan.output_schema_in(nl);
                let rs = plan.output_schema_in(nr);
                let mut merged = Vec::with_capacity(ls.len() + rs.len());
                for s in ls.iter() {
                    merged.push(String::from_str(s.as_str()));
                }
                for s in rs.iter() {
                    merged.push(String::from_str(s.as_str()));
                }
                ls.drop_with_alloc_elems(alloc);
                rs.drop_with_alloc_elems(alloc);
                return plan.push_node(PlanOp::Empty { schema: merged });
            }
            plan.push_node(
                PlanOp::HashJoin { left: nl, right: nr, left_key, right_key, build_side },
            )
        }
        PlanOp::Sort { input, col, desc } => {
            let child = fold_and_fuse(plan, input, stats);
            if matches!(plan.node(child), Some(PlanOp::Empty { .. })) {
                return child;
            }
            plan.push_node(PlanOp::Sort { input: child, col, desc })
        }
        PlanOp::Limit { input, n } => {
            let child = fold_and_fuse(plan, input, stats);
            if n == 0 || matches!(plan.node(child), Some(PlanOp::Empty { .. })) {
                let schema = plan.output_schema_in(child);
                return plan.push_node(PlanOp::Empty { schema });
            }
            plan.push_node(PlanOp::Limit { input: child, n })
        }
    }
}

// --- Optimizer Pass 2: Pure Predicate Pushdown ---

fn push_predicates(
    plan: &mut LogicalPlan,
    id: PlanId,
    stats: &mut OptStats,
) -> PlanId using alloc: Alloc<'_> {
    let op = match plan.node(id) {
        Some(n) => n.clone_in(),
        None => return id,
    };
    match op {
        PlanOp::Empty { schema } => {
            schema.drop_with_alloc_elems(alloc);
            id
        }
        PlanOp::Scan { table, projected_cols, schema, .. } => {
            table.free();
            if let Some(p) = projected_cols {
                p.free();
            }
            schema.drop_with_alloc_elems(alloc);
            id
        }
        PlanOp::Filter { input, pred } => {
            if pred.purity == Purity::Opaque {
                // Opaque barrier: optimize child subtree independently, NEVER push `pred` below!
                let child = push_predicates(plan, input, stats);
                return plan.push_node(PlanOp::Filter { input: child, pred });
            }
            // Split pure predicate into conjuncts and push each down as far as legally possible.
            let mut conjuncts = Vec::new();
            split_conjuncts(plan, pred.expr, &mut conjuncts);
            let mut cur_child = push_predicates(plan, input, stats);
            let mut remaining = Vec::new();

            for &conj in conjuncts.iter() {
                match try_push_one_pure_pred(plan, cur_child, conj, stats) {
                    Some(pushed) => cur_child = pushed,
                    None => remaining.push(conj),
                }
            }
            conjuncts.free();

            let out = if remaining.is_empty() {
                cur_child
            } else {
                let combined = combine_conjuncts(plan, remaining.as_slice());
                plan.push_node(
                    PlanOp::Filter { input: cur_child, pred: PurePred::pure(combined) },
                )
            };
            remaining.free();
            out
        }
        PlanOp::Project { input, cols } => {
            let child = push_predicates(plan, input, stats);
            plan.push_node(PlanOp::Project { input: child, cols })
        }
        PlanOp::GroupAgg { input, keys, aggs } => {
            let child = push_predicates(plan, input, stats);
            plan.push_node(PlanOp::GroupAgg { input: child, keys, aggs })
        }
        PlanOp::HashJoin { left, right, left_key, right_key, build_side } => {
            let nl = push_predicates(plan, left, stats);
            let nr = push_predicates(plan, right, stats);
            plan.push_node(
                PlanOp::HashJoin { left: nl, right: nr, left_key, right_key, build_side },
            )
        }
        PlanOp::Sort { input, col, desc } => {
            let child = push_predicates(plan, input, stats);
            plan.push_node(PlanOp::Sort { input: child, col, desc })
        }
        PlanOp::Limit { input, n } => {
            let child = push_predicates(plan, input, stats);
            plan.push_node(PlanOp::Limit { input: child, n })
        }
    }
}

/// Attempt to push a single pure conjunct `pred_expr` down through `target` (recursively).
fn try_push_one_pure_pred(
    plan: &mut LogicalPlan,
    target: PlanId,
    pred_expr: ExprId,
    stats: &mut OptStats,
) -> Option<PlanId> using alloc: Alloc<'_> {
    let op = plan.node(target)?.clone_in();
    match op {
        PlanOp::Project { input, cols } => {
            // Remap Col(i) -> Col(cols[i]) and push below Project!
            let Some(remapped) = remap_expr_via_slice(plan, pred_expr, cols.as_slice()) else {
                cols.free();
                return None;
            };
            stats.predicates_pushed += 1;
            let new_child = match try_push_one_pure_pred(plan, input, remapped, stats) {
                Some(deeper) => deeper,
                None => plan.push_node(
                    PlanOp::Filter { input, pred: PurePred::pure(remapped) },
                ),
            };
            Some(plan.push_node(PlanOp::Project { input: new_child, cols }))
        }
        PlanOp::Sort { input, col, desc } => {
            stats.predicates_pushed += 1;
            let new_child = match try_push_one_pure_pred(plan, input, pred_expr, stats) {
                Some(deeper) => deeper,
                None => plan.push_node(
                    PlanOp::Filter { input, pred: PurePred::pure(pred_expr) },
                ),
            };
            Some(plan.push_node(PlanOp::Sort { input: new_child, col, desc }))
        }
        PlanOp::HashJoin { left, right, left_key, right_key, build_side } => {
            let left_w = plan.output_width(left);
            let mut refs = Vec::new();
            collect_expr_cols(plan, pred_expr, &mut refs);
            let all_left = !refs.is_empty() && refs.iter().all(|&c| c < left_w);
            let all_right = !refs.is_empty() && refs.iter().all(|&c| c >= left_w);
            refs.free();

            if all_left {
                stats.predicates_pushed += 1;
                let new_left = match try_push_one_pure_pred(plan, left, pred_expr, stats) {
                    Some(deeper) => deeper,
                    None => plan.push_node(
                        PlanOp::Filter { input: left, pred: PurePred::pure(pred_expr) },
                    ),
                };
                Some(plan.push_node(
                    PlanOp::HashJoin { left: new_left, right, left_key, right_key, build_side },
                ))
            } else if all_right {
                let shifted = shift_expr_cols_down(plan, pred_expr, left_w)?;
                stats.predicates_pushed += 1;
                let new_right = match try_push_one_pure_pred(plan, right, shifted, stats) {
                    Some(deeper) => deeper,
                    None => plan.push_node(
                        PlanOp::Filter { input: right, pred: PurePred::pure(shifted) },
                    ),
                };
                Some(plan.push_node(
                    PlanOp::HashJoin { left, right: new_right, left_key, right_key, build_side },
                ))
            } else {
                None
            }
        }
        PlanOp::Filter { input, pred: child_pred } => {
            if child_pred.purity == Purity::Opaque {
                // Never push past an opaque filter barrier!
                return None;
            }
            // Push past pure filter if possible, or let post-pass fusion fuse them.
            if let Some(deeper) = try_push_one_pure_pred(plan, input, pred_expr, stats) {
                Some(plan.push_node(PlanOp::Filter { input: deeper, pred: child_pred }))
            } else {
                None
            }
        }
        PlanOp::GroupAgg { input, keys, aggs } => {
            // Only push predicates referencing exclusively group keys `0..keys.len()`.
            let mut refs = Vec::new();
            collect_expr_cols(plan, pred_expr, &mut refs);
            let keys_only = !refs.is_empty() && refs.iter().all(|&c| c < keys.len());
            refs.free();
            if !keys_only {
                keys.free();
                aggs.drop_with_alloc_elems(alloc);
                return None;
            }
            let Some(remapped) = remap_expr_via_slice(plan, pred_expr, keys.as_slice()) else {
                keys.free();
                aggs.drop_with_alloc_elems(alloc);
                return None;
            };
            stats.predicates_pushed += 1;
            let new_child = match try_push_one_pure_pred(plan, input, remapped, stats) {
                Some(deeper) => deeper,
                None => plan.push_node(
                    PlanOp::Filter { input, pred: PurePred::pure(remapped) },
                ),
            };
            Some(plan.push_node(PlanOp::GroupAgg { input: new_child, keys, aggs }))
        }
        // NEVER push past Limit, Scan, or Empty.
        PlanOp::Limit { .. } => None,
        PlanOp::Scan { table, projected_cols, schema, .. } => {
            table.free();
            if let Some(p) = projected_cols {
                p.free();
            }
            schema.drop_with_alloc_elems(alloc);
            None
        }
        PlanOp::Empty { schema } => {
            schema.drop_with_alloc_elems(alloc);
            None
        }
    }
}

fn split_conjuncts(plan: &LogicalPlan, id: ExprId, out: &mut Vec<ExprId>) using alloc: Alloc<'_> {
    if let Some(ExprNode::And(a, b)) = plan.expr(id) {
        split_conjuncts(plan, *a, out);
        split_conjuncts(plan, *b, out);
    } else {
        out.push(id);
    }
}

fn combine_conjuncts(plan: &mut LogicalPlan, items: &[ExprId]) -> ExprId using alloc: Alloc<'_> {
    let mut acc = items[0];
    for &item in &items[1..] {
        acc = plan.and(acc, item);
    }
    acc
}

fn collect_expr_cols(plan: &LogicalPlan, id: ExprId, out: &mut Vec<usize>) using alloc: Alloc<'_> {
    let Some(e) = plan.expr(id) else { return };
    match e {
        ExprNode::Col(c) => out.push(*c),
        ExprNode::Cmp { lhs, rhs, .. }
        | ExprNode::And(lhs, rhs)
        | ExprNode::Or(lhs, rhs)
        | ExprNode::Arith { lhs, rhs, .. } => {
            collect_expr_cols(plan, *lhs, out);
            collect_expr_cols(plan, *rhs, out);
        }
        ExprNode::Not(a)
        | ExprNode::IsNull(a)
        | ExprNode::StrContains { haystack: a, .. }
        | ExprNode::StrStartsWith { haystack: a, .. } => {
            collect_expr_cols(plan, *a, out);
        }
        ExprNode::LitInt(_)
        | ExprNode::LitFloat(_)
        | ExprNode::LitBool(_)
        | ExprNode::LitStr(_)
        | ExprNode::LitNull => {}
    }
}

fn remap_expr_via_slice(
    plan: &mut LogicalPlan,
    id: ExprId,
    map: &[usize],
) -> Option<ExprId> using alloc: Alloc<'_> {
    let e = plan.expr(id)?.clone_in();
    let res = match e {
        ExprNode::Col(c) => {
            let mapped = *map.get(c)?;
            Some(plan.col(mapped))
        }
        ExprNode::Cmp { op, lhs, rhs } => {
            let nl = remap_expr_via_slice(plan, lhs, map)?;
            let nr = remap_expr_via_slice(plan, rhs, map)?;
            Some(plan.cmp(op, nl, nr))
        }
        ExprNode::And(a, b) => {
            let na = remap_expr_via_slice(plan, a, map)?;
            let nb = remap_expr_via_slice(plan, b, map)?;
            Some(plan.and(na, nb))
        }
        ExprNode::Or(a, b) => {
            let na = remap_expr_via_slice(plan, a, map)?;
            let nb = remap_expr_via_slice(plan, b, map)?;
            Some(plan.or(na, nb))
        }
        ExprNode::Not(a) => {
            let na = remap_expr_via_slice(plan, a, map)?;
            Some(plan.not(na))
        }
        ExprNode::Arith { op, lhs, rhs } => {
            let nl = remap_expr_via_slice(plan, lhs, map)?;
            let nr = remap_expr_via_slice(plan, rhs, map)?;
            Some(plan.arith(op, nl, nr))
        }
        ExprNode::IsNull(a) => {
            let na = remap_expr_via_slice(plan, a, map)?;
            Some(plan.is_null(na))
        }
        ExprNode::StrContains { haystack, needle } => {
            let nh = remap_expr_via_slice(plan, haystack, map);
            let out = nh.map(|h| plan.str_contains(h, needle.as_str()));
            needle.free();
            out
        }
        ExprNode::StrStartsWith { haystack, prefix } => {
            let nh = remap_expr_via_slice(plan, haystack, map);
            let out = nh.map(|h| plan.str_starts_with(h, prefix.as_str()));
            prefix.free();
            out
        }
        ExprNode::LitStr(text) => {
            text.free();
            Some(id)
        }
        ExprNode::LitInt(_)
        | ExprNode::LitFloat(_)
        | ExprNode::LitBool(_)
        | ExprNode::LitNull => Some(id),
    };
    res
}

fn shift_expr_cols_down(
    plan: &mut LogicalPlan,
    id: ExprId,
    offset: usize,
) -> Option<ExprId> using alloc: Alloc<'_> {
    let e = plan.expr(id)?.clone_in();
    match e {
        ExprNode::Col(c) => {
            let shifted = c.checked_sub(offset)?;
            Some(plan.col(shifted))
        }
        ExprNode::Cmp { op, lhs, rhs } => {
            let nl = shift_expr_cols_down(plan, lhs, offset)?;
            let nr = shift_expr_cols_down(plan, rhs, offset)?;
            Some(plan.cmp(op, nl, nr))
        }
        ExprNode::And(a, b) => {
            let na = shift_expr_cols_down(plan, a, offset)?;
            let nb = shift_expr_cols_down(plan, b, offset)?;
            Some(plan.and(na, nb))
        }
        ExprNode::Or(a, b) => {
            let na = shift_expr_cols_down(plan, a, offset)?;
            let nb = shift_expr_cols_down(plan, b, offset)?;
            Some(plan.or(na, nb))
        }
        ExprNode::Not(a) => {
            let na = shift_expr_cols_down(plan, a, offset)?;
            Some(plan.not(na))
        }
        ExprNode::Arith { op, lhs, rhs } => {
            let nl = shift_expr_cols_down(plan, lhs, offset)?;
            let nr = shift_expr_cols_down(plan, rhs, offset)?;
            Some(plan.arith(op, nl, nr))
        }
        ExprNode::IsNull(a) => {
            let na = shift_expr_cols_down(plan, a, offset)?;
            Some(plan.is_null(na))
        }
        ExprNode::StrContains { haystack, needle } => {
            let nh = shift_expr_cols_down(plan, haystack, offset);
            let out = nh.map(|h| plan.str_contains(h, needle.as_str()));
            needle.free();
            out
        }
        ExprNode::StrStartsWith { haystack, prefix } => {
            let nh = shift_expr_cols_down(plan, haystack, offset);
            let out = nh.map(|h| plan.str_starts_with(h, prefix.as_str()));
            prefix.free();
            out
        }
        ExprNode::LitStr(text) => {
            text.free();
            Some(id)
        }
        ExprNode::LitInt(_)
        | ExprNode::LitFloat(_)
        | ExprNode::LitBool(_)
        | ExprNode::LitNull => Some(id),
    }
}

fn remap_expr_via_option(
    plan: &mut LogicalPlan,
    id: ExprId,
    map: &[Option<usize>],
) -> ExprId using alloc: Alloc<'_> {
    let Some(e) = plan.expr(id).map(|n| n.clone_in()) else {
        return id;
    };
    match e {
        ExprNode::Col(c) => {
            let mapped = map.get(c).copied().flatten().unwrap_or(c);
            plan.col(mapped)
        }
        ExprNode::Cmp { op, lhs, rhs } => {
            let nl = remap_expr_via_option(plan, lhs, map);
            let nr = remap_expr_via_option(plan, rhs, map);
            plan.cmp(op, nl, nr)
        }
        ExprNode::And(a, b) => {
            let na = remap_expr_via_option(plan, a, map);
            let nb = remap_expr_via_option(plan, b, map);
            plan.and(na, nb)
        }
        ExprNode::Or(a, b) => {
            let na = remap_expr_via_option(plan, a, map);
            let nb = remap_expr_via_option(plan, b, map);
            plan.or(na, nb)
        }
        ExprNode::Not(a) => {
            let na = remap_expr_via_option(plan, a, map);
            plan.not(na)
        }
        ExprNode::Arith { op, lhs, rhs } => {
            let nl = remap_expr_via_option(plan, lhs, map);
            let nr = remap_expr_via_option(plan, rhs, map);
            plan.arith(op, nl, nr)
        }
        ExprNode::IsNull(a) => {
            let na = remap_expr_via_option(plan, a, map);
            plan.is_null(na)
        }
        ExprNode::StrContains { haystack, needle } => {
            let nh = remap_expr_via_option(plan, haystack, map);
            let out = plan.str_contains(nh, needle.as_str());
            needle.free();
            out
        }
        ExprNode::StrStartsWith { haystack, prefix } => {
            let nh = remap_expr_via_option(plan, haystack, map);
            let out = plan.str_starts_with(nh, prefix.as_str());
            prefix.free();
            out
        }
        ExprNode::LitStr(text) => {
            text.free();
            id
        }
        ExprNode::LitInt(_)
        | ExprNode::LitFloat(_)
        | ExprNode::LitBool(_)
        | ExprNode::LitNull => id,
    }
}

// --- Optimizer Pass 3: Cost-Based Join Build-Side Ordering ---

fn order_join_build_sides(plan: &mut LogicalPlan, id: PlanId, stats: &mut OptStats) -> usize {
    enum Step {
        Leaf(usize),
        Unary(PlanId, u8, usize),
        Join(PlanId, PlanId, JoinBuildSide),
    }
    let step = match plan.node(id) {
        None | Some(PlanOp::Empty { .. }) => Step::Leaf(0),
        Some(PlanOp::Scan { est_rows, .. }) => Step::Leaf(*est_rows),
        Some(PlanOp::Filter { input, .. }) => Step::Unary(*input, 1, 0),
        Some(PlanOp::Project { input, .. }) | Some(PlanOp::Sort { input, .. }) => {
            Step::Unary(*input, 0, 0)
        }
        Some(PlanOp::Limit { input, n }) => Step::Unary(*input, 2, *n),
        Some(PlanOp::GroupAgg { input, .. }) => Step::Unary(*input, 3, 0),
        Some(PlanOp::HashJoin { left, right, build_side, .. }) => {
            Step::Join(*left, *right, *build_side)
        }
    };
    match step {
        Step::Leaf(est) => est,
        Step::Unary(child, kind, arg) => {
            let c = order_join_build_sides(plan, child, stats);
            match kind {
                1 => (c / 2).max(usize::from(c > 0)),
                2 => c.min(arg),
                3 => (c / 4).max(usize::from(c > 0)),
                0 | 4.. => c,
            }
        }
        Step::Join(left, right, prev) => {
            let est_l = order_join_build_sides(plan, left, stats);
            let est_r = order_join_build_sides(plan, right, stats);
            let chosen = if est_l <= est_r { JoinBuildSide::Left } else { JoinBuildSide::Right };
            if chosen != prev {
                stats.join_build_swaps += 1;
            }
            if let Some(PlanOp::HashJoin { build_side, .. }) = plan.nodes.get_mut_at(id.0) {
                *build_side = chosen;
            }
            est_l.min(est_r)
        }
    }
}

// --- Optimizer Pass 4: Projection Pushdown + Physical Column Index Remapping ---

// Required columns form a set. Physical order is the source column order.
fn canonical_columns(cols: &mut Vec<usize>) {
    cols.as_mut_slice().sort_unstable();
    cols.dedup();
}

fn push_projections(
    plan: &mut LogicalPlan,
    id: PlanId,
    required_out: &[usize],
    stats: &mut OptStats,
) -> (PlanId, Vec<Option<usize>>) using alloc: Alloc<'_> {
    let op = match plan.node(id) {
        Some(n) => n.clone_in(),
        None => return (id, Vec::new()),
    };
    match op {
        PlanOp::Empty { schema } => {
            let width = schema.len();
            let mut remap = Vec::with_capacity(width);
            for i in 0..width {
                remap.push(Some(i));
            }
            schema.drop_with_alloc_elems(alloc);
            (id, remap)
        }
        PlanOp::Scan { table, total_cols, projected_cols, est_rows, schema } => {
            let mut kept = Vec::with_capacity(required_out.len());
            if let Some(existing) = projected_cols {
                for &c in required_out {
                    if let Some(src_col) = existing.as_slice().get(c).copied().filter(|&src| src < total_cols) {
                        kept.push(src_col);
                    }
                }
                canonical_columns(&mut kept);
                let mut remap = Vec::with_capacity(existing.len());
                for &orig_src in existing.iter() {
                    let new_pos = kept.as_slice().binary_search(&orig_src).ok();
                    remap.push(new_pos);
                }
                let pruned = existing.len().saturating_sub(kept.len());
                stats.projections_pruned += pruned;
                existing.free();
                let new_id = plan.push_node(
                    PlanOp::Scan {
                        table,
                        total_cols,
                        projected_cols: Some(kept),
                        est_rows,
                        schema,
                    },
                );
                return (new_id, remap);
            }
            for &c in required_out {
                if c < total_cols {
                    kept.push(c);
                }
            }
            canonical_columns(&mut kept);
            let pruned = total_cols.saturating_sub(kept.len());
            stats.projections_pruned += pruned;

            let mut remap = Vec::with_capacity(total_cols);
            remap.resize(total_cols, None);
            for (new_idx, &old_idx) in kept.iter().enumerate() {
                remap.as_mut_slice()[old_idx] = Some(new_idx);
            }

            let new_id = plan.push_node(
                PlanOp::Scan {
                    table,
                    total_cols,
                    projected_cols: Some(kept),
                    est_rows,
                    schema,
                },
            );
            (new_id, remap)
        }
        PlanOp::Filter { input, pred } => {
            let mut req = Vec::with_capacity(required_out.len());
            req.extend_from_slice(required_out);
            collect_expr_cols(plan, pred.expr, &mut req);
            canonical_columns(&mut req);
            let (new_child, remap) = push_projections(plan, input, req.as_slice(), stats);
            req.free();
            let new_expr = remap_expr_via_option(plan, pred.expr, remap.as_slice());
            let new_id = plan.push_node(
                PlanOp::Filter {
                    input: new_child,
                    pred: PurePred { expr: new_expr, purity: pred.purity },
                },
            );
            (new_id, remap)
        }
        PlanOp::Sort { input, col, desc } => {
            let mut req = Vec::with_capacity(required_out.len() + 1);
            req.extend_from_slice(required_out);
            req.push(col);
            canonical_columns(&mut req);
            let (new_child, remap) = push_projections(plan, input, req.as_slice(), stats);
            req.free();
            let new_col = remap.as_slice().get(col).copied().flatten().unwrap_or(usize::MAX);
            let new_id = plan.push_node(PlanOp::Sort { input: new_child, col: new_col, desc });
            (new_id, remap)
        }
        PlanOp::Limit { input, n } => {
            let (new_child, remap) = push_projections(plan, input, required_out, stats);
            let new_id = plan.push_node(PlanOp::Limit { input: new_child, n });
            (new_id, remap)
        }
        PlanOp::Project { input, cols } => {
            let mut child_req = Vec::with_capacity(cols.len());
            let mut my_remap = Vec::with_capacity(cols.len());
            my_remap.resize(cols.len(), None);
            for &out_idx in required_out {
                if let Some(&src_col) = cols.as_slice().get(out_idx) {
                    my_remap.as_mut_slice()[out_idx] = Some(0);
                    child_req.push(src_col);
                }
            }
            canonical_columns(&mut child_req);
            let (new_child, child_remap) =
                push_projections(plan, input, child_req.as_slice(), stats);
            child_req.free();

            let out_len = cols.len();
            let mut new_cols = Vec::with_capacity(out_len);
            for (slot, &old_src) in blaze_iter::zip_exact_mut_left(my_remap.as_mut_slice(), cols.as_slice()) {
                if slot.is_some() {
                    let mapped = child_remap.as_slice().get(old_src).copied().flatten().unwrap_or(usize::MAX);
                    *slot = Some(new_cols.len());
                    new_cols.push(mapped);
                }
            }
            cols.free();
            child_remap.free();

            let new_id = plan.push_node(PlanOp::Project { input: new_child, cols: new_cols });
            (new_id, my_remap)
        }
        PlanOp::GroupAgg { input, keys, aggs } => {
            let mut child_req = Vec::with_capacity(keys.len() + aggs.len());
            child_req.extend_from_slice(keys.as_slice());
            for a in aggs.iter() {
                child_req.push(a.col);
            }
            canonical_columns(&mut child_req);
            let (new_child, child_remap) =
                push_projections(plan, input, child_req.as_slice(), stats);
            child_req.free();

            let mut new_keys = Vec::with_capacity(keys.len());
            for &k in keys.iter() {
                let mapped = child_remap.as_slice().get(k).copied().flatten().unwrap_or(usize::MAX);
                new_keys.push(mapped);
            }
            let mut new_aggs = Vec::with_capacity(aggs.len());
            for a in aggs.iter() {
                let mapped = child_remap.as_slice().get(a.col).copied().flatten().unwrap_or(usize::MAX);
                new_aggs.push(
                    AggSpec { op: a.op, col: mapped, alias: String::from_str(a.alias.as_str()) },
                );
            }
            let out_w = keys.len() + aggs.len();
            keys.free();
            aggs.drop_with_alloc_elems(alloc);
            child_remap.free();

            let mut my_remap = Vec::with_capacity(out_w);
            for i in 0..out_w {
                my_remap.push(Some(i));
            }
            let new_id = plan.push_node(
                PlanOp::GroupAgg { input: new_child, keys: new_keys, aggs: new_aggs },
            );
            (new_id, my_remap)
        }
        PlanOp::HashJoin { left, right, left_key, right_key, build_side } => {
            let old_left_w = plan.output_width(left);
            let mut req_l = Vec::with_capacity(required_out.len() + 1);
            let mut req_r = Vec::with_capacity(required_out.len() + 1);
            req_l.push(left_key);
            req_r.push(right_key);
            for &c in required_out {
                if c < old_left_w {
                    req_l.push(c);
                } else {
                    req_r.push(c - old_left_w);
                }
            }
            canonical_columns(&mut req_l);
            canonical_columns(&mut req_r);
            let (new_l, remap_l) = push_projections(plan, left, req_l.as_slice(), stats);
            let (new_r, remap_r) = push_projections(plan, right, req_r.as_slice(), stats);
            req_l.free();
            req_r.free();

            let new_left_key = remap_l.as_slice().get(left_key).copied().flatten().unwrap_or(usize::MAX);
            let new_right_key = remap_r.as_slice().get(right_key).copied().flatten().unwrap_or(usize::MAX);
            let new_left_w = plan.output_width(new_l);

            let mut my_remap = Vec::with_capacity(remap_l.len() + remap_r.len());
            for &m in remap_l.iter() {
                my_remap.push(m);
            }
            for &m in remap_r.iter() {
                my_remap.push(m.map(|r| new_left_w + r));
            }
            remap_l.free();
            remap_r.free();

            let new_id = plan.push_node(
                PlanOp::HashJoin {
                    left: new_l,
                    right: new_r,
                    left_key: new_left_key,
                    right_key: new_right_key,
                    build_side,
                },
            );
            (new_id, my_remap)
        }
    }
}

// ---------------------------------------------------------------------------
// Physical Vectorized Columnar Executor
// ---------------------------------------------------------------------------

/// Causal execution counters returned alongside the materialized [`DataFrame`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ExecStats {
    pub columns_scanned: usize,
    pub rows_scanned: usize,
    pub rows_entering_join: usize,
    pub filter_passes_executed: usize,
    pub fused_passes: usize,
    pub predicates_pushed: usize,
    pub projections_pruned: usize,
    pub join_build_swaps: usize,
}

/// Output of [`execute`] or [`execute_unoptimized`].
#[blaze::linear]
pub struct ExecResult {
    pub frame: DataFrame,
    pub stats: ExecStats,
}

impl ExecResult {
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.frame.free();
    }
}

impl<'a> DropWith<Alloc<'a>> for ExecResult {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        with alloc = cx { self.free() }
    }
}

/// Execute an [`OptimizedPlan`] over named source [`DataFrame`]s.
pub fn execute(
    optimized: &OptimizedPlan,
    tables: &[(&str, &DataFrame)],
) -> Result<ExecResult, FrameError> using alloc: Alloc<'_> {
    let mut stats = ExecStats {
        fused_passes: optimized.opt_stats.fused_passes,
        predicates_pushed: optimized.opt_stats.predicates_pushed,
        projections_pruned: optimized.opt_stats.projections_pruned,
        join_build_swaps: optimized.opt_stats.join_build_swaps,
        ..ExecStats::default()
    };
    let Some(root) = optimized.plan.root() else {
        return Ok(ExecResult { frame: DataFrame::new(), stats });
    };
    let frame = exec_node(&optimized.plan, root, tables, &mut stats)?;
    Ok(ExecResult { frame, stats })
}

/// Execute an unoptimized [`LogicalPlan`] directly (useful for Rule 23 causal before/after proofs).
pub fn execute_unoptimized(
    logical: &LogicalPlan,
    tables: &[(&str, &DataFrame)],
) -> Result<ExecResult, FrameError> using alloc: Alloc<'_> {
    let mut stats = ExecStats::default();
    let Some(root) = logical.root() else {
        return Ok(ExecResult { frame: DataFrame::new(), stats });
    };
    let frame = exec_node(logical, root, tables, &mut stats)?;
    Ok(ExecResult { frame, stats })
}

fn exec_node(
    plan: &LogicalPlan,
    id: PlanId,
    tables: &[(&str, &DataFrame)],
    stats: &mut ExecStats,
) -> Result<DataFrame, FrameError> using alloc: Alloc<'_> {
    let Some(node) = plan.node(id) else {
        return Err(FrameError::new_in("invalid PlanId in query execution"));
    };
    match node {
        PlanOp::Empty { schema } => Ok(DataFrame::empty_with_schema(schema.as_slice())),
        PlanOp::Scan { table, projected_cols, .. } => {
            let Some((_, df)) = tables.iter().find(|&&(name, _)| name == table.as_str()) else {
                let mut msg = String::from_str("unknown table `");
                msg.push_str(table.as_str());
                msg.push('`');
                return Err(FrameError { message: msg });
            };
            let mut columns = Vec::new();
            stats.rows_scanned = stats.rows_scanned.saturating_add(df.row_count());
            match projected_cols {
                None => {
                    stats.columns_scanned = stats.columns_scanned.saturating_add(df.col_count());
                    for c in df.columns() {
                        columns.push(c.clone_in());
                    }
                }
                Some(cols) => {
                    stats.columns_scanned = stats.columns_scanned.saturating_add(cols.len());
                    for &c_idx in cols.iter() {
                        let Some(col) = df.column(c_idx) else {
                            columns.drop_with_alloc_elems(alloc);
                            return Err(FrameError::new_in("scan projected column out of bounds"));
                        };
                        columns.push(col.clone_in());
                    }
                }
            }
            Ok(DataFrame { columns, row_count: df.row_count() })
        }
        PlanOp::Filter { input, pred } => {
            let child = exec_node(plan, *input, tables, stats)?;
            stats.filter_passes_executed += 1;
            let mut keep = Vec::new();
            for row in 0..child.row_count() {
                match eval_expr_row(plan, pred.expr, &child, row) {
                    Some(ScalarRef::Bool(true)) => keep.push(row),
                    Some(ScalarRef::Bool(false)) | Some(ScalarRef::Null) => {}
                    None | Some(ScalarRef::Int64(_) | ScalarRef::Float64(_) | ScalarRef::Str(_)) => {
                        keep.free();
                        child.free();
                        return Err(FrameError::new_in("filter predicate did not evaluate to Bool"));
                    }
                }
            }
            let out = child.gather_rows_in(keep.as_slice());
            keep.free();
            child.free();
            Ok(out)
        }
        PlanOp::Project { input, cols } => {
            let child = exec_node(plan, *input, tables, stats)?;
            let mut out_cols = Vec::with_capacity(cols.len());
            for &c_idx in cols.iter() {
                let Some(col) = child.column(c_idx) else {
                    out_cols.drop_with_alloc_elems(alloc);
                    child.free();
                    return Err(FrameError::new_in("project column index out of bounds"));
                };
                out_cols.push(col.clone_in());
            }
            let rc = child.row_count();
            child.free();
            Ok(DataFrame { columns: out_cols, row_count: rc })
        }
        PlanOp::Limit { input, n } => {
            let child = exec_node(plan, *input, tables, stats)?;
            let take = (*n).min(child.row_count());
            let mut out_cols = Vec::with_capacity(child.col_count());
            for c in child.columns() {
                out_cols.push(
                    Column {
                        name: String::from_str(c.name.as_str()),
                        data: c.data.slice_prefix_in(take),
                    },
                );
            }
            child.free();
            Ok(DataFrame { columns: out_cols, row_count: take })
        }
        PlanOp::Sort { input, col, desc } => {
            let child = exec_node(plan, *input, tables, stats)?;
            let Some(sort_col) = child.column(*col) else {
                child.free();
                return Err(FrameError::new_in("sort column index out of bounds"));
            };
            let Ok(mut perm) = Vec::try_with_capacity(child.row_count()) else {
                child.free();
                return Err(FrameError::new_in("cannot allocate sort permutation"));
            };
            for i in 0..child.row_count() {
                perm.push(i);
            }
            perm.as_mut_slice().sort_unstable_by(|&a, &b| {
                let va = sort_col.data.get(a).unwrap_or(ScalarRef::Null);
                let vb = sort_col.data.get(b).unwrap_or(ScalarRef::Null);
                let ord = va.cmp_total(vb);
                let primary = if *desc { ord.reverse() } else { ord };
                match primary {
                    Ordering::Equal => a.cmp(&b),
                    Ordering::Less | Ordering::Greater => primary,
                }
            });
            let out = child.gather_rows_in(perm.as_slice());
            perm.free();
            child.free();
            Ok(out)
        }
        PlanOp::HashJoin { left, right, left_key, right_key, build_side } => {
            let lhs = exec_node(plan, *left, tables, stats)?;
            let rhs = match exec_node(plan, *right, tables, stats) {
                Ok(r) => r,
                Err(e) => {
                    lhs.free();
                    return Err(e);
                }
            };
            stats.rows_entering_join = stats.rows_entering_join
                .saturating_add(lhs.row_count())
                .saturating_add(rhs.row_count());
            let res = exec_hash_join(&lhs, &rhs, *left_key, *right_key, *build_side);
            lhs.free();
            rhs.free();
            res
        }
        PlanOp::GroupAgg { input, keys, aggs } => {
            let child = exec_node(plan, *input, tables, stats)?;
            let res = exec_group_agg(&child, keys.as_slice(), aggs.as_slice());
            child.free();
            res
        }
    }
}

// A null column can describe usize::MAX rows without allocating row storage.
fn hash_heads(rows: usize) -> Result<Vec<usize>, FrameError> using alloc: Alloc<'_> {
    let cap = rows.checked_mul(2)
        .and_then(usize::checked_next_power_of_two)
        .ok_or_else(|| FrameError::new_in("hash table capacity overflow"))?
        .max(8);
    let mut heads = Vec::try_with_capacity(cap)
        .map_err(|_| FrameError::new_in("cannot allocate hash table buckets"))?;
    heads.resize(cap, 0usize);
    Ok(heads)
}

/// Vectorized open-addressed hash join building on `build_side` and probing with the opposite side.
fn exec_hash_join(
    lhs: &DataFrame,
    rhs: &DataFrame,
    left_key: usize,
    right_key: usize,
    build_side: JoinBuildSide,
) -> Result<DataFrame, FrameError> using alloc: Alloc<'_> {
    let Some(l_col) = lhs.column(left_key) else {
        return Err(FrameError::new_in("hash join left_key out of bounds"));
    };
    let Some(r_col) = rhs.column(right_key) else {
        return Err(FrameError::new_in("hash join right_key out of bounds"));
    };

    let (build_col, build_rows, probe_col, probe_rows, build_is_left) = match build_side {
        JoinBuildSide::Left => (&l_col.data, lhs.row_count(), &r_col.data, rhs.row_count(), true),
        JoinBuildSide::Right => (&r_col.data, rhs.row_count(), &l_col.data, lhs.row_count(), false),
    };

    let mut pairs: Vec<(usize, usize)> = Vec::new();
    if build_rows > 0 && probe_rows > 0 {
        // Bucket head index (+1, 0 = empty) and per-row intrusive next pointer (+1, 0 = end).
        let mut heads = match hash_heads(build_rows) {
            Ok(heads) => heads,
            Err(error) => {
                pairs.free();
                return Err(error);
            }
        };
        let mask = heads.len() - 1;
        let Ok(mut next) = Vec::try_with_capacity(build_rows) else {
            heads.free();
            pairs.free();
            return Err(FrameError::new_in("cannot allocate join row links"));
        };
        next.resize(build_rows, 0usize);

        // Build hash table in reverse so bucket chains preserve original row order.
        for row in (0..build_rows).rev() {
            let k = build_col.get(row).unwrap_or(ScalarRef::Null);
            if matches!(k, ScalarRef::Null) {
                continue;
            }
            let bucket = k.hash_u64().truncate_to::<usize>() & mask;
            next.as_mut_slice()[row] = heads[bucket];
            heads.as_mut_slice()[bucket] = row + 1;
        }

        // Probe hash table.
        for p_row in 0..probe_rows {
            let pk = probe_col.get(p_row).unwrap_or(ScalarRef::Null);
            if matches!(pk, ScalarRef::Null) {
                continue;
            }
            let bucket = pk.hash_u64().truncate_to::<usize>() & mask;
            let mut cur = heads[bucket];
            while cur != 0 {
                let b_row = cur - 1;
                let bk = build_col.get(b_row).unwrap_or(ScalarRef::Null);
                if pk.eq_total(bk) {
                    if build_is_left {
                        pairs.push((b_row, p_row));
                    } else {
                        pairs.push((p_row, b_row));
                    }
                }
                cur = next[b_row];
            }
        }

        heads.free();
        next.free();
    }

    // Canonicalize emission order `(left_row, right_row)` so cost-based build-side swapping
    // is 100% order-preserving with zero global allocations!
    pairs.as_mut_slice().sort_unstable();
    let out_rows = pairs.len();
    let mut left_matches = Vec::with_capacity(out_rows);
    let mut right_matches = Vec::with_capacity(out_rows);
    for &(l, r) in pairs.iter() {
        left_matches.push(l);
        right_matches.push(r);
    }
    pairs.free();

    let mut columns = Vec::with_capacity(lhs.col_count() + rhs.col_count());
    for c in lhs.columns() {
        columns.push(
            Column {
                name: String::from_str(c.name.as_str()),
                data: c.data.gather_in(left_matches.as_slice()),
            },
        );
    }
    for c in rhs.columns() {
        columns.push(
            Column {
                name: String::from_str(c.name.as_str()),
                data: c.data.gather_in(right_matches.as_slice()),
            },
        );
    }
    left_matches.free();
    right_matches.free();

    Ok(DataFrame { columns, row_count: out_rows })
}

/// Columnar hash-grouped aggregation (`Count`, `Sum`, `Min`, `Max`, `Mean`).
fn exec_group_agg(
    input: &DataFrame,
    keys: &[usize],
    aggs: &[AggSpec],
) -> Result<DataFrame, FrameError> using alloc: Alloc<'_> {
    for &k in keys {
        if k >= input.col_count() {
            return Err(FrameError::new_in("group_agg key column out of bounds"));
        }
    }
    for a in aggs {
        if a.col >= input.col_count() {
            return Err(FrameError::new_in("group_agg aggregate column out of bounds"));
        }
    }

    let mut heads = hash_heads(input.row_count())?;
    let mask = heads.len() - 1;
    // Row -> group_id mapping.
    let Ok(mut row_group) = Vec::try_with_capacity(input.row_count()) else {
        heads.free();
        return Err(FrameError::new_in("cannot allocate group row indices"));
    };
    // Representative row index for each distinct group (preserving first-seen order).
    let mut group_rep = Vec::new();
    let mut next_group = Vec::new();

    for row in 0..input.row_count() {
        let mut h = Fnv1a64::new();
        for &k in keys {
            let v = input.get(k, row).unwrap_or(ScalarRef::Null);
            h = h.u64_le(v.hash_u64());
        }
        let bucket = h.get().truncate_to::<usize>() & mask;
        let mut cur = heads[bucket];
        let mut found: Option<usize> = None;
        while cur != 0 {
            let g_idx = cur - 1;
            let rep = group_rep[g_idx];
            let mut same = true;
            for &k in keys {
                let a = input.get(k, rep).unwrap_or(ScalarRef::Null);
                let b = input.get(k, row).unwrap_or(ScalarRef::Null);
                if !a.eq_total(b) {
                    same = false;
                    break;
                }
            }
            if same {
                found = Some(g_idx);
                break;
            }
            cur = next_group[g_idx];
        }
        let g_id = match found {
            Some(g) => g,
            None => {
                let g = group_rep.len();
                group_rep.push(row);
                next_group.push(heads[bucket]);
                heads.as_mut_slice()[bucket] = g + 1;
                g
            }
        };
        row_group.push(g_id);
    }
    heads.free();
    next_group.free();

    let num_groups = group_rep.len();
    let mut out_cols = Vec::with_capacity(keys.len() + aggs.len());

    // Emit key columns by gathering representative rows.
    for &k in keys {
        let Some(col) = input.column(k) else {
            out_cols.drop_with_alloc_elems(alloc);
            group_rep.free();
            row_group.free();
            return Err(FrameError::new_in("group_agg key column out of bounds"));
        };
        out_cols.push(
            Column {
                name: String::from_str(col.name.as_str()),
                data: col.data.gather_in(group_rep.as_slice()),
            },
        );
    }

    // Compute each aggregate in a single columnar pass.
    for spec in aggs {
        let Some(src) = input.column(spec.col) else {
            out_cols.drop_with_alloc_elems(alloc);
            group_rep.free();
            row_group.free();
            return Err(FrameError::new_in("group_agg aggregate column out of bounds"));
        };
        let data = match spec.op {
            AggOp::Count => {
                let mut counts = Vec::with_capacity(num_groups);
                counts.resize(num_groups, 0i64);
                for (row, &g) in row_group.iter().enumerate() {
                    if !matches!(src.data.get(row).unwrap_or(ScalarRef::Null), ScalarRef::Null) {
                        counts.as_mut_slice()[g] += 1;
                    }
                }
                ColumnData::Int64(counts)
            }
            AggOp::Sum => {
                let mut sums = Vec::with_capacity(num_groups);
                sums.resize(num_groups, 0.0_f64);
                for (row, &g) in row_group.iter().enumerate() {
                    if let Some(v) = src.data.get(row).and_then(ScalarRef::as_f64) {
                        sums.as_mut_slice()[g] += v;
                    }
                }
                ColumnData::Float64(sums)
            }
            AggOp::Mean => {
                let mut sums = Vec::with_capacity(num_groups);
                sums.resize(num_groups, 0.0_f64);
                let mut counts = Vec::with_capacity(num_groups);
                counts.resize(num_groups, 0u64);
                for (row, &g) in row_group.iter().enumerate() {
                    if let Some(v) = src.data.get(row).and_then(ScalarRef::as_f64) {
                        sums.as_mut_slice()[g] += v;
                        counts.as_mut_slice()[g] += 1;
                    }
                }
                for g in 0..num_groups {
                    if counts[g] > 0 {
                        sums.as_mut_slice()[g] /= counts[g] as f64;
                    }
                }
                counts.free();
                ColumnData::Float64(sums)
            }
            AggOp::Min | AggOp::Max => {
                let is_min = spec.op == AggOp::Min;
                let mut best = Vec::with_capacity(num_groups);
                best.resize(num_groups, f64::NAN);
                let mut has = Vec::with_capacity(num_groups);
                has.resize(num_groups, false);
                for (row, &g) in row_group.iter().enumerate() {
                    if let Some(v) = src.data.get(row).and_then(ScalarRef::as_f64) {
                        if !has[g]
                            || (is_min && v.total_cmp(&best[g]) == Ordering::Less)
                            || (!is_min && v.total_cmp(&best[g]) == Ordering::Greater)
                        {
                            best.as_mut_slice()[g] = v;
                            has.as_mut_slice()[g] = true;
                        }
                    }
                }
                has.free();
                ColumnData::Float64(best)
            }
        };
        out_cols.push(Column { name: String::from_str(spec.alias.as_str()), data });
    }

    group_rep.free();
    row_group.free();

    Ok(DataFrame { columns: out_cols, row_count: num_groups })
}

fn eval_expr_row<'a>(
    plan: &'a LogicalPlan,
    id: ExprId,
    df: &'a DataFrame,
    row: usize,
) -> Option<ScalarRef<'a>> {
    match plan.expr(id)? {
        ExprNode::Col(c) => df.get(*c, row),
        ExprNode::LitInt(v) => Some(ScalarRef::Int64(*v)),
        ExprNode::LitFloat(v) => Some(ScalarRef::Float64(*v)),
        ExprNode::LitBool(b) => Some(ScalarRef::Bool(*b)),
        ExprNode::LitStr(s) => Some(ScalarRef::Str(s.as_str())),
        ExprNode::LitNull => Some(ScalarRef::Null),
        ExprNode::Cmp { op, lhs, rhs } => {
            let lv = eval_expr_row(plan, *lhs, df, row)?;
            let rv = eval_expr_row(plan, *rhs, df, row)?;
            Some(ScalarRef::Bool(eval_cmp_op(*op, lv, rv)))
        }
        ExprNode::And(a, b) => match eval_expr_row(plan, *a, df, row)? {
            ScalarRef::Bool(false) => Some(ScalarRef::Bool(false)),
            ScalarRef::Bool(true) => eval_expr_row(plan, *b, df, row),
            ScalarRef::Null => match eval_expr_row(plan, *b, df, row)? {
                ScalarRef::Bool(false) => Some(ScalarRef::Bool(false)),
                ScalarRef::Bool(true) | ScalarRef::Null => Some(ScalarRef::Null),
                ScalarRef::Int64(_) | ScalarRef::Float64(_) | ScalarRef::Str(_) => None,
            },
            ScalarRef::Int64(_) | ScalarRef::Float64(_) | ScalarRef::Str(_) => None,
        },
        ExprNode::Or(a, b) => match eval_expr_row(plan, *a, df, row)? {
            ScalarRef::Bool(true) => Some(ScalarRef::Bool(true)),
            ScalarRef::Bool(false) => eval_expr_row(plan, *b, df, row),
            ScalarRef::Null => match eval_expr_row(plan, *b, df, row)? {
                ScalarRef::Bool(true) => Some(ScalarRef::Bool(true)),
                ScalarRef::Bool(false) | ScalarRef::Null => Some(ScalarRef::Null),
                ScalarRef::Int64(_) | ScalarRef::Float64(_) | ScalarRef::Str(_) => None,
            },
            ScalarRef::Int64(_) | ScalarRef::Float64(_) | ScalarRef::Str(_) => None,
        },
        ExprNode::Not(a) => match eval_expr_row(plan, *a, df, row)? {
            ScalarRef::Bool(b) => Some(ScalarRef::Bool(!b)),
            ScalarRef::Null => Some(ScalarRef::Null),
            ScalarRef::Int64(_) | ScalarRef::Float64(_) | ScalarRef::Str(_) => None,
        },
        ExprNode::Arith { op, lhs, rhs } => {
            let lv = eval_expr_row(plan, *lhs, df, row)?;
            let rv = eval_expr_row(plan, *rhs, df, row)?;
            if let (ScalarRef::Int64(a), ScalarRef::Int64(b)) = (lv, rv) {
                let v = match op {
                    ArithOp::Add => a.saturating_add(b),
                    ArithOp::Sub => a.saturating_sub(b),
                    ArithOp::Mul => a.saturating_mul(b),
                    ArithOp::Div => a.checked_div(b).unwrap_or(0),
                };
                Some(ScalarRef::Int64(v))
            } else {
                let a = lv.as_f64()?;
                let b = rv.as_f64()?;
                let v = match op {
                    ArithOp::Add => a + b,
                    ArithOp::Sub => a - b,
                    ArithOp::Mul => a * b,
                    ArithOp::Div => if b == 0.0 { f64::NAN } else { a / b },
                };
                Some(ScalarRef::Float64(v))
            }
        }
        ExprNode::IsNull(a) => {
            let v = eval_expr_row(plan, *a, df, row)?;
            Some(ScalarRef::Bool(matches!(v, ScalarRef::Null)))
        }
        ExprNode::StrContains { haystack, needle } => match eval_expr_row(plan, *haystack, df, row)? {
            ScalarRef::Str(s) => Some(ScalarRef::Bool(s.contains(needle.as_str()))),
            ScalarRef::Null | ScalarRef::Int64(_) | ScalarRef::Float64(_) | ScalarRef::Bool(_) => Some(ScalarRef::Bool(false)),
        },
        ExprNode::StrStartsWith { haystack, prefix } => {
            match eval_expr_row(plan, *haystack, df, row)? {
                ScalarRef::Str(s) => Some(ScalarRef::Bool(s.starts_with(prefix.as_str()))),
                ScalarRef::Null | ScalarRef::Int64(_) | ScalarRef::Float64(_) | ScalarRef::Bool(_) => Some(ScalarRef::Bool(false)),
            }
        }
    }
}

fn eval_cmp_op(op: CmpOp, lhs: ScalarRef<'_>, rhs: ScalarRef<'_>) -> bool {
    let ord = match (lhs, rhs) {
        (ScalarRef::Int64(a), ScalarRef::Float64(b)) => cmp_i64_f64(a, b),
        (ScalarRef::Float64(a), ScalarRef::Int64(b)) => cmp_i64_f64(b, a).reverse(),
        (left, right) => left.cmp_total(right),
    };
    match op {
        CmpOp::Eq => ord == Ordering::Equal,
        CmpOp::Ne => ord != Ordering::Equal,
        CmpOp::Lt => ord == Ordering::Less,
        CmpOp::Le => ord != Ordering::Greater,
        CmpOp::Gt => ord == Ordering::Greater,
        CmpOp::Ge => ord != Ordering::Less,
    }
}

/// Exact comparison between `i64` and `f64` without precision-lossy rounding for `|a| > 2^53`.
fn cmp_i64_f64(a: i64, b: f64) -> Ordering {
    if b.is_nan() {
        return Ordering::Less;
    }
    const LIMIT: f64 = 9_223_372_036_854_775_808.0;
    if b < -LIMIT {
        return Ordering::Greater;
    }
    if b >= LIMIT {
        return Ordering::Less;
    }
    let b_trunc = b as i64;
    match a.cmp(&b_trunc) {
        Ordering::Equal => (0.0_f64).total_cmp(&(b - (b_trunc as f64))),
        Ordering::Less => Ordering::Less,
        Ordering::Greater => Ordering::Greater,
    }
}

// ---------------------------------------------------------------------------
// Internal Formatting & Clone Helpers
// ---------------------------------------------------------------------------

fn clone_schema(src: &[String]) -> Vec<String> using alloc: Alloc<'_> {
    let mut out = Vec::with_capacity(src.len());
    for s in src.iter() {
        out.push(String::from_str(s.as_str()));
    }
    out
}

fn push_usize(out: &mut String, mut n: usize) using alloc: Alloc<'_> {
    let mut buf = [0u8; 24];
    let mut i = buf.len();
    loop {
        i -= 1;
        buf[i] = b'0' + (n % 10).to_le_bytes()[0];
        n /= 10;
        if n == 0 {
            break;
        }
    }
    if let Ok(s) = core::str::from_utf8(&buf[i..]) {
        out.push_str(s);
    }
}

fn push_i64(out: &mut String, val: i64) using alloc: Alloc<'_> {
    if val < 0 {
        out.push('-');
    }
    let mut n = val.unsigned_abs();
    let mut buf = [0u8; 24];
    let mut i = buf.len();
    loop {
        i -= 1;
        buf[i] = b'0' + (n % 10).to_le_bytes()[0];
        n /= 10;
        if n == 0 {
            break;
        }
    }
    if let Ok(s) = core::str::from_utf8(&buf[i..]) {
        out.push_str(s);
    }
}

struct StackFmtBuf {
    buf: [u8; 64],
    len: usize,
}

impl StackFmtBuf {
    const fn new() -> Self {
        Self { buf: [0u8; 64], len: 0 }
    }

    fn as_str(&self) -> &str {
        core::str::from_utf8(&self.buf[..self.len]).unwrap_or("")
    }
}

impl fmt::Write for StackFmtBuf {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        let bytes = s.as_bytes();
        let avail = self.buf.len().saturating_sub(self.len);
        let take = bytes.len().min(avail);
        self.buf[self.len..self.len + take].copy_from_slice(&bytes[..take]);
        self.len += take;
        Ok(())
    }
}

fn push_f64(out: &mut String, val: f64) using alloc: Alloc<'_> {
    let mut sb = StackFmtBuf::new();
    let _ = write!(&mut sb, "{val}");
    out.push_str(sb.as_str());
}

fn push_tab_ident(out: &mut String, s: &str) using alloc: Alloc<'_> {
    let bare = !s.is_empty()
        && s.bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-');
    if bare {
        out.push_str(s);
    } else {
        push_tab_str(out, s);
    }
}

fn push_tab_str(out: &mut String, s: &str) using alloc: Alloc<'_> {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            other => out.push(other),
        }
    }
    out.push('"');
}

// ---------------------------------------------------------------------------
// Unit Tests (Rule 23 Causal Proofs + Zero-Leak Counting Allocator)
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use blaze_own::Erased;
    use blaze_own::testing::{Counting, TestHeap};

    use super::*;

    fn build_wide_left_frame(rows: usize) -> DataFrame using alloc: Alloc<'_> {
        let mut df = DataFrame::new();
        let mut ids = Vec::with_capacity(rows);
        let mut scores = Vec::with_capacity(rows);
        let mut c2 = Vec::with_capacity(rows);
        let mut c3 = Vec::with_capacity(rows);
        let mut c4 = Vec::with_capacity(rows);
        let mut c5 = Vec::with_capacity(rows);
        let mut c6 = Vec::with_capacity(rows);
        let mut flags = Vec::with_capacity(rows);
        for i in 0..rows {
            let v = i64::try_from(i).expect("fixture row");
            ids.push(v % 16);
            scores.push(v);
            c2.push(f64::from(i32::try_from(v * 3).expect("fixture value")));
            c3.push(v + 100);
            c4.push(v + 200);
            c5.push(v + 300);
            c6.push(v + 400);
            flags.push(i % 2 == 0);
        }
        df.add_i64_col("id", ids.as_slice()).expect("id");
        df.add_i64_col("score", scores.as_slice()).expect("score");
        df.add_f64_col("metric_a", c2.as_slice()).expect("metric_a");
        df.add_i64_col("unused_3", c3.as_slice()).expect("unused_3");
        df.add_i64_col("unused_4", c4.as_slice()).expect("unused_4");
        df.add_i64_col("unused_5", c5.as_slice()).expect("unused_5");
        df.add_i64_col("unused_6", c6.as_slice()).expect("unused_6");
        df.add_bool_col("unused_flag", flags.as_slice()).expect("unused_flag");
        ids.free();
        scores.free();
        c2.free();
        c3.free();
        c4.free();
        c5.free();
        c6.free();
        flags.free();
        df
    }

    fn build_right_dim_frame() -> DataFrame using alloc: Alloc<'_> {
        let mut df = DataFrame::new();
        df.add_i64_col("rid", &[0, 1, 2, 3, 4, 5, 6, 7]).expect("rid");
        df.add_str_col(
            "label",
            &["p0", "p1", "p2", "p3", "p4", "p5", "p6", "p7"],
        )
        .expect("label");
        df.add_i64_col("unused_r2", &[10, 20, 30, 40, 50, 60, 70, 80])
            .expect("unused_r2");
        df.add_bool_col(
            "unused_r3",
            &[true, false, true, false, true, false, true, false],
        )
        .expect("unused_r3");
        df
    }

    /// Rule 23 causal proof: `Scan(8 cols) -> Join(4 cols) -> Filter(pure) -> Project(2 cols)`
    /// causally scans far fewer columns (`< 8` total out of `12`!) AND pushes the pure filter
    /// below the join so `rows_entering_join` drops sharply, while selecting the smaller build side.
    #[test]
    fn causal_projection_and_predicate_pushdown_across_join() {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        with alloc = erased.handle() {
            let left_df = build_wide_left_frame(64);
            let right_df = build_right_dim_frame();
            let tables = [("left", &left_df), ("right", &right_df)];

            let mut plan = LogicalPlan::new();
            let s_l = plan.scan("left", &left_df);
            let s_r = plan.scan("right", &right_df);
            let joined = plan.hash_join(s_l, s_r, 0, 0);
            // Pure filter on left.score >= 48 (only 16 of 64 left rows pass; rows 48..56 have
            // id = 0..7 matching right_df so the join produces 8 non-empty verified output rows!).
            let c_score = plan.col(1);
            let lit_48 = plan.lit_int(48);
            let cmp = plan.cmp(CmpOp::Ge, c_score, lit_48);
            let filtered = plan.filter(joined, PurePred::pure(cmp));
            // Project only [left.id (0), right.label (8 + 1 = 9)].
            let _proj = plan.project(filtered, &[0, 9]);

            let unopt = execute_unoptimized(&plan, &tables).expect("unopt");
            let opt_plan = optimize_plan(&plan);
            let opt = execute(&opt_plan, &tables).expect("opt");

            // Causal assertions (Rule 23):
            assert_eq!(unopt.stats.columns_scanned, 12);
            assert!(
                opt.stats.columns_scanned < 8,
                "projection pushdown must scan < 8 cols (got {})",
                opt.stats.columns_scanned
            );
            assert_eq!(opt.stats.columns_scanned, 4, "2 cols from left (id, score) + 2 from right (rid, label)");
            assert_eq!(unopt.stats.rows_entering_join, 64 + 8);
            assert!(
                opt.stats.rows_entering_join < unopt.stats.rows_entering_join,
                "predicate pushdown must shrink join input: opt={} vs unopt={}",
                opt.stats.rows_entering_join,
                unopt.stats.rows_entering_join
            );
            assert_eq!(opt.stats.rows_entering_join, 16 + 8);
            assert!(opt_plan.opt_stats.projections_pruned >= 8);
            assert!(opt_plan.opt_stats.predicates_pushed >= 1);
            assert_eq!(opt_plan.opt_stats.join_build_swaps, 1, "smaller right side (8 rows) selected for build");

            // Non-empty exact result & order equivalence (8 matched rows: id 0..=7 -> "p0"..="p7").
            assert_eq!(opt.frame.row_count(), 8);
            assert_eq!(opt.frame.row_count(), unopt.frame.row_count());
            assert_eq!(opt.frame.col_count(), 2);
            assert_eq!(opt.frame.get(0, 0), Some(ScalarRef::Int64(0)));
            assert_eq!(opt.frame.get(1, 0), Some(ScalarRef::Str("p0")));
            assert_eq!(opt.frame.get(0, 7), Some(ScalarRef::Int64(7)));
            assert_eq!(opt.frame.get(1, 7), Some(ScalarRef::Str("p7")));
            for r in 0..opt.frame.row_count() {
                assert_eq!(opt.frame.get(0, r), unopt.frame.get(0, r));
                assert_eq!(opt.frame.get(1, r), unopt.frame.get(1, r));
            }

            let explained = opt_plan.explain();
            assert!(explained.as_str().contains("== Logical Plan =="));
            assert!(explained.as_str().contains("== Optimized Plan =="));
            assert!(explained.as_str().contains("build=right"));
            assert!(explained.as_str().contains("cols=2/8"));
            explained.free();

            opt.free();
            opt_plan.free();
            unopt.free();
            plan.free();
            right_df.free();
            left_df.free();
        }
        counting.assert_empty();
    }

    /// Soundness barrier test: `Purity::Opaque` filter MUST NOT be pushed past `HashJoin` or `Limit`.
    #[test]
    fn opaque_predicate_barrier_is_never_pushed_past_join_or_limit() {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        with alloc = erased.handle() {
            let left_df = build_wide_left_frame(32);
            let right_df = build_right_dim_frame();
            let tables = [("left", &left_df), ("right", &right_df)];

            // 1. Opaque filter above Join stays above Join (all 32 + 8 rows enter join).
            let mut plan = LogicalPlan::new();
            let s_l = plan.scan("left", &left_df);
            let s_r = plan.scan("right", &right_df);
            let joined = plan.hash_join(s_l, s_r, 0, 0);
            let c_score = plan.col(1);
            let lit_20 = plan.lit_int(20);
            let cmp = plan.cmp(CmpOp::Ge, c_score, lit_20);
            let _opaque = plan.filter(joined, PurePred::opaque(cmp));

            let opt_plan = optimize_plan(&plan);
            let opt = execute(&opt_plan, &tables).expect("opaque join exec");
            assert_eq!(opt_plan.opt_stats.predicates_pushed, 0);
            assert_eq!(opt.stats.rows_entering_join, 32 + 8);
            opt.free();
            opt_plan.free();
            plan.free();

            // 2. Filter above Limit(5) MUST NOT be pushed below Limit(5).
            let mut lim_plan = LogicalPlan::new();
            let s = lim_plan.scan("left", &left_df);
            let lim = lim_plan.limit(s, 5);
            let c1 = lim_plan.col(1);
            let l10 = lim_plan.lit_int(10);
            let gt10 = lim_plan.cmp(CmpOp::Ge, c1, l10);
            let _flt = lim_plan.filter(lim, PurePred::pure(gt10));

            let opt_lim = optimize_plan(&lim_plan);
            let lim_res = execute(&opt_lim, &tables).expect("limit barrier exec");
            // First 5 rows have score 0..=4, none >= 10 -> MUST return 0 rows!
            assert_eq!(lim_res.frame.row_count(), 0);
            assert_eq!(opt_lim.opt_stats.predicates_pushed, 0);
            lim_res.free();
            opt_lim.free();
            lim_plan.free();

            right_df.free();
            left_df.free();
        }
        counting.assert_empty();
    }

    /// Filter fusion & constant folding: stacked pure filters fuse into 1 pass, and constant-false
    /// collapses into an Empty scan with 0 rows and 0 columns scanned.
    #[test]
    fn filter_fusion_and_constant_false_elimination() {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        with alloc = erased.handle() {
            let df = build_wide_left_frame(20);
            let tables = [("t", &df)];

            // Stacked pure filters fuse.
            let mut plan = LogicalPlan::new();
            let s = plan.scan("t", &df);
            let c1 = plan.col(1);
            let l5 = plan.lit_int(5);
            let p1 = plan.cmp(CmpOp::Ge, c1, l5);
            let f1 = plan.filter(s, PurePred::pure(p1));
            let c1b = plan.col(1);
            let l10 = plan.lit_int(10);
            let p2 = plan.cmp(CmpOp::Lt, c1b, l10);
            let _f2 = plan.filter(f1, PurePred::pure(p2));

            let unopt = execute_unoptimized(&plan, &tables).expect("unopt fused");
            let opt_plan = optimize_plan(&plan);
            let res = execute(&opt_plan, &tables).expect("fused exec");
            assert_eq!(unopt.stats.filter_passes_executed, 2);
            assert_eq!(res.stats.filter_passes_executed, 1, "fusion must execute 1 physical filter pass");
            assert_eq!(res.stats.fused_passes, 1);
            assert_eq!(res.frame.row_count(), 5);
            unopt.free();
            res.free();
            opt_plan.free();
            plan.free();

            // Constant-false filter folds to Empty (0 cols scanned, 0 rows scanned!).
            let mut false_plan = LogicalPlan::new();
            let s2 = false_plan.scan("t", &df);
            let one = false_plan.lit_int(1);
            let two = false_plan.lit_int(2);
            let eq = false_plan.cmp(CmpOp::Eq, one, two);
            let _ff = false_plan.filter(s2, PurePred::pure(eq));

            let opt_false = optimize_plan(&false_plan);
            let res_false = execute(&opt_false, &tables).expect("empty exec");
            assert_eq!(res_false.frame.row_count(), 0);
            assert_eq!(res_false.stats.columns_scanned, 0);
            assert_eq!(res_false.stats.rows_scanned, 0);
            assert!(opt_false.opt_stats.constant_folded >= 1);
            res_false.free();
            opt_false.free();
            false_plan.free();

            df.free();
        }
        counting.assert_empty();
    }

    /// GroupAgg (`Count`, `Sum`, `Min`, `Max`, `Mean`), `Sort`, `Limit`, and `blaze-tab` rendering.
    #[test]
    fn group_agg_sort_limit_and_tab_render() {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        with alloc = erased.handle() {
            let mut df = DataFrame::new();
            df.add_str_col("phase", &["lto", "lto", "link", "link", "link", "front"])
                .expect("phase");
            df.add_f64_col("wall_ms", &[100.0, 200.0, 10.0, 20.0, 30.0, 5.0])
                .expect("wall_ms");
            df.add_i64_col("ignored", &[1, 2, 3, 4, 5, 6]).expect("ignored");
            let tables = [("spans", &df)];

            let mut plan = LogicalPlan::new();
            let s = plan.scan("spans", &df);
            let g = plan.group_agg(
                s,
                &[0],
                &[
                    (AggOp::Count, 1, "n"),
                    (AggOp::Sum, 1, "sum_ms"),
                    (AggOp::Min, 1, "min_ms"),
                    (AggOp::Max, 1, "max_ms"),
                    (AggOp::Mean, 1, "mean_ms"),
                ],
            );
            let sorted = plan.sort(g, 2, true); // sort by sum_ms DESC
            let _top2 = plan.limit(sorted, 2);

            let opt_plan = optimize_plan(&plan);
            let res = execute(&opt_plan, &tables).expect("group agg exec");
            // `ignored` column was pruned!
            assert_eq!(res.stats.columns_scanned, 2);
            assert_eq!(res.frame.row_count(), 2);

            // Row 0: lto -> n=2, sum=300, min=100, max=200, mean=150
            assert_eq!(res.frame.get(0, 0), Some(ScalarRef::Str("lto")));
            assert_eq!(res.frame.get(1, 0), Some(ScalarRef::Int64(2)));
            assert_eq!(res.frame.get(2, 0), Some(ScalarRef::Float64(300.0)));
            assert_eq!(res.frame.get(3, 0), Some(ScalarRef::Float64(100.0)));
            assert_eq!(res.frame.get(4, 0), Some(ScalarRef::Float64(200.0)));
            assert_eq!(res.frame.get(5, 0), Some(ScalarRef::Float64(150.0)));

            // Row 1: link -> n=3, sum=60, min=10, max=30, mean=20
            assert_eq!(res.frame.get(0, 1), Some(ScalarRef::Str("link")));
            assert_eq!(res.frame.get(1, 1), Some(ScalarRef::Int64(3)));
            assert_eq!(res.frame.get(2, 1), Some(ScalarRef::Float64(60.0)));
            assert_eq!(res.frame.get(3, 1), Some(ScalarRef::Float64(10.0)));
            assert_eq!(res.frame.get(4, 1), Some(ScalarRef::Float64(30.0)));
            assert_eq!(res.frame.get(5, 1), Some(ScalarRef::Float64(20.0)));

            let tab = res.frame.render_tab_in();
            assert!(tab.as_str().contains("[[phase n sum_ms min_ms max_ms mean_ms];"));
            assert!(tab.as_str().contains("lto"));
            tab.free();

            res.free();
            opt_plan.free();
            plan.free();
            df.free();
        }
        counting.assert_empty();
    }
}
