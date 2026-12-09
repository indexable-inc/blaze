//! Query-planned columnar DataFrame engine (`bstd::frame`).
//!
//! Pure `#![no_std]`, zero `unsafe`, zero external crates, zero stored allocators:
//! - Flat SoA columnar storage ([`DataFrame`], [`Column`], [`ColumnData`]: `Int64`, `Float64`,
//!   `Bool`, contiguous UTF-8 byte slab `Str`, zero-byte `Null`) using Blaze's branded unmanaged
//!   containers (`UnmanagedVec<'id, _>`, `UnmanagedString<'id>`, `BrandedAlloc<'id, A>`, `DropWith`).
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

use core::alloc::Allocator;
use core::cmp::Ordering;
use core::fmt::{self, Write as _};

use blaze_own::{BrandedAlloc, DropWith, UnmanagedString, UnmanagedVec};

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
            _ => None,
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
        let mut h = 0xcbf2_9ce4_8422_2325_u64;
        fnv_mix_u8(&mut h, self.type_rank());
        match self {
            Self::Null => {}
            Self::Bool(b) => fnv_mix_u8(&mut h, u8::from(b)),
            Self::Int64(v) => fnv_mix_bytes(&mut h, &v.to_le_bytes()),
            Self::Float64(v) => fnv_mix_bytes(&mut h, &canonical_f64(v).to_bits().to_le_bytes()),
            Self::Str(s) => fnv_mix_bytes(&mut h, s.as_bytes()),
        }
        h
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

#[inline]
fn fnv_mix_u8(h: &mut u64, b: u8) {
    *h ^= u64::from(b);
    *h = h.wrapping_mul(0x0000_0100_0000_01b3);
}

#[inline]
fn fnv_mix_bytes(h: &mut u64, bytes: &[u8]) {
    for &b in bytes {
        fnv_mix_u8(h, b);
    }
}

/// Typed frame error (zero stored allocator).
#[blaze::linear]
pub struct FrameError<'id> {
    pub message: UnmanagedString<'id>,
}

impl<'id> FrameError<'id> {
    pub fn new_in<A: Allocator>(msg: &str, alloc: &BrandedAlloc<'id, A>) -> Self {
        Self { message: UnmanagedString::from_str_in(alloc, msg) }
    }

    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.message.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for FrameError<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

impl fmt::Debug for FrameError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("FrameError").field("message", &self.message.as_str()).finish()
    }
}

impl fmt::Display for FrameError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.message.as_str())
    }
}

// ---------------------------------------------------------------------------
// Columnar SoA Storage: ColumnData, Column, DataFrame
// ---------------------------------------------------------------------------

/// Contiguous columnar storage for one [`Column`] (zero per-row object heap allocations).
/// Structurally linear through its [`UnmanagedVec`] payloads (unmarked so matching `Null` proves empty).
pub enum ColumnData<'id> {
    Int64(UnmanagedVec<'id, i64>),
    Float64(UnmanagedVec<'id, f64>),
    Bool(UnmanagedVec<'id, bool>),
    /// Flat UTF-8 byte slab with `len + 1` monotonically non-decreasing `u32` offsets.
    Str {
        offsets: UnmanagedVec<'id, u32>,
        data: UnmanagedVec<'id, u8>,
    },
    /// All-null column storing only its logical row length (0 bytes allocated).
    Null(usize),
}

impl<'id> ColumnData<'id> {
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
    pub fn from_i64_slice<A: Allocator>(vals: &[i64], alloc: &BrandedAlloc<'id, A>) -> Self {
        let mut out = UnmanagedVec::with_capacity_in(alloc, vals.len());
        for &v in vals {
            out.push(alloc, v);
        }
        Self::Int64(out)
    }

    #[must_use]
    pub fn from_f64_slice<A: Allocator>(vals: &[f64], alloc: &BrandedAlloc<'id, A>) -> Self {
        let mut out = UnmanagedVec::with_capacity_in(alloc, vals.len());
        for &v in vals {
            out.push(alloc, v);
        }
        Self::Float64(out)
    }

    #[must_use]
    pub fn from_bool_slice<A: Allocator>(vals: &[bool], alloc: &BrandedAlloc<'id, A>) -> Self {
        let mut out = UnmanagedVec::with_capacity_in(alloc, vals.len());
        for &v in vals {
            out.push(alloc, v);
        }
        Self::Bool(out)
    }

    #[must_use]
    pub fn from_str_slice<A: Allocator>(vals: &[&str], alloc: &BrandedAlloc<'id, A>) -> Self {
        let total_bytes: usize = vals.iter().map(|s| s.len()).sum();
        let mut offsets = UnmanagedVec::with_capacity_in(alloc, vals.len() + 1);
        let mut data = UnmanagedVec::with_capacity_in(alloc, total_bytes);
        offsets.push(alloc, 0u32);
        for &s in vals {
            for &b in s.as_bytes() {
                data.push(alloc, b);
            }
            let end = u32::try_from(data.len()).unwrap_or(u32::MAX);
            offsets.push(alloc, end);
        }
        Self::Str { offsets, data }
    }

    #[must_use]
    pub fn get(&self, row: usize) -> Option<ScalarRef<'_>> {
        match self {
            Self::Int64(v) => v.as_slice().get(row).copied().map(ScalarRef::Int64),
            Self::Float64(v) => v.as_slice().get(row).copied().map(ScalarRef::Float64),
            Self::Bool(v) => v.as_slice().get(row).copied().map(ScalarRef::Bool),
            Self::Str { offsets, data } => {
                let start = usize::try_from(*offsets.as_slice().get(row)?).ok()?;
                let end = usize::try_from(*offsets.as_slice().get(row + 1)?).ok()?;
                let slice = data.as_slice().get(start..end)?;
                let s = core::str::from_utf8(slice).ok()?;
                Some(ScalarRef::Str(s))
            }
            Self::Null(n) => (row < *n).then_some(ScalarRef::Null),
        }
    }

    #[must_use]
    pub fn clone_in<A: Allocator>(&self, alloc: &BrandedAlloc<'id, A>) -> Self {
        match self {
            Self::Int64(v) => Self::from_i64_slice(v.as_slice(), alloc),
            Self::Float64(v) => Self::from_f64_slice(v.as_slice(), alloc),
            Self::Bool(v) => Self::from_bool_slice(v.as_slice(), alloc),
            Self::Str { offsets, data } => {
                let mut o = UnmanagedVec::with_capacity_in(alloc, offsets.len());
                for &x in offsets.iter() {
                    o.push(alloc, x);
                }
                let mut d = UnmanagedVec::with_capacity_in(alloc, data.len());
                for &b in data.iter() {
                    d.push(alloc, b);
                }
                Self::Str { offsets: o, data: d }
            }
            Self::Null(n) => Self::Null(*n),
        }
    }

    /// Vectorized gather by row index slice (single pass over contiguous column slab).
    #[must_use]
    pub fn gather_in<A: Allocator>(&self, indices: &[usize], alloc: &BrandedAlloc<'id, A>) -> Self {
        match self {
            Self::Int64(v) => {
                let slice = v.as_slice();
                let mut out = UnmanagedVec::with_capacity_in(alloc, indices.len());
                for &idx in indices {
                    out.push(alloc, slice.get(idx).copied().unwrap_or(0));
                }
                Self::Int64(out)
            }
            Self::Float64(v) => {
                let slice = v.as_slice();
                let mut out = UnmanagedVec::with_capacity_in(alloc, indices.len());
                for &idx in indices {
                    out.push(alloc, slice.get(idx).copied().unwrap_or(0.0));
                }
                Self::Float64(out)
            }
            Self::Bool(v) => {
                let slice = v.as_slice();
                let mut out = UnmanagedVec::with_capacity_in(alloc, indices.len());
                for &idx in indices {
                    out.push(alloc, slice.get(idx).copied().unwrap_or(false));
                }
                Self::Bool(out)
            }
            Self::Str { offsets, data } => {
                let offs = offsets.as_slice();
                let bytes = data.as_slice();
                let mut out_offs = UnmanagedVec::with_capacity_in(alloc, indices.len() + 1);
                let mut out_data = UnmanagedVec::new();
                out_offs.push(alloc, 0u32);
                for &idx in indices {
                    if let (Some(&s), Some(&e)) = (offs.get(idx), offs.get(idx + 1)) {
                        let start = usize::try_from(s).unwrap_or(0);
                        let end = usize::try_from(e).unwrap_or(start);
                        if let Some(seg) = bytes.get(start..end) {
                            for &b in seg {
                                out_data.push(alloc, b);
                            }
                        }
                    }
                    let end = u32::try_from(out_data.len()).unwrap_or(u32::MAX);
                    out_offs.push(alloc, end);
                }
                Self::Str { offsets: out_offs, data: out_data }
            }
            Self::Null(_) => Self::Null(indices.len()),
        }
    }

    /// Take prefix `0..limit.min(self.len())` into a new columnar buffer.
    #[must_use]
    pub fn slice_prefix_in<A: Allocator>(
        &self,
        limit: usize,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Self {
        let take = limit.min(self.len());
        match self {
            Self::Int64(v) => Self::from_i64_slice(&v.as_slice()[..take], alloc),
            Self::Float64(v) => Self::from_f64_slice(&v.as_slice()[..take], alloc),
            Self::Bool(v) => Self::from_bool_slice(&v.as_slice()[..take], alloc),
            Self::Str { offsets, data } => {
                let mut out_offs = UnmanagedVec::with_capacity_in(alloc, take + 1);
                for &x in &offsets.as_slice()[..=take] {
                    out_offs.push(alloc, x);
                }
                let byte_end = usize::try_from(offsets.as_slice()[take]).unwrap_or(0).min(data.len());
                let mut out_data = UnmanagedVec::with_capacity_in(alloc, byte_end);
                for &b in &data.as_slice()[..byte_end] {
                    out_data.push(alloc, b);
                }
                Self::Str { offsets: out_offs, data: out_data }
            }
            Self::Null(_) => Self::Null(take),
        }
    }

    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        match self {
            Self::Int64(v) => v.free(alloc),
            Self::Float64(v) => v.free(alloc),
            Self::Bool(v) => v.free(alloc),
            Self::Str { offsets, data } => {
                offsets.free(alloc);
                data.free(alloc);
            }
            Self::Null(_) => {}
        }
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for ColumnData<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Named columnar series inside a [`DataFrame`].
#[blaze::linear]
pub struct Column<'id> {
    pub name: UnmanagedString<'id>,
    pub data: ColumnData<'id>,
}

impl<'id> Column<'id> {
    pub fn new_in<A: Allocator>(
        name: &str,
        data: ColumnData<'id>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Self {
        Self { name: UnmanagedString::from_str_in(alloc, name), data }
    }

    pub fn clone_in<A: Allocator>(&self, alloc: &BrandedAlloc<'id, A>) -> Self {
        Self { name: self.name.clone_in(alloc), data: self.data.clone_in(alloc) }
    }

    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.name.free(alloc);
        self.data.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for Column<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Columnar SoA DataFrame with zero row-object heap allocations and zero stored allocators.
#[blaze::linear]
pub struct DataFrame<'id> {
    columns: UnmanagedVec<'id, Column<'id>>,
    row_count: usize,
}

impl<'id> DataFrame<'id> {
    #[must_use]
    pub const fn new() -> Self {
        Self { columns: UnmanagedVec::new(), row_count: 0 }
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
    pub fn columns(&self) -> &[Column<'id>] {
        self.columns.as_slice()
    }

    #[must_use]
    pub fn col_index(&self, name: &str) -> Option<usize> {
        self.columns.iter().position(|c| c.name.as_str() == name)
    }

    #[must_use]
    pub fn column(&self, idx: usize) -> Option<&Column<'id>> {
        self.columns.as_slice().get(idx)
    }

    #[must_use]
    pub fn get(&self, col: usize, row: usize) -> Option<ScalarRef<'_>> {
        self.columns.as_slice().get(col)?.data.get(row)
    }

    /// Append a typed column, enforcing uniform row length across all columns.
    pub fn add_column<A: Allocator>(
        &mut self,
        col: Column<'id>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), FrameError<'id>> {
        let len = col.data.len();
        if self.columns.is_empty() {
            self.row_count = len;
        } else if len != self.row_count {
            col.free(alloc);
            return Err(FrameError::new_in("column length mismatch in DataFrame", alloc));
        }
        self.columns.push(alloc, col);
        Ok(())
    }

    pub fn add_i64_col<A: Allocator>(
        &mut self,
        name: &str,
        vals: &[i64],
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), FrameError<'id>> {
        let col = Column::new_in(name, ColumnData::from_i64_slice(vals, alloc), alloc);
        self.add_column(col, alloc)
    }

    pub fn add_f64_col<A: Allocator>(
        &mut self,
        name: &str,
        vals: &[f64],
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), FrameError<'id>> {
        let col = Column::new_in(name, ColumnData::from_f64_slice(vals, alloc), alloc);
        self.add_column(col, alloc)
    }

    pub fn add_bool_col<A: Allocator>(
        &mut self,
        name: &str,
        vals: &[bool],
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), FrameError<'id>> {
        let col = Column::new_in(name, ColumnData::from_bool_slice(vals, alloc), alloc);
        self.add_column(col, alloc)
    }

    pub fn add_str_col<A: Allocator>(
        &mut self,
        name: &str,
        vals: &[&str],
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), FrameError<'id>> {
        let col = Column::new_in(name, ColumnData::from_str_slice(vals, alloc), alloc);
        self.add_column(col, alloc)
    }

    pub fn add_null_col<A: Allocator>(
        &mut self,
        name: &str,
        len: usize,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), FrameError<'id>> {
        let col = Column::new_in(name, ColumnData::Null(len), alloc);
        self.add_column(col, alloc)
    }

    /// Build a zero-row DataFrame preserving schema column names.
    pub fn empty_with_schema<A: Allocator>(
        names: &[UnmanagedString<'id>],
        alloc: &BrandedAlloc<'id, A>,
    ) -> Self {
        let mut columns = UnmanagedVec::with_capacity_in(alloc, names.len());
        for name in names {
            columns.push(
                alloc,
                Column { name: name.clone_in(alloc), data: ColumnData::Null(0) },
            );
        }
        Self { columns, row_count: 0 }
    }

    /// Deep-clone this DataFrame into `alloc`.
    pub fn clone_in<A: Allocator>(&self, alloc: &BrandedAlloc<'id, A>) -> Self {
        let mut columns = UnmanagedVec::with_capacity_in(alloc, self.columns.len());
        for c in self.columns.iter() {
            columns.push(alloc, c.clone_in(alloc));
        }
        Self { columns, row_count: self.row_count }
    }

    /// Vectorized gather across all columns by row index slice.
    pub fn gather_rows_in<A: Allocator>(
        &self,
        indices: &[usize],
        alloc: &BrandedAlloc<'id, A>,
    ) -> Self {
        let mut columns = UnmanagedVec::with_capacity_in(alloc, self.columns.len());
        for c in self.columns.iter() {
            columns.push(
                alloc,
                Column {
                    name: c.name.clone_in(alloc),
                    data: c.data.gather_in(indices, alloc),
                },
            );
        }
        Self { columns, row_count: indices.len() }
    }

    /// Compact `blaze-tab` representation of this DataFrame.
    pub fn render_tab_in<A: Allocator>(&self, alloc: &BrandedAlloc<'id, A>) -> UnmanagedString<'id> {
        let mut out = UnmanagedString::from_str_in(alloc, "[[");
        for (i, c) in self.columns.iter().enumerate() {
            if i > 0 {
                out.push(alloc, ' ');
            }
            push_tab_ident(&mut out, c.name.as_str(), alloc);
        }
        out.push_str(alloc, "];");
        for row in 0..self.row_count {
            out.push_str(alloc, "\n  [");
            for col in 0..self.columns.len() {
                if col > 0 {
                    out.push(alloc, ' ');
                }
                match self.get(col, row).unwrap_or(ScalarRef::Null) {
                    ScalarRef::Null => out.push_str(alloc, "null"),
                    ScalarRef::Bool(true) => out.push_str(alloc, "true"),
                    ScalarRef::Bool(false) => out.push_str(alloc, "false"),
                    ScalarRef::Int64(v) => push_i64(&mut out, alloc, v),
                    ScalarRef::Float64(v) => push_f64(&mut out, alloc, v),
                    ScalarRef::Str(s) => push_tab_str(&mut out, s, alloc),
                }
            }
            out.push(alloc, ']');
        }
        out.push(alloc, ']');
        out
    }

    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.columns.free_elements_with(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for DataFrame<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

// ---------------------------------------------------------------------------
// Typed Expression & Relational LogicalPlan IR
// ---------------------------------------------------------------------------

/// Typed expression node stored in [`LogicalPlan`]'s flat expression arena.
/// Structurally linear through its [`UnmanagedString`] payloads (unmarked so matching `Copy` variants proves empty).
pub enum ExprNode<'id> {
    Col(usize),
    LitInt(i64),
    LitFloat(f64),
    LitBool(bool),
    LitStr(UnmanagedString<'id>),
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
        needle: UnmanagedString<'id>,
    },
    StrStartsWith {
        haystack: ExprId,
        prefix: UnmanagedString<'id>,
    },
}

impl<'id> ExprNode<'id> {
    pub fn clone_in<A: Allocator>(&self, alloc: &BrandedAlloc<'id, A>) -> Self {
        match self {
            Self::Col(c) => Self::Col(*c),
            Self::LitInt(v) => Self::LitInt(*v),
            Self::LitFloat(v) => Self::LitFloat(*v),
            Self::LitBool(b) => Self::LitBool(*b),
            Self::LitStr(s) => Self::LitStr(s.clone_in(alloc)),
            Self::LitNull => Self::LitNull,
            Self::Cmp { op, lhs, rhs } => Self::Cmp { op: *op, lhs: *lhs, rhs: *rhs },
            Self::And(a, b) => Self::And(*a, *b),
            Self::Or(a, b) => Self::Or(*a, *b),
            Self::Not(a) => Self::Not(*a),
            Self::Arith { op, lhs, rhs } => Self::Arith { op: *op, lhs: *lhs, rhs: *rhs },
            Self::IsNull(a) => Self::IsNull(*a),
            Self::StrContains { haystack, needle } => {
                Self::StrContains { haystack: *haystack, needle: needle.clone_in(alloc) }
            }
            Self::StrStartsWith { haystack, prefix } => {
                Self::StrStartsWith { haystack: *haystack, prefix: prefix.clone_in(alloc) }
            }
        }
    }

    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        match self {
            Self::LitStr(s) => s.free(alloc),
            Self::StrContains { needle, .. } => needle.free(alloc),
            Self::StrStartsWith { prefix, .. } => prefix.free(alloc),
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

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for ExprNode<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// One aggregate column specification in [`PlanOp::GroupAgg`].
#[blaze::linear]
pub struct AggSpec<'id> {
    pub op: AggOp,
    pub col: usize,
    pub alias: UnmanagedString<'id>,
}

impl<'id> AggSpec<'id> {
    pub fn new_in<A: Allocator>(
        op: AggOp,
        col: usize,
        alias: &str,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Self {
        Self { op, col, alias: UnmanagedString::from_str_in(alloc, alias) }
    }

    pub fn clone_in<A: Allocator>(&self, alloc: &BrandedAlloc<'id, A>) -> Self {
        Self { op: self.op, col: self.col, alias: self.alias.clone_in(alloc) }
    }

    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.alias.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for AggSpec<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Relational operator node in [`LogicalPlan`].
/// Structurally linear through its [`UnmanagedVec`]/[`UnmanagedString`]/[`AggSpec`] payloads
/// (unmarked so matching `Copy` variants proves empty).
pub enum PlanOp<'id> {
    /// Constant-false folded empty relation (0 columns scanned, 0 rows scanned).
    Empty {
        schema: UnmanagedVec<'id, UnmanagedString<'id>>,
    },
    Scan {
        table: UnmanagedString<'id>,
        total_cols: usize,
        projected_cols: Option<UnmanagedVec<'id, usize>>,
        est_rows: usize,
        schema: UnmanagedVec<'id, UnmanagedString<'id>>,
    },
    Filter {
        input: PlanId,
        pred: PurePred,
    },
    Project {
        input: PlanId,
        cols: UnmanagedVec<'id, usize>,
    },
    GroupAgg {
        input: PlanId,
        keys: UnmanagedVec<'id, usize>,
        aggs: UnmanagedVec<'id, AggSpec<'id>>,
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

impl<'id> PlanOp<'id> {
    pub fn clone_in<A: Allocator>(&self, alloc: &BrandedAlloc<'id, A>) -> Self {
        match self {
            Self::Empty { schema } => Self::Empty { schema: clone_ustr_vec(schema, alloc) },
            Self::Scan { table, total_cols, projected_cols, est_rows, schema } => Self::Scan {
                table: table.clone_in(alloc),
                total_cols: *total_cols,
                projected_cols: projected_cols.as_ref().map(|v| clone_usize_vec(v, alloc)),
                est_rows: *est_rows,
                schema: clone_ustr_vec(schema, alloc),
            },
            Self::Filter { input, pred } => Self::Filter { input: *input, pred: *pred },
            Self::Project { input, cols } => {
                Self::Project { input: *input, cols: clone_usize_vec(cols, alloc) }
            }
            Self::GroupAgg { input, keys, aggs } => {
                let mut a = UnmanagedVec::with_capacity_in(alloc, aggs.len());
                for spec in aggs.iter() {
                    a.push(alloc, spec.clone_in(alloc));
                }
                Self::GroupAgg { input: *input, keys: clone_usize_vec(keys, alloc), aggs: a }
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
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        match self {
            Self::Empty { schema } => schema.free_elements_with(alloc),
            Self::Scan { table, projected_cols, schema, .. } => {
                table.free(alloc);
                if let Some(p) = projected_cols {
                    p.free(alloc);
                }
                schema.free_elements_with(alloc);
            }
            Self::Project { cols, .. } => cols.free(alloc),
            Self::GroupAgg { keys, aggs, .. } => {
                keys.free(alloc);
                aggs.free_elements_with(alloc);
            }
            Self::Filter { .. } | Self::HashJoin { .. } | Self::Sort { .. } | Self::Limit { .. } => {
            }
        }
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for PlanOp<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Arena-backed relational logical query plan (zero recursive heap pointers, zero stored allocator).
#[blaze::linear]
pub struct LogicalPlan<'id> {
    nodes: UnmanagedVec<'id, PlanOp<'id>>,
    exprs: UnmanagedVec<'id, ExprNode<'id>>,
    root: Option<PlanId>,
}

impl<'id> LogicalPlan<'id> {
    #[must_use]
    pub const fn new() -> Self {
        Self { nodes: UnmanagedVec::new(), exprs: UnmanagedVec::new(), root: None }
    }

    #[must_use]
    pub const fn root(&self) -> Option<PlanId> {
        self.root
    }

    pub fn set_root(&mut self, id: PlanId) {
        self.root = Some(id);
    }

    #[must_use]
    pub fn node(&self, id: PlanId) -> Option<&PlanOp<'id>> {
        self.nodes.as_slice().get(id.0)
    }

    #[must_use]
    pub fn expr(&self, id: ExprId) -> Option<&ExprNode<'id>> {
        self.exprs.as_slice().get(id.0)
    }

    fn push_expr<A: Allocator>(&mut self, e: ExprNode<'id>, alloc: &BrandedAlloc<'id, A>) -> ExprId {
        let id = ExprId(self.exprs.len());
        self.exprs.push(alloc, e);
        id
    }

    fn push_node<A: Allocator>(&mut self, op: PlanOp<'id>, alloc: &BrandedAlloc<'id, A>) -> PlanId {
        let id = PlanId(self.nodes.len());
        self.nodes.push(alloc, op);
        self.root = Some(id);
        id
    }

    // --- Expression builders ---

    pub fn col<A: Allocator>(&mut self, idx: usize, alloc: &BrandedAlloc<'id, A>) -> ExprId {
        self.push_expr(ExprNode::Col(idx), alloc)
    }

    pub fn lit_int<A: Allocator>(&mut self, v: i64, alloc: &BrandedAlloc<'id, A>) -> ExprId {
        self.push_expr(ExprNode::LitInt(v), alloc)
    }

    pub fn lit_float<A: Allocator>(&mut self, v: f64, alloc: &BrandedAlloc<'id, A>) -> ExprId {
        self.push_expr(ExprNode::LitFloat(v), alloc)
    }

    pub fn lit_bool<A: Allocator>(&mut self, b: bool, alloc: &BrandedAlloc<'id, A>) -> ExprId {
        self.push_expr(ExprNode::LitBool(b), alloc)
    }

    pub fn lit_str<A: Allocator>(&mut self, s: &str, alloc: &BrandedAlloc<'id, A>) -> ExprId {
        let owned = UnmanagedString::from_str_in(alloc, s);
        self.push_expr(ExprNode::LitStr(owned), alloc)
    }

    pub fn lit_null<A: Allocator>(&mut self, alloc: &BrandedAlloc<'id, A>) -> ExprId {
        self.push_expr(ExprNode::LitNull, alloc)
    }

    pub fn cmp<A: Allocator>(
        &mut self,
        op: CmpOp,
        lhs: ExprId,
        rhs: ExprId,
        alloc: &BrandedAlloc<'id, A>,
    ) -> ExprId {
        self.push_expr(ExprNode::Cmp { op, lhs, rhs }, alloc)
    }

    pub fn and<A: Allocator>(
        &mut self,
        lhs: ExprId,
        rhs: ExprId,
        alloc: &BrandedAlloc<'id, A>,
    ) -> ExprId {
        self.push_expr(ExprNode::And(lhs, rhs), alloc)
    }

    pub fn or<A: Allocator>(
        &mut self,
        lhs: ExprId,
        rhs: ExprId,
        alloc: &BrandedAlloc<'id, A>,
    ) -> ExprId {
        self.push_expr(ExprNode::Or(lhs, rhs), alloc)
    }

    pub fn not<A: Allocator>(&mut self, inner: ExprId, alloc: &BrandedAlloc<'id, A>) -> ExprId {
        self.push_expr(ExprNode::Not(inner), alloc)
    }

    pub fn arith<A: Allocator>(
        &mut self,
        op: ArithOp,
        lhs: ExprId,
        rhs: ExprId,
        alloc: &BrandedAlloc<'id, A>,
    ) -> ExprId {
        self.push_expr(ExprNode::Arith { op, lhs, rhs }, alloc)
    }

    pub fn is_null<A: Allocator>(&mut self, inner: ExprId, alloc: &BrandedAlloc<'id, A>) -> ExprId {
        self.push_expr(ExprNode::IsNull(inner), alloc)
    }

    pub fn str_contains<A: Allocator>(
        &mut self,
        haystack: ExprId,
        needle: &str,
        alloc: &BrandedAlloc<'id, A>,
    ) -> ExprId {
        let owned = UnmanagedString::from_str_in(alloc, needle);
        self.push_expr(ExprNode::StrContains { haystack, needle: owned }, alloc)
    }

    pub fn str_starts_with<A: Allocator>(
        &mut self,
        haystack: ExprId,
        prefix: &str,
        alloc: &BrandedAlloc<'id, A>,
    ) -> ExprId {
        let owned = UnmanagedString::from_str_in(alloc, prefix);
        self.push_expr(ExprNode::StrStartsWith { haystack, prefix: owned }, alloc)
    }

    // --- Plan operator builders ---

    pub fn scan<A: Allocator>(
        &mut self,
        table: &str,
        df: &DataFrame<'id>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> PlanId {
        let mut schema = UnmanagedVec::with_capacity_in(alloc, df.col_count());
        for c in df.columns() {
            schema.push(alloc, c.name.clone_in(alloc));
        }
        self.push_node(
            PlanOp::Scan {
                table: UnmanagedString::from_str_in(alloc, table),
                total_cols: df.col_count(),
                projected_cols: None,
                est_rows: df.row_count(),
                schema,
            },
            alloc,
        )
    }

    pub fn filter<A: Allocator>(
        &mut self,
        input: PlanId,
        pred: PurePred,
        alloc: &BrandedAlloc<'id, A>,
    ) -> PlanId {
        self.push_node(PlanOp::Filter { input, pred }, alloc)
    }

    pub fn project<A: Allocator>(
        &mut self,
        input: PlanId,
        cols: &[usize],
        alloc: &BrandedAlloc<'id, A>,
    ) -> PlanId {
        let mut out = UnmanagedVec::with_capacity_in(alloc, cols.len());
        for &c in cols {
            out.push(alloc, c);
        }
        self.push_node(PlanOp::Project { input, cols: out }, alloc)
    }

    pub fn group_agg<A: Allocator>(
        &mut self,
        input: PlanId,
        keys: &[usize],
        aggs: &[(AggOp, usize, &str)],
        alloc: &BrandedAlloc<'id, A>,
    ) -> PlanId {
        let mut k = UnmanagedVec::with_capacity_in(alloc, keys.len());
        for &c in keys {
            k.push(alloc, c);
        }
        let mut a = UnmanagedVec::with_capacity_in(alloc, aggs.len());
        for &(op, col, alias) in aggs {
            a.push(alloc, AggSpec::new_in(op, col, alias, alloc));
        }
        self.push_node(PlanOp::GroupAgg { input, keys: k, aggs: a }, alloc)
    }

    pub fn hash_join<A: Allocator>(
        &mut self,
        left: PlanId,
        right: PlanId,
        left_key: usize,
        right_key: usize,
        alloc: &BrandedAlloc<'id, A>,
    ) -> PlanId {
        self.push_node(
            PlanOp::HashJoin {
                left,
                right,
                left_key,
                right_key,
                build_side: JoinBuildSide::Left,
            },
            alloc,
        )
    }

    pub fn sort<A: Allocator>(
        &mut self,
        input: PlanId,
        col: usize,
        desc: bool,
        alloc: &BrandedAlloc<'id, A>,
    ) -> PlanId {
        self.push_node(PlanOp::Sort { input, col, desc }, alloc)
    }

    pub fn limit<A: Allocator>(
        &mut self,
        input: PlanId,
        n: usize,
        alloc: &BrandedAlloc<'id, A>,
    ) -> PlanId {
        self.push_node(PlanOp::Limit { input, n }, alloc)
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
    pub fn output_schema_in<A: Allocator>(
        &self,
        id: PlanId,
        alloc: &BrandedAlloc<'id, A>,
    ) -> UnmanagedVec<'id, UnmanagedString<'id>> {
        let Some(node) = self.node(id) else {
            return UnmanagedVec::new();
        };
        match node {
            PlanOp::Empty { schema } => clone_ustr_vec(schema, alloc),
            PlanOp::Scan { projected_cols, schema, .. } => match projected_cols {
                None => clone_ustr_vec(schema, alloc),
                Some(cols) => {
                    let mut out = UnmanagedVec::with_capacity_in(alloc, cols.len());
                    for &c in cols.iter() {
                        let name = schema
                            .as_slice()
                            .get(c)
                            .map_or("?", UnmanagedString::as_str);
                        out.push(alloc, UnmanagedString::from_str_in(alloc, name));
                    }
                    out
                }
            },
            PlanOp::Filter { input, .. }
            | PlanOp::Sort { input, .. }
            | PlanOp::Limit { input, .. } => self.output_schema_in(*input, alloc),
            PlanOp::Project { input, cols } => {
                let child = self.output_schema_in(*input, alloc);
                let mut out = UnmanagedVec::with_capacity_in(alloc, cols.len());
                for &c in cols.iter() {
                    let name = child
                        .as_slice()
                        .get(c)
                        .map_or("?", UnmanagedString::as_str);
                    out.push(alloc, UnmanagedString::from_str_in(alloc, name));
                }
                child.free_elements_with(alloc);
                out
            }
            PlanOp::GroupAgg { input, keys, aggs } => {
                let child = self.output_schema_in(*input, alloc);
                let mut out = UnmanagedVec::with_capacity_in(alloc, keys.len() + aggs.len());
                for &k in keys.iter() {
                    let name = child
                        .as_slice()
                        .get(k)
                        .map_or("?", UnmanagedString::as_str);
                    out.push(alloc, UnmanagedString::from_str_in(alloc, name));
                }
                for a in aggs.iter() {
                    out.push(alloc, a.alias.clone_in(alloc));
                }
                child.free_elements_with(alloc);
                out
            }
            PlanOp::HashJoin { left, right, .. } => {
                let l = self.output_schema_in(*left, alloc);
                let r = self.output_schema_in(*right, alloc);
                let mut out = UnmanagedVec::with_capacity_in(alloc, l.len() + r.len());
                for s in l.iter() {
                    out.push(alloc, s.clone_in(alloc));
                }
                for s in r.iter() {
                    out.push(alloc, s.clone_in(alloc));
                }
                l.free_elements_with(alloc);
                r.free_elements_with(alloc);
                out
            }
        }
    }

    pub fn clone_in<A: Allocator>(&self, alloc: &BrandedAlloc<'id, A>) -> Self {
        let mut nodes = UnmanagedVec::with_capacity_in(alloc, self.nodes.len());
        for n in self.nodes.iter() {
            nodes.push(alloc, n.clone_in(alloc));
        }
        let mut exprs = UnmanagedVec::with_capacity_in(alloc, self.exprs.len());
        for e in self.exprs.iter() {
            exprs.push(alloc, e.clone_in(alloc));
        }
        Self { nodes, exprs, root: self.root }
    }

    /// Format a crisp indented textual tree of this plan.
    pub fn format_tree_in<A: Allocator>(
        &self,
        alloc: &BrandedAlloc<'id, A>,
    ) -> UnmanagedString<'id> {
        let mut out = UnmanagedString::new();
        if let Some(root) = self.root {
            self.fmt_node(root, 0, &mut out, alloc);
        } else {
            out.push_str(alloc, "<empty plan>");
        }
        out
    }

    fn fmt_node<A: Allocator>(
        &self,
        id: PlanId,
        depth: usize,
        out: &mut UnmanagedString<'id>,
        alloc: &BrandedAlloc<'id, A>,
    ) {
        for _ in 0..depth {
            out.push_str(alloc, "  ");
        }
        let Some(node) = self.node(id) else {
            out.push_str(alloc, "<invalid node>\n");
            return;
        };
        match node {
            PlanOp::Empty { schema } => {
                out.push_str(alloc, "Empty(cols=");
                push_usize(out, alloc, schema.len());
                out.push_str(alloc, ")\n");
            }
            PlanOp::Scan { table, total_cols, projected_cols, est_rows, .. } => {
                out.push_str(alloc, "Scan(");
                out.push_str(alloc, table.as_str());
                out.push_str(alloc, ", cols=");
                match projected_cols {
                    None => {
                        push_usize(out, alloc, *total_cols);
                        out.push(alloc, '/');
                        push_usize(out, alloc, *total_cols);
                    }
                    Some(p) => {
                        push_usize(out, alloc, p.len());
                        out.push(alloc, '/');
                        push_usize(out, alloc, *total_cols);
                        out.push_str(alloc, " [");
                        for (i, &c) in p.iter().enumerate() {
                            if i > 0 {
                                out.push(alloc, ',');
                            }
                            push_usize(out, alloc, c);
                        }
                        out.push(alloc, ']');
                    }
                }
                out.push_str(alloc, ", est_rows=");
                push_usize(out, alloc, *est_rows);
                out.push_str(alloc, ")\n");
            }
            PlanOp::Filter { input, pred } => {
                out.push_str(alloc, "Filter(");
                out.push_str(
                    alloc,
                    match pred.purity {
                        Purity::Pure => "pure: ",
                        Purity::Opaque => "opaque: ",
                    },
                );
                self.fmt_expr(pred.expr, out, alloc);
                out.push_str(alloc, ")\n");
                self.fmt_node(*input, depth + 1, out, alloc);
            }
            PlanOp::Project { input, cols } => {
                out.push_str(alloc, "Project([");
                for (i, &c) in cols.iter().enumerate() {
                    if i > 0 {
                        out.push_str(alloc, ", ");
                    }
                    push_usize(out, alloc, c);
                }
                out.push_str(alloc, "])\n");
                self.fmt_node(*input, depth + 1, out, alloc);
            }
            PlanOp::GroupAgg { input, keys, aggs } => {
                out.push_str(alloc, "GroupAgg(keys=[");
                for (i, &k) in keys.iter().enumerate() {
                    if i > 0 {
                        out.push_str(alloc, ", ");
                    }
                    push_usize(out, alloc, k);
                }
                out.push_str(alloc, "], aggs=[");
                for (i, a) in aggs.iter().enumerate() {
                    if i > 0 {
                        out.push_str(alloc, ", ");
                    }
                    out.push_str(alloc, a.op.as_str());
                    out.push(alloc, '(');
                    push_usize(out, alloc, a.col);
                    out.push_str(alloc, ") as ");
                    out.push_str(alloc, a.alias.as_str());
                }
                out.push_str(alloc, "])\n");
                self.fmt_node(*input, depth + 1, out, alloc);
            }
            PlanOp::HashJoin { left, right, left_key, right_key, build_side } => {
                out.push_str(alloc, "HashJoin(left[");
                push_usize(out, alloc, *left_key);
                out.push_str(alloc, "] == right[");
                push_usize(out, alloc, *right_key);
                out.push_str(alloc, "], build=");
                out.push_str(alloc, build_side.as_str());
                out.push_str(alloc, ")\n");
                self.fmt_node(*left, depth + 1, out, alloc);
                self.fmt_node(*right, depth + 1, out, alloc);
            }
            PlanOp::Sort { input, col, desc } => {
                out.push_str(alloc, "Sort(col=");
                push_usize(out, alloc, *col);
                out.push_str(alloc, if *desc { ", DESC)\n" } else { ", ASC)\n" });
                self.fmt_node(*input, depth + 1, out, alloc);
            }
            PlanOp::Limit { input, n } => {
                out.push_str(alloc, "Limit(");
                push_usize(out, alloc, *n);
                out.push_str(alloc, ")\n");
                self.fmt_node(*input, depth + 1, out, alloc);
            }
        }
    }

    fn fmt_expr<A: Allocator>(
        &self,
        id: ExprId,
        out: &mut UnmanagedString<'id>,
        alloc: &BrandedAlloc<'id, A>,
    ) {
        let Some(e) = self.expr(id) else {
            out.push_str(alloc, "?");
            return;
        };
        match e {
            ExprNode::Col(c) => {
                out.push(alloc, '#');
                push_usize(out, alloc, *c);
            }
            ExprNode::LitInt(v) => push_i64(out, alloc, *v),
            ExprNode::LitFloat(v) => push_f64(out, alloc, *v),
            ExprNode::LitBool(b) => out.push_str(alloc, if *b { "true" } else { "false" }),
            ExprNode::LitStr(s) => {
                out.push(alloc, '"');
                out.push_str(alloc, s.as_str());
                out.push(alloc, '"');
            }
            ExprNode::LitNull => out.push_str(alloc, "null"),
            ExprNode::Cmp { op, lhs, rhs } => {
                self.fmt_expr(*lhs, out, alloc);
                out.push(alloc, ' ');
                out.push_str(alloc, op.as_str());
                out.push(alloc, ' ');
                self.fmt_expr(*rhs, out, alloc);
            }
            ExprNode::And(a, b) => {
                out.push(alloc, '(');
                self.fmt_expr(*a, out, alloc);
                out.push_str(alloc, " && ");
                self.fmt_expr(*b, out, alloc);
                out.push(alloc, ')');
            }
            ExprNode::Or(a, b) => {
                out.push(alloc, '(');
                self.fmt_expr(*a, out, alloc);
                out.push_str(alloc, " || ");
                self.fmt_expr(*b, out, alloc);
                out.push(alloc, ')');
            }
            ExprNode::Not(a) => {
                out.push(alloc, '!');
                self.fmt_expr(*a, out, alloc);
            }
            ExprNode::Arith { op, lhs, rhs } => {
                out.push(alloc, '(');
                self.fmt_expr(*lhs, out, alloc);
                out.push(alloc, ' ');
                out.push_str(alloc, op.as_str());
                out.push(alloc, ' ');
                self.fmt_expr(*rhs, out, alloc);
                out.push(alloc, ')');
            }
            ExprNode::IsNull(a) => {
                self.fmt_expr(*a, out, alloc);
                out.push_str(alloc, " IS NULL");
            }
            ExprNode::StrContains { haystack, needle } => {
                self.fmt_expr(*haystack, out, alloc);
                out.push_str(alloc, ".contains(\"");
                out.push_str(alloc, needle.as_str());
                out.push_str(alloc, "\")");
            }
            ExprNode::StrStartsWith { haystack, prefix } => {
                self.fmt_expr(*haystack, out, alloc);
                out.push_str(alloc, ".starts_with(\"");
                out.push_str(alloc, prefix.as_str());
                out.push_str(alloc, "\")");
            }
        }
    }

    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.nodes.free_elements_with(alloc);
        self.exprs.free_elements_with(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for LogicalPlan<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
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
pub struct OptimizedPlan<'id> {
    logical_text: UnmanagedString<'id>,
    plan: LogicalPlan<'id>,
    pub opt_stats: OptStats,
}

impl<'id> OptimizedPlan<'id> {
    #[must_use]
    pub const fn plan(&self) -> &LogicalPlan<'id> {
        &self.plan
    }

    /// Render a crisp logical-vs-optimized plan diff and rewrite summary.
    pub fn explain<A: Allocator>(&self, alloc: &BrandedAlloc<'id, A>) -> UnmanagedString<'id> {
        let mut out = UnmanagedString::from_str_in(alloc, "== Logical Plan ==\n");
        out.push_str(alloc, self.logical_text.as_str());
        out.push_str(alloc, "\n== Optimized Plan ==\n");
        let opt_text = self.plan.format_tree_in(alloc);
        out.push_str(alloc, opt_text.as_str());
        opt_text.free(alloc);
        out.push_str(alloc, "\n== Optimizer Summary ==\n");
        out.push_str(
            alloc,
            "[[projections_pruned predicates_pushed fused_passes constant_folded join_build_swaps];\n  [",
        );
        push_usize(&mut out, alloc, self.opt_stats.projections_pruned);
        out.push(alloc, ' ');
        push_usize(&mut out, alloc, self.opt_stats.predicates_pushed);
        out.push(alloc, ' ');
        push_usize(&mut out, alloc, self.opt_stats.fused_passes);
        out.push(alloc, ' ');
        push_usize(&mut out, alloc, self.opt_stats.constant_folded);
        out.push(alloc, ' ');
        push_usize(&mut out, alloc, self.opt_stats.join_build_swaps);
        out.push_str(alloc, "]]");
        out
    }

    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.logical_text.free(alloc);
        self.plan.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for OptimizedPlan<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Optimize a [`LogicalPlan`] through all 4 relational passes:
/// 1. Constant folding & pure filter fusion
/// 2. Pure predicate pushdown (respecting [`Purity::Opaque`] and `Limit` barriers)
/// 3. Cost-based join build-side ordering
/// 4. Top-down projection pushdown with bottom-up physical column index remapping
pub fn optimize_plan<'id, A: Allocator>(
    logical: &LogicalPlan<'id>,
    alloc: &BrandedAlloc<'id, A>,
) -> OptimizedPlan<'id> {
    let logical_text = logical.format_tree_in(alloc);
    let mut plan = logical.clone_in(alloc);
    let mut stats = OptStats::default();

    if let Some(root) = plan.root {
        // Pass 1: Constant folding & pure filter fusion.
        let r1 = fold_and_fuse(&mut plan, root, &mut stats, alloc);
        plan.set_root(r1);

        // Pass 2: Predicate pushdown for `Purity::Pure` predicates + post-pushdown fusion.
        let r2 = push_predicates(&mut plan, r1, &mut stats, alloc);
        let r2_fused = fold_and_fuse(&mut plan, r2, &mut stats, alloc);
        plan.set_root(r2_fused);

        // Pass 3: Cost-based join build-side ordering.
        let _ = order_join_build_sides(&mut plan, r2_fused, &mut stats);

        // Pass 4: Projection pushdown + physical column index remapping.
        let root_w = plan.output_width(r2_fused);
        let mut req = UnmanagedVec::with_capacity_in(alloc, root_w);
        for c in 0..root_w {
            req.push(alloc, c);
        }
        let (r4, remap) = push_projections(&mut plan, r2_fused, req.as_slice(), &mut stats, alloc);
        req.free(alloc);
        remap.free(alloc);
        plan.set_root(r4);
    }

    OptimizedPlan { logical_text, plan, opt_stats: stats }
}

// --- Optimizer Pass 1: Constant Folding & Filter Fusion ---

fn const_fold_expr<'id, A: Allocator>(
    plan: &mut LogicalPlan<'id>,
    id: ExprId,
    stats: &mut OptStats,
    alloc: &BrandedAlloc<'id, A>,
) -> ExprId {
    let node = match plan.expr(id) {
        Some(n) => n.clone_in(alloc),
        None => return id,
    };
    let folded = match node {
        ExprNode::Not(a) => {
            let fa = const_fold_expr(plan, a, stats, alloc);
            match plan.expr(fa) {
                Some(ExprNode::LitBool(b)) => {
                    stats.constant_folded += 1;
                    plan.lit_bool(!*b, alloc)
                }
                _ => plan.not(fa, alloc),
            }
        }
        ExprNode::And(a, b) => {
            let fa = const_fold_expr(plan, a, stats, alloc);
            let fb = const_fold_expr(plan, b, stats, alloc);
            match (plan.expr(fa), plan.expr(fb)) {
                (Some(ExprNode::LitBool(false)), _) | (_, Some(ExprNode::LitBool(false))) => {
                    stats.constant_folded += 1;
                    plan.lit_bool(false, alloc)
                }
                (Some(ExprNode::LitBool(true)), _) => {
                    stats.constant_folded += 1;
                    fb
                }
                (_, Some(ExprNode::LitBool(true))) => {
                    stats.constant_folded += 1;
                    fa
                }
                _ => plan.and(fa, fb, alloc),
            }
        }
        ExprNode::Or(a, b) => {
            let fa = const_fold_expr(plan, a, stats, alloc);
            let fb = const_fold_expr(plan, b, stats, alloc);
            match (plan.expr(fa), plan.expr(fb)) {
                (Some(ExprNode::LitBool(true)), _) | (_, Some(ExprNode::LitBool(true))) => {
                    stats.constant_folded += 1;
                    plan.lit_bool(true, alloc)
                }
                (Some(ExprNode::LitBool(false)), _) => {
                    stats.constant_folded += 1;
                    fb
                }
                (_, Some(ExprNode::LitBool(false))) => {
                    stats.constant_folded += 1;
                    fa
                }
                _ => plan.or(fa, fb, alloc),
            }
        }
        ExprNode::Cmp { op, lhs, rhs } => {
            let fl = const_fold_expr(plan, lhs, stats, alloc);
            let fr = const_fold_expr(plan, rhs, stats, alloc);
            if let (Some(lv), Some(rv)) = (expr_as_const_scalar(plan, fl), expr_as_const_scalar(plan, fr)) {
                stats.constant_folded += 1;
                plan.lit_bool(eval_cmp_op(op, lv, rv), alloc)
            } else {
                plan.cmp(op, fl, fr, alloc)
            }
        }
        ExprNode::Arith { op, lhs, rhs } => {
            let fl = const_fold_expr(plan, lhs, stats, alloc);
            let fr = const_fold_expr(plan, rhs, stats, alloc);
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
                        plan.lit_int(v, alloc)
                    } else {
                        plan.arith(op, fl, fr, alloc)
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
                    plan.lit_float(res, alloc)
                }
                _ => plan.arith(op, fl, fr, alloc),
            }
        }
        ExprNode::IsNull(a) => {
            let fa = const_fold_expr(plan, a, stats, alloc);
            if let Some(sv) = expr_as_const_scalar(plan, fa) {
                stats.constant_folded += 1;
                plan.lit_bool(matches!(sv, ScalarRef::Null), alloc)
            } else {
                plan.is_null(fa, alloc)
            }
        }
        ExprNode::StrContains { haystack, needle } => {
            let fh = const_fold_expr(plan, haystack, stats, alloc);
            let res = if let Some(ScalarRef::Str(s)) = expr_as_const_scalar(plan, fh) {
                let matched = s.contains(needle.as_str());
                stats.constant_folded += 1;
                plan.lit_bool(matched, alloc)
            } else {
                plan.str_contains(fh, needle.as_str(), alloc)
            };
            needle.free(alloc);
            res
        }
        ExprNode::StrStartsWith { haystack, prefix } => {
            let fh = const_fold_expr(plan, haystack, stats, alloc);
            let res = if let Some(ScalarRef::Str(s)) = expr_as_const_scalar(plan, fh) {
                let matched = s.starts_with(prefix.as_str());
                stats.constant_folded += 1;
                plan.lit_bool(matched, alloc)
            } else {
                plan.str_starts_with(fh, prefix.as_str(), alloc)
            };
            prefix.free(alloc);
            res
        }
        other => {
            other.free(alloc);
            id
        }
    };
    folded
}

fn expr_as_const_scalar<'a>(plan: &'a LogicalPlan<'_>, id: ExprId) -> Option<ScalarRef<'a>> {
    match plan.expr(id)? {
        ExprNode::LitInt(v) => Some(ScalarRef::Int64(*v)),
        ExprNode::LitFloat(v) => Some(ScalarRef::Float64(*v)),
        ExprNode::LitBool(b) => Some(ScalarRef::Bool(*b)),
        ExprNode::LitStr(s) => Some(ScalarRef::Str(s.as_str())),
        ExprNode::LitNull => Some(ScalarRef::Null),
        _ => None,
    }
}

fn fold_and_fuse<'id, A: Allocator>(
    plan: &mut LogicalPlan<'id>,
    id: PlanId,
    stats: &mut OptStats,
    alloc: &BrandedAlloc<'id, A>,
) -> PlanId {
    let op = match plan.node(id) {
        Some(n) => n.clone_in(alloc),
        None => return id,
    };
    match op {
        PlanOp::Empty { schema } => {
            schema.free_elements_with(alloc);
            id
        }
        PlanOp::Scan { table, projected_cols, schema, .. } => {
            table.free(alloc);
            if let Some(p) = projected_cols {
                p.free(alloc);
            }
            schema.free_elements_with(alloc);
            id
        }
        PlanOp::Filter { input, pred } => {
            let child = fold_and_fuse(plan, input, stats, alloc);
            if matches!(plan.node(child), Some(PlanOp::Empty { .. })) {
                return child;
            }
            if pred.purity == Purity::Opaque {
                return plan.push_node(PlanOp::Filter { input: child, pred }, alloc);
            }
            let folded_expr = const_fold_expr(plan, pred.expr, stats, alloc);
            if let Some(ExprNode::LitBool(true)) = plan.expr(folded_expr) {
                return child;
            }
            if let Some(ExprNode::LitBool(false)) = plan.expr(folded_expr) {
                let schema = plan.output_schema_in(child, alloc);
                return plan.push_node(PlanOp::Empty { schema }, alloc);
            }
            // Fuse stacked Pure Filter(Filter(inner, p1), p2) into Filter(inner, p1 && p2).
            if let Some(PlanOp::Filter { input: grand, pred: inner_pred }) = plan.node(child)
                && inner_pred.purity == Purity::Pure
            {
                let grand_id = *grand;
                let inner_expr = inner_pred.expr;
                let fused = plan.and(inner_expr, folded_expr, alloc);
                let fused = const_fold_expr(plan, fused, stats, alloc);
                stats.fused_passes += 1;
                return plan.push_node(
                    PlanOp::Filter { input: grand_id, pred: PurePred::pure(fused) },
                    alloc,
                );
            }
            plan.push_node(
                PlanOp::Filter { input: child, pred: PurePred::pure(folded_expr) },
                alloc,
            )
        }
        PlanOp::Project { input, cols } => {
            let child = fold_and_fuse(plan, input, stats, alloc);
            if matches!(plan.node(child), Some(PlanOp::Empty { .. })) {
                let child_schema = plan.output_schema_in(child, alloc);
                let mut proj_schema = UnmanagedVec::with_capacity_in(alloc, cols.len());
                for &c in cols.iter() {
                    let name = child_schema.as_slice().get(c).map_or("?", UnmanagedString::as_str);
                    proj_schema.push(alloc, UnmanagedString::from_str_in(alloc, name));
                }
                child_schema.free_elements_with(alloc);
                cols.free(alloc);
                return plan.push_node(PlanOp::Empty { schema: proj_schema }, alloc);
            }
            plan.push_node(PlanOp::Project { input: child, cols }, alloc)
        }
        PlanOp::GroupAgg { input, keys, aggs } => {
            let child = fold_and_fuse(plan, input, stats, alloc);
            plan.push_node(PlanOp::GroupAgg { input: child, keys, aggs }, alloc)
        }
        PlanOp::HashJoin { left, right, left_key, right_key, build_side } => {
            let nl = fold_and_fuse(plan, left, stats, alloc);
            let nr = fold_and_fuse(plan, right, stats, alloc);
            if matches!(plan.node(nl), Some(PlanOp::Empty { .. }))
                || matches!(plan.node(nr), Some(PlanOp::Empty { .. }))
            {
                let ls = plan.output_schema_in(nl, alloc);
                let rs = plan.output_schema_in(nr, alloc);
                let mut merged = UnmanagedVec::with_capacity_in(alloc, ls.len() + rs.len());
                for s in ls.iter() {
                    merged.push(alloc, s.clone_in(alloc));
                }
                for s in rs.iter() {
                    merged.push(alloc, s.clone_in(alloc));
                }
                ls.free_elements_with(alloc);
                rs.free_elements_with(alloc);
                return plan.push_node(PlanOp::Empty { schema: merged }, alloc);
            }
            plan.push_node(
                PlanOp::HashJoin { left: nl, right: nr, left_key, right_key, build_side },
                alloc,
            )
        }
        PlanOp::Sort { input, col, desc } => {
            let child = fold_and_fuse(plan, input, stats, alloc);
            if matches!(plan.node(child), Some(PlanOp::Empty { .. })) {
                return child;
            }
            plan.push_node(PlanOp::Sort { input: child, col, desc }, alloc)
        }
        PlanOp::Limit { input, n } => {
            let child = fold_and_fuse(plan, input, stats, alloc);
            if n == 0 || matches!(plan.node(child), Some(PlanOp::Empty { .. })) {
                let schema = plan.output_schema_in(child, alloc);
                return plan.push_node(PlanOp::Empty { schema }, alloc);
            }
            plan.push_node(PlanOp::Limit { input: child, n }, alloc)
        }
    }
}

// --- Optimizer Pass 2: Pure Predicate Pushdown ---

fn push_predicates<'id, A: Allocator>(
    plan: &mut LogicalPlan<'id>,
    id: PlanId,
    stats: &mut OptStats,
    alloc: &BrandedAlloc<'id, A>,
) -> PlanId {
    let op = match plan.node(id) {
        Some(n) => n.clone_in(alloc),
        None => return id,
    };
    match op {
        PlanOp::Empty { schema } => {
            schema.free_elements_with(alloc);
            id
        }
        PlanOp::Scan { table, projected_cols, schema, .. } => {
            table.free(alloc);
            if let Some(p) = projected_cols {
                p.free(alloc);
            }
            schema.free_elements_with(alloc);
            id
        }
        PlanOp::Filter { input, pred } => {
            if pred.purity == Purity::Opaque {
                // Opaque barrier: optimize child subtree independently, NEVER push `pred` below!
                let child = push_predicates(plan, input, stats, alloc);
                return plan.push_node(PlanOp::Filter { input: child, pred }, alloc);
            }
            // Split pure predicate into conjuncts and push each down as far as legally possible.
            let mut conjuncts = UnmanagedVec::new();
            split_conjuncts(plan, pred.expr, &mut conjuncts, alloc);
            let mut cur_child = push_predicates(plan, input, stats, alloc);
            let mut remaining = UnmanagedVec::new();

            for &conj in conjuncts.iter() {
                match try_push_one_pure_pred(plan, cur_child, conj, stats, alloc) {
                    Some(pushed) => cur_child = pushed,
                    None => remaining.push(alloc, conj),
                }
            }
            conjuncts.free(alloc);

            let out = if remaining.is_empty() {
                cur_child
            } else {
                let combined = combine_conjuncts(plan, remaining.as_slice(), alloc);
                plan.push_node(
                    PlanOp::Filter { input: cur_child, pred: PurePred::pure(combined) },
                    alloc,
                )
            };
            remaining.free(alloc);
            out
        }
        PlanOp::Project { input, cols } => {
            let child = push_predicates(plan, input, stats, alloc);
            plan.push_node(PlanOp::Project { input: child, cols }, alloc)
        }
        PlanOp::GroupAgg { input, keys, aggs } => {
            let child = push_predicates(plan, input, stats, alloc);
            plan.push_node(PlanOp::GroupAgg { input: child, keys, aggs }, alloc)
        }
        PlanOp::HashJoin { left, right, left_key, right_key, build_side } => {
            let nl = push_predicates(plan, left, stats, alloc);
            let nr = push_predicates(plan, right, stats, alloc);
            plan.push_node(
                PlanOp::HashJoin { left: nl, right: nr, left_key, right_key, build_side },
                alloc,
            )
        }
        PlanOp::Sort { input, col, desc } => {
            let child = push_predicates(plan, input, stats, alloc);
            plan.push_node(PlanOp::Sort { input: child, col, desc }, alloc)
        }
        PlanOp::Limit { input, n } => {
            let child = push_predicates(plan, input, stats, alloc);
            plan.push_node(PlanOp::Limit { input: child, n }, alloc)
        }
    }
}

/// Attempt to push a single pure conjunct `pred_expr` down through `target` (recursively).
fn try_push_one_pure_pred<'id, A: Allocator>(
    plan: &mut LogicalPlan<'id>,
    target: PlanId,
    pred_expr: ExprId,
    stats: &mut OptStats,
    alloc: &BrandedAlloc<'id, A>,
) -> Option<PlanId> {
    let op = plan.node(target)?.clone_in(alloc);
    match op {
        PlanOp::Project { input, cols } => {
            // Remap Col(i) -> Col(cols[i]) and push below Project!
            let Some(remapped) = remap_expr_via_slice(plan, pred_expr, cols.as_slice(), alloc) else {
                cols.free(alloc);
                return None;
            };
            stats.predicates_pushed += 1;
            let new_child = match try_push_one_pure_pred(plan, input, remapped, stats, alloc) {
                Some(deeper) => deeper,
                None => plan.push_node(
                    PlanOp::Filter { input, pred: PurePred::pure(remapped) },
                    alloc,
                ),
            };
            Some(plan.push_node(PlanOp::Project { input: new_child, cols }, alloc))
        }
        PlanOp::Sort { input, col, desc } => {
            stats.predicates_pushed += 1;
            let new_child = match try_push_one_pure_pred(plan, input, pred_expr, stats, alloc) {
                Some(deeper) => deeper,
                None => plan.push_node(
                    PlanOp::Filter { input, pred: PurePred::pure(pred_expr) },
                    alloc,
                ),
            };
            Some(plan.push_node(PlanOp::Sort { input: new_child, col, desc }, alloc))
        }
        PlanOp::HashJoin { left, right, left_key, right_key, build_side } => {
            let left_w = plan.output_width(left);
            let mut refs = UnmanagedVec::new();
            collect_expr_cols(plan, pred_expr, &mut refs, alloc);
            let all_left = !refs.is_empty() && refs.iter().all(|&c| c < left_w);
            let all_right = !refs.is_empty() && refs.iter().all(|&c| c >= left_w);
            refs.free(alloc);

            if all_left {
                stats.predicates_pushed += 1;
                let new_left = match try_push_one_pure_pred(plan, left, pred_expr, stats, alloc) {
                    Some(deeper) => deeper,
                    None => plan.push_node(
                        PlanOp::Filter { input: left, pred: PurePred::pure(pred_expr) },
                        alloc,
                    ),
                };
                Some(plan.push_node(
                    PlanOp::HashJoin { left: new_left, right, left_key, right_key, build_side },
                    alloc,
                ))
            } else if all_right {
                let shifted = shift_expr_cols_down(plan, pred_expr, left_w, alloc)?;
                stats.predicates_pushed += 1;
                let new_right = match try_push_one_pure_pred(plan, right, shifted, stats, alloc) {
                    Some(deeper) => deeper,
                    None => plan.push_node(
                        PlanOp::Filter { input: right, pred: PurePred::pure(shifted) },
                        alloc,
                    ),
                };
                Some(plan.push_node(
                    PlanOp::HashJoin { left, right: new_right, left_key, right_key, build_side },
                    alloc,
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
            if let Some(deeper) = try_push_one_pure_pred(plan, input, pred_expr, stats, alloc) {
                Some(plan.push_node(PlanOp::Filter { input: deeper, pred: child_pred }, alloc))
            } else {
                None
            }
        }
        PlanOp::GroupAgg { input, keys, aggs } => {
            // Only push predicates referencing exclusively group keys `0..keys.len()`.
            let mut refs = UnmanagedVec::new();
            collect_expr_cols(plan, pred_expr, &mut refs, alloc);
            let keys_only = !refs.is_empty() && refs.iter().all(|&c| c < keys.len());
            refs.free(alloc);
            if !keys_only {
                keys.free(alloc);
                aggs.free_elements_with(alloc);
                return None;
            }
            let Some(remapped) = remap_expr_via_slice(plan, pred_expr, keys.as_slice(), alloc) else {
                keys.free(alloc);
                aggs.free_elements_with(alloc);
                return None;
            };
            stats.predicates_pushed += 1;
            let new_child = match try_push_one_pure_pred(plan, input, remapped, stats, alloc) {
                Some(deeper) => deeper,
                None => plan.push_node(
                    PlanOp::Filter { input, pred: PurePred::pure(remapped) },
                    alloc,
                ),
            };
            Some(plan.push_node(PlanOp::GroupAgg { input: new_child, keys, aggs }, alloc))
        }
        // NEVER push past Limit, Scan, or Empty.
        PlanOp::Limit { .. } => None,
        PlanOp::Scan { table, projected_cols, schema, .. } => {
            table.free(alloc);
            if let Some(p) = projected_cols {
                p.free(alloc);
            }
            schema.free_elements_with(alloc);
            None
        }
        PlanOp::Empty { schema } => {
            schema.free_elements_with(alloc);
            None
        }
    }
}

fn split_conjuncts<'id, A: Allocator>(
    plan: &LogicalPlan<'id>,
    id: ExprId,
    out: &mut UnmanagedVec<'id, ExprId>,
    alloc: &BrandedAlloc<'id, A>,
) {
    if let Some(ExprNode::And(a, b)) = plan.expr(id) {
        split_conjuncts(plan, *a, out, alloc);
        split_conjuncts(plan, *b, out, alloc);
    } else {
        out.push(alloc, id);
    }
}

fn combine_conjuncts<'id, A: Allocator>(
    plan: &mut LogicalPlan<'id>,
    items: &[ExprId],
    alloc: &BrandedAlloc<'id, A>,
) -> ExprId {
    let mut acc = items[0];
    for &item in &items[1..] {
        acc = plan.and(acc, item, alloc);
    }
    acc
}

fn collect_expr_cols<'id, A: Allocator>(
    plan: &LogicalPlan<'id>,
    id: ExprId,
    out: &mut UnmanagedVec<'id, usize>,
    alloc: &BrandedAlloc<'id, A>,
) {
    let Some(e) = plan.expr(id) else { return };
    match e {
        ExprNode::Col(c) => {
            if !out.iter().any(|&x| x == *c) {
                out.push(alloc, *c);
            }
        }
        ExprNode::Cmp { lhs, rhs, .. }
        | ExprNode::And(lhs, rhs)
        | ExprNode::Or(lhs, rhs)
        | ExprNode::Arith { lhs, rhs, .. } => {
            collect_expr_cols(plan, *lhs, out, alloc);
            collect_expr_cols(plan, *rhs, out, alloc);
        }
        ExprNode::Not(a)
        | ExprNode::IsNull(a)
        | ExprNode::StrContains { haystack: a, .. }
        | ExprNode::StrStartsWith { haystack: a, .. } => {
            collect_expr_cols(plan, *a, out, alloc);
        }
        ExprNode::LitInt(_)
        | ExprNode::LitFloat(_)
        | ExprNode::LitBool(_)
        | ExprNode::LitStr(_)
        | ExprNode::LitNull => {}
    }
}

fn remap_expr_via_slice<'id, A: Allocator>(
    plan: &mut LogicalPlan<'id>,
    id: ExprId,
    map: &[usize],
    alloc: &BrandedAlloc<'id, A>,
) -> Option<ExprId> {
    let e = plan.expr(id)?.clone_in(alloc);
    let res = match e {
        ExprNode::Col(c) => {
            let mapped = *map.get(c)?;
            Some(plan.col(mapped, alloc))
        }
        ExprNode::Cmp { op, lhs, rhs } => {
            let nl = remap_expr_via_slice(plan, lhs, map, alloc)?;
            let nr = remap_expr_via_slice(plan, rhs, map, alloc)?;
            Some(plan.cmp(op, nl, nr, alloc))
        }
        ExprNode::And(a, b) => {
            let na = remap_expr_via_slice(plan, a, map, alloc)?;
            let nb = remap_expr_via_slice(plan, b, map, alloc)?;
            Some(plan.and(na, nb, alloc))
        }
        ExprNode::Or(a, b) => {
            let na = remap_expr_via_slice(plan, a, map, alloc)?;
            let nb = remap_expr_via_slice(plan, b, map, alloc)?;
            Some(plan.or(na, nb, alloc))
        }
        ExprNode::Not(a) => {
            let na = remap_expr_via_slice(plan, a, map, alloc)?;
            Some(plan.not(na, alloc))
        }
        ExprNode::Arith { op, lhs, rhs } => {
            let nl = remap_expr_via_slice(plan, lhs, map, alloc)?;
            let nr = remap_expr_via_slice(plan, rhs, map, alloc)?;
            Some(plan.arith(op, nl, nr, alloc))
        }
        ExprNode::IsNull(a) => {
            let na = remap_expr_via_slice(plan, a, map, alloc)?;
            Some(plan.is_null(na, alloc))
        }
        ExprNode::StrContains { haystack, needle } => {
            let nh = remap_expr_via_slice(plan, haystack, map, alloc);
            let out = nh.map(|h| plan.str_contains(h, needle.as_str(), alloc));
            needle.free(alloc);
            out
        }
        ExprNode::StrStartsWith { haystack, prefix } => {
            let nh = remap_expr_via_slice(plan, haystack, map, alloc);
            let out = nh.map(|h| plan.str_starts_with(h, prefix.as_str(), alloc));
            prefix.free(alloc);
            out
        }
        other => {
            other.free(alloc);
            Some(id)
        }
    };
    res
}

fn shift_expr_cols_down<'id, A: Allocator>(
    plan: &mut LogicalPlan<'id>,
    id: ExprId,
    offset: usize,
    alloc: &BrandedAlloc<'id, A>,
) -> Option<ExprId> {
    let e = plan.expr(id)?.clone_in(alloc);
    match e {
        ExprNode::Col(c) => {
            let shifted = c.checked_sub(offset)?;
            Some(plan.col(shifted, alloc))
        }
        ExprNode::Cmp { op, lhs, rhs } => {
            let nl = shift_expr_cols_down(plan, lhs, offset, alloc)?;
            let nr = shift_expr_cols_down(plan, rhs, offset, alloc)?;
            Some(plan.cmp(op, nl, nr, alloc))
        }
        ExprNode::And(a, b) => {
            let na = shift_expr_cols_down(plan, a, offset, alloc)?;
            let nb = shift_expr_cols_down(plan, b, offset, alloc)?;
            Some(plan.and(na, nb, alloc))
        }
        ExprNode::Or(a, b) => {
            let na = shift_expr_cols_down(plan, a, offset, alloc)?;
            let nb = shift_expr_cols_down(plan, b, offset, alloc)?;
            Some(plan.or(na, nb, alloc))
        }
        ExprNode::Not(a) => {
            let na = shift_expr_cols_down(plan, a, offset, alloc)?;
            Some(plan.not(na, alloc))
        }
        ExprNode::Arith { op, lhs, rhs } => {
            let nl = shift_expr_cols_down(plan, lhs, offset, alloc)?;
            let nr = shift_expr_cols_down(plan, rhs, offset, alloc)?;
            Some(plan.arith(op, nl, nr, alloc))
        }
        ExprNode::IsNull(a) => {
            let na = shift_expr_cols_down(plan, a, offset, alloc)?;
            Some(plan.is_null(na, alloc))
        }
        ExprNode::StrContains { haystack, needle } => {
            let nh = shift_expr_cols_down(plan, haystack, offset, alloc);
            let out = nh.map(|h| plan.str_contains(h, needle.as_str(), alloc));
            needle.free(alloc);
            out
        }
        ExprNode::StrStartsWith { haystack, prefix } => {
            let nh = shift_expr_cols_down(plan, haystack, offset, alloc);
            let out = nh.map(|h| plan.str_starts_with(h, prefix.as_str(), alloc));
            prefix.free(alloc);
            out
        }
        other => {
            other.free(alloc);
            Some(id)
        }
    }
}

fn remap_expr_via_option<'id, A: Allocator>(
    plan: &mut LogicalPlan<'id>,
    id: ExprId,
    map: &[Option<usize>],
    alloc: &BrandedAlloc<'id, A>,
) -> ExprId {
    let Some(e) = plan.expr(id).map(|n| n.clone_in(alloc)) else {
        return id;
    };
    match e {
        ExprNode::Col(c) => {
            let mapped = map.get(c).copied().flatten().unwrap_or(c);
            plan.col(mapped, alloc)
        }
        ExprNode::Cmp { op, lhs, rhs } => {
            let nl = remap_expr_via_option(plan, lhs, map, alloc);
            let nr = remap_expr_via_option(plan, rhs, map, alloc);
            plan.cmp(op, nl, nr, alloc)
        }
        ExprNode::And(a, b) => {
            let na = remap_expr_via_option(plan, a, map, alloc);
            let nb = remap_expr_via_option(plan, b, map, alloc);
            plan.and(na, nb, alloc)
        }
        ExprNode::Or(a, b) => {
            let na = remap_expr_via_option(plan, a, map, alloc);
            let nb = remap_expr_via_option(plan, b, map, alloc);
            plan.or(na, nb, alloc)
        }
        ExprNode::Not(a) => {
            let na = remap_expr_via_option(plan, a, map, alloc);
            plan.not(na, alloc)
        }
        ExprNode::Arith { op, lhs, rhs } => {
            let nl = remap_expr_via_option(plan, lhs, map, alloc);
            let nr = remap_expr_via_option(plan, rhs, map, alloc);
            plan.arith(op, nl, nr, alloc)
        }
        ExprNode::IsNull(a) => {
            let na = remap_expr_via_option(plan, a, map, alloc);
            plan.is_null(na, alloc)
        }
        ExprNode::StrContains { haystack, needle } => {
            let nh = remap_expr_via_option(plan, haystack, map, alloc);
            let out = plan.str_contains(nh, needle.as_str(), alloc);
            needle.free(alloc);
            out
        }
        ExprNode::StrStartsWith { haystack, prefix } => {
            let nh = remap_expr_via_option(plan, haystack, map, alloc);
            let out = plan.str_starts_with(nh, prefix.as_str(), alloc);
            prefix.free(alloc);
            out
        }
        other => {
            other.free(alloc);
            id
        }
    }
}

// --- Optimizer Pass 3: Cost-Based Join Build-Side Ordering ---

fn order_join_build_sides(plan: &mut LogicalPlan<'_>, id: PlanId, stats: &mut OptStats) -> usize {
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
                _ => c,
            }
        }
        Step::Join(left, right, prev) => {
            let est_l = order_join_build_sides(plan, left, stats);
            let est_r = order_join_build_sides(plan, right, stats);
            let chosen = if est_l <= est_r { JoinBuildSide::Left } else { JoinBuildSide::Right };
            if chosen != prev {
                stats.join_build_swaps += 1;
            }
            if let Some(PlanOp::HashJoin { build_side, .. }) = plan.nodes.get_mut(id.0) {
                *build_side = chosen;
            }
            est_l.min(est_r)
        }
    }
}

// --- Optimizer Pass 4: Projection Pushdown + Physical Column Index Remapping ---

fn push_projections<'id, A: Allocator>(
    plan: &mut LogicalPlan<'id>,
    id: PlanId,
    required_out: &[usize],
    stats: &mut OptStats,
    alloc: &BrandedAlloc<'id, A>,
) -> (PlanId, UnmanagedVec<'id, Option<usize>>) {
    let op = match plan.node(id) {
        Some(n) => n.clone_in(alloc),
        None => return (id, UnmanagedVec::new()),
    };
    match op {
        PlanOp::Empty { schema } => {
            let width = schema.len();
            let mut remap = UnmanagedVec::with_capacity_in(alloc, width);
            for i in 0..width {
                remap.push(alloc, Some(i));
            }
            schema.free_elements_with(alloc);
            (id, remap)
        }
        PlanOp::Scan { table, total_cols, projected_cols, est_rows, schema } => {
            let mut kept = UnmanagedVec::with_capacity_in(alloc, required_out.len());
            if let Some(existing) = projected_cols {
                for &c in required_out {
                    if let Some(&src_col) = existing.as_slice().get(c)
                        && src_col < total_cols
                        && !kept.iter().any(|&x| x == src_col)
                    {
                        kept.push(alloc, src_col);
                    }
                }
                kept.as_mut_slice().sort_unstable();
                let mut remap = UnmanagedVec::with_capacity_in(alloc, existing.len());
                for &orig_src in existing.iter() {
                    let new_pos = kept.iter().position(|&x| x == orig_src);
                    remap.push(alloc, new_pos);
                }
                let pruned = existing.len().saturating_sub(kept.len());
                stats.projections_pruned += pruned;
                existing.free(alloc);
                let new_id = plan.push_node(
                    PlanOp::Scan {
                        table,
                        total_cols,
                        projected_cols: Some(kept),
                        est_rows,
                        schema,
                    },
                    alloc,
                );
                return (new_id, remap);
            }
            for &c in required_out {
                if c < total_cols && !kept.iter().any(|&x| x == c) {
                    kept.push(alloc, c);
                }
            }
            kept.as_mut_slice().sort_unstable();
            let pruned = total_cols.saturating_sub(kept.len());
            stats.projections_pruned += pruned;

            let mut remap = UnmanagedVec::with_capacity_in(alloc, total_cols);
            remap.resize(alloc, total_cols, None);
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
                alloc,
            );
            (new_id, remap)
        }
        PlanOp::Filter { input, pred } => {
            let mut req = UnmanagedVec::with_capacity_in(alloc, required_out.len());
            for &c in required_out {
                if !req.iter().any(|&x| x == c) {
                    req.push(alloc, c);
                }
            }
            collect_expr_cols(plan, pred.expr, &mut req, alloc);
            let (new_child, remap) = push_projections(plan, input, req.as_slice(), stats, alloc);
            req.free(alloc);
            let new_expr = remap_expr_via_option(plan, pred.expr, remap.as_slice(), alloc);
            let new_id = plan.push_node(
                PlanOp::Filter {
                    input: new_child,
                    pred: PurePred { expr: new_expr, purity: pred.purity },
                },
                alloc,
            );
            (new_id, remap)
        }
        PlanOp::Sort { input, col, desc } => {
            let mut req = UnmanagedVec::with_capacity_in(alloc, required_out.len() + 1);
            for &c in required_out {
                if !req.iter().any(|&x| x == c) {
                    req.push(alloc, c);
                }
            }
            if !req.iter().any(|&x| x == col) {
                req.push(alloc, col);
            }
            let (new_child, remap) = push_projections(plan, input, req.as_slice(), stats, alloc);
            req.free(alloc);
            let new_col = remap.as_slice().get(col).copied().flatten().unwrap_or(usize::MAX);
            let new_id = plan.push_node(PlanOp::Sort { input: new_child, col: new_col, desc }, alloc);
            (new_id, remap)
        }
        PlanOp::Limit { input, n } => {
            let (new_child, remap) = push_projections(plan, input, required_out, stats, alloc);
            let new_id = plan.push_node(PlanOp::Limit { input: new_child, n }, alloc);
            (new_id, remap)
        }
        PlanOp::Project { input, cols } => {
            let mut child_req = UnmanagedVec::with_capacity_in(alloc, cols.len());
            for &out_idx in required_out {
                if let Some(&src_col) = cols.as_slice().get(out_idx)
                    && !child_req.iter().any(|&x| x == src_col)
                {
                    child_req.push(alloc, src_col);
                }
            }
            let (new_child, child_remap) =
                push_projections(plan, input, child_req.as_slice(), stats, alloc);
            child_req.free(alloc);

            let out_len = cols.len();
            let mut new_cols = UnmanagedVec::with_capacity_in(alloc, out_len);
            let mut my_remap = UnmanagedVec::with_capacity_in(alloc, out_len);
            let mut compact_pos = 0usize;
            for (out_idx, &old_src) in cols.iter().enumerate() {
                if required_out.contains(&out_idx) {
                    let mapped = child_remap.as_slice().get(old_src).copied().flatten().unwrap_or(usize::MAX);
                    new_cols.push(alloc, mapped);
                    my_remap.push(alloc, Some(compact_pos));
                    compact_pos += 1;
                } else {
                    my_remap.push(alloc, None);
                }
            }
            cols.free(alloc);
            child_remap.free(alloc);

            let new_id = plan.push_node(PlanOp::Project { input: new_child, cols: new_cols }, alloc);
            (new_id, my_remap)
        }
        PlanOp::GroupAgg { input, keys, aggs } => {
            let mut child_req = UnmanagedVec::with_capacity_in(alloc, keys.len() + aggs.len());
            for &k in keys.iter() {
                if !child_req.iter().any(|&x| x == k) {
                    child_req.push(alloc, k);
                }
            }
            for a in aggs.iter() {
                if !child_req.iter().any(|&x| x == a.col) {
                    child_req.push(alloc, a.col);
                }
            }
            let (new_child, child_remap) =
                push_projections(plan, input, child_req.as_slice(), stats, alloc);
            child_req.free(alloc);

            let mut new_keys = UnmanagedVec::with_capacity_in(alloc, keys.len());
            for &k in keys.iter() {
                let mapped = child_remap.as_slice().get(k).copied().flatten().unwrap_or(usize::MAX);
                new_keys.push(alloc, mapped);
            }
            let mut new_aggs = UnmanagedVec::with_capacity_in(alloc, aggs.len());
            for a in aggs.iter() {
                let mapped = child_remap.as_slice().get(a.col).copied().flatten().unwrap_or(usize::MAX);
                new_aggs.push(
                    alloc,
                    AggSpec { op: a.op, col: mapped, alias: a.alias.clone_in(alloc) },
                );
            }
            let out_w = keys.len() + aggs.len();
            keys.free(alloc);
            aggs.free_elements_with(alloc);
            child_remap.free(alloc);

            let mut my_remap = UnmanagedVec::with_capacity_in(alloc, out_w);
            for i in 0..out_w {
                my_remap.push(alloc, Some(i));
            }
            let new_id = plan.push_node(
                PlanOp::GroupAgg { input: new_child, keys: new_keys, aggs: new_aggs },
                alloc,
            );
            (new_id, my_remap)
        }
        PlanOp::HashJoin { left, right, left_key, right_key, build_side } => {
            let old_left_w = plan.output_width(left);
            let mut req_l = UnmanagedVec::new();
            let mut req_r = UnmanagedVec::new();
            req_l.push(alloc, left_key);
            req_r.push(alloc, right_key);
            for &c in required_out {
                if c < old_left_w {
                    if !req_l.iter().any(|&x| x == c) {
                        req_l.push(alloc, c);
                    }
                } else {
                    let rc = c - old_left_w;
                    if !req_r.iter().any(|&x| x == rc) {
                        req_r.push(alloc, rc);
                    }
                }
            }
            let (new_l, remap_l) = push_projections(plan, left, req_l.as_slice(), stats, alloc);
            let (new_r, remap_r) = push_projections(plan, right, req_r.as_slice(), stats, alloc);
            req_l.free(alloc);
            req_r.free(alloc);

            let new_left_key = remap_l.as_slice().get(left_key).copied().flatten().unwrap_or(usize::MAX);
            let new_right_key = remap_r.as_slice().get(right_key).copied().flatten().unwrap_or(usize::MAX);
            let new_left_w = plan.output_width(new_l);

            let mut my_remap = UnmanagedVec::with_capacity_in(alloc, remap_l.len() + remap_r.len());
            for &m in remap_l.iter() {
                my_remap.push(alloc, m);
            }
            for &m in remap_r.iter() {
                my_remap.push(alloc, m.map(|r| new_left_w + r));
            }
            remap_l.free(alloc);
            remap_r.free(alloc);

            let new_id = plan.push_node(
                PlanOp::HashJoin {
                    left: new_l,
                    right: new_r,
                    left_key: new_left_key,
                    right_key: new_right_key,
                    build_side,
                },
                alloc,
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
pub struct ExecResult<'id> {
    pub frame: DataFrame<'id>,
    pub stats: ExecStats,
}

impl<'id> ExecResult<'id> {
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.frame.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for ExecResult<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Execute an [`OptimizedPlan`] over named source [`DataFrame`]s.
pub fn execute<'id, A: Allocator>(
    optimized: &OptimizedPlan<'id>,
    tables: &[(&str, &DataFrame<'id>)],
    alloc: &BrandedAlloc<'id, A>,
) -> Result<ExecResult<'id>, FrameError<'id>> {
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
    let frame = exec_node(&optimized.plan, root, tables, &mut stats, alloc)?;
    Ok(ExecResult { frame, stats })
}

/// Execute an unoptimized [`LogicalPlan`] directly (useful for Rule 23 causal before/after proofs).
pub fn execute_unoptimized<'id, A: Allocator>(
    logical: &LogicalPlan<'id>,
    tables: &[(&str, &DataFrame<'id>)],
    alloc: &BrandedAlloc<'id, A>,
) -> Result<ExecResult<'id>, FrameError<'id>> {
    let mut stats = ExecStats::default();
    let Some(root) = logical.root() else {
        return Ok(ExecResult { frame: DataFrame::new(), stats });
    };
    let frame = exec_node(logical, root, tables, &mut stats, alloc)?;
    Ok(ExecResult { frame, stats })
}

fn exec_node<'id, A: Allocator>(
    plan: &LogicalPlan<'id>,
    id: PlanId,
    tables: &[(&str, &DataFrame<'id>)],
    stats: &mut ExecStats,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<DataFrame<'id>, FrameError<'id>> {
    let Some(node) = plan.node(id) else {
        return Err(FrameError::new_in("invalid PlanId in query execution", alloc));
    };
    match node {
        PlanOp::Empty { schema } => Ok(DataFrame::empty_with_schema(schema.as_slice(), alloc)),
        PlanOp::Scan { table, projected_cols, .. } => {
            let Some((_, df)) = tables.iter().find(|&&(name, _)| name == table.as_str()) else {
                let mut msg = UnmanagedString::from_str_in(alloc, "unknown table `");
                msg.push_str(alloc, table.as_str());
                msg.push(alloc, '`');
                return Err(FrameError { message: msg });
            };
            let mut columns = UnmanagedVec::new();
            match projected_cols {
                None => {
                    stats.columns_scanned += df.col_count();
                    stats.rows_scanned += df.row_count();
                    for c in df.columns() {
                        columns.push(alloc, c.clone_in(alloc));
                    }
                }
                Some(cols) => {
                    stats.columns_scanned += cols.len();
                    stats.rows_scanned += df.row_count();
                    for &c_idx in cols.iter() {
                        let Some(col) = df.column(c_idx) else {
                            columns.free_elements_with(alloc);
                            return Err(FrameError::new_in("scan projected column out of bounds", alloc));
                        };
                        columns.push(alloc, col.clone_in(alloc));
                    }
                }
            }
            Ok(DataFrame { columns, row_count: df.row_count() })
        }
        PlanOp::Filter { input, pred } => {
            let child = exec_node(plan, *input, tables, stats, alloc)?;
            stats.filter_passes_executed += 1;
            let mut keep = UnmanagedVec::new();
            for row in 0..child.row_count() {
                match eval_expr_row(plan, pred.expr, &child, row) {
                    Some(ScalarRef::Bool(true)) => keep.push(alloc, row),
                    Some(ScalarRef::Bool(false)) | Some(ScalarRef::Null) => {}
                    _ => {
                        keep.free(alloc);
                        child.free(alloc);
                        return Err(FrameError::new_in("filter predicate did not evaluate to Bool", alloc));
                    }
                }
            }
            let out = child.gather_rows_in(keep.as_slice(), alloc);
            keep.free(alloc);
            child.free(alloc);
            Ok(out)
        }
        PlanOp::Project { input, cols } => {
            let child = exec_node(plan, *input, tables, stats, alloc)?;
            let mut out_cols = UnmanagedVec::with_capacity_in(alloc, cols.len());
            for &c_idx in cols.iter() {
                let Some(col) = child.column(c_idx) else {
                    out_cols.free_elements_with(alloc);
                    child.free(alloc);
                    return Err(FrameError::new_in("project column index out of bounds", alloc));
                };
                out_cols.push(alloc, col.clone_in(alloc));
            }
            let rc = child.row_count();
            child.free(alloc);
            Ok(DataFrame { columns: out_cols, row_count: rc })
        }
        PlanOp::Limit { input, n } => {
            let child = exec_node(plan, *input, tables, stats, alloc)?;
            let take = (*n).min(child.row_count());
            let mut out_cols = UnmanagedVec::with_capacity_in(alloc, child.col_count());
            for c in child.columns() {
                out_cols.push(
                    alloc,
                    Column {
                        name: c.name.clone_in(alloc),
                        data: c.data.slice_prefix_in(take, alloc),
                    },
                );
            }
            child.free(alloc);
            Ok(DataFrame { columns: out_cols, row_count: take })
        }
        PlanOp::Sort { input, col, desc } => {
            let child = exec_node(plan, *input, tables, stats, alloc)?;
            let Some(sort_col) = child.column(*col) else {
                child.free(alloc);
                return Err(FrameError::new_in("sort column index out of bounds", alloc));
            };
            let mut perm = UnmanagedVec::with_capacity_in(alloc, child.row_count());
            for i in 0..child.row_count() {
                perm.push(alloc, i);
            }
            perm.as_mut_slice().sort_unstable_by(|&a, &b| {
                let va = sort_col.data.get(a).unwrap_or(ScalarRef::Null);
                let vb = sort_col.data.get(b).unwrap_or(ScalarRef::Null);
                let ord = va.cmp_total(vb);
                let primary = if *desc { ord.reverse() } else { ord };
                match primary {
                    Ordering::Equal => a.cmp(&b),
                    other => other,
                }
            });
            let out = child.gather_rows_in(perm.as_slice(), alloc);
            perm.free(alloc);
            child.free(alloc);
            Ok(out)
        }
        PlanOp::HashJoin { left, right, left_key, right_key, build_side } => {
            let lhs = exec_node(plan, *left, tables, stats, alloc)?;
            let rhs = match exec_node(plan, *right, tables, stats, alloc) {
                Ok(r) => r,
                Err(e) => {
                    lhs.free(alloc);
                    return Err(e);
                }
            };
            stats.rows_entering_join += lhs.row_count() + rhs.row_count();
            let res = exec_hash_join(&lhs, &rhs, *left_key, *right_key, *build_side, alloc);
            lhs.free(alloc);
            rhs.free(alloc);
            res
        }
        PlanOp::GroupAgg { input, keys, aggs } => {
            let child = exec_node(plan, *input, tables, stats, alloc)?;
            let res = exec_group_agg(&child, keys.as_slice(), aggs.as_slice(), alloc);
            child.free(alloc);
            res
        }
    }
}

/// Vectorized open-addressed hash join building on `build_side` and probing with the opposite side.
fn exec_hash_join<'id, A: Allocator>(
    lhs: &DataFrame<'id>,
    rhs: &DataFrame<'id>,
    left_key: usize,
    right_key: usize,
    build_side: JoinBuildSide,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<DataFrame<'id>, FrameError<'id>> {
    let Some(l_col) = lhs.column(left_key) else {
        return Err(FrameError::new_in("hash join left_key out of bounds", alloc));
    };
    let Some(r_col) = rhs.column(right_key) else {
        return Err(FrameError::new_in("hash join right_key out of bounds", alloc));
    };

    let (build_col, build_rows, probe_col, probe_rows, build_is_left) = match build_side {
        JoinBuildSide::Left => (&l_col.data, lhs.row_count(), &r_col.data, rhs.row_count(), true),
        JoinBuildSide::Right => (&r_col.data, rhs.row_count(), &l_col.data, lhs.row_count(), false),
    };

    let mut pairs: UnmanagedVec<'id, (usize, usize)> = UnmanagedVec::new();

    if build_rows > 0 && probe_rows > 0 {
        let cap = (build_rows.saturating_mul(2)).next_power_of_two().max(8);
        let mask = cap - 1;
        // Bucket head index (+1, 0 = empty) and per-row intrusive next pointer (+1, 0 = end).
        let mut heads = UnmanagedVec::with_capacity_in(alloc, cap);
        heads.resize(alloc, cap, 0usize);
        let mut next = UnmanagedVec::with_capacity_in(alloc, build_rows);
        next.resize(alloc, build_rows, 0usize);

        // Build hash table in reverse so bucket chains preserve original row order.
        for row in (0..build_rows).rev() {
            let k = build_col.get(row).unwrap_or(ScalarRef::Null);
            if matches!(k, ScalarRef::Null) {
                continue;
            }
            let bucket = usize::try_from(k.hash_u64() & (mask as u64)).unwrap_or(0);
            next.as_mut_slice()[row] = heads[bucket];
            heads.as_mut_slice()[bucket] = row + 1;
        }

        // Probe hash table.
        for p_row in 0..probe_rows {
            let pk = probe_col.get(p_row).unwrap_or(ScalarRef::Null);
            if matches!(pk, ScalarRef::Null) {
                continue;
            }
            let bucket = usize::try_from(pk.hash_u64() & (mask as u64)).unwrap_or(0);
            let mut cur = heads[bucket];
            while cur != 0 {
                let b_row = cur - 1;
                let bk = build_col.get(b_row).unwrap_or(ScalarRef::Null);
                if pk.eq_total(bk) {
                    if build_is_left {
                        pairs.push(alloc, (b_row, p_row));
                    } else {
                        pairs.push(alloc, (p_row, b_row));
                    }
                }
                cur = next[b_row];
            }
        }

        heads.free(alloc);
        next.free(alloc);
    }

    // Canonicalize emission order `(left_row, right_row)` so cost-based build-side swapping
    // is 100% order-preserving with zero global allocations!
    pairs.as_mut_slice().sort_unstable();
    let out_rows = pairs.len();
    let mut left_matches = UnmanagedVec::with_capacity_in(alloc, out_rows);
    let mut right_matches = UnmanagedVec::with_capacity_in(alloc, out_rows);
    for &(l, r) in pairs.iter() {
        left_matches.push(alloc, l);
        right_matches.push(alloc, r);
    }
    pairs.free(alloc);

    let mut columns = UnmanagedVec::with_capacity_in(alloc, lhs.col_count() + rhs.col_count());
    for c in lhs.columns() {
        columns.push(
            alloc,
            Column {
                name: c.name.clone_in(alloc),
                data: c.data.gather_in(left_matches.as_slice(), alloc),
            },
        );
    }
    for c in rhs.columns() {
        columns.push(
            alloc,
            Column {
                name: c.name.clone_in(alloc),
                data: c.data.gather_in(right_matches.as_slice(), alloc),
            },
        );
    }
    left_matches.free(alloc);
    right_matches.free(alloc);

    Ok(DataFrame { columns, row_count: out_rows })
}

/// Columnar hash-grouped aggregation (`Count`, `Sum`, `Min`, `Max`, `Mean`).
fn exec_group_agg<'id, A: Allocator>(
    input: &DataFrame<'id>,
    keys: &[usize],
    aggs: &[AggSpec<'id>],
    alloc: &BrandedAlloc<'id, A>,
) -> Result<DataFrame<'id>, FrameError<'id>> {
    for &k in keys {
        if k >= input.col_count() {
            return Err(FrameError::new_in("group_agg key column out of bounds", alloc));
        }
    }
    for a in aggs {
        if a.col >= input.col_count() {
            return Err(FrameError::new_in("group_agg aggregate column out of bounds", alloc));
        }
    }

    // Representative row index for each distinct group (preserving first-seen order).
    let mut group_rep = UnmanagedVec::new();
    // Row -> group_id mapping.
    let mut row_group = UnmanagedVec::with_capacity_in(alloc, input.row_count());

    let cap = (input.row_count().saturating_mul(2)).next_power_of_two().max(8);
    let mask = cap - 1;
    let mut heads = UnmanagedVec::with_capacity_in(alloc, cap);
    heads.resize(alloc, cap, 0usize);
    let mut next_group = UnmanagedVec::new();

    for row in 0..input.row_count() {
        let mut h = 0xcbf2_9ce4_8422_2325_u64;
        for &k in keys {
            let v = input.get(k, row).unwrap_or(ScalarRef::Null);
            fnv_mix_bytes(&mut h, &v.hash_u64().to_le_bytes());
        }
        let bucket = usize::try_from(h & (mask as u64)).unwrap_or(0);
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
                group_rep.push(alloc, row);
                next_group.push(alloc, heads[bucket]);
                heads.as_mut_slice()[bucket] = g + 1;
                g
            }
        };
        row_group.push(alloc, g_id);
    }
    heads.free(alloc);
    next_group.free(alloc);

    let num_groups = group_rep.len();
    let mut out_cols = UnmanagedVec::with_capacity_in(alloc, keys.len() + aggs.len());

    // Emit key columns by gathering representative rows.
    for &k in keys {
        let col = input.column(k).expect("validated key col");
        out_cols.push(
            alloc,
            Column {
                name: col.name.clone_in(alloc),
                data: col.data.gather_in(group_rep.as_slice(), alloc),
            },
        );
    }

    // Compute each aggregate in a single columnar pass.
    for spec in aggs {
        let src = input.column(spec.col).expect("validated agg col");
        let data = match spec.op {
            AggOp::Count => {
                let mut counts = UnmanagedVec::with_capacity_in(alloc, num_groups);
                counts.resize(alloc, num_groups, 0i64);
                for (row, &g) in row_group.iter().enumerate() {
                    if !matches!(src.data.get(row).unwrap_or(ScalarRef::Null), ScalarRef::Null) {
                        counts.as_mut_slice()[g] += 1;
                    }
                }
                ColumnData::Int64(counts)
            }
            AggOp::Sum => {
                let mut sums = UnmanagedVec::with_capacity_in(alloc, num_groups);
                sums.resize(alloc, num_groups, 0.0_f64);
                for (row, &g) in row_group.iter().enumerate() {
                    if let Some(v) = src.data.get(row).and_then(ScalarRef::as_f64) {
                        sums.as_mut_slice()[g] += v;
                    }
                }
                ColumnData::Float64(sums)
            }
            AggOp::Mean => {
                let mut sums = UnmanagedVec::with_capacity_in(alloc, num_groups);
                sums.resize(alloc, num_groups, 0.0_f64);
                let mut counts = UnmanagedVec::with_capacity_in(alloc, num_groups);
                counts.resize(alloc, num_groups, 0u64);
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
                counts.free(alloc);
                ColumnData::Float64(sums)
            }
            AggOp::Min | AggOp::Max => {
                let is_min = spec.op == AggOp::Min;
                let mut best = UnmanagedVec::with_capacity_in(alloc, num_groups);
                best.resize(alloc, num_groups, f64::NAN);
                let mut has = UnmanagedVec::with_capacity_in(alloc, num_groups);
                has.resize(alloc, num_groups, false);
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
                has.free(alloc);
                ColumnData::Float64(best)
            }
        };
        out_cols.push(alloc, Column { name: spec.alias.clone_in(alloc), data });
    }

    group_rep.free(alloc);
    row_group.free(alloc);

    Ok(DataFrame { columns: out_cols, row_count: num_groups })
}

fn eval_expr_row<'a>(
    plan: &'a LogicalPlan<'_>,
    id: ExprId,
    df: &'a DataFrame<'_>,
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
                _ => None,
            },
            _ => None,
        },
        ExprNode::Or(a, b) => match eval_expr_row(plan, *a, df, row)? {
            ScalarRef::Bool(true) => Some(ScalarRef::Bool(true)),
            ScalarRef::Bool(false) => eval_expr_row(plan, *b, df, row),
            ScalarRef::Null => match eval_expr_row(plan, *b, df, row)? {
                ScalarRef::Bool(true) => Some(ScalarRef::Bool(true)),
                ScalarRef::Bool(false) | ScalarRef::Null => Some(ScalarRef::Null),
                _ => None,
            },
            _ => None,
        },
        ExprNode::Not(a) => match eval_expr_row(plan, *a, df, row)? {
            ScalarRef::Bool(b) => Some(ScalarRef::Bool(!b)),
            ScalarRef::Null => Some(ScalarRef::Null),
            _ => None,
        },
        ExprNode::Arith { op, lhs, rhs } => {
            let lv = eval_expr_row(plan, *lhs, df, row)?;
            let rv = eval_expr_row(plan, *rhs, df, row)?;
            match (lv, rv) {
                (ScalarRef::Int64(a), ScalarRef::Int64(b)) => {
                    let v = match op {
                        ArithOp::Add => a.saturating_add(b),
                        ArithOp::Sub => a.saturating_sub(b),
                        ArithOp::Mul => a.saturating_mul(b),
                        ArithOp::Div => a.checked_div(b).unwrap_or(0),
                    };
                    Some(ScalarRef::Int64(v))
                }
                _ => {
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
        }
        ExprNode::IsNull(a) => {
            let v = eval_expr_row(plan, *a, df, row)?;
            Some(ScalarRef::Bool(matches!(v, ScalarRef::Null)))
        }
        ExprNode::StrContains { haystack, needle } => match eval_expr_row(plan, *haystack, df, row)? {
            ScalarRef::Str(s) => Some(ScalarRef::Bool(s.contains(needle.as_str()))),
            _ => Some(ScalarRef::Bool(false)),
        },
        ExprNode::StrStartsWith { haystack, prefix } => {
            match eval_expr_row(plan, *haystack, df, row)? {
                ScalarRef::Str(s) => Some(ScalarRef::Bool(s.starts_with(prefix.as_str()))),
                _ => Some(ScalarRef::Bool(false)),
            }
        }
    }
}

fn eval_cmp_op(op: CmpOp, lhs: ScalarRef<'_>, rhs: ScalarRef<'_>) -> bool {
    let ord = match (lhs, rhs) {
        (ScalarRef::Int64(a), ScalarRef::Float64(b)) => cmp_i64_f64(a, b),
        (ScalarRef::Float64(a), ScalarRef::Int64(b)) => cmp_i64_f64(b, a).reverse(),
        _ => lhs.cmp_total(rhs),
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
    if b < (i64::MIN as f64) {
        return Ordering::Greater;
    }
    if b >= 9_223_372_036_854_775_808.0_f64 {
        return Ordering::Less;
    }
    let b_trunc = b as i64;
    match a.cmp(&b_trunc) {
        Ordering::Equal => (0.0_f64).total_cmp(&(b - (b_trunc as f64))),
        other => other,
    }
}

// ---------------------------------------------------------------------------
// Internal Formatting & Clone Helpers
// ---------------------------------------------------------------------------

fn clone_usize_vec<'id, A: Allocator>(
    src: &UnmanagedVec<'id, usize>,
    alloc: &BrandedAlloc<'id, A>,
) -> UnmanagedVec<'id, usize> {
    let mut out = UnmanagedVec::with_capacity_in(alloc, src.len());
    for &x in src.iter() {
        out.push(alloc, x);
    }
    out
}

fn clone_ustr_vec<'id, A: Allocator>(
    src: &UnmanagedVec<'id, UnmanagedString<'id>>,
    alloc: &BrandedAlloc<'id, A>,
) -> UnmanagedVec<'id, UnmanagedString<'id>> {
    let mut out = UnmanagedVec::with_capacity_in(alloc, src.len());
    for s in src.iter() {
        out.push(alloc, s.clone_in(alloc));
    }
    out
}

fn push_usize<'id, A: Allocator>(
    out: &mut UnmanagedString<'id>,
    alloc: &BrandedAlloc<'id, A>,
    mut n: usize,
) {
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
        out.push_str(alloc, s);
    }
}

fn push_i64<'id, A: Allocator>(
    out: &mut UnmanagedString<'id>,
    alloc: &BrandedAlloc<'id, A>,
    val: i64,
) {
    if val < 0 {
        out.push(alloc, '-');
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
        out.push_str(alloc, s);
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

fn push_f64<'id, A: Allocator>(
    out: &mut UnmanagedString<'id>,
    alloc: &BrandedAlloc<'id, A>,
    val: f64,
) {
    let mut sb = StackFmtBuf::new();
    let _ = write!(&mut sb, "{val}");
    out.push_str(alloc, sb.as_str());
}

fn push_tab_ident<'id, A: Allocator>(
    out: &mut UnmanagedString<'id>,
    s: &str,
    alloc: &BrandedAlloc<'id, A>,
) {
    let bare = !s.is_empty()
        && s.bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-');
    if bare {
        out.push_str(alloc, s);
    } else {
        push_tab_str(out, s, alloc);
    }
}

fn push_tab_str<'id, A: Allocator>(
    out: &mut UnmanagedString<'id>,
    s: &str,
    alloc: &BrandedAlloc<'id, A>,
) {
    out.push(alloc, '"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str(alloc, "\\\""),
            '\\' => out.push_str(alloc, "\\\\"),
            '\n' => out.push_str(alloc, "\\n"),
            '\r' => out.push_str(alloc, "\\r"),
            '\t' => out.push_str(alloc, "\\t"),
            other => out.push(alloc, other),
        }
    }
    out.push(alloc, '"');
}

// ---------------------------------------------------------------------------
// Unit Tests (Rule 23 Causal Proofs + Zero-Leak Counting Allocator)
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use blaze_own::testing::{Counting, TestHeap};
    use blaze_own::{BrandedAlloc, with_brand};

    use super::*;

    fn build_wide_left_frame<'id, A: Allocator>(
        rows: usize,
        alloc: &BrandedAlloc<'id, A>,
    ) -> DataFrame<'id> {
        let mut df = DataFrame::new();
        let mut ids = UnmanagedVec::with_capacity_in(alloc, rows);
        let mut scores = UnmanagedVec::with_capacity_in(alloc, rows);
        let mut c2 = UnmanagedVec::with_capacity_in(alloc, rows);
        let mut c3 = UnmanagedVec::with_capacity_in(alloc, rows);
        let mut c4 = UnmanagedVec::with_capacity_in(alloc, rows);
        let mut c5 = UnmanagedVec::with_capacity_in(alloc, rows);
        let mut c6 = UnmanagedVec::with_capacity_in(alloc, rows);
        let mut flags = UnmanagedVec::with_capacity_in(alloc, rows);
        for i in 0..rows {
            let v = i as i64;
            ids.push(alloc, v % 16);
            scores.push(alloc, v);
            c2.push(alloc, (v * 3) as f64);
            c3.push(alloc, v + 100);
            c4.push(alloc, v + 200);
            c5.push(alloc, v + 300);
            c6.push(alloc, v + 400);
            flags.push(alloc, i % 2 == 0);
        }
        df.add_i64_col("id", ids.as_slice(), alloc).expect("id");
        df.add_i64_col("score", scores.as_slice(), alloc).expect("score");
        df.add_f64_col("metric_a", c2.as_slice(), alloc).expect("metric_a");
        df.add_i64_col("unused_3", c3.as_slice(), alloc).expect("unused_3");
        df.add_i64_col("unused_4", c4.as_slice(), alloc).expect("unused_4");
        df.add_i64_col("unused_5", c5.as_slice(), alloc).expect("unused_5");
        df.add_i64_col("unused_6", c6.as_slice(), alloc).expect("unused_6");
        df.add_bool_col("unused_flag", flags.as_slice(), alloc).expect("unused_flag");
        ids.free(alloc);
        scores.free(alloc);
        c2.free(alloc);
        c3.free(alloc);
        c4.free(alloc);
        c5.free(alloc);
        c6.free(alloc);
        flags.free(alloc);
        df
    }

    fn build_right_dim_frame<'id, A: Allocator>(
        alloc: &BrandedAlloc<'id, A>,
    ) -> DataFrame<'id> {
        let mut df = DataFrame::new();
        df.add_i64_col("rid", &[0, 1, 2, 3, 4, 5, 6, 7], alloc).expect("rid");
        df.add_str_col(
            "label",
            &["p0", "p1", "p2", "p3", "p4", "p5", "p6", "p7"],
            alloc,
        )
        .expect("label");
        df.add_i64_col("unused_r2", &[10, 20, 30, 40, 50, 60, 70, 80], alloc)
            .expect("unused_r2");
        df.add_bool_col(
            "unused_r3",
            &[true, false, true, false, true, false, true, false],
            alloc,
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
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(&counting, brand);
            let left_df = build_wide_left_frame(64, &alloc);
            let right_df = build_right_dim_frame(&alloc);
            let tables = [("left", &left_df), ("right", &right_df)];

            let mut plan = LogicalPlan::new();
            let s_l = plan.scan("left", &left_df, &alloc);
            let s_r = plan.scan("right", &right_df, &alloc);
            let joined = plan.hash_join(s_l, s_r, 0, 0, &alloc);
            // Pure filter on left.score >= 48 (only 16 of 64 left rows pass; rows 48..56 have
            // id = 0..7 matching right_df so the join produces 8 non-empty verified output rows!).
            let c_score = plan.col(1, &alloc);
            let lit_48 = plan.lit_int(48, &alloc);
            let cmp = plan.cmp(CmpOp::Ge, c_score, lit_48, &alloc);
            let filtered = plan.filter(joined, PurePred::pure(cmp), &alloc);
            // Project only [left.id (0), right.label (8 + 1 = 9)].
            let _proj = plan.project(filtered, &[0, 9], &alloc);

            let unopt = execute_unoptimized(&plan, &tables, &alloc).expect("unopt");
            let opt_plan = optimize_plan(&plan, &alloc);
            let opt = execute(&opt_plan, &tables, &alloc).expect("opt");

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

            let explained = opt_plan.explain(&alloc);
            assert!(explained.as_str().contains("== Logical Plan =="));
            assert!(explained.as_str().contains("== Optimized Plan =="));
            assert!(explained.as_str().contains("build=right"));
            assert!(explained.as_str().contains("cols=2/8"));
            explained.free(&alloc);

            opt.free(&alloc);
            opt_plan.free(&alloc);
            unopt.free(&alloc);
            plan.free(&alloc);
            right_df.free(&alloc);
            left_df.free(&alloc);
        });
        counting.assert_empty();
    }

    /// Soundness barrier test: `Purity::Opaque` filter MUST NOT be pushed past `HashJoin` or `Limit`.
    #[test]
    fn opaque_predicate_barrier_is_never_pushed_past_join_or_limit() {
        let counting = Counting::new(TestHeap);
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(&counting, brand);
            let left_df = build_wide_left_frame(32, &alloc);
            let right_df = build_right_dim_frame(&alloc);
            let tables = [("left", &left_df), ("right", &right_df)];

            // 1. Opaque filter above Join stays above Join (all 32 + 8 rows enter join).
            let mut plan = LogicalPlan::new();
            let s_l = plan.scan("left", &left_df, &alloc);
            let s_r = plan.scan("right", &right_df, &alloc);
            let joined = plan.hash_join(s_l, s_r, 0, 0, &alloc);
            let c_score = plan.col(1, &alloc);
            let lit_20 = plan.lit_int(20, &alloc);
            let cmp = plan.cmp(CmpOp::Ge, c_score, lit_20, &alloc);
            let _opaque = plan.filter(joined, PurePred::opaque(cmp), &alloc);

            let opt_plan = optimize_plan(&plan, &alloc);
            let opt = execute(&opt_plan, &tables, &alloc).expect("opaque join exec");
            assert_eq!(opt_plan.opt_stats.predicates_pushed, 0);
            assert_eq!(opt.stats.rows_entering_join, 32 + 8);
            opt.free(&alloc);
            opt_plan.free(&alloc);
            plan.free(&alloc);

            // 2. Filter above Limit(5) MUST NOT be pushed below Limit(5).
            let mut lim_plan = LogicalPlan::new();
            let s = lim_plan.scan("left", &left_df, &alloc);
            let lim = lim_plan.limit(s, 5, &alloc);
            let c1 = lim_plan.col(1, &alloc);
            let l10 = lim_plan.lit_int(10, &alloc);
            let gt10 = lim_plan.cmp(CmpOp::Ge, c1, l10, &alloc);
            let _flt = lim_plan.filter(lim, PurePred::pure(gt10), &alloc);

            let opt_lim = optimize_plan(&lim_plan, &alloc);
            let lim_res = execute(&opt_lim, &tables, &alloc).expect("limit barrier exec");
            // First 5 rows have score 0..=4, none >= 10 -> MUST return 0 rows!
            assert_eq!(lim_res.frame.row_count(), 0);
            assert_eq!(opt_lim.opt_stats.predicates_pushed, 0);
            lim_res.free(&alloc);
            opt_lim.free(&alloc);
            lim_plan.free(&alloc);

            right_df.free(&alloc);
            left_df.free(&alloc);
        });
        counting.assert_empty();
    }

    /// Filter fusion & constant folding: stacked pure filters fuse into 1 pass, and constant-false
    /// collapses into an Empty scan with 0 rows and 0 columns scanned.
    #[test]
    fn filter_fusion_and_constant_false_elimination() {
        let counting = Counting::new(TestHeap);
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(&counting, brand);
            let df = build_wide_left_frame(20, &alloc);
            let tables = [("t", &df)];

            // Stacked pure filters fuse.
            let mut plan = LogicalPlan::new();
            let s = plan.scan("t", &df, &alloc);
            let c1 = plan.col(1, &alloc);
            let l5 = plan.lit_int(5, &alloc);
            let p1 = plan.cmp(CmpOp::Ge, c1, l5, &alloc);
            let f1 = plan.filter(s, PurePred::pure(p1), &alloc);
            let c1b = plan.col(1, &alloc);
            let l10 = plan.lit_int(10, &alloc);
            let p2 = plan.cmp(CmpOp::Lt, c1b, l10, &alloc);
            let _f2 = plan.filter(f1, PurePred::pure(p2), &alloc);

            let unopt = execute_unoptimized(&plan, &tables, &alloc).expect("unopt fused");
            let opt_plan = optimize_plan(&plan, &alloc);
            let res = execute(&opt_plan, &tables, &alloc).expect("fused exec");
            assert_eq!(unopt.stats.filter_passes_executed, 2);
            assert_eq!(res.stats.filter_passes_executed, 1, "fusion must execute 1 physical filter pass");
            assert_eq!(res.stats.fused_passes, 1);
            assert_eq!(res.frame.row_count(), 5);
            unopt.free(&alloc);
            res.free(&alloc);
            opt_plan.free(&alloc);
            plan.free(&alloc);

            // Constant-false filter folds to Empty (0 cols scanned, 0 rows scanned!).
            let mut false_plan = LogicalPlan::new();
            let s2 = false_plan.scan("t", &df, &alloc);
            let one = false_plan.lit_int(1, &alloc);
            let two = false_plan.lit_int(2, &alloc);
            let eq = false_plan.cmp(CmpOp::Eq, one, two, &alloc);
            let _ff = false_plan.filter(s2, PurePred::pure(eq), &alloc);

            let opt_false = optimize_plan(&false_plan, &alloc);
            let res_false = execute(&opt_false, &tables, &alloc).expect("empty exec");
            assert_eq!(res_false.frame.row_count(), 0);
            assert_eq!(res_false.stats.columns_scanned, 0);
            assert_eq!(res_false.stats.rows_scanned, 0);
            assert!(opt_false.opt_stats.constant_folded >= 1);
            res_false.free(&alloc);
            opt_false.free(&alloc);
            false_plan.free(&alloc);

            df.free(&alloc);
        });
        counting.assert_empty();
    }

    /// GroupAgg (`Count`, `Sum`, `Min`, `Max`, `Mean`), `Sort`, `Limit`, and `blaze-tab` rendering.
    #[test]
    fn group_agg_sort_limit_and_tab_render() {
        let counting = Counting::new(TestHeap);
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(&counting, brand);
            let mut df = DataFrame::new();
            df.add_str_col("phase", &["lto", "lto", "link", "link", "link", "front"], &alloc)
                .expect("phase");
            df.add_f64_col("wall_ms", &[100.0, 200.0, 10.0, 20.0, 30.0, 5.0], &alloc)
                .expect("wall_ms");
            df.add_i64_col("ignored", &[1, 2, 3, 4, 5, 6], &alloc).expect("ignored");
            let tables = [("spans", &df)];

            let mut plan = LogicalPlan::new();
            let s = plan.scan("spans", &df, &alloc);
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
                &alloc,
            );
            let sorted = plan.sort(g, 2, true, &alloc); // sort by sum_ms DESC
            let _top2 = plan.limit(sorted, 2, &alloc);

            let opt_plan = optimize_plan(&plan, &alloc);
            let res = execute(&opt_plan, &tables, &alloc).expect("group agg exec");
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

            let tab = res.frame.render_tab_in(&alloc);
            assert!(tab.as_str().contains("[[phase n sum_ms min_ms max_ms mean_ms];"));
            assert!(tab.as_str().contains("lto"));
            tab.free(&alloc);

            res.free(&alloc);
            opt_plan.free(&alloc);
            plan.free(&alloc);
            df.free(&alloc);
        });
        counting.assert_empty();
    }
}
