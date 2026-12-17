//! ECS-style archetypal / Enum-SoA expression buckets (`Buckets<ExprId>` by `ExprArchetype`).
//!
//! Built once per checked body in two cache-friendly linear passes over `BodyView::exprs`
//! (1 contiguous `entries` slab + `[u32; COUNT + 1]` CSR offsets — Rule 95 `Buckets`, zero
//! `Vec<Vec<...>>`). Every bulk post-walk / writeback / lint sweep iterates only its exact
//! homogeneous archetype slice (`Closure`, `Do`, `OutRef`, `Break`, `Struct`, `Record`, `Call`,
//! `MethodCall`, `Index`, `Missing`, `Lit`, ...) in ascending `ExprId` order with zero branch
//! mispredictions across unrelated `Expr` variants and `O(1)` empty-archetype fast skips.
#![blaze::sans_io]
#![deny(blaze::std_use)]

use blaze_own::blaze_int::idx;
use blaze_own::{Alloc, DropWith, LinearGuard};
use blaze_own::cap::Vec;
use crate::error::{CheckError, table_alloc};

use crate::body::{BodyView, Expr, Lit};
use crate::ids::ExprId;

/// Exhaustive 1-byte discriminant tag over [`Expr`] (Rule 30: zero `_ =>` wildcards).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub(crate) enum ExprArchetype {
    Missing,
    Lit,
    Local,
    Path,
    Paren,
    Block,
    If,
    Let,
    Match,
    Loop,
    Break,
    Continue,
    Return,
    Become,
    Call,
    MethodCall,
    Field,
    TupleField,
    Unary,
    Binary,
    Assign,
    AssignOp,
    Ref,
    Cast,
    Tuple,
    Array,
    Repeat,
    Struct,
    Record,
    Index,
    Closure,
    FormatArgs,
    Await,
    Do,
    Defer,
    AsyncBlock,
    Underscore,
    OffsetOf,
    RawRef,
    OutRef,
    ConstBlock,
    Asm,
}

impl ExprArchetype {
    pub(crate) const COUNT: usize = Self::Asm.index() + 1;

    const fn index(self) -> usize {
        match self {
            Self::Missing => 0,
            Self::Lit => 1,
            Self::Local => 2,
            Self::Path => 3,
            Self::Paren => 4,
            Self::Block => 5,
            Self::If => 6,
            Self::Let => 7,
            Self::Match => 8,
            Self::Loop => 9,
            Self::Break => 10,
            Self::Continue => 11,
            Self::Return => 12,
            Self::Become => 13,
            Self::Call => 14,
            Self::MethodCall => 15,
            Self::Field => 16,
            Self::TupleField => 17,
            Self::Unary => 18,
            Self::Binary => 19,
            Self::Assign => 20,
            Self::AssignOp => 21,
            Self::Ref => 22,
            Self::Cast => 23,
            Self::Tuple => 24,
            Self::Array => 25,
            Self::Repeat => 26,
            Self::Struct => 27,
            Self::Record => 28,
            Self::Index => 29,
            Self::Closure => 30,
            Self::FormatArgs => 31,
            Self::Await => 32,
            Self::Do => 33,
            Self::Defer => 34,
            Self::AsyncBlock => 35,
            Self::Underscore => 36,
            Self::OffsetOf => 37,
            Self::RawRef => 38,
            Self::OutRef => 39,
            Self::ConstBlock => 40,
            Self::Asm => 41,
        }
    }

    #[inline]
    pub(crate) const fn of(expr: &Expr) -> Self {
        match *expr {
            Expr::Missing => Self::Missing,
            Expr::Lit(_) => Self::Lit,
            Expr::Local(_) => Self::Local,
            Expr::Path(_) => Self::Path,
            Expr::Paren(_) => Self::Paren,
            Expr::Block { .. } => Self::Block,
            Expr::If { .. } => Self::If,
            Expr::Let { .. } => Self::Let,
            Expr::Match { .. } => Self::Match,
            Expr::Loop { .. } => Self::Loop,
            Expr::Break { .. } => Self::Break,
            Expr::Continue { .. } => Self::Continue,
            Expr::Return { .. } => Self::Return,
            Expr::Become { .. } => Self::Become,
            Expr::Call { .. } => Self::Call,
            Expr::MethodCall { .. } => Self::MethodCall,
            Expr::Field { .. } => Self::Field,
            Expr::TupleField { .. } => Self::TupleField,
            Expr::Unary { .. } => Self::Unary,
            Expr::Binary { .. } => Self::Binary,
            Expr::Assign { .. } => Self::Assign,
            Expr::AssignOp { .. } => Self::AssignOp,
            Expr::Ref { .. } => Self::Ref,
            Expr::Cast { .. } => Self::Cast,
            Expr::Tuple { .. } => Self::Tuple,
            Expr::Array { .. } => Self::Array,
            Expr::Repeat { .. } => Self::Repeat,
            Expr::Struct { .. } => Self::Struct,
            Expr::Record { .. } => Self::Record,
            Expr::Index { .. } => Self::Index,
            Expr::Closure { .. } => Self::Closure,
            Expr::FormatArgs { .. } => Self::FormatArgs,
            Expr::Await(_) => Self::Await,
            Expr::Do(_) => Self::Do,
            Expr::Defer(_) => Self::Defer,
            Expr::AsyncBlock { .. } => Self::AsyncBlock,
            Expr::Underscore => Self::Underscore,
            Expr::OffsetOf { .. } => Self::OffsetOf,
            Expr::RawRef { .. } => Self::RawRef,
            Expr::OutRef { .. } => Self::OutRef,
            Expr::ConstBlock { .. } => Self::ConstBlock,
            Expr::Asm { .. } => Self::Asm,
        }
    }
}

/// Contiguous CSR archetype table (`Buckets<ExprId>`) plus packed `Lit` payload column for
/// homogeneous batch sweeps over a body's `Expr` table.
#[blaze::linear]
pub(crate) struct ExprBuckets {
    offsets: [u32; ExprArchetype::COUNT + 1],
    entries: Vec<ExprId>,
    /// Packed `Lit` payloads parallel to `self.of(ExprArchetype::Lit)` (Enum-SoA payload column).
    lit_payloads: Vec<Lit>,
}

impl DropWith<Alloc<'_>> for ExprBuckets {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.entries.drop_with(alloc);
        self.lit_payloads.drop_with(alloc);
    }
}

impl ExprBuckets {
    /// Partitions `body.exprs` into contiguous ascending-`ExprId` archetype slices in two linear
    /// passes (`O(exprs)` total, 1 slab allocation for `entries`).
    pub(crate) fn build<'a>(body: &BodyView<'_>, alloc: Alloc<'a>) -> Result<crate::zir::Guarded<'a, Self>, CheckError> {
        // Machine construction checks the expression count before building columns.
        // Enumerate in the same ID domain as the CSR offsets.
        let exprs = body.exprs.iter().zip(0..u32::MAX);
        let mut counts = [0u32; ExprArchetype::COUNT];
        for (expr, _) in exprs.clone() {
            let tag = ExprArchetype::of(expr).index();
            if let Some(count) = counts.get_mut(tag) {
                *count += 1;
            }
        }
        let mut offsets = [0u32; ExprArchetype::COUNT + 1];
        let mut acc = 0u32;
        for (end, &count) in offsets.iter_mut().skip(1).zip(counts.iter()) {
            acc += count;
            *end = acc;
        }

        let n = idx(acc);
        let mut entries = crate::scratch_vec(alloc);
        with alloc = alloc { entries.try_resize(n, ExprId(0)) }.map_err(table_alloc)?;
        let lit_count = counts.get(ExprArchetype::Lit.index()).copied().map(idx).unwrap_or(0);
        let mut lit_payloads = crate::scratch_vec(alloc);
        with alloc = alloc { lit_payloads.try_reserve_exact(lit_count) }.map_err(table_alloc)?;
        let mut cursors = offsets;
        for (expr, i) in exprs {
            let tag = ExprArchetype::of(expr).index();
            if let Some(cursor) = cursors.get_mut(tag) {
                if let Some(dst) = entries.get_mut(idx(*cursor)) {
                    *dst = ExprId(i);
                    *cursor += 1;
                    if let Expr::Lit(lit) = *expr {
                        with alloc = alloc { lit_payloads.try_push(lit) }.map_err(|r| table_alloc(r.why))?;
                    }
                }
            }
        }
        Ok(crate::zir::Guarded::new(Self {
            offsets,
            entries: LinearGuard::dismiss(entries),
            lit_payloads: LinearGuard::dismiss(lit_payloads),
        }, alloc))
    }

    /// Ascending-`ExprId` slice of every expression belonging to `kind`.
    #[inline]
    pub(crate) fn of(&self, kind: ExprArchetype) -> &[ExprId] {
        let tag = kind.index();
        let Some(&[lo, hi]) = self.offsets.get(tag..=tag + 1) else { return &[] };
        self.entries.get(idx(lo)..idx(hi)).unwrap_or_default()
    }

    /// Packed `(ExprId, Lit)` parallel columns for tight homogeneous literal batch sweeps.
    #[inline]
    pub(crate) fn lit_columns(&self) -> (&[ExprId], &[Lit]) {
        (self.of(ExprArchetype::Lit), self.lit_payloads.as_slice())
    }

    /// `O(1)` check whether any expression of `kind` exists in the body.
    #[inline]
    pub(crate) fn has(&self, kind: ExprArchetype) -> bool {
        !self.of(kind).is_empty()
    }

    /// Merges two ascending-`ExprId` archetype slices in exact ascending `ExprId` order
    /// (preserving bit-exact diagnostic ordering for passes over e.g. `Struct | Record` or
    /// `Closure | AsyncBlock`).
    pub(crate) fn try_for_each_pair_sorted<E>(
        &self,
        a: ExprArchetype,
        b: ExprArchetype,
        mut f: impl FnMut(ExprId) -> Result<(), E>,
    ) -> Result<(), E> {
        let mut sa = self.of(a);
        let mut sb = self.of(b);
        while let (Some((&x, xs)), Some((&y, ys))) = (sa.split_first(), sb.split_first()) {
            if x.0 <= y.0 {
                f(x)?;
                sa = xs;
            } else {
                f(y)?;
                sb = ys;
            }
        }
        for &e in sa.iter().chain(sb) {
            f(e)?;
        }
        Ok(())
    }

    /// `O(log C)` closure ordinal of `e` (number of `Expr::Closure` expressions strictly before `e`
    /// in `ExprId` order), replacing full-body scans and per-export hash maps.
    #[inline]
    pub(crate) fn closure_ordinal(&self, e: ExprId) -> u32 {
        let closures = self.of(ExprArchetype::Closure);
        u32::try_from(closures.partition_point(|&c| c.0 < e.0)).unwrap_or(u32::MAX)
    }
}
