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

use blaze_own::{Alloc, Vec};

use crate::body::{BodyView, Expr, Lit};
use crate::ids::ExprId;

/// Exhaustive 1-byte discriminant tag over [`Expr`] (Rule 30: zero `_ =>` wildcards).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub(crate) enum ExprArchetype {
    Missing = 0,
    Lit = 1,
    Local = 2,
    Path = 3,
    Paren = 4,
    Block = 5,
    If = 6,
    Let = 7,
    Match = 8,
    Loop = 9,
    Break = 10,
    Continue = 11,
    Return = 12,
    Become = 13,
    Call = 14,
    MethodCall = 15,
    Field = 16,
    TupleField = 17,
    Unary = 18,
    Binary = 19,
    Assign = 20,
    AssignOp = 21,
    Ref = 22,
    Cast = 23,
    Tuple = 24,
    Array = 25,
    Repeat = 26,
    Struct = 27,
    Record = 28,
    Index = 29,
    Closure = 30,
    FormatArgs = 31,
    Await = 32,
    Do = 33,
    Defer = 34,
    AsyncBlock = 35,
    Underscore = 36,
    OffsetOf = 37,
    RawRef = 38,
    OutRef = 39,
    ConstBlock = 40,
    Asm = 41,
}

impl ExprArchetype {
    pub(crate) const COUNT: usize = 42;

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
pub(crate) struct ExprBuckets<'a> {
    offsets: [u32; ExprArchetype::COUNT + 1],
    entries: Vec<ExprId, Alloc<'a>>,
    /// Packed `Lit` payloads parallel to `self.of(ExprArchetype::Lit)` (Enum-SoA payload column).
    lit_payloads: Vec<Lit, Alloc<'a>>,
}

impl<'a> ExprBuckets<'a> {
    /// Partitions `body.exprs` into contiguous ascending-`ExprId` archetype slices in two linear
    /// passes (`O(exprs)` total, 1 slab allocation for `entries`).
    pub(crate) fn build(body: &BodyView<'_>, alloc: Alloc<'a>) -> Self {
        let n = body.exprs.len();
        let mut counts = [0u32; ExprArchetype::COUNT];
        for expr in body.exprs.iter() {
            let tag = ExprArchetype::of(expr) as usize;
            counts[tag] = counts[tag].saturating_add(1);
        }
        let mut offsets = [0u32; ExprArchetype::COUNT + 1];
        let mut acc = 0u32;
        for tag in 0..ExprArchetype::COUNT {
            offsets[tag] = acc;
            acc = acc.saturating_add(counts[tag]);
        }
        offsets[ExprArchetype::COUNT] = acc;

        let mut entries = Vec::with_capacity_in(n, alloc);
        entries.resize(n, ExprId(0));
        let lit_count = counts[ExprArchetype::Lit as usize] as usize;
        let mut lit_payloads = Vec::with_capacity_in(lit_count, alloc);
        let mut cursors = offsets;
        for (i, expr) in body.exprs.iter().enumerate() {
            let tag = ExprArchetype::of(expr) as usize;
            let dst = cursors[tag] as usize;
            if dst < entries.len() {
                entries[dst] = ExprId(i as u32);
                cursors[tag] += 1;
            }
            if let Expr::Lit(lit) = *expr {
                lit_payloads.push(lit);
            }
        }
        Self { offsets, entries, lit_payloads }
    }

    /// Ascending-`ExprId` slice of every expression belonging to `kind`.
    #[inline]
    pub(crate) fn of(&self, kind: ExprArchetype) -> &[ExprId] {
        let tag = kind as usize;
        let lo = self.offsets[tag] as usize;
        let hi = self.offsets[tag + 1] as usize;
        &self.entries[lo..hi]
    }

    /// Packed `(ExprId, Lit)` parallel columns for tight homogeneous literal batch sweeps.
    #[inline]
    pub(crate) fn lit_columns(&self) -> (&[ExprId], &[Lit]) {
        (self.of(ExprArchetype::Lit), self.lit_payloads.as_slice())
    }

    /// `O(1)` check whether any expression of `kind` exists in the body.
    #[inline]
    pub(crate) fn has(&self, kind: ExprArchetype) -> bool {
        let tag = kind as usize;
        self.offsets[tag] < self.offsets[tag + 1]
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
        let sa = self.of(a);
        let sb = self.of(b);
        let (mut i, mut j) = (0usize, 0usize);
        while i < sa.len() && j < sb.len() {
            if sa[i].0 <= sb[j].0 {
                f(sa[i])?;
                i += 1;
            } else {
                f(sb[j])?;
                j += 1;
            }
        }
        for &e in &sa[i..] {
            f(e)?;
        }
        for &e in &sb[j..] {
            f(e)?;
        }
        Ok(())
    }

    /// `O(log C)` closure ordinal of `e` (number of `Expr::Closure` expressions strictly before `e`
    /// in `ExprId` order), replacing full-body scans and per-export hash maps.
    #[inline]
    pub(crate) fn closure_ordinal(&self, e: ExprId) -> u32 {
        let closures = self.of(ExprArchetype::Closure);
        closures.partition_point(|&c| c.0 < e.0) as u32
    }
}
