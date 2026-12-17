//! Exhaustiveness checking for `match` expressions (`blaze-typeck::rules::match_exhaust`).
//!
//! Checks all scrutinee types — standard Rust (`enum`, `bool`, integers, `char`, `str`, floats,
//! slices, tuples, structs, references, and nested combinations) AND structural unions (`T | U`,
//! both top-level and nested) — using a bounded Maranget usefulness / pattern-matrix check
//! (`#![forbid(unsafe_code)]`, `#![no_std]`, explicit `Alloc<'a>`, Rule 18).
//!
//! Missing match arms MUST be rejected with [`DiagCode::NonExhaustiveMatch`] (`E0004`) rather than
//! silently lowering to `unreachable` UB.

#![forbid(unsafe_code)]

use blaze_hash::{FixedState, HashMap, Set, SetOpts};
use blaze_own::blaze_int::idx;
use blaze_own::{Alloc, Vec};

use crate::body::{Arm, Expr, Lit, Pat};
use crate::columns::UnionPat;
use crate::diag::{About, At, DiagCode};
use crate::error::{CheckError, Limit, Stop, table_alloc};
use crate::ids::{ExprId, ItemKey, Name, PatId};
use crate::machine::{Lower, Machine};
#[cfg(feature = "regex")]
use crate::regex_dfa::{RegexArm, RegexDfaErrorKind, RegexDfaLimits, check_regex_match};
use crate::ty::{Cause, Ty, TyList, TyView, TypeCtx};
use crate::world::{Adt, AdtKind, Def, Field, TypeAttrs, Variant, World};

/// Maximum matrix recursion depth (Rule 18).
const MAX_DEPTH: usize = 16;
/// Maximum total matrix usefulness steps per `match` expression (Rule 18).
const MAX_STEPS: usize = 4096;
/// One row can spell the entire byte domain under a single or-pattern.
const MAX_ROW_EXPANSION_STEPS: usize = 1 + 256;
/// A single specialization may duplicate every wildcard row into every
/// branch before the next DFS step. Bound total materialized cells too.
pub(super) const MAX_CELLS: usize = MAX_STEPS * MAX_DEPTH * MAX_DEPTH;
/// Largest slice length enumerated during matrix specialization.
const MAX_SLICE_LEN_CHECK: usize = 16;
/// Maximum depth when checking whether a type is uninhabited (Rule 18).
const MAX_UNINHAB_DEPTH: usize = 8;
/// Maximum total node evaluations per `is_uninhabited` query (prevents exponential blowup
/// on wide/recursive ADTs, Rule 18).
const MAX_UNINHAB_STEPS: usize = 256;

/// Closed, zero-based domain. Flipping the sign bit puts two's-complement
/// constants in increasing numeric order, including the i128 extrema.
#[derive(Clone, Copy)]
struct Domain {
    last: u128,
    sign: u128,
}

enum RankedRange {
    Unknown,
    Empty,
    Closed(u128, u128),
}

impl Domain {
    // Dense ranks put U+E000 immediately after U+D7FF.
    const CHAR: Self = Self { last: 0x10ffff - 0x800, sign: 0 };

    fn integer(width: u8, signed: bool) -> Option<Self> {
        // Pointer-sized bounds are unknown without the target's width.
        if width == 0 || width > 128 {
            return None;
        }
        let last = u128::MAX >> (128 - width);
        let sign = if signed { 1u128 << (width - 1) } else { 0 };
        Some(Self { last, sign })
    }

    fn rank(self, bits: u128) -> Option<u128> {
        if self.last == Self::CHAR.last {
            return match bits {
                0..=0xd7ff => Some(bits),
                0xe000..=0x10ffff => Some(bits - 0x800),
                _ => None,
            };
        }
        (bits <= self.last).then_some(bits ^ self.sign)
    }

    fn range(
        self, lo: Option<PatId>, hi: Option<PatId>, inclusive: bool,
        mut rank: impl FnMut(PatId) -> Result<Option<u128>, Stop>,
    ) -> Result<RankedRange, Stop> {
        let start = match lo {
            Some(id) => rank(id)?,
            None => Some(0),
        };
        let end = match hi {
            Some(id) => rank(id)?,
            None => Some(self.last),
        };
        let (Some(a), Some(b)) = (start, end) else { return Ok(RankedRange::Unknown) };
        let exclusive = hi.is_some() && !inclusive;
        if b < a || (exclusive && b == a) {
            return Ok(RankedRange::Empty);
        }
        Ok(RankedRange::Closed(a, if exclusive { b - 1 } else { b }))
    }

    fn covered<T>(self, intervals: &mut [(u128, u128, T)]) -> bool {
        intervals.sort_unstable_by_key(|&(lo, hi, _)| (lo, hi));
        let mut next = 0u128;
        for &(lo, hi, _) in intervals.iter() {
            if lo > next {
                return false;
            }
            if hi == self.last {
                return true;
            }
            next = next.max(hi.saturating_add(1));
        }
        false
    }
}

struct ScalarCoverage<'a> {
    intervals: Vec<(u128, u128), Alloc<'a>>,
    byte_ranks: [u64; 4],
    bool_mask: u8,
    unresolved: bool,
    rows: usize,
}

impl<'a> ScalarCoverage<'a> {
    fn new(alloc: Alloc<'a>) -> Self {
        Self {
            intervals: Vec::new_in(alloc),
            byte_ranks: [0; 4],
            bool_mask: 0,
            unresolved: false,
            rows: 0,
        }
    }

    fn is_complete(&self, domain: Domain) -> bool {
        self.intervals.as_slice() == [(0, domain.last)]
    }

    fn cover_range(&mut self, domain: Domain, range: RankedRange) -> Result<bool, Stop> {
        if domain.last == u128::from(u8::MAX) {
            return self.cover_byte(range);
        }
        match range {
            RankedRange::Unknown => self.unresolved = true,
            RankedRange::Empty => {}
            RankedRange::Closed(lo, hi) => {
                // Both endpoints increase strictly. The touching intervals form
                // one contiguous run, even when the new range bridges gaps.
                let intervals = self.intervals.as_slice();
                let start = intervals.partition_point(|&(_, b)| b.saturating_add(1) < lo);
                let end = intervals.partition_point(|&(a, _)| a <= hi.saturating_add(1));
                if start == end {
                    self.intervals.try_insert_slice_shift(start, &[(lo, hi)]).map_err(table_alloc)?;
                } else {
                    let run = self.intervals.get_mut(start..end).ok_or(CheckError::Limit(Limit::Table))?;
                    let &(_, last) = run.last().ok_or(CheckError::Limit(Limit::Table))?;
                    let first = run.first_mut().ok_or(CheckError::Limit(Limit::Table))?;
                    *first = (lo.min(first.0), hi.max(last));
                    if start + 1 < end {
                        drop(self.intervals.drain(start + 1..end));
                    }
                }
            }
        }
        // Only the matrix can resolve an unknown endpoint, including on later rows.
        Ok(self.unresolved || self.is_complete(domain))
    }

    fn cover_byte(&mut self, range: RankedRange) -> Result<bool, Stop> {
        match range {
            // An unresolved endpoint cannot rule out coverage, even on later rows.
            RankedRange::Unknown => self.byte_ranks = [u64::MAX; 4],
            RankedRange::Empty => {}
            RankedRange::Closed(lo, hi) => {
                let (Ok(lo), Ok(hi)) = (u8::try_from(lo), u8::try_from(hi)) else {
                    return Err(CheckError::Limit(Limit::Table).into());
                };
                let first = lo >> 6;
                let last = hi >> 6;
                let words = self.byte_ranks.get_mut(usize::from(first)..=usize::from(last))
                    .ok_or(CheckError::Limit(Limit::Table))?;
                for (index, word) in (first..=last).zip(words) {
                    let lower = if index == first { lo & 63 } else { 0 };
                    let upper = if index == last { hi & 63 } else { 63 };
                    *word |= (u64::MAX << lower) & (u64::MAX >> (63 - upper));
                }
            }
        }
        Ok(self.byte_ranks == [u64::MAX; 4])
    }
}

/// A missing column (including a rest gap) is unconstrained for that row.
/// Only columns still short after every previous row can rule out coverage.
/// Keep those sparsely so an array rest costs nothing for omitted elements.
pub(crate) struct PayloadCoverage<'a> {
    scalar: ScalarCoverage<'a>,
    columns: HashMap<u64, ScalarCoverage<'a>, Alloc<'a>>,
}

impl<'a> PayloadCoverage<'a> {
    pub(super) fn new(alloc: Alloc<'a>) -> Self {
        Self { scalar: ScalarCoverage::new(alloc), columns: HashMap::new_in(alloc) }
    }
}

/// One cell in a Maranget pattern matrix.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Cell {
    Wild,
    Pat(PatId),
}

/// One active type. Fields and variant starts are stacked in reverse declaration
/// order, so popping visits fields in source order without a Vec per variant.
#[derive(Clone, Copy)]
struct ProductFrame {
    owner: Ty,
    fields: usize,
    variants: usize,
}

impl ProductFrame {
    fn next_field(self, variants: &[usize], fields: &mut Vec<Ty, Alloc<'_>>) -> Option<Ty> {
        if variants.len() > self.variants && fields.len() > *variants.last()? {
            fields.pop()
        } else {
            None
        }
    }
}

struct Inhabitation<'a> {
    // Only complete root queries have identical depth, step budget and active set.
    roots: HashMap<Ty, bool, Alloc<'a>>,
    // Within one query, None marks an active ancestor and Some is a finished node.
    nodes: HashMap<Ty, Option<bool>, Alloc<'a>>,
    stack: Vec<ProductFrame, Alloc<'a>>,
    fields: Vec<Ty, Alloc<'a>>,
    variants: Vec<usize, Alloc<'a>>,
}

impl<'a> Inhabitation<'a> {
    fn new(alloc: Alloc<'a>) -> Self {
        Self {
            roots: HashMap::new_in(alloc),
            nodes: HashMap::new_in(alloc),
            stack: Vec::new_in(alloc),
            fields: Vec::new_in(alloc),
            variants: Vec::new_in(alloc),
        }
    }
}

type Row<'a> = Vec<Cell, Alloc<'a>>;
type Matrix<'a> = Vec<Row<'a>, Alloc<'a>>;
type Columns<'a> = Vec<Ty, Alloc<'a>>;
type MatrixTask<'a> = (Matrix<'a>, Columns<'a>, usize, Option<Ty>);

/// Index each constructor row once. The last bucket holds the defaults
/// shared by all constructors, including structural union members.
fn group_rows<'a>(
    rows: &[Row<'a>],
    count: usize,
    alloc: Alloc<'a>,
    mut variant: impl FnMut(PatId) -> Result<Option<usize>, CheckError>,
) -> Result<Vec<Vec<usize, Alloc<'a>>, Alloc<'a>>, Stop> {
    if count > MAX_STEPS {
        return Err(CheckError::Limit(Limit::Steps).into());
    }
    let mut groups = Vec::try_with_capacity_in(count + 1, alloc).map_err(table_alloc)?;
    for _ in 0..=count {
        groups.try_push(Vec::new_in(alloc)).map_err(|r| table_alloc(r.why))?;
    }
    for (i, row) in rows.iter().enumerate() {
        let bucket = match row.first() {
            Some(Cell::Wild) => groups.last_mut().ok_or(CheckError::Limit(Limit::Table))?,
            Some(&Cell::Pat(p)) => {
                let Some(v) = variant(p)? else { continue };
                groups.get_mut(v).filter(|_| v < count)
                    .ok_or(CheckError::Malformed(crate::Malformed::Pat(p)))?
            }
            None => continue,
        };
        bucket.try_push(i).map_err(|r| table_alloc(r.why))?;
    }
    Ok(groups)
}

fn match_variants<'w>(adt: Adt<'w>) -> Result<&'w [Variant], CheckError> {
    match adt.kind {
        AdtKind::Enum => Ok(adt.variants),
        AdtKind::Struct => {
            if adt.variants.len() != 1 {
                return Err(CheckError::Malformed(crate::Malformed::List {
                    column: "struct variants", start: 0,
                    len: crate::table_index(adt.variants.len())?,
                }));
            }
            Ok(adt.variants)
        }
        AdtKind::Union => Ok(&[]),
    }
}

/// Pending siblings own their buffers. Only completed tasks return storage here.
pub(crate) struct MatrixScratch<'a> {
    remaining_cells: usize,
    // Sparse columns in the machine are in evaluation order. Index once per
    // body, retaining the last resolution just like a reverse lookup.
    indexed: [usize; 3],
    defs: HashMap<PatId, Def, Alloc<'a>>,
    generic_consts: Set<PatId, FixedState, Alloc<'a>>,
    union_pats: HashMap<PatId, UnionPat, Alloc<'a>>,
    outer_tags: HashMap<TyList, HashMap<Ty, u32, Alloc<'a>>, Alloc<'a>>,
    work: Vec<MatrixTask<'a>, Alloc<'a>>,
    matrices: Vec<Matrix<'a>, Alloc<'a>>,
    rows: Vec<Row<'a>, Alloc<'a>>,
    columns: Vec<Columns<'a>, Alloc<'a>>,
    expand: Row<'a>,
    inhabitation: Inhabitation<'a>,
}

impl<'a> MatrixScratch<'a> {
    fn new(alloc: Alloc<'a>) -> Self {
        Self {
            remaining_cells: MAX_CELLS,
            indexed: [0; 3],
            defs: HashMap::new_in(alloc),
            generic_consts: Set::new(SetOpts { hasher: FixedState, alloc, capacity: None }),
            union_pats: HashMap::new_in(alloc),
            outer_tags: HashMap::new_in(alloc),
            work: Vec::new_in(alloc),
            matrices: Vec::new_in(alloc),
            rows: Vec::new_in(alloc),
            columns: Vec::new_in(alloc),
            expand: Vec::new_in(alloc),
            inhabitation: Inhabitation::new(alloc),
        }
    }

    pub(crate) fn indexed_past(&self, lengths: [usize; 3]) -> bool {
        self.indexed.iter().zip(lengths).any(|(&indexed, len)| indexed > len)
    }

    fn index_new_patterns(
        &mut self, defs: &[(At, Def)], consts: &[(At, TyList)], unions: &[(PatId, UnionPat)],
    ) -> Result<(), Stop> {
        let [d, c, u] = self.indexed;
        for &(site, def) in defs.get(d..).ok_or(CheckError::Limit(Limit::Table))? {
            if let At::Pat(p) = site {
                *self.defs.try_get_or_insert_with(&p, |&id| (id, def)).map_err(table_alloc)? = def;
            }
        }
        for &(site, _) in consts.get(c..).ok_or(CheckError::Limit(Limit::Table))? {
            if let At::Pat(p) = site {
                self.generic_consts.try_get_or_insert_with(&p, |&id| id).map_err(table_alloc)?;
            }
        }
        for &(p, kind) in unions.get(u..).ok_or(CheckError::Limit(Limit::Table))? {
            *self.union_pats.try_get_or_insert_with(&p, |&id| (id, kind)).map_err(table_alloc)? = kind;
        }
        self.indexed = [defs.len(), consts.len(), unions.len()];
        Ok(())
    }

    fn pat_ctor_def(&self, p: PatId) -> Option<(ItemKey, u32)> {
        let &Def::Ctor { adt, variant, .. } = self.defs.get(&p)? else { return None };
        Some((adt, variant))
    }

    // Outside a union a binding annotation is an equality check, not a discriminant.
    fn is_catch_all(&self, p: PatId, pat: Pat) -> bool {
        matches!(pat, Pat::Wild)
            || matches!(pat, Pat::Bind { sub: None, .. })
                && !matches!(self.defs.get(&p), Some(Def::Ctor { .. } | Def::Const(_)))
                && !matches!(self.union_pats.get(&p), Some(UnionPat::Variant(_)))
    }

    fn recycle(&mut self, mut matrix: Matrix<'a>) -> Result<(), Stop> {
        while let Some(row) = matrix.pop() {
            self.rows.try_push(row).map_err(|r| table_alloc(r.why))?;
        }
        self.matrices.try_push(matrix).map_err(|r| table_alloc(r.why))?;
        Ok(())
    }

    fn charge(&mut self, len: usize) -> Result<(), Stop> {
        self.remaining_cells = self.remaining_cells.checked_sub(len.max(1))
            .ok_or(CheckError::Limit(Limit::Steps))?;
        Ok(())
    }

    fn row(&mut self, len: usize, alloc: Alloc<'a>) -> Result<Row<'a>, Stop> {
        self.charge(len)?;
        let mut row = self.rows.pop().unwrap_or_else(|| Vec::new_in(alloc));
        row.clear();
        row.try_reserve(len).map_err(table_alloc)?;
        Ok(row)
    }

    fn matrix(&mut self, alloc: Alloc<'a>) -> Matrix<'a> {
        self.matrices.pop().unwrap_or_else(|| Vec::new_in(alloc))
    }

    fn types(&mut self, len: usize, alloc: Alloc<'a>) -> Result<Columns<'a>, Stop> {
        self.charge(len)?;
        let mut types = self.columns.pop().unwrap_or_else(|| Vec::new_in(alloc));
        types.clear();
        types.try_reserve(len).map_err(table_alloc)?;
        Ok(types)
    }
}

impl<'a, W: World, C: TypeCtx> Machine<'_, '_, '_, 'a, W, C> {
    fn indexed_matrix_scratch(&mut self) -> Result<blaze_own::Box<MatrixScratch<'a>, Alloc<'a>>, Stop> {
        let mut scratch = match self.matrix_scratch.take() {
            Some(cache) => cache,
            None => blaze_own::Box::try_new_in(MatrixScratch::new(self.alloc), self.alloc)
                .map_err(|r| table_alloc(r.why))?,
        };
        scratch.index_new_patterns(&self.defs, &self.const_args, &self.union_pats)?;
        Ok(scratch)
    }

    /// Run the same bounded usefulness search as a match with one unguarded arm.
    /// Products of literals and wildcards need no body-wide resolution index.
    pub(super) fn payload_covers_type(&mut self, root: PatId, needs_index: bool, steps: &mut usize) -> Result<bool, Stop> {
        let ty = self.checked_pat_ty(root)?;
        if needs_index {
            return self.payloads_cover_type(core::slice::from_ref(&root), ty, steps);
        }
        let mut scratch = MatrixScratch::new(self.alloc);
        Ok(self.matrix_has_uncovered_budgeted(core::iter::once(root), ty, &mut scratch, steps)?.is_none())
    }

    /// Use the reference-stripped view for union discrimination, but check
    /// explicit references against their own type since some may be implicit.
    fn peel_payload(&mut self, mut id: PatId, view: TyView) -> Result<(PatId, Pat), Stop> {
        let mut pat = self.body.pat(id)?;
        let mut fuel = crate::machine::RECURSION_LIMIT;
        while let Pat::Ref { inner, .. } | Pat::Bind { sub: Some(inner), .. } = pat {
            if let Pat::Ref { mutbl, .. } = pat {
                let ty = self.checked_pat_ty(id)?;
                if !matches!(self.view(ty), TyView::Ref(m, _) if m == mutbl) {
                    break;
                }
            } else if matches!(view, TyView::Union(_)) && matches!(pat, Pat::Bind { ty: Some(_), .. }) {
                break;
            }
            fuel = fuel.checked_sub(1).ok_or(CheckError::Limit(Limit::Steps))?;
            id = inner;
            pat = self.body.pat(id)?;
        }
        Ok((id, pat))
    }

    /// Coverage of a product requires coverage of every projection. Inspect
    /// only this row, leaving correlations between columns to the matrix.
    pub(super) fn payloads_may_cover(
        &mut self, root: PatId, member: Ty, coverage: &mut PayloadCoverage<'a>, rows: usize,
    ) -> Result<bool, Stop> {
        let peeled = self.peel_refs_resolved(member)?;
        let view = self.ty.view(peeled);
        let (root, pat) = self.peel_payload(root, view)?;
        let mut possible = true;
        let mut project = |m: &mut Self, pos: u64, id: PatId| -> Result<(), Stop> {
            let ty = m.peel_refs_resolved(m.checked_pat_ty(id)?)?;
            let scalar = m.ty.view(ty);
            let (id, field) = m.peel_payload(id, scalar)?;
            let column = if rows == 1 {
                coverage.columns.try_get_or_insert_with(&pos, |&i| (i, ScalarCoverage::new(m.alloc)))
                    .map_err(table_alloc)?
            } else if let Some(column) = coverage.columns.get_mut(&pos) {
                column
            } else {
                return Ok(());
            };
            if column.rows.checked_add(1) == Some(rows) && !m.record_scalar_payload(id, field, scalar, column)? {
                column.rows = rows;
                possible = false;
            }
            Ok(())
        };
        if let Pat::Tuple { elems, rest } | Pat::TupleStruct { elems, rest, .. } | Pat::Slice { elems, rest } = pat {
            let width = if let TyView::Tuple(types) = view {
                u64::from(self.ty.list_len(types))
            } else if let TyView::Array(_, length) = view {
                let Some(len) = self.len_of(length) else { return Ok(rows > 1) };
                len
            } else if let TyView::Adt(key, _) = view {
                let Some(adt) = self.reads.adt(key)? else { return Ok(rows > 1) };
                let [variant] = match_variants(adt)? else { return Ok(rows > 1) };
                u64::from(crate::table_index(adt.checked_fields(variant)?.len())?)
            } else {
                return Ok(rows > 1);
            };
            // Tuple rests are gaps. Slice rests occupy a slot in the pattern list.
            let prefix = rest.unwrap_or(elems.len);
            let suffix = elems.len.saturating_sub(prefix)
                .saturating_sub(u32::from(matches!(pat, Pat::Slice { rest: Some(_), .. })));
            let pats = self.body.pat_list(elems)?;
            for (pos, &id) in (0..prefix).zip(pats) {
                project(self, u64::from(pos), id)?;
            }
            for (offset, &id) in (1..=suffix).zip(pats.iter().rev()) {
                let Some(pos) = width.checked_sub(u64::from(offset)) else { return Ok(rows > 1) };
                project(self, pos, id)?;
            }
        } else if let (TyView::Adt(key, _), Pat::Struct { fields, .. }) = (view, pat) {
            let Some(adt) = self.reads.adt(key)? else { return Ok(rows > 1) };
            let [variant] = match_variants(adt)? else { return Ok(rows > 1) };
            let declared = adt.checked_fields(variant)?;
            for field in self.body.field_pat_list(fields)? {
                let Some(pos) = self.find_adt_field(key, 0, declared, field.name)? else { return Ok(rows > 1) };
                project(self, u64::from(pos), field.pat)?;
            }
        } else {
            possible = self.record_scalar_payload(root, pat, view, &mut coverage.scalar)?;
        }
        // Only ranges bypass irrefutable_payload's single-row matrix search.
        Ok(possible && (rows > 1 || matches!(pat, Pat::Range { .. })))
    }

    /// Alternatives contribute to the same row. Charge each before queuing it
    /// so nested or-patterns share one expansion budget.
    fn record_scalar_payload(
        &mut self, mut id: PatId, mut pat: Pat, view: TyView, coverage: &mut ScalarCoverage<'a>,
    ) -> Result<bool, Stop> {
        let mut pending = Vec::new_in(self.alloc);
        let mut remaining = MAX_ROW_EXPANSION_STEPS - 1;
        let mut possible = false;
        loop {
            if let Pat::Or { alts } = pat {
                let alternatives = self.body.pat_list(alts)?;
                remaining = remaining.checked_sub(alternatives.len()).ok_or(CheckError::Limit(Limit::Steps))?;
                pending.try_extend_from_slice(alternatives).map_err(table_alloc)?;
            } else {
                possible |= self.scalar_may_cover(id, pat, view, coverage)?;
            }
            let Some(next) = pending.pop() else { return Ok(possible) };
            (id, pat) = self.peel_payload(next, view)?;
        }
    }

    /// Keep literal-only columns independent of the resolution index.
    fn scalar_rank(&mut self, id: PatId, domain: Domain) -> Result<Option<u128>, Stop> {
        if !matches!(self.body.pat(id)?, Pat::Path(_)) {
            return self.literal_rank(id, domain);
        }
        let scratch = self.indexed_matrix_scratch()?;
        let rank = self.const_rank(id, domain, &scratch);
        self.matrix_scratch = Some(scratch);
        rank
    }

    /// Track distinct ranks across rows, including repeated literals and overlapping ranges.
    fn scalar_may_cover(&mut self, id: PatId, pat: Pat, view: TyView, coverage: &mut ScalarCoverage<'a>) -> Result<bool, Stop> {
        if matches!(view, TyView::Bool) {
            coverage.bool_mask |= if let Pat::Lit(Lit::Bool(value)) = pat {
                1 << u8::from(value)
            } else if let Some(rank) = self.scalar_rank(id, Domain { last: 1, sign: 0 })? {
                1 << rank
            } else {
                3
            };
            return Ok(coverage.bool_mask == 3);
        }
        let domain = if let TyView::Int(i) = view {
            Domain::integer(i.bit_width(0), true)
        } else if let TyView::Uint(u) = view {
            Domain::integer(u.bit_width(0), false)
        } else if matches!(view, TyView::Char) {
            Some(Domain::CHAR)
        } else {
            None
        };
        let Some(domain) = domain else {
            // The matrix cannot exhaust an open or target-dependent domain with literals alone.
            coverage.unresolved |= !matches!(view, TyView::Int(_) | TyView::Uint(_) | TyView::Float(_) | TyView::Str)
                || !matches!(pat, Pat::Lit(_) | Pat::NegLit(_));
            return Ok(coverage.unresolved);
        };
        let range = if let Pat::Range { lo, hi, inclusive } = pat {
            domain.range(lo, hi, inclusive, |id| self.scalar_rank(id, domain))?
        } else if let Some(rank) = self.scalar_rank(id, domain)? {
            RankedRange::Closed(rank, rank)
        } else {
            RankedRange::Unknown
        };
        coverage.cover_range(domain, range)
    }

    /// Keep only the resolution index and reusable buffers across searches.
    /// Charge repeated prefix scans before materializing rows. A single DFS
    /// visit can otherwise revisit every previous arm for just one step.
    pub(super) fn payloads_cover_type(&mut self, roots: &[PatId], ty: Ty, steps: &mut usize) -> Result<bool, Stop> {
        if roots.len() >= MAX_STEPS.saturating_sub(*steps) {
            return Err(CheckError::Limit(Limit::Steps).into());
        }
        *steps += roots.len();
        let mut scratch = self.indexed_matrix_scratch()?;
        let uncovered = self.matrix_has_uncovered_budgeted(roots.iter().copied(), ty, &mut scratch, steps);
        self.matrix_scratch = Some(scratch);
        Ok(uncovered?.is_none())
    }

    /// Checks exhaustiveness of every `Expr::Match` in the body (including structural unions
    /// `T | U`, both top-level and nested inside compound scrutinees).
    pub(crate) fn check_match_exhaustiveness(&mut self) -> Result<(), Stop> {
        let body = self.body;
        let mut matches = body.exprs.iter().enumerate().filter_map(|(ix, &node)| {
            let Expr::Match { scrutinee, arms } = node else { return None };
            Some((ix, scrutinee, arms))
        }).peekable();
        if matches.peek().is_none() {
            return Ok(());
        }

        let mut scratch = self.indexed_matrix_scratch()?;
        let mut errors = Set::new(SetOpts { hasher: FixedState, alloc: self.alloc, capacity: None });
        let mut indexed = 0;
        let mut pending: Vec<PatId, Alloc<'a>> = Vec::new_in(self.alloc);
        for (ix, scrutinee, arms_list) in matches {
            let match_expr = ExprId(crate::table_index(ix)?);
            // Skip if an error was already reported on this match expression or its scrutinee
            // (avoids cascading E0004 on type-broken code).
            for diag in self.diags.get(indexed..).ok_or(CheckError::Limit(Limit::Table))? {
                errors.try_get_or_insert_with(&diag.at, |&at| at).map_err(table_alloc)?;
            }
            indexed = self.diags.len();
            if errors.contains(&At::Expr(match_expr)) || errors.contains(&At::Expr(scrutinee)) {
                continue;
            }
            let &raw_ty = self.expr_ty.get(scrutinee.ix())
                .ok_or(CheckError::Malformed(crate::Malformed::Expr(scrutinee)))?;
            let scr_ty = self.ty.shallow_resolve(raw_ty);
            let peeled = self.peel_refs_resolved(scr_ty)?;
            if matches!(self.view(peeled), TyView::Error | TyView::Infer(_)) {
                continue;
            }

            let arms = self.body.arm_list(arms_list)?;
            if arms.len() > MAX_STEPS {
                return Err(CheckError::Limit(Limit::Steps).into());
            }
            let mut has_error_pat = false;
            let mut remaining = MAX_CELLS;
            for arm in arms {
                if errors.contains(&At::Pat(arm.pat)) {
                    has_error_pat = true;
                    break;
                }
                // ZIR's spare rest nodes are never reachable through an arm.
                // A reachable hole must not disable the whole proof.
                if self.pat_contains_missing(arm.pat, &mut pending, &mut remaining, |_: PatId| false)? {
                    return Err(CheckError::Malformed(crate::Malformed::Pat(arm.pat)).into());
                }
            }
            if has_error_pat {
                continue;
            }

            // String matches containing `re"..."` (`Pat::Regex`) delegate to the exact
            // Boolean-algebra DFA engine (`crate::regex_dfa::check_regex_match`) for shadowed-arm
            // detection and exact exhaustiveness + shortest missing witness generation.
            #[cfg(feature = "regex")]
            if matches!(self.view(peeled), TyView::Str) && self.arms_contain_regex(arms)? {
                self.check_regex_match_exhaustiveness(match_expr, scr_ty, arms, &scratch)?;
                continue;
            }

            if self.trivially_covered(peeled, arms, &scratch)? {
                continue;
            }
            let unguarded = arms.iter().filter(|arm| arm.guard.is_none()).map(|arm| arm.pat);
            if let Some(uncovered) = self.matrix_has_uncovered_budgeted(unguarded, scr_ty, &mut scratch, &mut 0)? {
                self.diag(DiagCode::NonExhaustiveMatch, At::Expr(match_expr), About::expected(uncovered));
            }
        }
        Ok(())
    }

    /// Sufficient proofs only. Partial coverage still uses the original DFS order
    /// and budget, including when the omitted variants might be uninhabited.
    fn trivially_covered(&mut self, ty: Ty, arms: &[Arm], scratch: &MatrixScratch<'a>) -> Result<bool, Stop> {
        let (mut seen_false, mut seen_true) = (false, false);
        for arm in arms {
            if arm.guard.is_some() {
                continue;
            }
            // An or-pattern can fill the normalization budget before a later
            // arm. Let the matrix apply its usual cutoff in that case.
            let pat = self.body.pat(arm.pat)?;
            if matches!(pat, Pat::Range { .. } | Pat::Or { .. } | Pat::Ref { .. } | Pat::Bind { sub: Some(_), .. }) {
                return Ok(false);
            }
            if scratch.is_catch_all(arm.pat, pat) {
                return Ok(true);
            }
            if let Pat::Lit(Lit::Bool(b)) = pat {
                seen_false |= !b;
                seen_true |= b;
            }
        }
        if matches!(self.view(ty), TyView::Bool) {
            return Ok(seen_false && seen_true);
        }
        Ok(false)
    }

    fn covers_all_variants(&self, key: ItemKey, variants: usize, norm: &[Row<'a>], scratch: &MatrixScratch<'a>) -> Result<bool, Stop> {
        if norm.len() < variants {
            return Ok(false);
        }
        let mut covered = crate::scratch_vec::<bool>(self.alloc);
        with alloc = self.alloc { covered.try_resize(variants, false) }.map_err(table_alloc)?;
        'arm: for row in norm {
            let pat = match row.first() {
                Some(&Cell::Pat(pat)) => pat,
                Some(Cell::Wild) => return Ok(true),
                None => continue,
            };
            let Some((owner, variant)) = scratch.pat_ctor_def(pat) else { continue };
            if owner != key {
                continue;
            }
            match self.body.pat(pat)? {
                Pat::Path(_) => {}
                Pat::TupleStruct { elems, .. } => {
                    for &p in self.body.pat_list(elems)? {
                        if !scratch.is_catch_all(p, self.body.pat(p)?) {
                            continue 'arm;
                        }
                    }
                }
                Pat::Struct { fields, .. } => {
                    for field in self.body.field_pat_list(fields)? {
                        if !scratch.is_catch_all(field.pat, self.body.pat(field.pat)?) {
                            continue 'arm;
                        }
                    }
                }
                Pat::Lit(_) | Pat::NegLit(_) | Pat::Missing | Pat::Wild | Pat::Bind { .. }
                | Pat::Tuple { .. } | Pat::Ref { .. } | Pat::Record { .. } | Pat::Or { .. }
                | Pat::Slice { .. } | Pat::Range { .. } | Pat::Regex { .. } => continue,
            }
            if let Some(slot) = covered.get_mut(idx(variant)) {
                *slot = true;
            }
        }
        Ok(covered.iter().all(|&seen| seen))
    }

    /// Returns `true` iff any arm pattern in `arms` contains a `Pat::Regex` leaf.
    #[cfg(feature = "regex")]
    fn arms_contain_regex(&self, arms: &[Arm]) -> Result<bool, Stop> {
        let limit = self.body.pats.len().saturating_add(1);
        let mut stack = crate::scratch_vec::<PatId>(self.alloc);
        with alloc = self.alloc { stack.try_reserve(16) }.map_err(table_alloc)?;
        for arm in arms {
            stack.clear();
            with alloc = self.alloc { stack.try_push(arm.pat) }.map_err(|r| table_alloc(r.why))?;
            let mut steps = 0usize;
            while let Some(pid) = stack.pop() {
                steps += 1;
                if steps > limit || steps > MAX_STEPS {
                    return Err(CheckError::Limit(Limit::Steps).into());
                }
                match self.body.pat(pid)? {
                    Pat::Regex { .. } => return Ok(true),
                    Pat::Bind { sub: Some(s), .. } | Pat::Ref { inner: s, .. } => {
                        with alloc = self.alloc { stack.try_push(s) }.map_err(|r| table_alloc(r.why))?;
                    }
                    Pat::Or { alts } => {
                        let list = self.body.pat_list(alts)?;
                        if list.len().saturating_add(stack.len()) > MAX_STEPS - steps {
                            return Err(CheckError::Limit(Limit::Steps).into());
                        }
                        with alloc = self.alloc { stack.try_extend_from_slice(list) }.map_err(table_alloc)?;
                    }
                    Pat::Missing
                    | Pat::Wild
                    | Pat::Bind { sub: None, .. }
                    | Pat::Tuple { .. }
                    | Pat::Lit(_)
                    | Pat::NegLit(_)
                    | Pat::Path(_)
                    | Pat::TupleStruct { .. }
                    | Pat::Struct { .. }
                    | Pat::Record { .. }
                    | Pat::Slice { .. }
                    | Pat::Range { .. } => {}
                }
            }
        }
        Ok(false)
    }

    /// Delegates string `match` arms containing `Pat::Regex` to [`check_regex_match`], emitting
    /// exact shadowed-arm (`DiagCode::RedundantPattern` with shortest witness), missing-witness
    /// (`DiagCode::NonExhaustiveMatch` with shortest counterexample), and invalid-regex
    /// (`DiagCode::InvalidRegexPattern`) diagnostics.
    #[cfg(feature = "regex")]
    fn check_regex_match_exhaustiveness(
        &mut self,
        match_expr: ExprId,
        scr_ty: Ty,
        arms: &[Arm],
        scratch: &MatrixScratch<'a>,
    ) -> Result<(), Stop> {
        let limit = self.body.pats.len().saturating_add(1);
        let mut regex_arms = crate::scratch_vec::<RegexArm<'_>>(self.alloc);
        with alloc = self.alloc { regex_arms.try_reserve(arms.len()) }.map_err(table_alloc)?;
        let mut regex_pats = crate::scratch_vec::<PatId>(self.alloc);
        with alloc = self.alloc { regex_pats.try_reserve(arms.len()) }.map_err(table_alloc)?;
        let mut has_wildcard = false;
        let mut work = crate::scratch_vec::<PatId>(self.alloc);
        with alloc = self.alloc { work.try_reserve(16) }.map_err(table_alloc)?;

        for arm in arms {
            if has_wildcard {
                self.diag(DiagCode::RedundantPattern, At::Pat(arm.pat), About::found(scr_ty));
                continue;
            }
            if arm.guard.is_some() {
                continue;
            }
            work.clear();
            with alloc = self.alloc { work.try_push(arm.pat) }.map_err(|r| table_alloc(r.why))?;
            let mut steps = 0usize;
            while let Some(pid) = work.pop() {
                steps += 1;
                if steps > limit || steps > MAX_STEPS {
                    return Err(CheckError::Limit(Limit::Steps).into());
                }
                match self.body.pat(pid)? {
                    pat @ (Pat::Wild | Pat::Bind { sub: None, .. }) => {
                        has_wildcard |= scratch.is_catch_all(pid, pat);
                    }
                    Pat::Bind { sub: Some(inner), .. } | Pat::Ref { inner, .. } => {
                        with alloc = self.alloc { work.try_push(inner) }.map_err(|r| table_alloc(r.why))?;
                    }
                    Pat::Or { alts } => {
                        let list = self.body.pat_list(alts)?;
                        if list.len().saturating_add(work.len()) > MAX_STEPS - steps {
                            return Err(CheckError::Limit(Limit::Steps).into());
                        }
                        for &alt in list.iter().rev() {
                            with alloc = self.alloc { work.try_push(alt) }.map_err(|r| table_alloc(r.why))?;
                        }
                    }
                    Pat::Regex { first, len } => {
                        if regex_arms.len() >= MAX_STEPS {
                            return Err(CheckError::Limit(Limit::Steps).into());
                        }
                        let pattern = self.body.regex_text_at(first, len)?;
                        with alloc = self.alloc { regex_arms.try_push(RegexArm { pattern }) }.map_err(|r| table_alloc(r.why))?;
                        with alloc = self.alloc { regex_pats.try_push(pid) }.map_err(|r| table_alloc(r.why))?;
                    }
                    Pat::Missing
                    | Pat::Tuple { .. }
                    | Pat::Lit(_)
                    | Pat::NegLit(_)
                    | Pat::Path(_)
                    | Pat::TupleStruct { .. }
                    | Pat::Struct { .. }
                    | Pat::Record { .. }
                    | Pat::Slice { .. }
                    | Pat::Range { .. } => {}
                }
            }
        }

        if regex_arms.is_empty() {
            if !has_wildcard {
                self.diag(DiagCode::NonExhaustiveMatch, At::Expr(match_expr), About::expected(scr_ty));
            }
            return Ok(());
        }

        match check_regex_match(
            regex_arms.as_slice(),
            has_wildcard,
            RegexDfaLimits::SHIPPED,
            self.alloc,
        ) {
            Ok(report) => {
                for dead in report.dead_arms.as_slice() {
                    if let Some(&pat_id) = regex_pats.get(dead.arm_index) {
                        let about = match &dead.witness {
                            Some(w) => About::found_named(scr_ty, Name::of(w.as_str())),
                            None => About::found(scr_ty),
                        };
                        self.diag(DiagCode::RedundantPattern, At::Pat(pat_id), about);
                    }
                }
                if !report.exhaustive {
                    let about = match &report.missing_witness {
                        Some(w) => About::expected_named(scr_ty, Name::of(w.as_str())),
                        None => About::expected(scr_ty),
                    };
                    self.diag(DiagCode::NonExhaustiveMatch, At::Expr(match_expr), about);
                }
            }
            Err(err) => {
                let arm_at = |arm_idx: Option<usize>| -> At {
                    arm_idx
                        .and_then(|i| regex_pats.get(i).copied())
                        .map_or(At::Expr(match_expr), At::Pat)
                };
                let (at, says) = match err.kind {
                    RegexDfaErrorKind::Parse { arm, .. } => (
                        arm_at(Some(arm)),
                        "invalid or non-regular `re\"...\"` pattern (backreferences and lookaround are not regular)",
                    ),
                    RegexDfaErrorKind::UnsupportedAnchor { arm, .. } => (
                        arm_at(Some(arm)),
                        "unsupported anchor in full-string `re\"...\"` pattern",
                    ),
                    RegexDfaErrorKind::NfaStateBudgetExceeded { .. }
                    | RegexDfaErrorKind::DfaStateBudgetExceeded { .. }
                    | RegexDfaErrorKind::TooManyMinterms { .. }
                    | RegexDfaErrorKind::TooManyArms { .. } => {
                        return Err(CheckError::Limit(Limit::Steps).into());
                    }
                    RegexDfaErrorKind::Alloc(cause) => return Err(table_alloc(cause).into()),
                };
                self.diag(
                    DiagCode::InvalidRegexPattern,
                    at,
                    About::Rule { rule: "pat.regex", says },
                );
            }
        }
        Ok(())
    }

    #[cfg(feature = "regex")]
    fn nested_regex_exhaustive(&self, arms: &[RegexArm<'_>], wild: bool) -> Result<bool, Stop> {
        match check_regex_match(arms, wild, RegexDfaLimits::SHIPPED, self.alloc) {
            Ok(report) => Ok(report.exhaustive),
            Err(err) => match err.kind {
                // pat_rule already diagnoses invalid regexes at their pattern sites.
                RegexDfaErrorKind::Parse { .. } | RegexDfaErrorKind::UnsupportedAnchor { .. } => Ok(false),
                RegexDfaErrorKind::Alloc(cause) => Err(table_alloc(cause).into()),
                RegexDfaErrorKind::NfaStateBudgetExceeded { .. }
                | RegexDfaErrorKind::DfaStateBudgetExceeded { .. }
                | RegexDfaErrorKind::TooManyMinterms { .. }
                | RegexDfaErrorKind::TooManyArms { .. } => Err(CheckError::Limit(Limit::Steps).into()),
            },
        }
    }

    /// Peels `&T` / `&mut T` layers off `ty` after shallow resolution, to the pattern checker's limit.
    pub(super) fn peel_refs_resolved(&mut self, mut ty: Ty) -> Result<Ty, Stop> {
        for _ in 0..=crate::machine::RECURSION_LIMIT {
            ty = self.ty.shallow_resolve(ty);
            let TyView::Ref(_, inner) = self.ty.view(ty) else { return Ok(ty) };
            ty = inner;
        }
        Err(CheckError::Limit(Limit::Steps).into())
    }

    /// Inspect the whole pattern, including payloads. Reuse the stack across arms, so a
    /// large or-pattern cannot hide missing syntax or an error behind a fixed stack limit.
    pub(super) fn pat_contains_missing(
        &self,
        root: PatId,
        pending: &mut Vec<PatId, Alloc<'a>>,
        remaining: &mut usize,
        has_error: impl Fn(PatId) -> bool,
    ) -> Result<bool, Stop> {
        pending.clear();
        pending.try_push(root).map_err(|r| table_alloc(r.why))?;
        let mut local = self.body.pats.len()
            .saturating_add(self.body.pat_lists.len())
            .saturating_add(self.body.field_pats.len());
        while let Some(p) = pending.pop() {
            if local == 0 {
                return Err(CheckError::Limit(Limit::Table).into());
            }
            local -= 1;
            *remaining = remaining.checked_sub(1).ok_or(CheckError::Limit(Limit::Steps))?;
            let available = (*remaining).min(local).saturating_sub(pending.len());
            if has_error(p) {
                return Ok(true);
            }
            match self.body.pat(p)? {
                Pat::Missing => return Ok(true),
                Pat::Bind { sub: Some(s), .. } | Pat::Ref { inner: s, .. } => pending.try_push(s).map_err(|r| table_alloc(r.why))?,
                Pat::Tuple { elems, .. }
                | Pat::TupleStruct { elems, .. }
                | Pat::Slice { elems, .. }
                | Pat::Or { alts: elems } => {
                    let children = self.body.pat_list(elems)?;
                    if children.len() > available {
                        return Err(CheckError::Limit(Limit::Steps).into());
                    }
                    pending.try_extend_from_slice(children).map_err(table_alloc)?;
                }
                Pat::Struct { fields, .. } | Pat::Record { fields, .. } => {
                    let children = self.body.field_pat_list(fields)?;
                    if children.len() > available {
                        return Err(CheckError::Limit(Limit::Steps).into());
                    }
                    for fp in children {
                        pending.try_push(fp.pat).map_err(|r| table_alloc(r.why))?;
                    }
                }
                Pat::Range { lo, hi, .. } => {
                    if let Some(p) = lo {
                        pending.try_push(p).map_err(|r| table_alloc(r.why))?;
                    }
                    if let Some(p) = hi {
                        pending.try_push(p).map_err(|r| table_alloc(r.why))?;
                    }
                }
                Pat::Wild
                | Pat::Bind { sub: None, .. }
                | Pat::Lit(_)
                | Pat::NegLit(_)
                | Pat::Path(_)
                | Pat::Regex { .. } => {}
            }
        }
        Ok(false)
    }

    /// A decisive product/union bit can hide an earlier cold ADT, e.g. `(Cold, !)`.
    /// Only bypass the walk for a flat root whose visited prefix needs no reads.
    /// Inside the walk shortcut leaves only, so each field still costs one step.
    fn known_uninhabited(&self, t: Ty, at_root: bool) -> Option<bool> {
        use blaze_ty::{Prop, PropState};
        let known = |ty| match self.ty.prop_state(ty, Prop::IS_UNINHABITED) {
            PropState::True => Some(true),
            PropState::False => Some(false),
            PropState::Unknown => None,
        };
        let answer = known(t)?;
        let leaf = |view| {
            matches!(
                view,
                TyView::Never
                    | TyView::Bool
                    | TyView::Char
                    | TyView::Int(_)
                    | TyView::Uint(_)
                    | TyView::Float(_)
                    | TyView::Str
                    | TyView::OutRef(_)
                    | TyView::Ptr(_, _)
                    | TyView::Slice(_)
                    | TyView::FnDef(_, _)
                    | TyView::FnPtr(_, _)
            )
        };
        let view = self.ty.view(t);
        if leaf(view) {
            return Some(answer);
        }
        if !at_root {
            return None;
        }
        let field = |ty| known(ty).filter(|_| leaf(self.ty.view(ty)));
        match view {
            TyView::Tuple(list) | TyView::Record(_, list) | TyView::Union(list) => {
                let decisive = !matches!(view, TyView::Union(_));
                let len = self.ty.list_len(list);
                if idx(len) >= MAX_UNINHAB_STEPS {
                    return None;
                }
                for i in 0..len {
                    if field(self.ty.list_get(list, i))? == decisive {
                        break;
                    }
                }
            }
            TyView::Pat(base, _) => {
                field(base)?;
            }
            // The arena accepts u128 lengths. The walker requires a positive u64.
            TyView::Array(elem, len) => {
                let TyView::ConstValue { bits, .. } = self.ty.view(len) else { return None };
                if u64::try_from(bits).is_err() {
                    return None;
                }
                if bits != 0 {
                    field(elem)?;
                }
            }
            TyView::Never | TyView::Bool | TyView::Char | TyView::Int(_) | TyView::Uint(_)
            | TyView::Float(_) | TyView::Str | TyView::Ref(_, _) | TyView::OutRef(_)
            | TyView::Ptr(_, _) | TyView::Slice(_) | TyView::FnDef(_, _) | TyView::FnPtr(_, _)
            | TyView::Adt(_, _) | TyView::Closure(_, _) | TyView::ClosureOf { .. }
            | TyView::CoroutineOf { .. } | TyView::Future(_, _, _) | TyView::Param(_)
            | TyView::Alias { .. } | TyView::Opaque(_, _) | TyView::Infer(_) | TyView::Error
            | TyView::ConstValue { .. } | TyView::ConstParam(_) | TyView::ConstInfer(_)
            | TyView::Dynamic(_) | TyView::ExTrait(_, _) | TyView::ExProj { .. }
            | TyView::ExAuto(_) | TyView::Foreign(_) => return None,
        }
        Some(answer)
    }

    /// A future variant is always a possible inhabitant, even when today's
    /// definition has no variants. Both matrix paths must record this dependency.
    pub(super) fn open_enum(&mut self, key: ItemKey) -> Result<bool, Stop> {
        Ok(self.reads.attrs(key)?.0 & TypeAttrs::NON_EXHAUSTIVE != 0
            && !self.reads.same_crate(self.body.owner, key)?)
    }

    fn match_field_ty(&mut self, key: ItemKey, adt: Adt<'_>, args: TyList, field: &Field) -> Result<Ty, Stop> {
        // An inaccessible field can only be omitted. Model it as one opaque
        // possibility, preserving positional indices without leaking emptiness.
        if adt.kind == AdtKind::Struct && !self.reads.member_visible(key, field.name)? {
            return Ok(self.common.unit);
        }
        self.lower(adt.types, field.ty, Lower::Args(args), Cause::Body)
    }

    /// Conservatively checks whether `ty` is proven uninhabited (`!`, 0-variant enum, or a
    /// tuple/record/struct/non-empty array with an uninhabited field — e.g. `Result<T, Infallible>`'s
    /// `Err` payload).
    /// Uses an explicit iterative worklist with cycle detection, memoization, and a hard step
    /// budget (zero direct recursion, bounded time & memory per Rule 18).
    fn is_uninhabited(&mut self, ty: Ty, cache: &mut Inhabitation<'a>) -> Result<bool, Stop> {
        let root = self.peel_refs_resolved(ty)?;
        if let Some(answer) = self.known_uninhabited(root, true) {
            return Ok(answer);
        }
        if let Some(&answer) = cache.roots.get(&root) {
            return Ok(answer);
        }
        let Inhabitation { roots, nodes, stack, fields, variants } = cache;
        nodes.clear();
        stack.clear();
        fields.clear();
        variants.clear();
        let mut depth_truncated = false;
        let mut next = root;

        'eval: for _ in 0..MAX_UNINHAB_STEPS {
            let t = if stack.is_empty() || stack.len() >= MAX_UNINHAB_DEPTH {
                next
            } else {
                self.peel_refs_resolved(next)?
            };
            let frame = ProductFrame { owner: t, fields: fields.len(), variants: variants.len() };
            let mut empty = if stack.len() >= MAX_UNINHAB_DEPTH {
                depth_truncated = true;
                false
            } else if let Some(answer) = self.known_uninhabited(t, false).filter(|_| !stack.is_empty()) {
                answer
            } else if let Some(&cached) = nodes.get(&t) {
                // A back edge is conservatively inhabited, never a proof of emptiness.
                cached.unwrap_or(false)
            } else {
                // A type is empty iff every variant has at least one empty field.
                // Products have one variant, structural union members one field each.
                match self.view(t) {
                    TyView::Never => {}
                    TyView::Union(members) => {
                        if idx(self.ty.list_len(members)) > MAX_STEPS {
                            return Err(CheckError::Limit(Limit::Steps).into());
                        }
                        for i in (0..self.ty.list_len(members)).rev() {
                            variants.try_push(fields.len()).map_err(|r| table_alloc(r.why))?;
                            fields.try_push(self.ty.list_get(members, i)).map_err(|r| table_alloc(r.why))?;
                        }
                    }
                    TyView::Tuple(elems) | TyView::Record(_, elems) => {
                        if idx(self.ty.list_len(elems)) > MAX_STEPS {
                            return Err(CheckError::Limit(Limit::Steps).into());
                        }
                        variants.try_push(fields.len()).map_err(|r| table_alloc(r.why))?;
                        for i in (0..self.ty.list_len(elems)).rev() {
                            fields.try_push(self.ty.list_get(elems, i)).map_err(|r| table_alloc(r.why))?;
                        }
                    }
                    TyView::Pat(base, _) => {
                        variants.try_push(fields.len()).map_err(|r| table_alloc(r.why))?;
                        fields.try_push(base).map_err(|r| table_alloc(r.why))?;
                    }
                    TyView::Array(elem, len) => {
                        variants.try_push(fields.len()).map_err(|r| table_alloc(r.why))?;
                        if self.len_of(len).is_some_and(|n| n > 0) {
                            fields.try_push(elem).map_err(|r| table_alloc(r.why))?;
                        }
                    }
                    TyView::Adt(k, args) => {
                        if let Some(adt) = self.reads.adt(k)? {
                            let cases = match_variants(adt)?;
                            // A unit variant proves inhabitation without reading any payloads.
                            if (adt.kind == AdtKind::Enum && self.open_enum(k)?)
                                || adt.kind == AdtKind::Union
                                || cases.iter().any(|v| v.fields.len == 0)
                            {
                                variants.try_push(fields.len()).map_err(|r| table_alloc(r.why))?;
                            } else {
                                let mut remaining = MAX_STEPS;
                                for v in cases.iter().rev() {
                                    let declared = adt.checked_fields(v)?;
                                    remaining = remaining.checked_sub(declared.len())
                                        .ok_or(CheckError::Limit(Limit::Steps))?;
                                    variants.try_push(fields.len()).map_err(|r| table_alloc(r.why))?;
                                    for f in declared.iter().rev() {
                                        fields.try_push(self.match_field_ty(k, adt, args, f)?).map_err(|r| table_alloc(r.why))?;
                                    }
                                }
                            }
                        } else {
                            variants.try_push(fields.len()).map_err(|r| table_alloc(r.why))?;
                        }
                    }
                    TyView::Bool
                    | TyView::Char
                    | TyView::Int(_)
                    | TyView::Uint(_)
                    | TyView::Float(_)
                    | TyView::Str
                    | TyView::Ref(_, _)
                    | TyView::OutRef(_)
                    | TyView::Ptr(_, _)
                    | TyView::Slice(_)
                    | TyView::FnDef(_, _)
                    | TyView::FnPtr(_, _)
                    | TyView::Closure(_, _)
                    | TyView::ClosureOf { .. }
                    | TyView::CoroutineOf { .. }
                    | TyView::Future(_, _, _)
                    | TyView::Param(_)
                    | TyView::Alias { .. }
                    | TyView::Opaque(_, _)
                    | TyView::Infer(_)
                    | TyView::Error
                    | TyView::ConstValue { .. }
                    | TyView::ConstParam(_)
                    | TyView::ConstInfer(_)
                    | TyView::Dynamic(_)
                    | TyView::ExTrait(_, _)
                    | TyView::ExProj { .. }
                    | TyView::ExAuto(_)
                    | TyView::Foreign(_) => variants.try_push(fields.len()).map_err(|r| table_alloc(r.why))?,
                }
                if let Some(child) = frame.next_field(variants, fields) {
                    nodes.try_get_or_insert_with(&t, |&key| (key, None)).map_err(table_alloc)?;
                    stack.try_push(frame).map_err(|r| table_alloc(r.why))?;
                    next = child;
                    continue 'eval;
                }
                let result = variants.len() == frame.variants;
                fields.truncate(frame.fields);
                variants.truncate(frame.variants);
                nodes.try_get_or_insert_with(&t, |&key| (key, Some(result))).map_err(table_alloc)?;
                result
            };

            while let Some(&parent) = stack.last() {
                if empty {
                    // One empty field rules out this variant. Try the next variant.
                    let Some(start) = variants.pop() else {
                        // No complete proof of emptiness. Leave the root uncached.
                        return Ok(false);
                    };
                    fields.truncate(start);
                }
                if let Some(child) = parent.next_field(variants, fields) {
                    next = child;
                    continue 'eval;
                }
                // Exhausting all variants proves emptiness. Exhausting just the
                // fields of a live variant proves nothing about emptiness.
                empty = variants.len() == parent.variants;
                stack.pop();
                fields.truncate(parent.fields);
                variants.truncate(parent.variants);
                if empty || !depth_truncated {
                    *nodes.get_mut(&parent.owner).ok_or(CheckError::Limit(Limit::Table))? = Some(empty);
                } else {
                    nodes.remove(&parent.owner);
                }
            }
            if empty || !depth_truncated {
                roots.try_get_or_insert_with(&root, |&key| (key, empty)).map_err(table_alloc)?;
            }
            return Ok(empty);
        }
        // Never publish an unfinished traversal. The next query resets all stacks.
        Err(CheckError::Limit(Limit::Steps).into())
    }

    /// Expands column 0 of `rows` by peeling `Pat::Ref`, `Pat::Bind { sub: Some(..) }`, and
    /// flattening `Pat::Or { alts }`, converting unguarded `Pat::Wild` / `Pat::Bind { sub: None }`
    /// into `Cell::Wild`.
    fn normalize_col0(
        &mut self,
        mut rows: Matrix<'a>,
        scratch: &mut MatrixScratch<'a>,
    ) -> Result<Matrix<'a>, Stop> {
        let mut out = scratch.matrix(self.alloc);
        out.try_reserve(rows.len()).map_err(table_alloc)?;
        for mut row in rows.drain(..) {
            let Some(&c0) = row.first() else { continue };
            scratch.expand.clear();
            scratch.expand.try_push(c0).map_err(|r| table_alloc(r.why))?;
            let mut expand_steps = 0usize;
            while let Some(cell) = scratch.expand.pop() {
                expand_steps += 1;
                if expand_steps > MAX_ROW_EXPANSION_STEPS || out.len() >= MAX_STEPS {
                    return Err(CheckError::Limit(Limit::Steps).into());
                }
                let head = match cell {
                    Cell::Wild => Cell::Wild,
                    Cell::Pat(pid) => match self.body.pat(pid)? {
                        pat if scratch.is_catch_all(pid, pat) => Cell::Wild,
                        Pat::Range { lo: None, hi: None, .. } => Cell::Wild,
                        // Only a variant binding introduces a payload column. The
                        // inner pattern retains its input union for push_union_col0.
                        Pat::Bind { sub: Some(inner), .. }
                            if !matches!(scratch.union_pats.get(&pid), Some(UnionPat::Variant(_))) =>
                        {
                            scratch.expand.try_push(Cell::Pat(inner)).map_err(|r| table_alloc(r.why))?;
                            continue;
                        }
                        Pat::Ref { inner, .. } => {
                            scratch.expand.try_push(Cell::Pat(inner)).map_err(|r| table_alloc(r.why))?;
                            continue;
                        }
                        Pat::Or { alts } => {
                            let alternatives = self.body.pat_list(alts)?;
                            if alternatives.len().saturating_add(scratch.expand.len()) > MAX_ROW_EXPANSION_STEPS - expand_steps {
                                return Err(CheckError::Limit(Limit::Steps).into());
                            }
                            for &a in alternatives.iter().rev() {
                                scratch.expand.try_push(Cell::Pat(a)).map_err(|r| table_alloc(r.why))?;
                            }
                            continue;
                        }
                        Pat::Missing
                        | Pat::Wild
                        | Pat::Bind { .. }
                        | Pat::Tuple { .. }
                        | Pat::Lit(_)
                        | Pat::NegLit(_)
                        | Pat::Path(_)
                        | Pat::TupleStruct { .. }
                        | Pat::Struct { .. }
                        | Pat::Record { .. }
                        | Pat::Slice { .. }
                        | Pat::Range { .. }
                        | Pat::Regex { .. } => cell,
                    },
                };
                // Only extra or-pattern alternatives need their own row.
                *row.first_mut().ok_or(CheckError::Limit(Limit::Table))? = head;
                if scratch.expand.is_empty() {
                    out.try_push(row).map_err(|r| table_alloc(r.why))?;
                    break;
                }
                let mut copy = scratch.row(row.len(), self.alloc)?;
                copy.try_extend_from_slice(&row).map_err(table_alloc)?;
                out.try_push(copy).map_err(|r| table_alloc(r.why))?;
            }
        }
        scratch.matrices.try_push(rows).map_err(|r| table_alloc(r.why))?;
        Ok(out)
    }

    /// Returns `Ok(Some(witness_ty))` iff the pattern matrix `rows` leaves at least one inhabited
    /// value of `col_tys` uncovered (Maranget usefulness of the wildcard vector). For a top-level
    /// structural union scrutinee, `witness_ty` is the exact first missing union member; otherwise
    /// it is the scrutinee type.
    /// Uses an explicit iterative DFS worklist (zero direct recursion per Rule 18).
    fn matrix_has_uncovered_budgeted(
        &mut self, patterns: impl Iterator<Item = PatId>, root_ty: Ty, scratch: &mut MatrixScratch<'a>,
        steps: &mut usize,
    ) -> Result<Option<Ty>, Stop> {
        // A witness ends the previous search before its siblings are popped.
        scratch.work.clear();
        scratch.remaining_cells = MAX_CELLS;
        scratch.inhabitation.roots.clear();
        let mut rows = scratch.matrix(self.alloc);
        for pat in patterns {
            let mut row = scratch.row(1, self.alloc)?;
            row.try_push(Cell::Pat(pat)).map_err(|r| table_alloc(r.why))?;
            rows.try_push(row).map_err(|r| table_alloc(r.why))?;
        }
        let mut types = scratch.types(1, self.alloc)?;
        types.try_push(root_ty).map_err(|r| table_alloc(r.why))?;
        scratch.work.try_push((rows, types, 0, None)).map_err(|r| table_alloc(r.why))?;

        while let Some((rows, col_tys, depth, witness)) = scratch.work.pop() {
            if *steps >= MAX_STEPS || depth >= MAX_DEPTH {
                return Err(CheckError::Limit(Limit::Steps).into());
            }
            *steps += 1;
            // A truncated row must never become an unconditional terminal row.
            if rows.iter().any(|row| row.len() != col_tys.len()) {
                return Err(CheckError::Limit(Limit::Table).into());
            }
            if col_tys.is_empty() {
                if rows.is_empty() {
                    return Ok(Some(witness.unwrap_or(root_ty)));
                }
                scratch.recycle(rows)?;
                scratch.columns.try_push(col_tys).map_err(|r| table_alloc(r.why))?;
                continue;
            }
            if rows.is_empty() {
                let mut any_uninhab = false;
                for &ct in &col_tys {
                    if self.is_uninhabited(ct, &mut scratch.inhabitation)? {
                        any_uninhab = true;
                        break;
                    }
                }
                if !any_uninhab {
                    if witness.is_none() && depth == 0 && col_tys.len() == 1 {
                        let peeled = self.peel_refs_resolved(root_ty)?;
                        if let TyView::Union(members) = self.view(peeled) {
                            let count = self.ty.list_len(members);
                            for vi in 0..count {
                                let member_ty = self.ty.list_get(members, vi);
                                if !self.is_uninhabited(member_ty, &mut scratch.inhabitation)? {
                                    return Ok(Some(member_ty));
                                }
                            }
                            continue;
                        }
                    }
                    return Ok(Some(witness.unwrap_or(root_ty)));
                }
                scratch.recycle(rows)?;
                scratch.columns.try_push(col_tys).map_err(|r| table_alloc(r.why))?;
                continue;
            }

            let norm = self.normalize_col0(rows, scratch)?;
            // Reference, @ and or-patterns can expose a catch-all only after expansion.
            let covered = col_tys.len() == 1 && norm.iter().any(|row| row.first() == Some(&Cell::Wild));
            if !covered {
                self.specialize(&norm, &col_tys, depth, witness, scratch, MAX_STEPS.saturating_sub(*steps))?;
            }
            scratch.recycle(norm)?;
            scratch.columns.try_push(col_tys).map_err(|r| table_alloc(r.why))?;
        }
        Ok(None)
    }

    fn specialize(
        &mut self,
        norm: &[Row<'a>],
        col_tys: &[Ty],
        depth: usize,
        witness: Option<Ty>,
        scratch: &mut MatrixScratch<'a>,
        remaining_steps: usize,
    ) -> Result<(), Stop> {
        let (&first, rest_tys) = col_tys.split_first().ok_or(CheckError::Limit(Limit::Table))?;
        let ty0 = self.peel_refs_resolved(first)?;

        // An unconstrained column has the same continuation for every
        // constructor. Splitting here doubles work per ignored boolean and
        // can exhaust the entire budget before reaching the tested suffix.
        if norm.iter().all(|r| r.first() == Some(&Cell::Wild)) {
            if !self.is_uninhabited(ty0, &mut scratch.inhabitation)? {
                self.push_wildcards_only_col0(norm, rest_tys, depth, witness, scratch)?;
            }
            return Ok(());
        }
        let view = self.view(ty0);
        match view {
            TyView::Never => {}
            TyView::Error | TyView::Infer(_) => {
                self.push_wildcards_only_col0(norm, rest_tys, depth, witness, scratch)?;
            }

            TyView::Union(members) => {
                self.push_union_col0(norm, members, rest_tys, depth, witness, scratch)?;
            }

            TyView::Bool => {
                let boolean = Domain { last: 1, sign: 0 };
                for want in [true, false] {
                    let mut sub_bool = scratch.matrix(self.alloc);
                    for r in norm.iter() {
                        let matched = match r.first().copied() {
                            Some(Cell::Wild) => true,
                            Some(Cell::Pat(p)) => {
                                let pat = self.body.pat(p)?;
                                matches!(pat, Pat::Lit(Lit::Bool(b)) if b == want)
                                    || (matches!(pat, Pat::Path(_))
                                        && self.const_rank(p, boolean, scratch)? == Some(u128::from(want)))
                            }
                            None => false,
                        };
                        if matched {
                            let mut nr = scratch.row(rest_tys.len(), self.alloc)?;
                            nr.try_extend_from_slice(r.get(1..).ok_or(CheckError::Limit(Limit::Table))?).map_err(table_alloc)?;
                            sub_bool.try_push(nr).map_err(|r| table_alloc(r.why))?;
                        }
                    }
                    let mut next_tys = scratch.types(rest_tys.len(), self.alloc)?;
                    next_tys.try_extend_from_slice(rest_tys).map_err(table_alloc)?;
                    scratch.work.try_push((sub_bool, next_tys, depth + 1, witness)).map_err(|r| table_alloc(r.why))?;
                }
            }

            TyView::Tuple(elems) => {
                let count = self.ty.list_len(elems);
                let arity = idx(count);
                let mut next_tys_tup = scratch.types(arity.saturating_add(rest_tys.len()), self.alloc)?;
                for i in 0..count {
                    next_tys_tup.try_push(self.ty.list_get(elems, i)).map_err(|r| table_alloc(r.why))?;
                }
                next_tys_tup.try_extend_from_slice(rest_tys).map_err(table_alloc)?;

                let mut sub_tup = scratch.matrix(self.alloc);
                for r in norm.iter() {
                    let mut nr_tup = scratch.row(next_tys_tup.len(), self.alloc)?;
                    match r.first().copied() {
                        Some(Cell::Wild) => {
                            for _ in 0..arity {
                                nr_tup.try_push(Cell::Wild).map_err(|r| table_alloc(r.why))?;
                            }
                        }
                        Some(Cell::Pat(p)) => match self.body.pat(p)? {
                            Pat::Tuple { elems: pe, rest } => {
                                let pats = self.body.pat_list(pe)?;
                                if !self.push_positional_subpats(pats, rest, arity, &mut nr_tup)? {
                                    continue;
                                }
                            }
                            Pat::Path(_)
                            | Pat::Missing
                            | Pat::Wild
                            | Pat::Bind { .. }
                            | Pat::Ref { .. }
                            | Pat::Lit(_)
                            | Pat::NegLit(_)
                            | Pat::TupleStruct { .. }
                            | Pat::Struct { .. }
                            | Pat::Record { .. }
                            | Pat::Or { .. }
                            | Pat::Slice { .. }
                            | Pat::Range { .. }
                            | Pat::Regex { .. } => continue,
                        },
                        None => continue,
                    }
                    nr_tup.try_extend_from_slice(r.get(1..).ok_or(CheckError::Limit(Limit::Table))?).map_err(table_alloc)?;
                    sub_tup.try_push(nr_tup).map_err(|r| table_alloc(r.why))?;
                }
                scratch.work.try_push((sub_tup, next_tys_tup, depth + 1, witness)).map_err(|r| table_alloc(r.why))?;
            }

            TyView::Adt(adt_key, adt_args) => {
                self.push_adt_col0(norm, adt_key, adt_args, rest_tys, depth, witness, scratch)?;
            }

            TyView::Record(_, _) => {
                let mut fields: Vec<(Name, Ty), Alloc<'a>> = Vec::try_with_capacity_in(8, self.alloc).map_err(table_alloc)?;
                let Some(flat) = self.flatten_record(ty0, &mut fields)? else {
                    self.push_wildcards_only_col0(norm, rest_tys, depth, witness, scratch)?;
                    return Ok(());
                };
                if let Some(tail_ty) = flat.tail {
                    if self.is_uninhabited(tail_ty, &mut scratch.inhabitation)? {
                        return Ok(());
                    }
                }
                let arity = fields.len();
                let mut next_tys_rec = scratch.types(arity.saturating_add(rest_tys.len()), self.alloc)?;
                let mut positions = blaze_hash::HashMap::new_in(self.alloc);
                for (pos, &(name, fty)) in fields.iter().enumerate() {
                    *positions.try_get_or_insert_with(&name, |&key| (key, pos)).map_err(table_alloc)? = pos;
                    next_tys_rec.try_push(fty).map_err(|r| table_alloc(r.why))?;
                }
                next_tys_rec.try_extend_from_slice(rest_tys).map_err(table_alloc)?;

                let mut sub_rec = scratch.matrix(self.alloc);
                for r in norm.iter() {
                    let mut nr_rec = scratch.row(next_tys_rec.len(), self.alloc)?;
                    match r.first().copied() {
                        Some(Cell::Wild) => {
                            for _ in 0..arity {
                                nr_rec.try_push(Cell::Wild).map_err(|r| table_alloc(r.why))?;
                            }
                        }
                        Some(Cell::Pat(p)) => match self.body.pat(p)? {
                            Pat::Record { fields: pat_fields, .. } => {
                                for _ in 0..arity {
                                    nr_rec.try_push(Cell::Wild).map_err(|r| table_alloc(r.why))?;
                                }
                                let fps = self.body.field_pat_list(pat_fields)?;
                                let mut unknown_field = false;
                                for fp in fps {
                                    if let Some(slot) = positions.get(&fp.name).and_then(|&pos| nr_rec.get_mut(pos)) {
                                        if *slot != Cell::Wild {
                                            return Err(CheckError::Malformed(crate::Malformed::Pat(p)).into());
                                        }
                                        *slot = Cell::Pat(fp.pat);
                                    } else {
                                        unknown_field = true;
                                        break;
                                    }
                                }
                                if unknown_field {
                                    // Pattern constrains a field outside the known flattened row
                                    // (unresolved tail or error): do not treat it as covering all
                                    // values of that unknown field.
                                    continue;
                                }
                            }
                            Pat::Path(_)
                            | Pat::Missing
                            | Pat::Wild
                            | Pat::Bind { .. }
                            | Pat::Tuple { .. }
                            | Pat::Ref { .. }
                            | Pat::Lit(_)
                            | Pat::NegLit(_)
                            | Pat::TupleStruct { .. }
                            | Pat::Struct { .. }
                            | Pat::Or { .. }
                            | Pat::Slice { .. }
                            | Pat::Range { .. }
                            | Pat::Regex { .. } => continue,
                        },
                        None => continue,
                    }
                    nr_rec.try_extend_from_slice(r.get(1..).ok_or(CheckError::Limit(Limit::Table))?).map_err(table_alloc)?;
                    sub_rec.try_push(nr_rec).map_err(|r| table_alloc(r.why))?;
                }
                scratch.work.try_push((sub_rec, next_tys_rec, depth + 1, witness)).map_err(|r| table_alloc(r.why))?;
            }

            TyView::Int(ity) => {
                let domain = Domain::integer(ity.bit_width(0), true);
                self.push_open_domain_col0(norm, domain, rest_tys, depth, witness, scratch, remaining_steps)?;
            }
            TyView::Uint(uty) => {
                let domain = Domain::integer(uty.bit_width(0), false);
                self.push_open_domain_col0(norm, domain, rest_tys, depth, witness, scratch, remaining_steps)?;
            }
            TyView::Char => {
                self.push_open_domain_col0(norm, Some(Domain::CHAR), rest_tys, depth, witness, scratch, remaining_steps)?;
            }
            TyView::Float(_) => {
                self.push_wildcards_only_col0(norm, rest_tys, depth, witness, scratch)?;
            }
            #[cfg(not(feature = "regex"))]
            TyView::Str => {
                self.push_wildcards_only_col0(norm, rest_tys, depth, witness, scratch)?;
            }
            #[cfg(feature = "regex")]
            TyView::Str => {
                // Nested regex patterns (e.g. `(re".*",)` or `Some(re"" | re".+")`): if this
                // is the final column and the column-0 regex union proves Σ* coverage, the
                // sub-matrix is exhaustively covered; otherwise specialize on wildcards plus
                // any individually universal regex rows (e.g. `(re".*", true)` + `(re".*", false)`).
                let mut col0_regex: Vec<RegexArm<'_>, Alloc<'a>> =
                    Vec::try_with_capacity_in(norm.len(), self.alloc).map_err(table_alloc)?;
                let mut has_wild = false;
                for r in norm.iter() {
                    match r.first().copied() {
                        Some(Cell::Wild) => has_wild = true,
                        Some(Cell::Pat(p)) => {
                            if let Pat::Regex { first, len } = self.body.pat(p)? {
                                let pattern = self.body.regex_text_at(first, len)?;
                                col0_regex.try_push(RegexArm { pattern }).map_err(|r| table_alloc(r.why))?;
                            }
                        }
                        None => {}
                    }
                }
                if !col0_regex.is_empty() && rest_tys.is_empty() {
                    if self.nested_regex_exhaustive(&col0_regex, has_wild)? {
                        return Ok(());
                    }
                }
                if !col0_regex.is_empty() && !rest_tys.is_empty() {
                    let mut sub = scratch.matrix(self.alloc);
                    for r in norm.iter() {
                        let is_universal = match r.first().copied() {
                            Some(Cell::Wild) => true,
                            Some(Cell::Pat(p)) => {
                                if let Pat::Regex { first, len } = self.body.pat(p)? {
                                    let pattern = self.body.regex_text_at(first, len)?;
                                    self.nested_regex_exhaustive(&[RegexArm { pattern }], false)?
                                } else {
                                    false
                                }
                            }
                            None => false,
                        };
                        if is_universal {
                            let mut nr = scratch.row(rest_tys.len(), self.alloc)?;
                            nr.try_extend_from_slice(r.get(1..).ok_or(CheckError::Limit(Limit::Table))?).map_err(table_alloc)?;
                            sub.try_push(nr).map_err(|r| table_alloc(r.why))?;
                        }
                    }
                    let mut next_tys = scratch.types(rest_tys.len(), self.alloc)?;
                    next_tys.try_extend_from_slice(rest_tys).map_err(table_alloc)?;
                    scratch.work.try_push((sub, next_tys, depth + 1, witness)).map_err(|r| table_alloc(r.why))?;
                } else {
                    self.push_wildcards_only_col0(norm, rest_tys, depth, witness, scratch)?;
                }
            }
            TyView::Slice(elem_ty) | TyView::Array(elem_ty, _) => {
                // Only the empty byte string covers every value of its length.
                // Use the same exact row for length discovery and specialization.
                let slice_pattern = |pat: Pat| {
                    if matches!(pat, Pat::Lit(Lit::ByteStr(0))) {
                        Pat::Slice { elems: crate::List::EMPTY, rest: None }
                    } else {
                        pat
                    }
                };
                let mut beyond_exact = 0usize;
                let mut max_prefix = 0usize;
                let mut max_suffix = 0usize;
                let mut has_slice = false;
                for r in norm.iter() {
                    let Some(&Cell::Pat(p)) = r.first() else { continue };
                    let Pat::Slice { elems, rest } = slice_pattern(self.body.pat(p)?) else { continue };
                    has_slice = true;
                    let len = self.body.pat_list(elems)?.len();
                    if let Some(pos) = rest {
                        let prefix = idx(pos);
                        if prefix >= len {
                            return Err(CheckError::Malformed(crate::Malformed::Pat(p)).into());
                        }
                        max_prefix = max_prefix.max(prefix);
                        max_suffix = max_suffix.max(len.saturating_sub(prefix + 1));
                    } else {
                        beyond_exact = beyond_exact.max(len + 1);
                    }
                }
                // Longer slices are equivalent once no exact arm matches and the
                // longest prefix and suffix (possibly from different arms) are disjoint.
                let (lower, upper) = if let TyView::Array(_, length) = view {
                    if !has_slice {
                        self.push_wildcards_only_col0(norm, rest_tys, depth, witness, scratch)?;
                        return Ok(());
                    }
                    let Some(n) = self.len_of(length) else {
                        self.push_wildcards_only_col0(norm, rest_tys, depth, witness, scratch)?;
                        return Ok(());
                    };
                    if n > 0 && self.is_uninhabited(elem_ty, &mut scratch.inhabitation)? {
                        return Ok(());
                    }
                    let len = blaze_own::blaze_int::Cast::<u64, usize>::narrow(n)
                        .map_err(|cause| CheckError::Limit(Limit::Narrowed(cause)))?;
                    // With only rest patterns, every row ignores the middle.
                    // Keep the real length when prefix and suffix overlap.
                    let width = if beyond_exact == 0 {
                        len.min(max_prefix + max_suffix)
                    } else {
                        len
                    };
                    (width, width)
                } else if self.is_uninhabited(elem_ty, &mut scratch.inhabitation)? {
                    (0, 0)
                } else {
                    (0, beyond_exact.max(max_prefix + max_suffix))
                };
                if upper > MAX_SLICE_LEN_CHECK {
                    return Err(CheckError::Limit(Limit::Steps).into());
                }
                for len in (lower..=upper).rev() {
                    let mut sub_tys = scratch.types(len + rest_tys.len(), self.alloc)?;
                    for _ in 0..len {
                        sub_tys.try_push(elem_ty).map_err(|r| table_alloc(r.why))?;
                    }
                    sub_tys.try_extend_from_slice(rest_tys).map_err(table_alloc)?;

                    let mut sub = scratch.matrix(self.alloc);
                    for r in norm.iter() {
                        let tail = r.get(1..).ok_or(CheckError::Limit(Limit::Table))?;
                        match r.first().copied() {
                            Some(Cell::Wild) => {
                                let mut nr = scratch.row(len + tail.len(), self.alloc)?;
                                for _ in 0..len {
                                    nr.try_push(Cell::Wild).map_err(|r| table_alloc(r.why))?;
                                }
                                nr.try_extend_from_slice(tail).map_err(table_alloc)?;
                                sub.try_push(nr).map_err(|r| table_alloc(r.why))?;
                            }
                            Some(Cell::Pat(p)) => match slice_pattern(self.body.pat(p)?) {
                                Pat::Slice { elems, rest: None } => {
                                    let list = self.body.pat_list(elems)?;
                                    if list.len() == len {
                                        let mut nr = scratch.row(len + tail.len(), self.alloc)?;
                                        for &ep in list {
                                            nr.try_push(Cell::Pat(ep)).map_err(|r| table_alloc(r.why))?;
                                        }
                                        nr.try_extend_from_slice(tail).map_err(table_alloc)?;
                                        sub.try_push(nr).map_err(|r| table_alloc(r.why))?;
                                    }
                                }
                                Pat::Slice { elems, rest: Some(rpos) } => {
                                    let list = self.body.pat_list(elems)?;
                                    let min_len = list.len().saturating_sub(1);
                                    if min_len <= len {
                                        let prefix = list.get(..idx(rpos))
                                            .ok_or(CheckError::Malformed(crate::Malformed::Pat(p)))?;
                                        let (&rest_pat, suffix) = list.get(idx(rpos)..).and_then(|s| s.split_first())
                                            .ok_or(CheckError::Malformed(crate::Malformed::Pat(p)))?;
                                        // Only an unconstrained rest can justify wildcard gap cells.
                                        let mut gap_pat = rest_pat;
                                        if let Pat::Bind { sub: Some(inner), .. } = self.body.pat(rest_pat)? {
                                            if scratch.union_pats.get(&rest_pat).is_some() {
                                                continue;
                                            }
                                            gap_pat = inner;
                                        }
                                        if !scratch.is_catch_all(gap_pat, self.body.pat(gap_pat)?) {
                                            continue;
                                        }
                                        let gap = len.saturating_sub(prefix.len() + suffix.len());
                                        let mut nr = scratch.row(len + tail.len(), self.alloc)?;
                                        for &ep in prefix {
                                            nr.try_push(Cell::Pat(ep)).map_err(|r| table_alloc(r.why))?;
                                        }
                                        for _ in 0..gap {
                                            nr.try_push(Cell::Wild).map_err(|r| table_alloc(r.why))?;
                                        }
                                        for &ep in suffix {
                                            nr.try_push(Cell::Pat(ep)).map_err(|r| table_alloc(r.why))?;
                                        }
                                        nr.try_extend_from_slice(tail).map_err(table_alloc)?;
                                        sub.try_push(nr).map_err(|r| table_alloc(r.why))?;
                                    }
                                }
                                Pat::Lit(_) | Pat::NegLit(_) | Pat::Missing | Pat::Wild | Pat::Path(_)
                                | Pat::Bind { .. } | Pat::Tuple { .. } | Pat::Ref { .. }
                                | Pat::TupleStruct { .. } | Pat::Struct { .. } | Pat::Record { .. }
                                | Pat::Or { .. } | Pat::Range { .. } | Pat::Regex { .. } => {}
                            },
                            None => {}
                        }
                    }
                    scratch.work.try_push((sub, sub_tys, depth + 1, witness)).map_err(|r| table_alloc(r.why))?;
                }
            }

            // All other inhabited types (references, pointers, pattern-refined types, fn items/ptrs,
            // generic params, opaques, aliases, trait objects, closures, futures, extern types, consts):
            // only wildcard/binding patterns cover the domain.
            TyView::Ref(_, _)
            | TyView::OutRef(_)
            | TyView::Ptr(_, _)
            | TyView::Pat(_, _)
            | TyView::FnDef(_, _)
            | TyView::FnPtr(_, _)
            | TyView::Closure(_, _)
            | TyView::ClosureOf { .. }
            | TyView::CoroutineOf { .. }
            | TyView::Future(_, _, _)
            | TyView::Param(_)
            | TyView::Alias { .. }
            | TyView::Opaque(_, _)
            | TyView::ConstValue { .. }
            | TyView::ConstParam(_)
            | TyView::ConstInfer(_)
            | TyView::Dynamic(_)
            | TyView::ExTrait(_, _)
            | TyView::ExProj { .. }
            | TyView::ExAuto(_)
            | TyView::Foreign(_) => {
                self.push_wildcards_only_col0(norm, rest_tys, depth, witness, scratch)?;
            }
        }
        Ok(())
    }

    pub(super) fn indexed_pat_def(&mut self, p: PatId) -> Result<Option<Def>, Stop> {
        let scratch = self.indexed_matrix_scratch()?;
        let def = scratch.defs.get(&p).copied();
        self.matrix_scratch = Some(scratch);
        Ok(def)
    }

    pub(super) fn indexed_union_pat(&mut self, p: PatId, outer: Option<TyList>) -> Result<Option<UnionPat>, Stop> {
        let mut scratch = self.indexed_matrix_scratch()?;
        let pattern = self.union_pattern(p, outer, &mut scratch)?;
        self.matrix_scratch = Some(scratch);
        Ok(pattern)
    }

    /// A residual binding remaps the value before its subpattern runs. Only
    /// narrowing and matrix specialization need the original discriminant.
    fn union_pattern(
        &self, p: PatId, outer: Option<TyList>, scratch: &mut MatrixScratch<'a>,
    ) -> Result<Option<UnionPat>, CheckError> {
        let pattern = scratch.union_pats.get(&p).copied();
        let (Some(UnionPat::Variant(tag)), Some(outer)) = (pattern, outer) else {
            return Ok(pattern);
        };
        let malformed = CheckError::Malformed(crate::Malformed::Pat(p));
        let count = self.ty.list_len(outer);
        if tag >= count {
            return Err(malformed);
        }
        // A singleton residual already carries its outer tag. A multi-member
        // residual is a strict subsequence of the original member list.
        if let TyView::Union(local) = self.ty.view(self.checked_pat_ty(p)?) {
            let len = self.ty.list_len(local);
            if len < count {
                if tag >= len {
                    return Err(malformed);
                }
                // Every residual of this union shares the same inverse index.
                let tags = scratch.outer_tags.try_get_or_insert_with(&outer, |&list| {
                    (list, HashMap::new_in(self.alloc))
                }).map_err(table_alloc)?;
                if tags.is_empty() {
                    for i in 0..count {
                        let member = self.ty.list_get(outer, i);
                        tags.try_get_or_insert_with(&member, |&ty| (ty, i)).map_err(table_alloc)?;
                    }
                }
                let member = self.ty.list_get(local, tag);
                let &original = tags.get(&member).filter(|&&i| i >= tag).ok_or(malformed)?;
                return Ok(Some(UnionPat::Variant(original)));
            }
        }
        Ok(pattern)
    }

    fn push_union_col0(
        &mut self,
        norm: &[Row<'a>],
        members: TyList,
        rest_tys: &[Ty],
        depth: usize,
        witness: Option<Ty>,
        scratch: &mut MatrixScratch<'a>,
    ) -> Result<(), Stop> {
        let count = self.ty.list_len(members);
        let groups = group_rows(norm, idx(count), self.alloc, |p| {
            match self.union_pattern(p, Some(members), scratch)? {
                Some(UnionPat::Variant(v)) => Ok(Some(idx(v))),
                Some(UnionPat::Residual) | None => Ok(None),
            }
        })?;
        let (defaults, branches) = groups.split_last().ok_or(CheckError::Limit(Limit::Table))?;
        for vi in (0..count).rev() {
            let member_ty = self.ty.list_get(members, vi);
            if self.is_uninhabited(member_ty, &mut scratch.inhabitation)? {
                continue;
            }
            let mut next_tys = scratch.types(1 + rest_tys.len(), self.alloc)?;
            next_tys.try_push(member_ty).map_err(|r| table_alloc(r.why))?;
            next_tys.try_extend_from_slice(rest_tys).map_err(table_alloc)?;

            let mut sub = scratch.matrix(self.alloc);
            let branch = branches.get(idx(vi)).ok_or(CheckError::Limit(Limit::Table))?;
            for &i in branch.iter().chain(defaults.iter()) {
                let r = norm.get(i).ok_or(CheckError::Limit(Limit::Table))?;
                let payload_cell = match r.first().copied() {
                    Some(Cell::Wild) => Cell::Wild,
                    Some(Cell::Pat(p)) => {
                        if let Pat::Bind { sub: Some(inner), .. } = self.body.pat(p)? {
                            Cell::Pat(inner)
                        } else {
                            Cell::Wild
                        }
                    },
                    None => continue,
                };
                let mut nr = scratch.row(1 + rest_tys.len(), self.alloc)?;
                nr.try_push(payload_cell).map_err(|r| table_alloc(r.why))?;
                nr.try_extend_from_slice(r.get(1..).ok_or(CheckError::Limit(Limit::Table))?).map_err(table_alloc)?;
                sub.try_push(nr).map_err(|r| table_alloc(r.why))?;
            }
            let branch_witness = witness.or_else(|| (depth == 0).then_some(member_ty));
            scratch.work.try_push((sub, next_tys, depth + 1, branch_witness)).map_err(|r| table_alloc(r.why))?;
        }
        Ok(())
    }

    fn literal_rank(&self, p: PatId, domain: Domain) -> Result<Option<u128>, Stop> {
        let pat = self.body.pat(p)?;
        if domain.last == Domain::CHAR.last && matches!(pat, Pat::Lit(Lit::Char)) {
            return Ok(self.body.pat_int(p)?.and_then(|n| domain.rank(n)));
        }
        if matches!(pat, Pat::NegLit(Lit::Int(_))) {
            // Signed ranks are offset from the minimum by sign - magnitude.
            return Ok(self.body.pat_int(p)?.filter(|_| domain.sign != 0)
                .and_then(|n| domain.sign.checked_sub(n)));
        }
        if matches!(pat, Pat::Lit(Lit::Int(_))) {
            let value = self.body.pat_int(p)?;
            return Ok(value.filter(|&n| domain.last != Domain::CHAR.last && n <= domain.last - domain.sign)
                .map(|n| n ^ domain.sign));
        }
        Ok(None)
    }

    fn const_rank(&mut self, p: PatId, domain: Domain, scratch: &MatrixScratch<'a>) -> Result<Option<u128>, Stop> {
        if let Some(rank) = self.literal_rank(p, domain)? {
            return Ok(Some(rank));
        }
        let Some(&Def::Const(key)) = scratch.defs.get(&p) else {
            return Ok(None);
        };
        // const_value is keyed by item alone. It cannot evaluate a generic instance.
        if scratch.generic_consts.contains(&p) {
            return Ok(None);
        }
        Ok(self.reads.const_value(key)?.and_then(|bits| domain.rank(u128::from(bits))))
    }

    fn push_open_domain_col0(
        &mut self,
        norm: &[Row<'a>],
        domain: Option<Domain>,
        rest_tys: &[Ty],
        depth: usize,
        witness: Option<Ty>,
        scratch: &mut MatrixScratch<'a>,
        remaining_steps: usize,
    ) -> Result<(), Stop> {
        let Some(domain) = domain else {
            return self.push_wildcards_only_col0(norm, rest_tys, depth, witness, scratch);
        };
        // Keep each tail attached to its interval through the coverage sort.
        let mut intervals = crate::scratch_vec::<(u128, u128, &Row<'a>)>(self.alloc);
        for row in norm {
            let range = match *row.first().ok_or(CheckError::Limit(Limit::Table))? {
                Cell::Wild => RankedRange::Closed(0, domain.last),
                Cell::Pat(p) => {
                    if let Pat::Range { lo, hi, inclusive } = self.body.pat(p)? {
                        domain.range(lo, hi, inclusive, |id| self.const_rank(id, domain, scratch))?
                    } else if let Some(n) = self.const_rank(p, domain, scratch)? {
                        RankedRange::Closed(n, n)
                    } else {
                        RankedRange::Unknown
                    }
                }
            };
            if let RankedRange::Closed(lo, hi) = range {
                with alloc = self.alloc { intervals.try_push((lo, hi, row)) }.map_err(|r| table_alloc(r.why))?;
            }
        }
        if !domain.covered(intervals.as_mut_slice()) {
            // At a gap only wildcard rows apply. Their tails also apply everywhere else.
            return self.push_wildcards_only_col0(norm, rest_tys, depth, witness, scratch);
        }
        if rest_tys.is_empty() {
            return Ok(());
        }

        // Dense ranks skip the surrogate gap. Coverage guarantees a cut at zero.
        let mut cuts = crate::scratch_vec::<u128>(self.alloc);
        for &(lo, hi, _) in intervals.iter() {
            with alloc = self.alloc { cuts.try_push(lo) }.map_err(|r| table_alloc(r.why))?;
            if hi < domain.last {
                with alloc = self.alloc { cuts.try_push(hi.saturating_add(1)) }.map_err(|r| table_alloc(r.why))?;
            }
        }
        cuts.sort_unstable();
        cuts.dedup();
        // Each queued tail consumes a shared step when popped by the matrix DFS.
        if depth.saturating_add(1) >= MAX_DEPTH || cuts.len() > remaining_steps {
            return Err(CheckError::Limit(Limit::Steps).into());
        }
        let mut end = domain.last;
        for &start in cuts.iter().rev() {
            let rows = intervals.iter().filter_map(|&(lo, hi, row)| {
                (lo <= start && end <= hi).then_some(row)
            });
            self.push_tails(rows, rest_tys, depth, witness, scratch)?;
            end = start.saturating_sub(1);
        }
        Ok(())
    }

    fn push_wildcards_only_col0(
        &self,
        norm: &[Row<'a>],
        rest_tys: &[Ty],
        depth: usize,
        witness: Option<Ty>,
        scratch: &mut MatrixScratch<'a>,
    ) -> Result<(), Stop> {
        let rows = norm.iter().filter(|r| matches!(r.first(), Some(Cell::Wild)));
        self.push_tails(rows, rest_tys, depth, witness, scratch)
    }

    fn push_tails<'r>(
        &self,
        rows: impl Iterator<Item = &'r Row<'a>>,
        rest_tys: &[Ty],
        depth: usize,
        witness: Option<Ty>,
        scratch: &mut MatrixScratch<'a>,
    ) -> Result<(), Stop>
    where
        'a: 'r,
    {
        let mut sub = scratch.matrix(self.alloc);
        for row in rows {
            let mut nr = scratch.row(rest_tys.len(), self.alloc)?;
            nr.try_extend_from_slice(row.get(1..).ok_or(CheckError::Limit(Limit::Table))?).map_err(table_alloc)?;
            sub.try_push(nr).map_err(|r| table_alloc(r.why))?;
        }
        let mut next_tys = scratch.types(rest_tys.len(), self.alloc)?;
        next_tys.try_extend_from_slice(rest_tys).map_err(table_alloc)?;
        scratch.work.try_push((sub, next_tys, depth + 1, witness)).map_err(|r| table_alloc(r.why))?;
        Ok(())
    }

    fn push_positional_subpats(
        &self,
        pats: &[PatId],
        rest: Option<u32>,
        arity: usize,
        out: &mut Vec<Cell, Alloc<'a>>,
    ) -> Result<bool, Stop> {
        let prefix = rest.map_or(pats.len(), idx);
        if prefix > pats.len() || pats.len() > arity || (rest.is_none() && pats.len() != arity) {
            return Ok(false);
        }
        for &p in pats.iter().take(prefix) {
            out.try_push(Cell::Pat(p)).map_err(|r| table_alloc(r.why))?;
        }
        for _ in pats.len()..arity {
            out.try_push(Cell::Wild).map_err(|r| table_alloc(r.why))?;
        }
        for &p in pats.iter().skip(prefix) {
            out.try_push(Cell::Pat(p)).map_err(|r| table_alloc(r.why))?;
        }
        Ok(true)
    }

    fn push_adt_col0(
        &mut self,
        norm: &[Row<'a>],
        adt_key: ItemKey,
        adt_args: TyList,
        rest_tys: &[Ty],
        depth: usize,
        witness: Option<Ty>,
        scratch: &mut MatrixScratch<'a>,
    ) -> Result<(), Stop> {
        let Some(adt) = self.reads.adt(adt_key)? else {
            self.push_wildcards_only_col0(norm, rest_tys, depth, witness, scratch)?;
            return Ok(());
        };
        if adt.kind == AdtKind::Union {
            // A field pattern can still constrain the selected field's value.
            let mut sub = scratch.matrix(self.alloc);
            for r in norm {
                let ok = match r.first().copied() {
                    Some(Cell::Wild) => true,
                    Some(Cell::Pat(p)) => {
                        let Pat::Struct { fields, .. } = self.body.pat(p)? else { continue };
                        let mut all = true;
                        for field in self.body.field_pat_list(fields)? {
                            if !scratch.is_catch_all(field.pat, self.body.pat(field.pat)?) {
                                all = false;
                                break;
                            }
                        }
                        all
                    }
                    None => false,
                };
                if ok {
                    let mut nr = scratch.row(rest_tys.len(), self.alloc)?;
                    nr.try_extend_from_slice(r.get(1..).ok_or(CheckError::Limit(Limit::Table))?).map_err(table_alloc)?;
                    sub.try_push(nr).map_err(|r| table_alloc(r.why))?;
                }
            }
            let mut next_tys = scratch.types(rest_tys.len(), self.alloc)?;
            next_tys.try_extend_from_slice(rest_tys).map_err(table_alloc)?;
            scratch.work.try_push((sub, next_tys, depth + 1, witness)).map_err(|r| table_alloc(r.why))?;
            return Ok(());
        }

        let is_enum = adt.kind == AdtKind::Enum;
        let cases = match_variants(adt)?;
        let count = cases.len();
        if is_enum && self.open_enum(adt_key)? {
            // Only default rows cover a future variant. If their tails cover
            // every remaining column they already cover all known variants too.
            self.push_wildcards_only_col0(norm, rest_tys, depth, witness, scratch)?;
            return Ok(());
        }
        if is_enum && depth == 0 && self.covers_all_variants(adt_key, count, norm, scratch)? {
            return Ok(());
        }
        let groups = group_rows(norm, count, self.alloc, |p| {
            Ok(if is_enum {
                scratch.pat_ctor_def(p).and_then(|(owner, v)| (owner == adt_key).then_some(idx(v)))
            } else {
                Some(0)
            })
        })?;
        let (defaults, branches) = groups.split_last().ok_or(CheckError::Limit(Limit::Table))?;
        'variant: for (vi, case) in cases.iter().enumerate().rev() {
            let variant = crate::table_index(vi)?;
            let declared = adt.checked_fields(case)?;
            let mut next_tys = scratch.types(declared.len().saturating_add(rest_tys.len()), self.alloc)?;
            for f in declared {
                let ft = self.match_field_ty(adt_key, adt, adt_args, f)?;
                if self.is_uninhabited(ft, &mut scratch.inhabitation)? {
                    scratch.columns.try_push(next_tys).map_err(|r| table_alloc(r.why))?;
                    continue 'variant;
                }
                next_tys.try_push(ft).map_err(|r| table_alloc(r.why))?;
            }
            let arity = next_tys.len();
            next_tys.try_extend_from_slice(rest_tys).map_err(table_alloc)?;
            let mut sub = scratch.matrix(self.alloc);
            let branch = branches.get(vi).ok_or(CheckError::Limit(Limit::Table))?;
            for &i in branch.iter().chain(defaults.iter()) {
                let r = norm.get(i).ok_or(CheckError::Limit(Limit::Table))?;
                let Some((&cell, tail)) = r.split_first() else { continue };
                if let Cell::Pat(p) = cell {
                    // A constant of the ADT is not its constructor.
                    if !is_enum && matches!(self.body.pat(p)?, Pat::Path(_))
                        && scratch.pat_ctor_def(p) != Some((adt_key, variant))
                    {
                        continue;
                    }
                }
                let mut nr = scratch.row(next_tys.len(), self.alloc)?;
                match cell {
                    Cell::Wild => {
                        for _ in 0..arity {
                            nr.try_push(Cell::Wild).map_err(|r| table_alloc(r.why))?;
                        }
                    }
                    Cell::Pat(p) => {
                        if !self.push_ctor_subpats(p, adt_key, variant, declared, arity, &mut nr)? {
                            scratch.rows.try_push(nr).map_err(|r| table_alloc(r.why))?;
                            continue;
                        }
                    }
                }
                nr.try_extend_from_slice(tail).map_err(table_alloc)?;
                sub.try_push(nr).map_err(|r| table_alloc(r.why))?;
            }
            scratch.work.try_push((sub, next_tys, depth + 1, witness)).map_err(|r| table_alloc(r.why))?;
        }
        Ok(())
    }

    fn push_ctor_subpats(
        &mut self,
        p: PatId,
        adt_key: ItemKey,
        variant: u32,
        declared: &[crate::world::Field],
        arity: usize,
        out: &mut Vec<Cell, Alloc<'a>>,
    ) -> Result<bool, Stop> {
        match self.body.pat(p)? {
            Pat::Path(_) => {
                for _ in 0..arity {
                    out.try_push(Cell::Wild).map_err(|r| table_alloc(r.why))?;
                }
                Ok(true)
            }
            Pat::TupleStruct { elems, rest, .. } => {
                let pats = self.body.pat_list(elems)?;
                self.push_positional_subpats(pats, rest, arity, out)
            }
            Pat::Struct { fields, .. } => {
                let base = out.len();
                for _ in 0..arity {
                    out.try_push(Cell::Wild).map_err(|r| table_alloc(r.why))?;
                }
                let fps = self.body.field_pat_list(fields)?;
                for fp in fps {
                    let Some(pos) = self.find_adt_field(adt_key, variant, declared, fp.name)? else {
                        return Ok(false);
                    };
                    let Some(slot) = base.checked_add(idx(pos)).and_then(|i| out.get_mut(i)) else {
                        return Ok(false);
                    };
                    if *slot != Cell::Wild {
                        return Ok(false);
                    }
                    *slot = Cell::Pat(fp.pat);
                }
                Ok(true)
            }
            Pat::Missing
            | Pat::Wild
            | Pat::Bind { .. }
            | Pat::Tuple { .. }
            | Pat::Ref { .. }
            | Pat::Lit(_)
            | Pat::NegLit(_)
            | Pat::Record { .. }
            | Pat::Or { .. }
            | Pat::Slice { .. }
            | Pat::Range { .. }
            | Pat::Regex { .. } => Ok(false),
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::tests::{present, success};
    use super::{Domain, MAX_DEPTH, MAX_SLICE_LEN_CHECK, RankedRange};
    use blaze_own::testing::heap;
    use crate::body::{Lit, Pat};
    use crate::fixture::{Bb, Fx};
    use crate::infer::InferCtx;
    use crate::{
        Adt, AssocItem, AssocParent, CheckError, ClosureFacts, ConstHolds, ConstParams,
        Def, DiagCode, Fetch, FnSig, Hidden, ImplHeader, IntTy, ItemKey, LangItem, Limit,
        Name, Needs, Outcome, PNode, PTy, PTys, PatId, PathIdx, Predicates, ScopeId, Seal,
        Shape, TraitDef, TypeAttrs, UintTy, World,
    };
    use std::vec::Vec;

    // Fx gives constants signatures, but no values. Supply exact bits for these paths.
    struct Constants {
        fx: Fx,
        values: [(ItemKey, u64); 4],
    }

    impl World for Constants {
        fn const_value(&self, _: Seal, item: ItemKey) -> Fetch<Option<u64>> {
            Ok(self.values.iter().find(|&&(key, _)| key == item).map(|&(_, bits)| bits))
        }
        fn fn_sig(&self, seal: Seal, item: ItemKey) -> Fetch<Option<FnSig<'_>>> {
            self.fx.fn_sig(seal, item)
        }
        fn predicates(&self, seal: Seal, item: ItemKey) -> Fetch<Predicates<'_>> {
            self.fx.predicates(seal, item)
        }
        fn adt(&self, seal: Seal, item: ItemKey) -> Fetch<Option<Adt<'_>>> {
            self.fx.adt(seal, item)
        }
        fn impls_of(&self, seal: Seal, trait_: ItemKey, shape: Shape) -> Fetch<&[ItemKey]> {
            self.fx.impls_of(seal, trait_, shape)
        }
        fn impl_header(&self, seal: Seal, item: ItemKey) -> Fetch<Option<ImplHeader<'_>>> {
            self.fx.impl_header(seal, item)
        }
        fn inherent(&self, seal: Seal, shape: Shape, name: Name) -> Fetch<&[AssocItem]> {
            self.fx.inherent(seal, shape, name)
        }
        fn assoc_item(&self, seal: Seal, container: ItemKey, name: Name) -> Fetch<Option<AssocItem>> {
            self.fx.assoc_item(seal, container, name)
        }
        fn traits_in_scope(&self, seal: Seal, scope: ScopeId) -> Fetch<&[ItemKey]> {
            self.fx.traits_in_scope(seal, scope)
        }
        fn resolve_path(&self, seal: Seal, scope: ScopeId, path: PathIdx, segments: &[Name]) -> Fetch<crate::path_miss::PathAnswer> {
            self.fx.resolve_path(seal, scope, path, segments)
        }
        fn lang_item(&self, seal: Seal, item: LangItem) -> Fetch<Option<ItemKey>> {
            self.fx.lang_item(seal, item)
        }
        fn lang_path(&self, seal: Seal, item: LangItem) -> Fetch<Option<Def>> {
            self.fx.lang_path(seal, item)
        }
        fn opaque_hidden(&self, seal: Seal, item: ItemKey) -> Fetch<Option<Hidden<'_>>> {
            self.fx.opaque_hidden(seal, item)
        }
        fn closure(&self, seal: Seal, owner: ItemKey, ordinal: u32) -> Fetch<Option<ClosureFacts<'_>>> {
            self.fx.closure(seal, owner, ordinal)
        }
        fn attrs(&self, seal: Seal, item: ItemKey) -> Fetch<TypeAttrs> {
            self.fx.attrs(seal, item)
        }
        fn trait_def(&self, seal: Seal, trait_: ItemKey) -> Fetch<Option<TraitDef<'_>>> {
            self.fx.trait_def(seal, trait_)
        }
        fn assoc_parent(&self, seal: Seal, item: ItemKey) -> Fetch<Option<AssocParent>> {
            self.fx.assoc_parent(seal, item)
        }
        fn const_holds(&self, seal: Seal, cond: ItemKey, args: &[PTy], types: PTys<'_>) -> Fetch<ConstHolds> {
            self.fx.const_holds(seal, cond, args, types)
        }
        fn const_params(&self, seal: Seal, item: ItemKey) -> Fetch<ConstParams<'_>> {
            self.fx.const_params(seal, item)
        }
    }

    fn check_match(
        fx: Fx,
        input: PTy,
        b: Bb,
        patterns: &[PatId],
        replacements: &[(PatId, Pat)],
    ) -> Result<Vec<DiagCode>, CheckError> {
        let checked = check_match_record(fx, input, b, patterns, replacements)?;
        Ok(checked.diags.iter().map(|d| d.code).collect())
    }

    fn check_match_record(
        mut fx: Fx,
        input: PTy,
        mut b: Bb,
        patterns: &[PatId],
        replacements: &[(PatId, Pat)],
    ) -> Result<crate::Checked<'static>, CheckError> {
        let byte = fx.ty(PNode::Uint(UintTy::U8));
        let owner = fx.func("test_match", 0, &[input], byte, Vec::new());
        let word = fx.ty(PNode::Uint(UintTy::U16));
        let values = [
            ("MIN", "MIN_storage", byte, 0),
            ("HALF", "HALF_storage", byte, 127),
            ("MAX", "MAX_storage", byte, 255),
            ("MID", "MID_storage", word, 0),
        ];
        let values = values.map(|(name, storage, ty, value)| {
            let key = fx.func(storage, 0, &[], ty, Vec::new());
            fx.use_path(name, Def::Const(key));
            (key, value)
        });
        fx.finish();
        let world = Constants { fx, values };
        let param = b.param("x");
        let scrutinee = b.local(param);
        let arms: Vec<_> = patterns.iter().map(|&p| (p, b.int(None))).collect();
        let root = b.match_(scrutinee, &arms);
        let mut body = b.view(owner, root);
        let mut pats = body.pats.to_vec();
        for &(id, pat) in replacements {
            *pats.get_mut(id.ix()).ok_or(CheckError::Malformed(crate::Malformed::Pat(id)))? = pat;
        }
        body.pats = &pats;
        let alloc = heap().alloc();
        let mut ty = InferCtx::new_in(alloc);
        match crate::check(&body, &world, &mut ty, &Needs::new_in(alloc), alloc)? {
            Outcome::Done(c) => Ok(c),
            Outcome::Need(n) => panic!("missing match facts: {:?}", n.questions),
        }
    }

    #[test]
    fn missing_struct_variant_is_not_a_unit_constructor() {
        let adt = Adt { kind: super::AdtKind::Struct, generics: 0, variants: &[], fields: &[], types: PTys::EMPTY };
        assert!(matches!(super::match_variants(adt), Err(CheckError::Malformed(crate::Malformed::List { .. }))));
        let empty = Adt { kind: super::AdtKind::Enum, ..adt };
        assert!(success(super::match_variants(empty)).is_empty());
    }

    #[test]
    fn payload_index_reads_only_appended_resolutions() {
        use super::{At, MatrixScratch, TyList, UnionPat};
        let mut scratch = MatrixScratch::new(heap().alloc());
        let p = PatId(0);
        let q = PatId(1);
        let def = Def::Const(ItemKey(1));
        let tag = UnionPat::Variant(0);
        success(scratch.index_new_patterns(&[(At::Pat(p), def)], &[(At::Pat(p), TyList(0))], &[(p, tag)]));
        // Poison the already indexed prefix so a second visit is observable.
        let other = Def::Const(ItemKey(2));
        success(scratch.index_new_patterns(
            &[(At::Pat(p), other), (At::Pat(q), other)],
            &[(At::Pat(q), TyList(0))],
            &[(p, UnionPat::Residual), (q, tag)],
        ));
        assert_eq!(scratch.defs.get(&p), Some(&def));
        assert_eq!(scratch.defs.get(&q), Some(&other));
        assert!(scratch.generic_consts.contains(&p));
        assert!(!scratch.generic_consts.contains(&q));
        assert_eq!(scratch.union_pats.get(&p), Some(&tag));
        assert_eq!(scratch.union_pats.get(&q), Some(&tag));
        assert!(!scratch.indexed_past([2, 1, 2]));
        assert!(scratch.indexed_past([2, 1, 1]));
    }

    #[test]
    fn branch_expansion_charges_rows_and_types_before_allocating() {
        let alloc = heap().alloc();
        let mut scratch = super::MatrixScratch::new(alloc);
        scratch.remaining_cells = 3;
        assert!(scratch.types(2, alloc).is_ok());
        assert!(scratch.row(0, alloc).is_ok());
        assert!(matches!(scratch.row(1, alloc), Err(super::Stop::Error(CheckError::Limit(Limit::Steps)))));
        assert!(matches!(scratch.types(0, alloc), Err(super::Stop::Error(CheckError::Limit(Limit::Steps)))));
    }

    #[test]
    fn narrowing_matrix_preserves_row_allocation_refusal() -> Result<(), crate::Stop> {
        let fail = blaze_own::testing::FailAt::never(heap().alloc());
        let owner = blaze_own::Erased::new(&fail);
        let alloc = owner.handle();
        let mut fx = Fx::new();
        fx.finish();
        let mut body = Bb::new();
        let root = body.bool();
        let pat = body.lit_pat(Lit::Bool(true));
        let reads = crate::world::Reads::new_in(&fx, alloc);
        let mut cx = InferCtx::new_in(alloc);
        let mut m = super::Machine::new_in(body.view(ItemKey(42), root), reads, &mut cx, crate::machine::Plant::None, alloc)?;
        // Cache the index first so the refusal hits the first matrix row.
        m.matrix_scratch = Some(m.indexed_matrix_scratch()?);
        fail.fail_at(fail.seen());
        assert!(matches!(
            m.payloads_cover_type(&[pat], m.common.bool_, &mut 0),
            Err(crate::Stop::Error(CheckError::Limit(Limit::Allocation(blaze_own::AllocFailure::Refused { .. }))))
        ));
        assert!(!m.payloads_cover_type(&[pat], m.common.bool_, &mut 0)?);
        Ok(())
    }

    #[test]
    fn reachable_missing_pattern_never_suppresses_exhaustiveness() {
        let mut fx = Fx::new();
        let ty = fx.ty(PNode::Bool);
        let mut b = Bb::new();
        let pat = b.wild();
        assert_eq!(
            check_match(fx, ty, b, &[pat], &[(pat, Pat::Missing)]),
            Err(CheckError::Malformed(crate::Malformed::Pat(pat))),
        );
    }

    #[test]
    fn repeated_true_payloads_leave_false_uncovered() -> Result<(), CheckError> {
        let mut fx = Fx::new();
        let flag = fx.ty(PNode::Bool);
        let letter = fx.ty(PNode::Char);
        let members = fx.list(&[flag, letter]);
        let union = fx.ty(PNode::Union(members));
        let mut b = Bb::new();
        let ty = b.ty(PNode::Bool);
        let mut patterns = Vec::new();
        for _ in 0..100 {
            let point = b.lit_pat(Lit::Bool(true));
            patterns.push(b.bind_typed_sub("flag", ty, Some(point)));
        }
        patterns.push(b.wild());
        assert!(check_match(fx, union, b, &patterns, &[])?.is_empty());
        Ok(())
    }

    #[test]
    fn named_u16_ranges_skip_prefix_matrices() -> Result<(), CheckError> {
        let mut fx = Fx::new();
        let word = fx.ty(PNode::Uint(UintTy::U16));
        let letter = fx.ty(PNode::Char);
        let members = fx.list(&[word, letter]);
        let union = fx.ty(PNode::Union(members));
        let mut b = Bb::new();
        let ty = b.ty(PNode::Uint(UintTy::U16));
        let mut patterns = Vec::new();
        // Rechecking all prefixes would charge 5050 rows against MAX_STEPS.
        for end in 40000..=40099 {
            let lo = Some(b.path_pat(&["MID"]));
            let hi = Some(b.int_pat_value(end)?);
            let payload = b.push_pat(Pat::Range { lo, hi, inclusive: true });
            patterns.push(b.bind_typed_sub("word", ty, Some(payload)));
        }
        patterns.push(b.wild());
        let checked = check_match_record(fx, union, b, &patterns, &[])?;
        assert!(checked.diags.is_empty(), "{:?}", checked.diags);
        Ok(())
    }

    #[test]
    fn overlapping_u16_ranges_skip_prefix_matrices_until_complete() -> Result<(), CheckError> {
        for complete in [false, true] {
            let mut fx = Fx::new();
            let word = fx.ty(PNode::Uint(UintTy::U16));
            let letter = fx.ty(PNode::Char);
            let members = fx.list(&[word, letter]);
            let union = fx.ty(PNode::Union(members));
            let mut b = Bb::new();
            let ty = b.ty(PNode::Uint(UintTy::U16));
            let mut patterns = Vec::new();
            let mut add_range = |lo, hi| -> Result<(), CheckError> {
                let lo = Some(b.int_pat_value(lo)?);
                let hi = Some(b.int_pat_value(hi)?);
                let payload = b.push_pat(Pat::Range { lo, hi, inclusive: true });
                patterns.push(b.bind_typed_sub("word", ty, Some(payload)));
                Ok(())
            };
            if complete {
                add_range(0, 40000)?;
                add_range(40001, 65535)?;
            } else {
                for start in 0..100 {
                    add_range(start, start + 40000)?;
                }
            }
            let rest = if complete { b.bind("rest") } else { b.wild() };
            patterns.push(rest);
            let checked = check_match_record(fx, union, b, &patterns, &[])?;
            assert!(checked.diags.is_empty(), "{:?}", checked.diags);
            if complete {
                let residual = present(checked.local_ty.get(rest.ix()).copied());
                assert_eq!(checked.types.view().node(residual), Ok(PNode::Char));
            }
        }
        Ok(())
    }

    #[test]
    fn scalar_intervals_merge_duplicates_and_bridge_gaps() -> Result<(), crate::Stop> {
        let word = present(Domain::integer(16, false));
        let mut coverage = super::ScalarCoverage::new(heap().alloc());
        for start in 0..100 {
            assert!(!coverage.cover_range(word, RankedRange::Closed(start, start + 40000))?);
        }
        assert_eq!(coverage.intervals.as_slice(), &[(0, 40099)]);
        let wide = present(Domain::integer(128, false));
        let mut coverage = super::ScalarCoverage::new(heap().alloc());
        for rank in [u128::MAX, 0, u128::MAX, 0] {
            assert!(!coverage.cover_range(wide, RankedRange::Closed(rank, rank))?);
        }
        assert_eq!(coverage.intervals.as_slice(), &[(0, 0), (u128::MAX, u128::MAX)]);
        assert!(coverage.cover_range(wide, RankedRange::Closed(1, u128::MAX - 1))?);
        assert!(coverage.is_complete(wide));
        Ok(())
    }

    #[test]
    fn byte_ranges_count_overlapping_words_once() -> Result<(), crate::Stop> {
        let mut coverage = super::ScalarCoverage::new(heap().alloc());
        assert!(!coverage.cover_byte(RankedRange::Closed(1, 254))?);
        assert!(!coverage.cover_byte(RankedRange::Closed(63, 192))?);
        assert!(!coverage.cover_byte(RankedRange::Closed(0, 0))?);
        assert!(coverage.cover_byte(RankedRange::Closed(255, 255))?);
        Ok(())
    }

    #[test]
    fn tuple_range_partitions_require_complete_boolean_tails() -> Result<(), CheckError> {
        for (lower_flags, complete) in [
            ([None].as_slice(), true),
            ([Some(true), Some(false)].as_slice(), true),
            ([Some(true)].as_slice(), false),
        ] {
            let mut fx = Fx::new();
            let byte = fx.u8();
            let flag = fx.ty(PNode::Bool);
            let pair = fx.tuple(&[byte, flag]);
            let letter = fx.ty(PNode::Char);
            let members = fx.list(&[pair, letter]);
            let union = fx.ty(PNode::Union(members));
            let mut b = Bb::new();
            let byte = b.ty(PNode::Uint(UintTy::U8));
            let flag = b.ty(PNode::Bool);
            let fields = b.t.intern_list(&[byte, flag])?;
            let ty = b.ty(PNode::Tuple(fields));
            let alloc = heap().alloc();
            let mut patterns = crate::scratch_vec::<PatId>(alloc);
            let lower = lower_flags.iter().map(|&bit| (0, 127, bit));
            for (lo, hi, bit) in lower.chain([(128, 255, None)]) {
                let lo = Some(b.int_pat_value(lo)?);
                let hi = Some(b.int_pat_value(hi)?);
                let range = b.push_pat(Pat::Range { lo, hi, inclusive: true });
                let tail = match bit {
                    Some(value) => b.lit_pat(Lit::Bool(value)),
                    None => b.wild(),
                };
                let tuple = b.tuple_pat(&[range, tail]);
                let pat = b.bind_typed_sub("pair", ty, Some(tuple));
                with alloc = alloc { patterns.try_push(pat) }.map_err(|r| super::table_alloc(r.why))?;
            }
            let rest = b.bind("rest");
            with alloc = alloc { patterns.try_push(rest) }.map_err(|r| super::table_alloc(r.why))?;
            let checked = check_match_record(fx, union, b, &patterns, &[])?;
            assert!(checked.diags.is_empty(), "{lower_flags:?}: {:?}", checked.diags);
            let residual = present(checked.local_ty.get(rest.ix()).copied());
            if complete {
                assert_eq!(checked.types.view().node(residual), Ok(PNode::Char));
            } else {
                assert!(matches!(checked.types.view().node(residual), Ok(PNode::Union(_))));
            }
        }
        Ok(())
    }

    #[test]
    fn incomplete_tuple_columns_skip_prefix_matrices() -> Result<(), CheckError> {
        // The first case has 100 distinct (byte, true) rows. Vary one column
        // at a time so each projection has to rule out coverage independently.
        fn check_rows(rows: impl Iterator<Item = (u128, bool)>) -> Result<(), CheckError> {
            let mut fx = Fx::new();
            let byte = fx.u8();
            let flag = fx.ty(PNode::Bool);
            let pair = fx.tuple(&[byte, flag]);
            let letter = fx.ty(PNode::Char);
            let members = fx.list(&[pair, letter]);
            let union = fx.ty(PNode::Union(members));
            let mut b = Bb::new();
            let byte = b.ty(PNode::Uint(UintTy::U8));
            let flag = b.ty(PNode::Bool);
            let fields = b.t.intern_list(&[byte, flag])?;
            let ty = b.ty(PNode::Tuple(fields));
            let mut patterns = Vec::new();
            for (value, flag) in rows {
                let point = b.int_pat_value(value)?;
                let bit = b.lit_pat(Lit::Bool(flag));
                let pair = b.tuple_pat(&[point, bit]);
                patterns.push(b.bind_typed_sub("pair", ty, Some(pair)));
            }
            patterns.push(b.wild());
            let diags = check_match(fx, union, b, &patterns, &[])?;
            assert!(diags.is_empty(), "{diags:?}");
            Ok(())
        }
        check_rows((0..100).map(|i| (i, true)))?;
        check_rows((0..100).map(|i| (i, i % 2 == 0)))?;
        check_rows((0..500).map(|i| (i % 256, true)))?;
        // With both flags, 272 rows still cover only 136 distinct byte ranks.
        check_rows((0..136).flat_map(|i| [(i, false), (i, true)]))
    }

    #[test]
    fn correlated_tuple_payloads_still_share_the_matrix_budget() -> Result<(), CheckError> {
        let mut fx = Fx::new();
        let flag = fx.ty(PNode::Bool);
        let pair = fx.tuple(&[flag, flag]);
        let letter = fx.ty(PNode::Char);
        let members = fx.list(&[pair, letter]);
        let union = fx.ty(PNode::Union(members));
        let mut b = Bb::new();
        let flag = b.ty(PNode::Bool);
        let fields = b.t.intern_list(&[flag, flag])?;
        let ty = b.ty(PNode::Tuple(fields));
        let mut patterns = Vec::new();
        // Both projections are full, but the off-diagonal pairs are absent.
        for i in 0..100 {
            let bits = [i % 2 == 0; 2].map(|bit| b.lit_pat(Lit::Bool(bit)));
            let pair = b.tuple_pat(&bits);
            patterns.push(b.bind_typed_sub("pair", ty, Some(pair)));
        }
        patterns.push(b.wild());
        assert_eq!(check_match(fx, union, b, &patterns, &[]), Err(CheckError::Limit(Limit::Steps)));
        Ok(())
    }

    #[test]
    fn incomplete_matrix_walks_never_prove_coverage() {
        let mut fx = Fx::new();
        let mut ty = fx.ty(PNode::Bool);
        let mut b = Bb::new();
        let mut pat = b.lit_pat(Lit::Bool(true));
        for _ in 0..MAX_DEPTH {
            ty = fx.tuple(&[ty]);
            pat = b.tuple_pat(&[pat]);
        }
        let limit = Err(CheckError::Limit(Limit::Steps));
        assert_eq!(check_match(fx, ty, b, &[pat], &[]), limit);

        // Explicit alternatives reach the step cap before the depth cap.
        // The same tuple with wildcard columns only branches on its suffix.
        for split in [false, true] {
            let mut fx = Fx::new();
            let boolean = fx.ty(PNode::Bool);
            let ty = fx.tuple(&[boolean; 13]);
            let mut b = Bb::new();
            let pats = [false, true].map(|value| {
                let mut fields: Vec<_> = (0..12).map(|_| {
                    if split {
                        let alts = [b.lit_pat(Lit::Bool(false)), b.lit_pat(Lit::Bool(true))];
                        b.or_pat(&alts)
                    } else {
                        b.wild()
                    }
                }).collect();
                fields.push(b.lit_pat(Lit::Bool(value)));
                b.tuple_pat(&fields)
            });
            let result = check_match(fx, ty, b, &pats, &[]);
            if split {
                assert_eq!(result, limit);
            } else {
                assert!(success(result).is_empty());
            }
        }

        let mut fx = Fx::new();
        let ty = fx.ty(PNode::Bool);
        let mut b = Bb::new();
        let alts: Vec<_> = (0..257).map(|_| b.lit_pat(Lit::Bool(true))).collect();
        let pat = b.or_pat(&alts);
        assert_eq!(check_match(fx, ty, b, &[pat], &[]), limit);

        let mut fx = Fx::new();
        let elem = fx.ty(PNode::Bool);
        let ty = fx.ty(PNode::Slice(elem));
        let mut b = Bb::new();
        let elems: Vec<_> = (0..MAX_SLICE_LEN_CHECK).map(|_| b.wild()).collect();
        let pat = b.slice_pat(&elems, None);
        assert_eq!(check_match(fx, ty, b, &[pat], &[]), limit);
    }

    #[test]
    fn signed_byte_literals_cover_both_halves_only_with_the_minimum() -> Result<(), CheckError> {
        for (last_magnitude, single_arm) in [(127, false), (128, false), (127, true), (128, true)] {
            let mut fx = Fx::new();
            let ty = fx.ty(PNode::Int(IntTy::I8));
            let mut b = Bb::new();
            let mut arms = Vec::new();
            let mut negatives = Vec::new();
            for value in 0..=127 {
                arms.push(b.int_pat_value(value)?);
            }
            for magnitude in 1..=last_magnitude {
                let point = b.int_pat_value(magnitude)?;
                negatives.push((point, Pat::NegLit(Lit::Int(None))));
                arms.push(point);
            }
            if single_arm {
                let pattern = b.or_pat(&arms);
                arms.clear();
                arms.push(pattern);
            }
            let diags = check_match(fx, ty, b, &arms, &negatives)?;
            if last_magnitude == 128 {
                assert!(diags.is_empty(), "{diags:?}");
            } else {
                assert_eq!(diags, [DiagCode::NonExhaustiveMatch]);
            }
        }
        Ok(())
    }

    #[test]
    fn unknown_literal_bounds_and_repetition_do_not_prove_coverage() {
        for input in [PNode::Uint(UintTy::U8), PNode::Int(IntTy::I32)] {
            let mut fx = Fx::new();
            let ty = fx.ty(input);
            let mut b = Bb::new();
            // No magnitude rows were supplied for these two bounds.
            let lo = Some(b.lit_pat(Lit::Int(None)));
            let hi = Some(b.lit_pat(Lit::Int(None)));
            let pat = b.wild();
            let range = Pat::Range { lo, hi, inclusive: true };
            assert_eq!(success(check_match(fx, ty, b, &[pat], &[(pat, range)])), [DiagCode::NonExhaustiveMatch]);
        }
        for path in [false, true] {
            let mut fx = Fx::new();
            let ty = fx.ty(PNode::Uint(UintTy::U8));
            let mut b = Bb::new();
            let arms: Vec<_> = (0..256).map(|_| {
                if path { b.path_pat(&["MIN"]) } else { b.lit_pat(Lit::Int(None)) }
            }).collect();
            assert_eq!(success(check_match(fx, ty, b, &arms, &[])), [DiagCode::NonExhaustiveMatch]);
        }
    }

    fn assert_byte_char_residual(checked: &crate::Checked<'_>, rest: PatId) {
        assert_eq!(checked.union_pat_of(rest), Some(super::UnionPat::Residual));
        let view = checked.types.view();
        let residual = present(checked.local_ty.get(rest.ix()).copied());
        let PNode::Union(list) = success(view.node(residual)) else { panic!("expected residual union") };
        let &[number, character] = success(view.list(list)) else { panic!("expected two members") };
        assert_eq!(view.node(number), Ok(PNode::Uint(UintTy::U8)));
        assert_eq!(view.node(character), Ok(PNode::Char));
    }

    #[test]
    fn residual_at_wildcard_covers_the_remaining_union_members() {
        let mut fx = Fx::new();
        let flag = fx.ty(PNode::Bool);
        let byte = fx.u8();
        let letter = fx.ty(PNode::Char);
        let members = fx.list(&[flag, byte, letter]);
        let union = fx.ty(PNode::Union(members));
        let mut b = Bb::new();
        let bool_ty = b.ty(PNode::Bool);
        let first = b.bind_typed("b", bool_ty);
        let wild = b.wild();
        let rest = b.bind_sub("rest", wild);
        let checked = success(check_match_record(fx, union, b, &[first, rest], &[]));
        assert!(checked.diags.is_empty(), "{:?}", checked.diags);
        assert_byte_char_residual(&checked, rest);
    }

    #[test]
    fn residual_binding_preserves_inner_member_coverage_and_narrowing() {
        for explicit_char in [true, false] {
            let mut fx = Fx::new();
            let flag = fx.ty(PNode::Bool);
            let byte = fx.u8();
            let letter = fx.ty(PNode::Char);
            let members = fx.list(&[flag, byte, letter]);
            let union = fx.ty(PNode::Union(members));
            let mut b = Bb::new();
            let bool_ty = b.ty(PNode::Bool);
            let byte_ty = b.ty(PNode::Uint(UintTy::U8));
            let wild = b.wild();
            let first = b.bind_typed_sub("a", bool_ty, Some(wild));
            let inner = b.bind_typed("b", byte_ty);
            let rest = b.bind_sub("rest", inner);
            // An explicit final member checks exhaustiveness independently of
            // whether narrowing inferred the right type for a trailing binding.
            let last = if explicit_char {
                let char_ty = b.ty(PNode::Char);
                b.bind_typed("c", char_ty)
            } else {
                b.bind("c")
            };
            let checked = success(check_match_record(fx, union, b, &[first, rest, last], &[]));
            assert!(checked.diags.is_empty(), "{:?}", checked.diags);
            assert_byte_char_residual(&checked, rest);
            assert_eq!(checked.union_pat_of(inner), Some(super::UnionPat::Variant(0)));
            assert_eq!(checked.union_pat_of(last), Some(super::UnionPat::Variant(2)));
            let ty = present(checked.local_ty.get(last.ix()).copied());
            assert_eq!(checked.types.view().node(ty), Ok(PNode::Char));
        }
    }

    #[test]
    fn scalar_ranges_use_dense_ranks_and_include_an_omitted_upper_bound() {
        let byte = present(Domain::integer(8, false));
        let id = Some(PatId(0));
        let tail = success(byte.range(id, None, false, |_| Ok(Some(2))));
        assert!(matches!(tail, RankedRange::Closed(2, 255)));
        let empty = success(byte.range(None, id, false, |_| Ok(Some(0))));
        assert!(matches!(empty, RankedRange::Empty));
        let signed = present(Domain::integer(8, true));
        let negative = success(signed.range(None, id, false, |_| Ok(signed.rank(0))));
        assert!(matches!(negative, RankedRange::Closed(0, 127)));
        assert_eq!(Domain::CHAR.rank(0xd800), None);
        assert_eq!(Domain::CHAR.rank(0xe000), Some(0xd800));
        assert_eq!(Domain::CHAR.rank(0x10ffff), Some(Domain::CHAR.last));
    }

    #[test]
    fn singleton_variant_narrows_union_only_when_its_sibling_is_uninhabited() -> Result<(), CheckError> {
        for impossible in [true, false] {
            let mut fx = Fx::new();
            let field = if impossible { fx.never() } else { fx.u8() };
            let (key, _) = fx.enum_("E", 0, &[("Only", &[]), ("Other", &[field])]);
            let member = fx.adt(key, &[]);
            let letter = fx.ty(PNode::Char);
            let members = fx.list(&[member, letter]);
            let union = fx.ty(PNode::Union(members));
            let mut b = Bb::new();
            let ty = b.ty(PNode::Adt(key, crate::List::EMPTY));
            let only = b.path_pat(&["E", "Only"]);
            let first = b.bind_typed_sub("e", ty, Some(only));
            let rest = b.bind("rest");
            let checked = check_match_record(fx, union, b, &[first, rest], &[])?;
            assert!(checked.diags.is_empty(), "{:?}", checked.diags);
            let residual = present(checked.local_ty.get(rest.ix()).copied());
            if impossible {
                assert_eq!(checked.types.view().node(residual), Ok(PNode::Char));
            } else {
                assert!(matches!(checked.types.view().node(residual), Ok(PNode::Union(_))));
            }
        }
        Ok(())
    }

    #[test]
    fn single_byte_range_leaves_only_char_exactly_when_complete() {
        for (upper, inclusive, complete) in [
            (None, true, true),
            (Some(255), true, true),
            (Some(254), true, false),
            (Some(255), false, false),
        ] {
            let mut fx = Fx::new();
            let byte = fx.u8();
            let letter = fx.ty(PNode::Char);
            let members = fx.list(&[byte, letter]);
            let union = fx.ty(PNode::Union(members));
            let mut b = Bb::new();
            let ty = b.ty(PNode::Uint(UintTy::U8));
            let (lo, hi) = match upper {
                None => (b.path_pat(&["MIN"]), b.path_pat(&["MAX"])),
                Some(end) => (success(b.int_pat_value(0)), success(b.int_pat_value(end))),
            };
            let payload = b.wild();
            let range = Pat::Range { lo: Some(lo), hi: Some(hi), inclusive };
            let first = b.bind_typed_sub("x", ty, Some(payload));
            let rest = b.bind("rest");
            let checked = success(check_match_record(fx, union, b, &[first, rest], &[(payload, range)]));
            assert!(checked.diags.is_empty(), "{range:?}: {:?}", checked.diags);
            let residual = present(checked.local_ty.get(rest.ix()).copied());
            if complete {
                assert_eq!(checked.union_pat_of(rest), Some(super::UnionPat::Variant(1)));
                assert_eq!(checked.types.view().node(residual), Ok(PNode::Char));
            } else {
                assert!(matches!(checked.types.view().node(residual), Ok(PNode::Union(_))));
            }
        }
    }

    #[test]
    fn named_range_alternatives_remove_the_entire_byte_payload() {
        let mut fx = Fx::new();
        let byte = fx.u8();
        let letter = fx.ty(PNode::Char);
        let members = fx.list(&[byte, letter]);
        let union = fx.ty(PNode::Union(members));
        let mut b = Bb::new();
        let ty = b.ty(PNode::Uint(UintTy::U8));
        let below = b.wild();
        let above = b.wild();
        let ranges = [
            (below, Pat::Range { lo: None, hi: Some(b.path_pat(&["HALF"])), inclusive: false }),
            (above, Pat::Range { lo: Some(b.path_pat(&["HALF"])), hi: None, inclusive: false }),
        ];
        let either = b.or_pat(&[below, above]);
        let first = b.bind_typed_sub("byte", ty, Some(either));
        let rest = b.bind("rest");
        let checked = success(check_match_record(fx, union, b, &[first, rest], &ranges));
        assert!(checked.diags.is_empty(), "{:?}", checked.diags);
        assert_eq!(checked.union_pat_of(rest), Some(super::UnionPat::Variant(1)));
        let residual = present(checked.local_ty.get(rest.ix()).copied());
        assert_eq!(checked.types.view().node(residual), Ok(PNode::Char));
    }

    #[test]
    fn const_ranges_require_complete_closed_intervals() {
        for (upper, inclusive, complete) in [("MAX", true, true), ("MAX", false, false), ("HALF", true, false)] {
            let mut fx = Fx::new();
            let ty = fx.ty(PNode::Uint(UintTy::U8));
            let mut b = Bb::new();
            let lo = Some(b.path_pat(&["MIN"]));
            let hi = Some(b.path_pat(&[upper]));
            let p = b.wild();
            let diags = success(check_match(fx, ty, b, &[p], &[(p, Pat::Range { lo, hi, inclusive })]));
            if complete {
                assert!(diags.is_empty(), "{diags:?}");
            } else {
                assert_eq!(diags, [DiagCode::NonExhaustiveMatch]);
            }
        }
        let signed = present(Domain::integer(8, true));
        assert_eq!(signed.rank(128), Some(0));
        assert_eq!(signed.rank(127), Some(255));
        assert!(signed.covered(&mut [(128, 255, ()), (0, 127, ()), (0, 127, ())]));
        assert!(!signed.covered(&mut [(129, 255, ()), (0, 127, ()), (0, 127, ())]));
    }

    #[test]
    fn final_wildcard_only_covers_its_own_branch() {
        let mut fx = Fx::new();
        let boolean = fx.ty(PNode::Bool);
        let pair = fx.tuple(&[boolean, boolean]);
        let mut b = Bb::new();
        let no = b.lit_pat(Lit::Bool(false));
        let any = b.wild();
        let pat = b.tuple_pat(&[no, any]);
        assert_eq!(success(check_match(fx, pair, b, &[pat], &[])), [DiagCode::NonExhaustiveMatch]);

        for both in [false, true] {
            let mut fx = Fx::new();
            let boolean = fx.ty(PNode::Bool);
            let array = fx.array(boolean, 1);
            let mut b = Bb::new();
            let pats = [false, true].map(|value| {
                let element = b.lit_pat(Lit::Bool(value));
                b.slice_pat(&[element], None)
            });
            let count = if both { 2 } else { 1 };
            let diags = success(check_match(fx, array, b, &pats[..count], &[]));
            if both {
                assert!(diags.is_empty(), "{diags:?}");
            } else {
                assert_eq!(diags, [DiagCode::NonExhaustiveMatch]);
            }
        }
    }

    #[test]
    fn full_range_preserves_later_columns() {
        // A source tuple rest is represented by an index, with no placeholder
        // in the element list. Its suffix must still constrain the last column.
        let mut fx = Fx::new();
        let byte = fx.u8();
        let boolean = fx.ty(PNode::Bool);
        let pair = fx.tuple(&[byte, boolean]);
        let mut b = Bb::new();
        let yes = b.lit_pat(Lit::Bool(true));
        let arm = b.tuple_pat(&[yes]);
        let rest = Pat::Tuple { elems: crate::List { start: 0, len: 1 }, rest: Some(0) };
        assert_eq!(success(check_match(fx, pair, b, &[arm], &[(arm, rest)])), [DiagCode::NonExhaustiveMatch]);

        for pair in [false, true] {
            let mut fx = Fx::new();
            let byte = fx.ty(PNode::Uint(UintTy::U8));
            let mut b = Bb::new();
            let p = b.wild();
            let (ty, arm) = if pair {
                let boolean = fx.ty(PNode::Bool);
                let yes = b.lit_pat(Lit::Bool(true));
                (fx.tuple(&[byte, boolean]), b.tuple_pat(&[p, yes]))
            } else {
                (byte, p)
            };
            let range = Pat::Range { lo: None, hi: None, inclusive: false };
            let diags = success(check_match(fx, ty, b, &[arm], &[(p, range)]));
            if pair {
                assert_eq!(diags, [DiagCode::NonExhaustiveMatch]);
            } else {
                assert!(diags.is_empty(), "{diags:?}");
            }
        }
    }
}
