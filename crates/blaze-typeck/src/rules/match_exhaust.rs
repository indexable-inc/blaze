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

impl Domain {
    const CHAR: Self = Self { last: 0x10ffff, sign: 0 };

    fn integer(width: u8, signed: bool) -> Option<Self> {
        // Pointer-sized bounds are unknown without the target's width.
        if width == 0 || width > 128 {
            return None;
        }
        let last = u128::MAX >> (128 - width);
        let sign = if signed { 1u128 << (width - 1) } else { 0 };
        Some(Self { last, sign })
    }

    fn rank(self, value: u64) -> Option<u128> {
        let bits = u128::from(value);
        if bits > self.last {
            return None;
        }
        if self.last == Self::CHAR.last && (0xd800..=0xdfff).contains(&bits) {
            return None;
        }
        Some(bits ^ self.sign)
    }

    fn covered(self, intervals: &mut [(u128, u128)]) -> bool {
        intervals.sort_unstable();
        let mut next = 0u128;
        for &(lo, hi) in intervals.iter() {
            if lo > next {
                return false;
            }
            if hi == self.last {
                return true;
            }
            next = next.max(hi + 1);
        }
        false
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
    variant: impl Fn(PatId) -> Option<usize>,
) -> Result<Vec<Vec<usize, Alloc<'a>>, Alloc<'a>>, Stop> {
    if count > MAX_STEPS {
        return Err(CheckError::Limit(Limit::Steps).into());
    }
    let mut groups = Vec::with_capacity_in(count + 1, alloc);
    for _ in 0..=count {
        groups.push(Vec::new_in(alloc));
    }
    for (i, row) in rows.iter().enumerate() {
        match row.first() {
            Some(Cell::Wild) => groups.last_mut().ok_or(CheckError::Limit(Limit::Table))?.push(i),
            Some(&Cell::Pat(p)) => {
                if let Some(v) = variant(p) {
                    groups.get_mut(v).filter(|_| v < count)
                        .ok_or(CheckError::Malformed(crate::Malformed::Pat(p)))?.push(i);
                }
            }
            None => {}
        }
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
struct MatrixScratch<'a> {
    remaining_cells: usize,
    // Sparse columns in the machine are in evaluation order. Index once per
    // body, retaining the last resolution just like a reverse lookup.
    defs: HashMap<PatId, Def, Alloc<'a>>,
    generic_consts: Set<PatId, FixedState, Alloc<'a>>,
    union_pats: HashMap<PatId, UnionPat, Alloc<'a>>,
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
            defs: HashMap::new_in(alloc),
            generic_consts: Set::new(SetOpts { hasher: FixedState, alloc, capacity: None }),
            union_pats: HashMap::new_in(alloc),
            work: Vec::new_in(alloc),
            matrices: Vec::new_in(alloc),
            rows: Vec::new_in(alloc),
            columns: Vec::new_in(alloc),
            expand: Vec::new_in(alloc),
            inhabitation: Inhabitation::new(alloc),
        }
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

    fn recycle(&mut self, mut matrix: Matrix<'a>) {
        while let Some(row) = matrix.pop() {
            self.rows.push(row);
        }
        self.matrices.push(matrix);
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
        row.reserve(len);
        Ok(row)
    }

    fn matrix(&mut self, alloc: Alloc<'a>) -> Matrix<'a> {
        self.matrices.pop().unwrap_or_else(|| Vec::new_in(alloc))
    }

    fn types(&mut self, len: usize, alloc: Alloc<'a>) -> Result<Columns<'a>, Stop> {
        self.charge(len)?;
        let mut types = self.columns.pop().unwrap_or_else(|| Vec::new_in(alloc));
        types.clear();
        types.reserve(len);
        Ok(types)
    }
}

impl<'a, W: World, C: TypeCtx> Machine<'_, '_, '_, 'a, W, C> {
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

        let mut scratch = MatrixScratch::new(self.alloc);
        for &(site, def) in self.defs.iter() {
            if let At::Pat(p) = site {
                scratch.defs.insert(p, def);
            }
        }
        for &(site, _) in self.const_args.iter() {
            if let At::Pat(p) = site {
                scratch.generic_consts.insert(p);
            }
        }
        for &(p, kind) in self.union_pats.iter() {
            scratch.union_pats.insert(p, kind);
        }
        let mut errors = Set::new(SetOpts { hasher: FixedState, alloc: self.alloc, capacity: None });
        let mut indexed = 0;
        let mut pending: Vec<PatId, Alloc<'a>> = Vec::new_in(self.alloc);
        for (ix, scrutinee, arms_list) in matches {
            let match_expr = ExprId(crate::table_index(ix)?);
            // Skip if an error was already reported on this match expression or its scrutinee
            // (avoids cascading E0004 on type-broken code).
            for diag in self.diags.get(indexed..).ok_or(CheckError::Limit(Limit::Table))? {
                errors.insert(diag.at);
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
            if let Some(uncovered) = self.matrix_has_uncovered(arms, scr_ty, &mut scratch)? {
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
        pending.push(root);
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
                Pat::Bind { sub: Some(s), .. } | Pat::Ref { inner: s, .. } => pending.push(s),
                Pat::Tuple { elems, .. }
                | Pat::TupleStruct { elems, .. }
                | Pat::Slice { elems, .. }
                | Pat::Or { alts: elems } => {
                    let children = self.body.pat_list(elems)?;
                    if children.len() > available {
                        return Err(CheckError::Limit(Limit::Steps).into());
                    }
                    pending.extend_from_slice(children);
                }
                Pat::Struct { fields, .. } | Pat::Record { fields, .. } => {
                    let children = self.body.field_pat_list(fields)?;
                    if children.len() > available {
                        return Err(CheckError::Limit(Limit::Steps).into());
                    }
                    for fp in children {
                        pending.push(fp.pat);
                    }
                }
                Pat::Range { lo, hi, .. } => {
                    if let Some(p) = lo {
                        pending.push(p);
                    }
                    if let Some(p) = hi {
                        pending.push(p);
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
                            variants.push(fields.len());
                            fields.push(self.ty.list_get(members, i));
                        }
                    }
                    TyView::Tuple(elems) | TyView::Record(_, elems) => {
                        if idx(self.ty.list_len(elems)) > MAX_STEPS {
                            return Err(CheckError::Limit(Limit::Steps).into());
                        }
                        variants.push(fields.len());
                        for i in (0..self.ty.list_len(elems)).rev() {
                            fields.push(self.ty.list_get(elems, i));
                        }
                    }
                    TyView::Pat(base, _) => {
                        variants.push(fields.len());
                        fields.push(base);
                    }
                    TyView::Array(elem, len) => {
                        variants.push(fields.len());
                        if self.len_of(len).is_some_and(|n| n > 0) {
                            fields.push(elem);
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
                                variants.push(fields.len());
                            } else {
                                let mut remaining = MAX_STEPS;
                                for v in cases.iter().rev() {
                                    let declared = adt.checked_fields(v)?;
                                    remaining = remaining.checked_sub(declared.len())
                                        .ok_or(CheckError::Limit(Limit::Steps))?;
                                    variants.push(fields.len());
                                    for f in declared.iter().rev() {
                                        fields.push(self.match_field_ty(k, adt, args, f)?);
                                    }
                                }
                            }
                        } else {
                            variants.push(fields.len());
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
                    | TyView::Foreign(_) => variants.push(fields.len()),
                }
                if let Some(child) = frame.next_field(variants, fields) {
                    nodes.insert(t, None);
                    stack.push(frame);
                    next = child;
                    continue 'eval;
                }
                let result = variants.len() == frame.variants;
                fields.truncate(frame.fields);
                variants.truncate(frame.variants);
                nodes.insert(t, Some(result));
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
                    nodes.insert(parent.owner, Some(empty));
                } else {
                    nodes.remove(&parent.owner);
                }
            }
            if empty || !depth_truncated {
                roots.insert(root, empty);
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
        &self,
        mut rows: Matrix<'a>,
        scratch: &mut MatrixScratch<'a>,
    ) -> Result<Matrix<'a>, Stop> {
        let mut out = scratch.matrix(self.alloc);
        out.reserve(rows.len());
        for mut row in rows.drain(..) {
            let Some(&c0) = row.first() else { continue };
            scratch.expand.clear();
            scratch.expand.push(c0);
            let mut expand_steps = 0usize;
            while let Some(cell) = scratch.expand.pop() {
                expand_steps += 1;
                if expand_steps > 256 || out.len() >= MAX_STEPS {
                    return Err(CheckError::Limit(Limit::Steps).into());
                }
                let head = match cell {
                    Cell::Wild => Cell::Wild,
                    Cell::Pat(pid) => match self.body.pat(pid)? {
                        pat if scratch.is_catch_all(pid, pat) => Cell::Wild,
                        Pat::Range { lo: None, hi: None, .. } => Cell::Wild,
                        Pat::Bind { sub: Some(inner), .. }
                            if scratch.union_pats.get(&pid).is_none() =>
                        {
                            scratch.expand.push(Cell::Pat(inner));
                            continue;
                        }
                        Pat::Ref { inner, .. } => {
                            scratch.expand.push(Cell::Pat(inner));
                            continue;
                        }
                        Pat::Or { alts } => {
                            let alternatives = self.body.pat_list(alts)?;
                            if alternatives.len().saturating_add(scratch.expand.len()) > 256 - expand_steps {
                                return Err(CheckError::Limit(Limit::Steps).into());
                            }
                            for &a in alternatives.iter().rev() {
                                scratch.expand.push(Cell::Pat(a));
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
                    out.push(row);
                    break;
                }
                let mut copy = scratch.row(row.len(), self.alloc)?;
                copy.extend_from_slice(&row);
                out.push(copy);
            }
        }
        scratch.matrices.push(rows);
        Ok(out)
    }

    /// Returns `Ok(Some(witness_ty))` iff the pattern matrix `rows` leaves at least one inhabited
    /// value of `col_tys` uncovered (Maranget usefulness of the wildcard vector). For a top-level
    /// structural union scrutinee, `witness_ty` is the exact first missing union member; otherwise
    /// it is the scrutinee type.
    /// Uses an explicit iterative DFS worklist (zero direct recursion per Rule 18).
    fn matrix_has_uncovered(&mut self, arms: &[Arm], root_ty: Ty, scratch: &mut MatrixScratch<'a>) -> Result<Option<Ty>, Stop> {
        // A witness ends the previous search before its siblings are popped.
        scratch.work.clear();
        scratch.remaining_cells = MAX_CELLS;
        scratch.inhabitation.roots.clear();
        let mut rows = scratch.matrix(self.alloc);
        for arm in arms {
            if arm.guard.is_none() {
                let mut row = scratch.row(1, self.alloc)?;
                row.push(Cell::Pat(arm.pat));
                rows.push(row);
            }
        }
        let mut types = scratch.types(1, self.alloc)?;
        types.push(root_ty);
        scratch.work.push((rows, types, 0, None));

        let mut steps = 0;
        while let Some((rows, col_tys, depth, witness)) = scratch.work.pop() {
            steps += 1;
            if steps > MAX_STEPS || depth >= MAX_DEPTH {
                return Err(CheckError::Limit(Limit::Steps).into());
            }
            // A truncated row must never become an unconditional terminal row.
            if rows.iter().any(|row| row.len() != col_tys.len()) {
                return Err(CheckError::Limit(Limit::Table).into());
            }
            if col_tys.is_empty() {
                if rows.is_empty() {
                    return Ok(Some(witness.unwrap_or(root_ty)));
                }
                scratch.recycle(rows);
                scratch.columns.push(col_tys);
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
                scratch.recycle(rows);
                scratch.columns.push(col_tys);
                continue;
            }

            let norm = self.normalize_col0(rows, scratch)?;
            // Reference, @ and or-patterns can expose a catch-all only after expansion.
            let covered = col_tys.len() == 1 && norm.iter().any(|row| row.first() == Some(&Cell::Wild));
            if !covered {
                self.specialize(&norm, &col_tys, depth, witness, scratch)?;
            }
            scratch.recycle(norm);
            scratch.columns.push(col_tys);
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
                    for r in norm {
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
                            nr.extend_from_slice(r.get(1..).ok_or(CheckError::Limit(Limit::Table))?);
                            sub_bool.push(nr);
                        }
                    }
                    let mut next_tys = scratch.types(rest_tys.len(), self.alloc)?;
                    next_tys.extend_from_slice(rest_tys);
                    scratch.work.push((sub_bool, next_tys, depth + 1, witness));
                }
            }

            TyView::Tuple(elems) => {
                let count = self.ty.list_len(elems);
                let arity = idx(count);
                let mut next_tys_tup = scratch.types(arity.saturating_add(rest_tys.len()), self.alloc)?;
                for i in 0..count {
                    next_tys_tup.push(self.ty.list_get(elems, i));
                }
                next_tys_tup.extend_from_slice(rest_tys);

                let mut sub_tup = scratch.matrix(self.alloc);
                for r in norm {
                    let mut nr_tup = scratch.row(next_tys_tup.len(), self.alloc)?;
                    match r.first().copied() {
                        Some(Cell::Wild) => {
                            for _ in 0..arity {
                                nr_tup.push(Cell::Wild);
                            }
                        }
                        Some(Cell::Pat(p)) => match self.body.pat(p)? {
                            Pat::Tuple { elems: pe, rest } => {
                                let pats = self.body.pat_list(pe)?;
                                if !self.push_positional_subpats(pats, rest, arity, &mut nr_tup) {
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
                    nr_tup.extend_from_slice(r.get(1..).ok_or(CheckError::Limit(Limit::Table))?);
                    sub_tup.push(nr_tup);
                }
                scratch.work.push((sub_tup, next_tys_tup, depth + 1, witness));
            }

            TyView::Adt(adt_key, adt_args) => {
                self.push_adt_col0(norm, adt_key, adt_args, rest_tys, depth, witness, scratch)?;
            }

            TyView::Record(_, _) => {
                let mut fields: Vec<(Name, Ty), Alloc<'a>> = Vec::with_capacity_in(8, self.alloc);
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
                    positions.insert(name, pos);
                    next_tys_rec.push(fty);
                }
                next_tys_rec.extend_from_slice(rest_tys);

                let mut sub_rec = scratch.matrix(self.alloc);
                for r in norm {
                    let mut nr_rec = scratch.row(next_tys_rec.len(), self.alloc)?;
                    match r.first().copied() {
                        Some(Cell::Wild) => {
                            for _ in 0..arity {
                                nr_rec.push(Cell::Wild);
                            }
                        }
                        Some(Cell::Pat(p)) => match self.body.pat(p)? {
                            Pat::Record { fields: pat_fields, .. } => {
                                for _ in 0..arity {
                                    nr_rec.push(Cell::Wild);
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
                    nr_rec.extend_from_slice(r.get(1..).ok_or(CheckError::Limit(Limit::Table))?);
                    sub_rec.push(nr_rec);
                }
                scratch.work.push((sub_rec, next_tys_rec, depth + 1, witness));
            }

            TyView::Int(ity) => {
                self.push_open_domain_col0(norm, Domain::integer(ity.bit_width(0), true), rest_tys, depth, witness, scratch)?;
            }
            TyView::Uint(uty) => {
                self.push_open_domain_col0(norm, Domain::integer(uty.bit_width(0), false), rest_tys, depth, witness, scratch)?;
            }
            TyView::Char => {
                self.push_open_domain_col0(norm, Some(Domain::CHAR), rest_tys, depth, witness, scratch)?;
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
                    Vec::with_capacity_in(norm.len(), self.alloc);
                let mut has_wild = false;
                for r in norm {
                    match r.first().copied() {
                        Some(Cell::Wild) => has_wild = true,
                        Some(Cell::Pat(p)) => {
                            if let Pat::Regex { first, len } = self.body.pat(p)? {
                                let pattern = self.body.regex_text_at(first, len)?;
                                col0_regex.push(RegexArm { pattern });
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
                    for r in norm {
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
                            nr.extend_from_slice(r.get(1..).ok_or(CheckError::Limit(Limit::Table))?);
                            sub.push(nr);
                        }
                    }
                    let mut next_tys = scratch.types(rest_tys.len(), self.alloc)?;
                    next_tys.extend_from_slice(rest_tys);
                    scratch.work.push((sub, next_tys, depth + 1, witness));
                } else {
                    self.push_wildcards_only_col0(norm, rest_tys, depth, witness, scratch)?;
                }
            }
            TyView::Slice(elem_ty) | TyView::Array(elem_ty, _) => {
                let mut beyond_exact = 0usize;
                let mut max_prefix = 0usize;
                let mut max_suffix = 0usize;
                let mut has_slice = false;
                for r in norm {
                    let Some(&Cell::Pat(p)) = r.first() else { continue };
                    let Pat::Slice { elems, rest } = self.body.pat(p)? else { continue };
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
                    let len = usize::try_from(n).map_err(|_: core::num::TryFromIntError| CheckError::Limit(Limit::Steps))?;
                    (len, len)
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
                        sub_tys.push(elem_ty);
                    }
                    sub_tys.extend_from_slice(rest_tys);

                    let mut sub = scratch.matrix(self.alloc);
                    for r in norm {
                        let tail = r.get(1..).ok_or(CheckError::Limit(Limit::Table))?;
                        match r.first().copied() {
                            Some(Cell::Wild) => {
                                let mut nr = scratch.row(len + tail.len(), self.alloc)?;
                                for _ in 0..len {
                                    nr.push(Cell::Wild);
                                }
                                nr.extend_from_slice(tail);
                                sub.push(nr);
                            }
                            Some(Cell::Pat(p)) => match self.body.pat(p)? {
                                Pat::Slice { elems, rest: None } => {
                                    let list = self.body.pat_list(elems)?;
                                    if list.len() == len {
                                        let mut nr = scratch.row(len + tail.len(), self.alloc)?;
                                        for &ep in list {
                                            nr.push(Cell::Pat(ep));
                                        }
                                        nr.extend_from_slice(tail);
                                        sub.push(nr);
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
                                            nr.push(Cell::Pat(ep));
                                        }
                                        for _ in 0..gap {
                                            nr.push(Cell::Wild);
                                        }
                                        for &ep in suffix {
                                            nr.push(Cell::Pat(ep));
                                        }
                                        nr.extend_from_slice(tail);
                                        sub.push(nr);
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
                    scratch.work.push((sub, sub_tys, depth + 1, witness));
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
            match scratch.union_pats.get(&p) {
                Some(UnionPat::Variant(v)) => Some(idx(*v)),
                Some(UnionPat::Residual) | None => None,
            }
        })?;
        let (defaults, branches) = groups.split_last().ok_or(CheckError::Limit(Limit::Table))?;
        for vi in (0..count).rev() {
            let member_ty = self.ty.list_get(members, vi);
            if self.is_uninhabited(member_ty, &mut scratch.inhabitation)? {
                continue;
            }
            let mut next_tys = scratch.types(1 + rest_tys.len(), self.alloc)?;
            next_tys.push(member_ty);
            next_tys.extend_from_slice(rest_tys);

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
                nr.push(payload_cell);
                nr.extend_from_slice(r.get(1..).ok_or(CheckError::Limit(Limit::Table))?);
                sub.push(nr);
            }
            let branch_witness = witness.or_else(|| (depth == 0).then_some(member_ty));
            scratch.work.push((sub, next_tys, depth + 1, branch_witness));
        }
        Ok(())
    }

    fn const_rank(&mut self, p: PatId, domain: Domain, scratch: &MatrixScratch<'a>) -> Result<Option<u128>, Stop> {
        let Some(&Def::Const(key)) = scratch.defs.get(&p) else {
            return Ok(None);
        };
        // const_value is keyed by item alone. It cannot evaluate a generic instance.
        if scratch.generic_consts.contains(&p) {
            return Ok(None);
        }
        Ok(self.reads.const_value(key)?.and_then(|bits| domain.rank(bits)))
    }

    fn push_open_domain_col0(
        &mut self,
        norm: &[Row<'a>],
        domain: Option<Domain>,
        rest_tys: &[Ty],
        depth: usize,
        witness: Option<Ty>,
        scratch: &mut MatrixScratch<'a>,
    ) -> Result<(), Stop> {
        // Rows covering disjoint values cannot be combined across later columns.
        // Full '..' rows were normalized to Wild and retain their remaining cells.
        if let Some(domain) = domain.filter(|_| rest_tys.is_empty()) {
            let mut intervals = Vec::new_in(self.alloc);
            if domain.last == Domain::CHAR.last {
                // Surrogates are not Unicode scalar values.
                intervals.push((0xd800, 0xdfff));
            }
            for row in norm {
                let Some(&Cell::Pat(p)) = row.first() else { continue };
                match self.body.pat(p)? {
                    Pat::Range { lo, hi, inclusive } => {
                        let start = match lo {
                            Some(id) => self.const_rank(id, domain, scratch)?,
                            None => Some(0),
                        };
                        let end = match hi {
                            Some(id) if !inclusive => self.const_rank(id, domain, scratch)?.and_then(|n| n.checked_sub(1)),
                            Some(id) => self.const_rank(id, domain, scratch)?,
                            None => Some(domain.last),
                        };
                        if let (Some(a), Some(b)) = (start, end) {
                            if a <= b {
                                intervals.push((a, b));
                            }
                        }
                    }
                    Pat::Path(_) => {
                        if let Some(n) = self.const_rank(p, domain, scratch)? {
                            intervals.push((n, n));
                        }
                    }
                    // BodyView retains only the type of numeric literals.
                    Pat::Lit(_) | Pat::NegLit(_) | Pat::Missing | Pat::Wild
                    | Pat::Bind { .. } | Pat::Tuple { .. } | Pat::Ref { .. }
                    | Pat::TupleStruct { .. } | Pat::Struct { .. } | Pat::Record { .. }
                    | Pat::Or { .. } | Pat::Slice { .. } | Pat::Regex { .. } => {}
                }
            }
            if domain.covered(&mut intervals) {
                return Ok(());
            }
        }
        self.push_wildcards_only_col0(norm, rest_tys, depth, witness, scratch)?;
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
        let mut sub = scratch.matrix(self.alloc);
        for r in norm {
            if matches!(r.first(), Some(Cell::Wild)) {
                let mut nr = scratch.row(rest_tys.len(), self.alloc)?;
                nr.extend_from_slice(r.get(1..).ok_or(CheckError::Limit(Limit::Table))?);
                sub.push(nr);
            }
        }
        let mut next_tys = scratch.types(rest_tys.len(), self.alloc)?;
        next_tys.extend_from_slice(rest_tys);
        scratch.work.push((sub, next_tys, depth + 1, witness));
        Ok(())
    }

    fn push_positional_subpats(
        &self,
        pats: &[PatId],
        rest: Option<u32>,
        arity: usize,
        out: &mut Vec<Cell, Alloc<'a>>,
    ) -> bool {
        let prefix = rest.map_or(pats.len(), idx);
        if prefix > pats.len() || pats.len() > arity || (rest.is_none() && pats.len() != arity) {
            return false;
        }
        for &p in pats.iter().take(prefix) {
            out.push(Cell::Pat(p));
        }
        for _ in pats.len()..arity {
            out.push(Cell::Wild);
        }
        for &p in pats.iter().skip(prefix) {
            out.push(Cell::Pat(p));
        }
        true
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
                    nr.extend_from_slice(r.get(1..).ok_or(CheckError::Limit(Limit::Table))?);
                    sub.push(nr);
                }
            }
            let mut next_tys = scratch.types(rest_tys.len(), self.alloc)?;
            next_tys.extend_from_slice(rest_tys);
            scratch.work.push((sub, next_tys, depth + 1, witness));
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
            if is_enum {
                let (owner, v) = scratch.pat_ctor_def(p)?;
                (owner == adt_key).then_some(idx(v))
            } else {
                Some(0)
            }
        })?;
        let (defaults, branches) = groups.split_last().ok_or(CheckError::Limit(Limit::Table))?;
        'variant: for (vi, case) in cases.iter().enumerate().rev() {
            let variant = crate::table_index(vi)?;
            let declared = adt.checked_fields(case)?;
            let mut next_tys = scratch.types(declared.len().saturating_add(rest_tys.len()), self.alloc)?;
            for f in declared {
                let ft = self.match_field_ty(adt_key, adt, adt_args, f)?;
                if self.is_uninhabited(ft, &mut scratch.inhabitation)? {
                    scratch.columns.push(next_tys);
                    continue 'variant;
                }
                next_tys.push(ft);
            }
            let arity = next_tys.len();
            next_tys.extend_from_slice(rest_tys);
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
                    Cell::Wild => nr.resize(arity, Cell::Wild),
                    Cell::Pat(p) => {
                        if !self.push_ctor_subpats(p, adt_key, variant, declared, arity, &mut nr)? {
                            scratch.rows.push(nr);
                            continue;
                        }
                    }
                }
                nr.extend_from_slice(tail);
                sub.push(nr);
            }
            scratch.work.push((sub, next_tys, depth + 1, witness));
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
                    out.push(Cell::Wild);
                }
                Ok(true)
            }
            Pat::TupleStruct { elems, rest, .. } => {
                let pats = self.body.pat_list(elems)?;
                Ok(self.push_positional_subpats(pats, rest, arity, out))
            }
            Pat::Struct { fields, .. } => {
                let base = out.len();
                for _ in 0..arity {
                    out.push(Cell::Wild);
                }
                let fps = self.body.field_pat_list(fields)?;
                for fp in fps {
                    let Some(pos) = self.find_adt_field(adt_key, variant, declared, fp.name) else {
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
    use super::{Domain, MAX_DEPTH, MAX_SLICE_LEN_CHECK};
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
        values: [(ItemKey, u64); 3],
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
        mut fx: Fx,
        input: PTy,
        mut b: Bb,
        patterns: &[PatId],
        replacements: &[(PatId, Pat)],
    ) -> Result<Vec<DiagCode>, CheckError> {
        let byte = fx.ty(PNode::Uint(UintTy::U8));
        let owner = fx.func("test_match", 0, &[input], byte, Vec::new());
        let values = [("MIN", "MIN_storage", 0), ("MID", "MID_storage", 127), ("MAX", "MAX_storage", 255)];
        let values = values.map(|(name, storage, value)| {
            let key = fx.func(storage, 0, &[], byte, Vec::new());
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
            pats[id.ix()] = pat;
        }
        body.pats = &pats;
        let alloc = heap().alloc();
        let mut ty = InferCtx::new_in(alloc);
        match crate::check(&body, &world, &mut ty, &Needs::new_in(alloc), alloc)? {
            Outcome::Done(c) => Ok(c.diags.iter().map(|d| d.code).collect()),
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
        let alts: Vec<_> = (0..256).map(|_| b.lit_pat(Lit::Bool(true))).collect();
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
    fn unknown_literal_bounds_and_repetition_do_not_prove_coverage() {
        for input in [PNode::Uint(UintTy::U8), PNode::Int(IntTy::I32)] {
            let mut fx = Fx::new();
            let ty = fx.ty(input);
            let mut b = Bb::new();
            // BodyView erases both magnitudes in 0..=1.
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

    #[test]
    fn const_ranges_require_complete_closed_intervals() {
        for (upper, inclusive, complete) in [("MAX", true, true), ("MAX", false, false), ("MID", true, false)] {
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
        assert!(signed.covered(&mut [(128, 255), (0, 127), (0, 127)]));
        assert!(!signed.covered(&mut [(129, 255), (0, 127), (0, 127)]));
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
