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

use blaze_hash::HashMap;
use blaze_own::{Alloc, Vec};

use crate::body::{Arm, Expr, Lit, Pat};
use crate::columns::UnionPat;
use crate::diag::{About, At, DiagCode};
use crate::error::{CheckError, Limit, Stop};
use crate::ids::{ExprId, IntTy, ItemKey, Name, PatId, UintTy};
use crate::machine::{Lower, Machine};
#[cfg(feature = "regex")]
use crate::regex_dfa::{RegexArm, RegexDfaErrorKind, RegexDfaLimits, check_regex_match};
use crate::ty::{Cause, Ty, TyList, TyView, TypeCtx};
use crate::world::{AdtKind, Def, World};

/// Maximum matrix recursion depth (Rule 18).
const MAX_DEPTH: usize = 16;
/// Maximum total matrix usefulness steps per `match` expression (Rule 18).
const MAX_STEPS: usize = 4096;
/// Largest slice length enumerated during matrix specialization.
const MAX_SLICE_LEN_CHECK: usize = 16;
/// Maximum depth when checking whether a type is uninhabited (Rule 18).
const MAX_UNINHAB_DEPTH: usize = 8;
/// Maximum total node evaluations per `is_uninhabited` query (prevents exponential blowup
/// on wide/recursive ADTs, Rule 18).
const MAX_UNINHAB_STEPS: usize = 256;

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

/// Pending siblings own their buffers. Only completed tasks return storage here.
struct MatrixScratch<'a> {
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
            work: Vec::new_in(alloc),
            matrices: Vec::new_in(alloc),
            rows: Vec::new_in(alloc),
            columns: Vec::new_in(alloc),
            expand: Vec::new_in(alloc),
            inhabitation: Inhabitation::new(alloc),
        }
    }

    fn recycle(&mut self, mut matrix: Matrix<'a>) {
        while let Some(row) = matrix.pop() {
            self.rows.push(row);
        }
        self.matrices.push(matrix);
    }

    fn row(&mut self, len: usize, alloc: Alloc<'a>) -> Row<'a> {
        let mut row = self.rows.pop().unwrap_or_else(|| Vec::new_in(alloc));
        row.clear();
        row.reserve(len);
        row
    }

    fn matrix(&mut self, alloc: Alloc<'a>) -> Matrix<'a> {
        self.matrices.pop().unwrap_or_else(|| Vec::new_in(alloc))
    }

    fn types(&mut self, len: usize, alloc: Alloc<'a>) -> Columns<'a> {
        let mut types = self.columns.pop().unwrap_or_else(|| Vec::new_in(alloc));
        types.clear();
        types.reserve(len);
        types
    }
}

impl<'a, W: World, C: TypeCtx> Machine<'_, '_, '_, 'a, W, C> {
    /// Checks exhaustiveness of every `Expr::Match` in the body (including structural unions
    /// `T | U`, both top-level and nested inside compound scrutinees).
    pub(crate) fn check_match_exhaustiveness(&mut self) -> Result<(), Stop> {
        let mut matches: Vec<(ExprId, ExprId, crate::ids::List), Alloc<'a>> = Vec::new_in(self.alloc);
        for (ix, &node) in self.body.exprs.iter().enumerate() {
            if let Expr::Match { scrutinee, arms } = node {
                matches.push((ExprId(ix as u32), scrutinee, arms));
            }
        }
        if matches.is_empty() {
            return Ok(());
        }

        let mut pending: Vec<PatId, Alloc<'a>> = Vec::new_in(self.alloc);
        for (match_expr, scrutinee, arms_list) in matches {
            // Skip if an error was already reported on this match expression or its scrutinee
            // (avoids cascading E0004 on type-broken code).
            if self.diags.iter().any(|d| {
                d.at == At::Expr(match_expr)
                    || d.at == At::Expr(scrutinee)
                    || d.code == DiagCode::NonExhaustiveMatch
                        && d.at == At::Expr(match_expr)
            }) {
                continue;
            }
            let Some(&raw_ty) = self.expr_ty.get(scrutinee.ix()) else { continue };
            let scr_ty = self.ty.shallow_resolve(raw_ty);
            let peeled = self.peel_refs_resolved(scr_ty);
            match self.view(peeled) {
                TyView::Error | TyView::Infer(_) => continue,
                _ => {}
            }

            let arms = self.body.arm_list(arms_list)?;
            let mut has_error_pat = false;
            for arm in arms {
                if self.diags.iter().any(|d| d.at == At::Pat(arm.pat))
                    || self.pat_contains_missing(arm.pat, &mut pending, |_: PatId| false)?
                {
                    has_error_pat = true;
                    break;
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
                self.check_regex_match_exhaustiveness(match_expr, scr_ty, arms)?;
                continue;
            }

            if self.trivially_covered(peeled, arms)? {
                continue;
            }
            if let Some(uncovered) = self.matrix_has_uncovered(arms, scr_ty)? {
                self.diag(DiagCode::NonExhaustiveMatch, At::Expr(match_expr), About::expected(uncovered));
            }
        }
        Ok(())
    }

    // Outside a union, a binding's type annotation is an equality check, not a
    // discriminant (pat_rule). Union member bindings carry an explicit Variant.
    fn is_catch_all(&self, p: PatId, pat: Pat) -> bool {
        match pat {
            Pat::Wild => true,
            Pat::Bind { sub: None, .. } => {
                !matches!(self.union_pat_of(p), Some(UnionPat::Variant(_)))
            }
            _ => false,
        }
    }

    /// Sufficient proofs only. Partial coverage still uses the original DFS order
    /// and budget, including when the omitted variants might be uninhabited.
    fn trivially_covered(&mut self, ty: Ty, arms: &[Arm]) -> Result<bool, Stop> {
        if arms.len() > MAX_STEPS {
            return Ok(false);
        }
        let mut bools = [false; 2];
        for arm in arms {
            if arm.guard.is_some() {
                continue;
            }
            // An or-pattern can fill the normalization budget before a later
            // arm. Let the matrix apply its usual cutoff in that case.
            let pat = self.body.pat(arm.pat)?;
            if matches!(pat, Pat::Or { .. } | Pat::Ref { .. } | Pat::Bind { sub: Some(_), .. }) {
                return Ok(false);
            }
            if self.is_catch_all(arm.pat, pat) {
                return Ok(true);
            }
            if let Pat::Lit(Lit::Bool(b)) = pat {
                bools[usize::from(b)] = true;
            }
        }
        if matches!(self.view(ty), TyView::Bool) {
            return Ok(bools == [true, true]);
        }
        Ok(false)
    }

    fn covers_all_variants(&self, key: ItemKey, variants: usize, norm: &[Row<'a>]) -> Result<bool, Stop> {
        if norm.len() < variants {
            return Ok(false);
        }
        let mut covered = Vec::with_capacity_in(variants, self.alloc);
        covered.resize(variants, false);
        'arm: for row in norm {
            let pat = match row.first() {
                Some(&Cell::Pat(pat)) => pat,
                Some(Cell::Wild) => return Ok(true),
                None => continue,
            };
            let Some((owner, variant)) = self.pat_ctor_def(pat) else { continue };
            if owner != key {
                continue;
            }
            match self.body.pat(pat)? {
                Pat::Path(_) => {}
                Pat::TupleStruct { elems, .. } => {
                    for &p in self.body.pat_list(elems)? {
                        if !self.is_catch_all(p, self.body.pat(p)?) {
                            continue 'arm;
                        }
                    }
                }
                Pat::Struct { fields, .. } => {
                    for field in self.body.field_pat_list(fields)? {
                        if !self.is_catch_all(field.pat, self.body.pat(field.pat)?) {
                            continue 'arm;
                        }
                    }
                }
                _ => continue,
            }
            if let Some(slot) = covered.get_mut(variant as usize) {
                *slot = true;
            }
        }
        Ok(covered.iter().all(|&seen| seen))
    }

    /// Returns `true` iff any arm pattern in `arms` contains a `Pat::Regex` leaf.
    #[cfg(feature = "regex")]
    fn arms_contain_regex(&self, arms: &[Arm]) -> Result<bool, Stop> {
        let limit = self.body.pats.len().saturating_add(1);
        let mut stack: Vec<PatId, Alloc<'a>> = Vec::with_capacity_in(16, self.alloc);
        for arm in arms {
            stack.clear();
            stack.push(arm.pat);
            let mut steps = 0usize;
            while let Some(pid) = stack.pop() {
                steps += 1;
                if steps > limit {
                    break;
                }
                match self.body.pat(pid)? {
                    Pat::Regex { .. } => return Ok(true),
                    Pat::Bind { sub: Some(s), .. } | Pat::Ref { inner: s, .. } => stack.push(s),
                    Pat::Or { alts } => stack.extend_from_slice(self.body.pat_list(alts)?),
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
    ) -> Result<(), Stop> {
        let limit = self.body.pats.len().saturating_add(1);
        let mut regex_arms: Vec<RegexArm<'_>, Alloc<'a>> =
            Vec::with_capacity_in(arms.len(), self.alloc);
        let mut regex_pats: Vec<PatId, Alloc<'a>> = Vec::with_capacity_in(arms.len(), self.alloc);
        let mut has_wildcard = false;
        let mut work: Vec<PatId, Alloc<'a>> = Vec::with_capacity_in(16, self.alloc);

        for arm in arms {
            if has_wildcard {
                self.diag(DiagCode::RedundantPattern, At::Pat(arm.pat), About::found(scr_ty));
                continue;
            }
            if arm.guard.is_some() {
                continue;
            }
            work.clear();
            work.push(arm.pat);
            let mut steps = 0usize;
            while let Some(pid) = work.pop() {
                steps += 1;
                if steps > limit {
                    break;
                }
                match self.body.pat(pid)? {
                    Pat::Wild => has_wildcard = true,
                    Pat::Bind { sub: None, ty: None, .. } => has_wildcard = true,
                    Pat::Bind { sub: Some(inner), ty: None, .. } | Pat::Ref { inner, .. } => {
                        work.push(inner);
                    }
                    Pat::Or { alts } => {
                        let list = self.body.pat_list(alts)?;
                        for &alt in list.iter().rev() {
                            work.push(alt);
                        }
                    }
                    Pat::Regex { first, len } => {
                        let pattern = self.body.regex_text_at(first, len)?;
                        regex_arms.push(RegexArm { pattern });
                        regex_pats.push(pid);
                    }
                    Pat::Missing
                    | Pat::Bind { ty: Some(_), .. }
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
                    RegexDfaErrorKind::NfaStateBudgetExceeded { arm, .. } => (
                        arm_at(arm),
                        "`re\"...\"` pattern exceeded compile-time NFA state budget",
                    ),
                    RegexDfaErrorKind::DfaStateBudgetExceeded { arm, .. } => (
                        arm_at(arm),
                        "`re\"...\"` match exceeded compile-time DFA state budget",
                    ),
                    RegexDfaErrorKind::TooManyMinterms { .. } => (
                        At::Expr(match_expr),
                        "`re\"...\"` match exceeded compile-time character class budget",
                    ),
                    RegexDfaErrorKind::TooManyArms { .. } => (
                        At::Expr(match_expr),
                        "`re\"...\"` match exceeded maximum arm count",
                    ),
                    RegexDfaErrorKind::Alloc(_) => (
                        At::Expr(match_expr),
                        "`re\"...\"` compile-time DFA analysis ran out of memory",
                    ),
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

    /// Peels `&T` / `&mut T` layers off `ty` after shallow resolution, to the pattern checker's limit.
    pub(super) fn peel_refs_resolved(&mut self, mut ty: Ty) -> Ty {
        for _ in 0..crate::machine::RECURSION_LIMIT {
            ty = self.ty.shallow_resolve(ty);
            match self.ty.view(ty) {
                TyView::Ref(_, inner) => ty = inner,
                _ => break,
            }
        }
        ty
    }

    /// Inspect the whole pattern, including payloads. Reuse the stack across arms, so a
    /// large or-pattern cannot hide missing syntax or an error behind a fixed stack limit.
    pub(super) fn pat_contains_missing(
        &self,
        root: PatId,
        pending: &mut Vec<PatId, Alloc<'a>>,
        has_error: impl Fn(PatId) -> bool,
    ) -> Result<bool, Stop> {
        pending.clear();
        pending.push(root);
        let mut remaining = self.body.pats.len()
            .saturating_add(self.body.pat_lists.len())
            .saturating_add(self.body.field_pats.len());
        while let Some(p) = pending.pop() {
            if remaining == 0 {
                return Err(CheckError::Limit(Limit::Table).into());
            }
            remaining -= 1;
            if has_error(p) {
                return Ok(true);
            }
            match self.body.pat(p)? {
                Pat::Missing => return Ok(true),
                Pat::Bind { sub: Some(s), .. } | Pat::Ref { inner: s, .. } => pending.push(s),
                Pat::Tuple { elems, .. }
                | Pat::TupleStruct { elems, .. }
                | Pat::Slice { elems, .. }
                | Pat::Or { alts: elems } => pending.extend_from_slice(self.body.pat_list(elems)?),
                Pat::Struct { fields, .. } | Pat::Record { fields, .. } => {
                    for fp in self.body.field_pat_list(fields)? {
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
                if len as usize >= MAX_UNINHAB_STEPS {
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
            TyView::Array(elem, len) => match self.ty.view(len) {
                TyView::ConstValue { bits: 0, .. } => {}
                TyView::ConstValue { bits, .. } if u64::try_from(bits).is_ok() => {
                    field(elem)?;
                }
                _ => return None,
            },
            _ => return None,
        }
        Some(answer)
    }

    /// Conservatively checks whether `ty` is proven uninhabited (`!`, 0-variant enum, or a
    /// tuple/record/struct/non-empty array with an uninhabited field — e.g. `Result<T, Infallible>`'s
    /// `Err` payload).
    /// Uses an explicit iterative worklist with cycle detection, memoization, and a hard step
    /// budget (zero direct recursion, bounded time & memory per Rule 18).
    fn is_uninhabited(&mut self, ty: Ty, cache: &mut Inhabitation<'a>) -> Result<bool, Stop> {
        let root = self.peel_refs_resolved(ty);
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
                self.peel_refs_resolved(next)
            };
            let frame = ProductFrame { owner: t, fields: fields.len(), variants: variants.len() };
            let mut empty = if stack.len() >= MAX_UNINHAB_DEPTH {
                depth_truncated = true;
                false
            } else if !stack.is_empty() && let Some(answer) = self.known_uninhabited(t, false) {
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
                        for i in (0..self.ty.list_len(members)).rev() {
                            variants.push(fields.len());
                            fields.push(self.ty.list_get(members, i));
                        }
                    }
                    TyView::Tuple(elems) | TyView::Record(_, elems) => {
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
                            let cases = match adt.kind {
                                AdtKind::Enum => adt.variants,
                                AdtKind::Struct => &adt.variants[..adt.variants.len().min(1)],
                                AdtKind::Union => &[],
                            };
                            // A unit variant proves inhabitation without reading any payloads.
                            if (cases.is_empty() && !matches!(adt.kind, AdtKind::Enum))
                                || cases.iter().any(|v| v.fields.range().is_empty())
                            {
                                variants.push(fields.len());
                            } else {
                                for v in cases.iter().rev() {
                                    variants.push(fields.len());
                                    for fi in v.fields.range().rev() {
                                        let Some(f) = adt.fields.get(fi) else { break };
                                        fields.push(self.lower(adt.types, f.ty, Lower::Args(args), Cause::Body)?);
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
                    fields.truncate(variants.pop().expect("active variant"));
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
            roots.insert(root, empty);
            return Ok(empty);
        }
        // Never publish an unfinished traversal. The next query resets all stacks.
        Ok(false)
    }

    /// Resolves a `PatId` to its recorded `Def::Ctor { adt, variant }` if it is a constructor.
    fn pat_ctor_def(&self, p: PatId) -> Option<(ItemKey, u32)> {
        self.defs.iter().rev().find(|&&(at, _)| at == At::Pat(p)).and_then(|&(_, d)| match d {
            Def::Ctor { adt, variant, .. } => Some((adt, variant)),
            Def::Fn(_)
            | Def::Const(_)
            | Def::Static(_, _)
            | Def::Adt(_)
            | Def::Trait(_)
            | Def::TyParam(_)
            | Def::Prim(_)
            | Def::SelfTy
            | Def::Alias(_) => None,
        })
    }

    /// Resolves a `PatId` to its recorded structural union pattern classification, if any.
    fn union_pat_of(&self, p: PatId) -> Option<UnionPat> {
        self.union_pats.iter().rev().find(|&&(q, _)| q == p).map(|&(_, kind)| kind)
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
                    break;
                }
                let head = match cell {
                    Cell::Wild => Cell::Wild,
                    Cell::Pat(pid) => match self.body.pat(pid)? {
                        pat if self.is_catch_all(pid, pat) => Cell::Wild,
                        Pat::Bind { sub: Some(inner), .. }
                            if self.union_pat_of(pid).is_none() =>
                        {
                            scratch.expand.push(Cell::Pat(inner));
                            continue;
                        }
                        Pat::Ref { inner, .. } => {
                            scratch.expand.push(Cell::Pat(inner));
                            continue;
                        }
                        Pat::Or { alts } => {
                            for &a in self.body.pat_list(alts)?.iter().rev() {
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
                row[0] = head;
                if scratch.expand.is_empty() {
                    out.push(row);
                    break;
                }
                let mut copy = scratch.row(row.len(), self.alloc);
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
    fn matrix_has_uncovered(&mut self, arms: &[Arm], root_ty: Ty) -> Result<Option<Ty>, Stop> {
        let mut scratch = MatrixScratch::new(self.alloc);
        let mut rows: Matrix<'a> = Vec::with_capacity_in(arms.len(), self.alloc);
        for arm in arms {
            if arm.guard.is_none() {
                let mut row: Row<'a> = Vec::with_capacity_in(1, self.alloc);
                row.push(Cell::Pat(arm.pat));
                rows.push(row);
            }
        }
        let mut types: Columns<'a> = Vec::with_capacity_in(1, self.alloc);
        types.push(root_ty);
        scratch.work.push((rows, types, 0, None));

        let mut steps = 0;
        while let Some((rows, col_tys, depth, witness)) = scratch.work.pop() {
            steps += 1;
            if steps > MAX_STEPS {
                break;
            }
            if depth >= MAX_DEPTH {
                scratch.recycle(rows);
                scratch.columns.push(col_tys);
                continue;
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
                        let peeled = self.peel_refs_resolved(col_tys[0]);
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

            let norm = self.normalize_col0(rows, &mut scratch)?;
            // Reference, @ and or-patterns can expose a catch-all only after expansion.
            if depth == 0 && norm.iter().any(|row| row.first() == Some(&Cell::Wild)) {
                return Ok(None);
            }
            self.specialize(&norm, &col_tys, depth, witness, &mut scratch)?;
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
        let ty0 = self.peel_refs_resolved(col_tys[0]);
        let rest_tys = &col_tys[1..];

        match self.view(ty0) {
            TyView::Error | TyView::Infer(_) | TyView::Never => {}

            TyView::Union(members) => {
                self.push_union_col0(norm, members, rest_tys, depth, witness, scratch)?;
            }

            TyView::Bool => {
                // If any arm uses a `const` bool path, skip conservatively (const value not in BodyView).
                let mut has_const_path = false;
                for r in norm {
                    if let Some(&Cell::Pat(p)) = r.first()
                        && matches!(self.body.pat(p)?, Pat::Path(_))
                    {
                        has_const_path = true;
                        break;
                    }
                }
                if has_const_path {
                    return Ok(());
                }
                for want in [true, false] {
                    let mut sub_bool = scratch.matrix(self.alloc);
                    for r in norm {
                        let matched = match r.first().copied() {
                            Some(Cell::Wild) => true,
                            Some(Cell::Pat(p)) => {
                                matches!(self.body.pat(p)?, Pat::Lit(Lit::Bool(b)) if b == want)
                            }
                            None => false,
                        };
                        if matched {
                            let mut nr = scratch.row(rest_tys.len(), self.alloc);
                            nr.extend_from_slice(r.get(1..).unwrap_or(&[]));
                            sub_bool.push(nr);
                        }
                    }
                    let mut next_tys = scratch.types(rest_tys.len(), self.alloc);
                    next_tys.extend_from_slice(rest_tys);
                    scratch.work.push((sub_bool, next_tys, depth + 1, witness));
                }
            }

            TyView::Tuple(elems) => {
                let arity = usize::try_from(self.ty.list_len(elems)).unwrap_or(0);
                let mut next_tys_tup = scratch.types(arity + rest_tys.len(), self.alloc);
                for i in 0..arity {
                    next_tys_tup.push(self.ty.list_get(elems, i as u32));
                }
                next_tys_tup.extend_from_slice(rest_tys);

                let mut sub_tup = scratch.matrix(self.alloc);
                for r in norm {
                    let mut nr_tup = scratch.row(arity + rest_tys.len(), self.alloc);
                    match r.first().copied() {
                        Some(Cell::Wild) => {
                            for _ in 0..arity {
                                nr_tup.push(Cell::Wild);
                            }
                        }
                        Some(Cell::Pat(p)) => match self.body.pat(p)? {
                            Pat::Tuple { elems: pe, rest } => {
                                let pats = self.body.pat_list(pe)?;
                                self.push_positional_subpats(pats, rest, arity, &mut nr_tup);
                            }
                            // Unknown/const path on tuple: conservatively treat as matching.
                            Pat::Path(_) => {
                                for _ in 0..arity {
                                    nr_tup.push(Cell::Wild);
                                }
                            }
                            Pat::Missing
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
                    nr_tup.extend_from_slice(r.get(1..).unwrap_or(&[]));
                    sub_tup.push(nr_tup);
                }
                scratch.work.push((sub_tup, next_tys_tup, depth + 1, witness));
            }

            TyView::Adt(adt_key, adt_args) => {
                self.push_adt_col0(norm, adt_key, adt_args, rest_tys, depth, witness, scratch)?;
            }

            TyView::Record(_, _) => {
                let mut fields: Vec<(Name, Ty), Alloc<'a>> = Vec::with_capacity_in(8, self.alloc);
                let Some(flat) = self.flatten_record(ty0, &mut fields) else {
                    self.push_wildcards_only_col0(norm, rest_tys, depth, witness, scratch);
                    return Ok(());
                };
                if let Some(tail_ty) = flat.tail
                    && self.is_uninhabited(tail_ty, &mut scratch.inhabitation)?
                {
                    return Ok(());
                }
                let arity = fields.len();
                let mut next_tys_rec = scratch.types(arity + rest_tys.len(), self.alloc);
                let mut positions = blaze_hash::HashMap::new_in(self.alloc);
                for (pos, &(name, fty)) in fields.iter().enumerate() {
                    positions.insert(name, pos);
                    next_tys_rec.push(fty);
                }
                next_tys_rec.extend_from_slice(rest_tys);

                let mut sub_rec = scratch.matrix(self.alloc);
                for r in norm {
                    let mut nr_rec = scratch.row(arity + rest_tys.len(), self.alloc);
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
                            // Unknown/const path on record: conservatively treat as matching.
                            Pat::Path(_) => {
                                for _ in 0..arity {
                                    nr_rec.push(Cell::Wild);
                                }
                            }
                            Pat::Missing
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
                    nr_rec.extend_from_slice(r.get(1..).unwrap_or(&[]));
                    sub_rec.push(nr_rec);
                }
                scratch.work.push((sub_rec, next_tys_rec, depth + 1, witness));
            }

            TyView::Int(ity) => {
                self.push_open_domain_col0(norm, matches!(ity, IntTy::I8), rest_tys, depth, witness, scratch)?;
            }
            TyView::Uint(uty) => {
                self.push_open_domain_col0(norm, matches!(uty, UintTy::U8), rest_tys, depth, witness, scratch)?;
            }
            TyView::Char | TyView::Float(_) => {
                self.push_open_domain_col0(norm, false, rest_tys, depth, witness, scratch)?;
            }
            #[cfg(not(feature = "regex"))]
            TyView::Str => {
                self.push_open_domain_col0(norm, false, rest_tys, depth, witness, scratch)?;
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
                    if let Ok(rep) = check_regex_match(
                        col0_regex.as_slice(),
                        has_wild,
                        RegexDfaLimits::SHIPPED,
                        self.alloc,
                    ) && rep.exhaustive
                    {
                        return Ok(());
                    }
                }
                if !col0_regex.is_empty() && !rest_tys.is_empty() {
                    let mut sub = scratch.matrix(self.alloc);
                    for r in norm {
                        let is_universal = match r.first().copied() {
                            Some(Cell::Wild) => true,
                            Some(Cell::Pat(p)) => match self.body.pat(p)? {
                                Pat::Regex { first, len } => {
                                    let pattern = self.body.regex_text_at(first, len)?;
                                    check_regex_match(
                                        &[RegexArm { pattern }],
                                        false,
                                        RegexDfaLimits::SHIPPED,
                                        self.alloc,
                                    )
                                    .is_ok_and(|rep| rep.exhaustive)
                                }
                                _ => false,
                            },
                            None => false,
                        };
                        if is_universal {
                            let mut nr = scratch.row(rest_tys.len(), self.alloc);
                            nr.extend_from_slice(r.get(1..).unwrap_or(&[]));
                            sub.push(nr);
                        }
                    }
                    let mut next_tys = scratch.types(rest_tys.len(), self.alloc);
                    next_tys.extend_from_slice(rest_tys);
                    scratch.work.push((sub, next_tys, depth + 1, witness));
                } else {
                    self.push_open_domain_col0(norm, false, rest_tys, depth, witness, scratch)?;
                }
            }
            TyView::Slice(elem_ty) => {
                let mut beyond_exact = 0usize;
                let mut max_prefix = 0usize;
                let mut max_suffix = 0usize;
                for r in norm {
                    let Some(&Cell::Pat(p)) = r.first() else { continue };
                    let Pat::Slice { elems, rest } = self.body.pat(p)? else { continue };
                    let len = self.body.pat_list(elems)?.len();
                    if let Some(pos) = rest {
                        let prefix = (pos as usize).min(len);
                        max_prefix = max_prefix.max(prefix);
                        max_suffix = max_suffix.max(len.saturating_sub(prefix + 1));
                    } else {
                        beyond_exact = beyond_exact.max(len + 1);
                    }
                }
                // Longer slices are equivalent once no exact arm matches and the
                // longest prefix and suffix (possibly from different arms) are disjoint.
                let upper = if self.is_uninhabited(elem_ty, &mut scratch.inhabitation)? {
                    0
                } else {
                    beyond_exact.max(max_prefix + max_suffix).min(MAX_SLICE_LEN_CHECK)
                };
                for len in (0..=upper).rev() {
                    let mut sub_tys = scratch.types(len + rest_tys.len(), self.alloc);
                    for _ in 0..len {
                        sub_tys.push(elem_ty);
                    }
                    sub_tys.extend_from_slice(rest_tys);

                    let mut sub = scratch.matrix(self.alloc);
                    for r in norm {
                        let tail = r.get(1..).unwrap_or(&[]);
                        match r.first().copied() {
                            Some(Cell::Wild) => {
                                let mut nr = scratch.row(len + tail.len(), self.alloc);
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
                                        let mut nr = scratch.row(len + tail.len(), self.alloc);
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
                                        let rpos_u = (rpos as usize).min(list.len());
                                        let prefix = &list[..rpos_u];
                                        let suffix = if rpos_u < list.len() {
                                            &list[rpos_u + 1..]
                                        } else {
                                            &[]
                                        };
                                        let gap = len.saturating_sub(prefix.len() + suffix.len());
                                        let mut nr = scratch.row(len + tail.len(), self.alloc);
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
                                _ => {}
                            },
                            None => {}
                        }
                    }
                    scratch.work.push((sub, sub_tys, depth + 1, witness));
                }
            }
            TyView::Array(_, _) => {
                let mut has_slice_pat = false;
                for r in norm {
                    if let Some(&Cell::Pat(p)) = r.first()
                        && matches!(self.body.pat(p)?, Pat::Slice { .. })
                    {
                        has_slice_pat = true;
                        break;
                    }
                }
                if !has_slice_pat {
                    self.push_wildcards_only_col0(norm, rest_tys, depth, witness, scratch);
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
                self.push_wildcards_only_col0(norm, rest_tys, depth, witness, scratch);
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
        for vi in (0..count).rev() {
            let member_ty = self.ty.list_get(members, vi);
            if self.is_uninhabited(member_ty, &mut scratch.inhabitation)? {
                continue;
            }
            let mut next_tys = scratch.types(1 + rest_tys.len(), self.alloc);
            next_tys.push(member_ty);
            next_tys.extend_from_slice(rest_tys);

            let mut sub = scratch.matrix(self.alloc);
            for r in norm {
                let payload_cell = match r.first().copied() {
                    Some(Cell::Wild) => Cell::Wild,
                    Some(Cell::Pat(p)) => match self.union_pat_of(p) {
                        Some(UnionPat::Variant(v)) if v == vi => match self.body.pat(p)? {
                            Pat::Bind { sub: Some(inner), .. } => Cell::Pat(inner),
                            _ => Cell::Wild,
                        },
                        Some(UnionPat::Residual) => match self.body.pat(p)? {
                            Pat::Bind { sub: None, .. } => Cell::Wild,
                            _ => continue,
                        },
                        _ => continue,
                    },
                    None => continue,
                };
                let mut nr = scratch.row(1 + rest_tys.len(), self.alloc);
                nr.push(payload_cell);
                nr.extend_from_slice(r.get(1..).unwrap_or(&[]));
                sub.push(nr);
            }
            let branch_witness = witness.or_else(|| (depth == 0).then_some(member_ty));
            scratch.work.push((sub, next_tys, depth + 1, branch_witness));
        }
        Ok(())
    }

    fn push_open_domain_col0(
        &mut self,
        norm: &[Row<'a>],
        is_8bit: bool,
        rest_tys: &[Ty],
        depth: usize,
        witness: Option<Ty>,
        scratch: &mut MatrixScratch<'a>,
    ) -> Result<(), Stop> {
        let mut lit_count = 0usize;
        for r in norm {
            if let Some(&Cell::Pat(p)) = r.first() {
                match self.body.pat(p)? {
                    // Range patterns can cover an entire integer/char domain (e.g. `0..=127` + `128..=255`),
                    // and exact integer literal values are not carried in `BodyView`, so conservatively accept.
                    Pat::Range { .. } => return Ok(()),
                    Pat::Lit(_) | Pat::NegLit(_) | Pat::Path(_) => lit_count += 1,
                    Pat::Missing
                    | Pat::Wild
                    | Pat::Bind { .. }
                    | Pat::Tuple { .. }
                    | Pat::Ref { .. }
                    | Pat::TupleStruct { .. }
                    | Pat::Struct { .. }
                    | Pat::Record { .. }
                    | Pat::Or { .. }
                    | Pat::Slice { .. }
                    | Pat::Regex { .. } => {}
                }
            }
        }
        if is_8bit && lit_count >= 256 {
            return Ok(());
        }
        self.push_wildcards_only_col0(norm, rest_tys, depth, witness, scratch);
        Ok(())
    }

    fn push_wildcards_only_col0(
        &self,
        norm: &[Row<'a>],
        rest_tys: &[Ty],
        depth: usize,
        witness: Option<Ty>,
        scratch: &mut MatrixScratch<'a>,
    ) {
        let mut sub = scratch.matrix(self.alloc);
        for r in norm {
            if matches!(r.first(), Some(Cell::Wild)) {
                let mut nr = scratch.row(rest_tys.len(), self.alloc);
                nr.extend_from_slice(r.get(1..).unwrap_or(&[]));
                sub.push(nr);
            }
        }
        let mut next_tys = scratch.types(rest_tys.len(), self.alloc);
        next_tys.extend_from_slice(rest_tys);
        scratch.work.push((sub, next_tys, depth + 1, witness));
    }

    fn push_positional_subpats(
        &self,
        pats: &[PatId],
        rest: Option<u32>,
        arity: usize,
        out: &mut Vec<Cell, Alloc<'a>>,
    ) {
        match rest {
            None => {
                for i in 0..arity {
                    match pats.get(i).copied() {
                        Some(p) => out.push(Cell::Pat(p)),
                        None => out.push(Cell::Wild),
                    }
                }
            }
            Some(rpos) => {
                let prefix = (rpos as usize).min(pats.len()).min(arity);
                let suffix = pats.len().saturating_sub(prefix).min(arity.saturating_sub(prefix));
                let gap = arity.saturating_sub(prefix + suffix);
                for &p in &pats[..prefix] {
                    out.push(Cell::Pat(p));
                }
                for _ in 0..gap {
                    out.push(Cell::Wild);
                }
                let start = pats.len().saturating_sub(suffix);
                for &p in &pats[start..] {
                    out.push(Cell::Pat(p));
                }
            }
        }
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
        let Some(adt) = self.reads.adt(adt_key)? else { return Ok(()) };
        if adt.kind == AdtKind::Union {
            // Rust `union` types have no discriminant; wildcard or any struct-field pattern matches.
            let mut sub = scratch.matrix(self.alloc);
            for r in norm {
                let ok = match r.first().copied() {
                    Some(Cell::Wild) => true,
                    Some(Cell::Pat(p)) => matches!(self.body.pat(p)?, Pat::Struct { .. }),
                    None => false,
                };
                if ok {
                    let mut nr = scratch.row(rest_tys.len(), self.alloc);
                    nr.extend_from_slice(r.get(1..).unwrap_or(&[]));
                    sub.push(nr);
                }
            }
            let mut next_tys = scratch.types(rest_tys.len(), self.alloc);
            next_tys.extend_from_slice(rest_tys);
            scratch.work.push((sub, next_tys, depth + 1, witness));
            return Ok(());
        }

        let is_enum = adt.kind == AdtKind::Enum;
        let count = if is_enum { adt.variants.len() } else { 1 };
        if is_enum && depth == 0 && self.covers_all_variants(adt_key, count, norm)? {
            return Ok(());
        }
        // A constant path's value isn't available here.
        for r in norm {
            if let Some(&Cell::Pat(p)) = r.first()
                && matches!(self.body.pat(p)?, Pat::Path(_))
                && self.pat_ctor_def(p).is_none()
            {
                return Ok(());
            }
        }
        'variant: for vi in (0..count).rev() {
            let variant = u32::try_from(vi).unwrap_or(u32::MAX);
            let range = adt.variants.get(vi).map_or(0..0, |v| v.fields.range());
            let start = range.start;
            let mut next_tys = scratch.types(range.len() + rest_tys.len(), self.alloc);
            for fi in range {
                let Some(f) = adt.fields.get(fi) else { break };
                let ft = self.lower(adt.types, f.ty, Lower::Args(adt_args), Cause::Body)?;
                if self.is_uninhabited(ft, &mut scratch.inhabitation)? {
                    scratch.columns.push(next_tys);
                    continue 'variant;
                }
                next_tys.push(ft);
            }
            let arity = next_tys.len();
            next_tys.extend_from_slice(rest_tys);
            let mut sub = scratch.matrix(self.alloc);
            for r in norm {
                let Some((&cell, tail)) = r.split_first() else { continue };
                if is_enum && let Cell::Pat(p) = cell
                    && self.pat_ctor_def(p) != Some((adt_key, variant))
                {
                    continue;
                }
                let mut nr = scratch.row(next_tys.len(), self.alloc);
                match cell {
                    Cell::Wild => nr.resize(arity, Cell::Wild),
                    Cell::Pat(p) => {
                        let declared = adt.fields.get(start..start + arity).unwrap_or(&[]);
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
                self.push_positional_subpats(pats, rest, arity, out);
                Ok(true)
            }
            Pat::Struct { fields, .. } => {
                let base = out.len();
                for _ in 0..arity {
                    out.push(Cell::Wild);
                }
                let fps = self.body.field_pat_list(fields)?;
                for fp in fps {
                    if let Some(idx) = self.find_adt_field(adt_key, variant, declared, fp.name)
                        && let Some(slot) = out.get_mut(base + idx as usize)
                    {
                        *slot = Cell::Pat(fp.pat);
                    }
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
