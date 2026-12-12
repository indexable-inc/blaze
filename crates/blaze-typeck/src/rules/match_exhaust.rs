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

use blaze_own::{Alloc, Vec};

#[cfg(feature = "regex")]
use crate::body::Arm;
use crate::body::{Expr, Lit, Pat};
use crate::columns::UnionPat;
use crate::diag::{About, At, DiagCode};
use crate::error::Stop;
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
            let mut rows: Vec<Vec<Cell, Alloc<'a>>, Alloc<'a>> =
                Vec::with_capacity_in(arms.len(), self.alloc);
            for arm in arms {
                if self.diags.iter().any(|d| d.at == At::Pat(arm.pat))
                    || self.pat_contains_missing(arm.pat)
                {
                    has_error_pat = true;
                    break;
                }
                // Guarded arms may fail at runtime and never contribute to exhaustiveness.
                if arm.guard.is_some() {
                    continue;
                }
                let mut row: Vec<Cell, Alloc<'a>> = Vec::with_capacity_in(1, self.alloc);
                row.push(Cell::Pat(arm.pat));
                rows.push(row);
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

            let mut steps = 0usize;
            if let Some(uncovered) = self.matrix_has_uncovered(&rows, &[scr_ty], 0, &mut steps)? {
                self.diag(DiagCode::NonExhaustiveMatch, At::Expr(match_expr), About::expected(uncovered));
            }
        }
        Ok(())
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

    /// Peels `&T` / `&mut T` layers off `ty` after shallow resolution (bounded by `MAX_DEPTH`).
    fn peel_refs_resolved(&mut self, mut ty: Ty) -> Ty {
        for _ in 0..MAX_DEPTH {
            ty = self.ty.shallow_resolve(ty);
            match self.view(ty) {
                TyView::Ref(_, inner) => ty = inner,
                _ => break,
            }
        }
        ty
    }

    fn pat_contains_missing(&self, root: PatId) -> bool {
        let mut stack = [PatId(0); 32];
        let mut sp = 1usize;
        stack[0] = root;
        let mut steps = 0usize;
        while sp > 0 && steps < 128 {
            sp -= 1;
            steps += 1;
            let Ok(pat) = self.body.pat(stack[sp]) else { return true };
            match pat {
                Pat::Missing => return true,
                Pat::Bind { sub: Some(s), .. } | Pat::Ref { inner: s, .. } => {
                    if sp < stack.len() {
                        stack[sp] = s;
                        sp += 1;
                    }
                }
                Pat::Tuple { elems, .. }
                | Pat::TupleStruct { elems, .. }
                | Pat::Slice { elems, .. }
                | Pat::Or { alts: elems } => {
                    if let Ok(list) = self.body.pat_list(elems) {
                        for &s in list {
                            if sp < stack.len() {
                                stack[sp] = s;
                                sp += 1;
                            }
                        }
                    }
                }
                Pat::Struct { fields, .. } | Pat::Record { fields, .. } => {
                    if let Ok(list) = self.body.field_pat_list(fields) {
                        for fp in list {
                            if sp < stack.len() {
                                stack[sp] = fp.pat;
                                sp += 1;
                            }
                        }
                    }
                }
                Pat::Wild
                | Pat::Bind { sub: None, .. }
                | Pat::Lit(_)
                | Pat::NegLit(_)
                | Pat::Path(_)
                | Pat::Range { .. }
                | Pat::Regex { .. } => {}
            }
        }
        false
    }

    /// Conservatively checks whether `ty` is proven uninhabited (`!`, 0-variant enum, or a
    /// tuple/record/struct/non-empty array with an uninhabited field — e.g. `Result<T, Infallible>`'s
    /// `Err` payload).
    /// Uses an explicit iterative worklist with cycle detection, memoization, and a hard step
    /// budget (zero direct recursion, bounded time & memory per Rule 18).
    fn is_uninhabited(&mut self, root_ty: Ty, root_depth: usize) -> Result<bool, Stop> {
        enum UninhabStep<'a> {
            /// True iff ANY remaining type is uninhabited. When `owner` is `Some(t)` (Tuple/Record/Struct),
            /// `t` is popped from `active` and memoized when this frame completes; when `None` (one
            /// variant's field list inside an `Enum`), the enclosing `And { owner }` manages `active`/`memo`.
            Or { owner: Option<Ty>, rest: Vec<Ty, Alloc<'a>>, depth: usize },
            /// True iff EVERY remaining variant's field list has an uninhabited field.
            And { owner: Ty, rest: Vec<Vec<Ty, Alloc<'a>>, Alloc<'a>>, depth: usize },
        }
        enum UninhabState {
            Eval(Ty, usize),
            Done(bool),
        }

        let mut steps: Vec<UninhabStep<'a>, Alloc<'a>> =
            Vec::with_capacity_in(MAX_UNINHAB_DEPTH * 2, self.alloc);
        let mut active: Vec<Ty, Alloc<'a>> = Vec::with_capacity_in(MAX_UNINHAB_DEPTH, self.alloc);
        let mut memo: Vec<(Ty, bool), Alloc<'a>> =
            Vec::with_capacity_in(MAX_UNINHAB_STEPS.min(32), self.alloc);
        let mut state = UninhabState::Eval(root_ty, root_depth);
        let mut eval_steps = 0usize;
        let mut depth_truncated = false;

        loop {
            match state {
                UninhabState::Eval(ty, depth) => {
                    eval_steps += 1;
                    if eval_steps > MAX_UNINHAB_STEPS {
                        // Hard step budget hit: conservatively inhabited without further work.
                        return Ok(false);
                    }
                    if depth >= MAX_UNINHAB_DEPTH {
                        depth_truncated = true;
                        state = UninhabState::Done(false);
                        continue;
                    }
                    let t = self.peel_refs_resolved(ty);
                    if let Some(&(_, cached)) = memo.iter().find(|&&(k, _)| k == t) {
                        state = UninhabState::Done(cached);
                        continue;
                    }
                    if active.contains(&t) {
                        // Recursive type cycle: conservatively treat as inhabited so we never
                        // drop arms or loop indefinitely.
                        state = UninhabState::Done(false);
                        continue;
                    }
                    match self.view(t) {
                        TyView::Never => state = UninhabState::Done(true),
                        TyView::Union(members) => {
                            let n = self.ty.list_len(members);
                            if n == 0 {
                                memo.push((t, true));
                                state = UninhabState::Done(true);
                            } else {
                                let mut variants: Vec<Vec<Ty, Alloc<'a>>, Alloc<'a>> =
                                    Vec::with_capacity_in(usize::try_from(n).unwrap_or(0), self.alloc);
                                for i in (0..n).rev() {
                                    let mut single: Vec<Ty, Alloc<'a>> = Vec::with_capacity_in(1, self.alloc);
                                    single.push(self.ty.list_get(members, i));
                                    variants.push(single);
                                }
                                if let Some(mut first_var) = variants.pop() {
                                    active.push(t);
                                    steps.push(UninhabStep::And { owner: t, rest: variants, depth: depth + 1 });
                                    if let Some(first_f) = first_var.pop() {
                                        steps.push(UninhabStep::Or { owner: None, rest: first_var, depth: depth + 1 });
                                        state = UninhabState::Eval(first_f, depth + 1);
                                    } else {
                                        state = UninhabState::Done(false);
                                    }
                                } else {
                                    memo.push((t, true));
                                    state = UninhabState::Done(true);
                                }
                            }
                        }
                        TyView::Tuple(elems) | TyView::Record(_, elems) => {
                            let n = self.ty.list_len(elems);
                            let mut rest: Vec<Ty, Alloc<'a>> =
                                Vec::with_capacity_in(usize::try_from(n).unwrap_or(0), self.alloc);
                            for i in (0..n).rev() {
                                rest.push(self.ty.list_get(elems, i));
                            }
                            if let Some(first) = rest.pop() {
                                active.push(t);
                                steps.push(UninhabStep::Or { owner: Some(t), rest, depth: depth + 1 });
                                state = UninhabState::Eval(first, depth + 1);
                            } else {
                                memo.push((t, false));
                                state = UninhabState::Done(false);
                            }
                        }
                        TyView::Pat(base, _) => {
                            active.push(t);
                            steps.push(UninhabStep::Or {
                                owner: Some(t),
                                rest: Vec::new_in(self.alloc),
                                depth: depth + 1,
                            });
                            state = UninhabState::Eval(base, depth + 1);
                        }
                        TyView::Array(elem, len) => {
                            if self.len_of(len).is_some_and(|n| n > 0) {
                                active.push(t);
                                steps.push(UninhabStep::Or {
                                    owner: Some(t),
                                    rest: Vec::new_in(self.alloc),
                                    depth: depth + 1,
                                });
                                state = UninhabState::Eval(elem, depth + 1);
                            } else {
                                memo.push((t, false));
                                state = UninhabState::Done(false);
                            }
                        }
                        TyView::Adt(k, args) => {
                            let Some(adt) = self.reads.adt(k)? else {
                                memo.push((t, false));
                                state = UninhabState::Done(false);
                                continue;
                            };
                            let kind = adt.kind;
                            let v_count = adt.variants.len();
                            let mut v_field_ranges: Vec<(usize, usize), Alloc<'a>> =
                                Vec::with_capacity_in(v_count, self.alloc);
                            for v in adt.variants {
                                let r = v.fields.range();
                                v_field_ranges.push((r.start, r.end));
                            }
                            match kind {
                                AdtKind::Enum => {
                                    if v_field_ranges.is_empty() {
                                        memo.push((t, true));
                                        state = UninhabState::Done(true);
                                    } else if v_field_ranges.iter().any(|&(start, end)| start == end) {
                                        // Any 0-field variant is immediately inhabited (e.g. `Option::None`),
                                        // avoiding lowering fields of other variants.
                                        memo.push((t, false));
                                        state = UninhabState::Done(false);
                                    } else {
                                        let mut variants: Vec<Vec<Ty, Alloc<'a>>, Alloc<'a>> =
                                            Vec::with_capacity_in(v_field_ranges.len(), self.alloc);
                                        let mut abort_unknown = false;
                                        for (start, end) in v_field_ranges.into_iter().rev() {
                                            let mut f_tys: Vec<Ty, Alloc<'a>> =
                                                Vec::with_capacity_in(end.saturating_sub(start), self.alloc);
                                            for fi in (start..end).rev() {
                                                let Some(adt2) = self.reads.adt(k)? else {
                                                    abort_unknown = true;
                                                    break;
                                                };
                                                let Some(f) = adt2.fields.get(fi).copied() else { break };
                                                let ptys = adt2.types;
                                                let ft = self.lower(ptys, f.ty, Lower::Args(args), Cause::Body)?;
                                                f_tys.push(ft);
                                            }
                                            if abort_unknown {
                                                break;
                                            }
                                            variants.push(f_tys);
                                        }
                                        if abort_unknown {
                                            memo.push((t, false));
                                            state = UninhabState::Done(false);
                                        } else if let Some(mut first_var) = variants.pop() {
                                            active.push(t);
                                            steps.push(UninhabStep::And { owner: t, rest: variants, depth: depth + 1 });
                                            if let Some(first_f) = first_var.pop() {
                                                steps.push(UninhabStep::Or { owner: None, rest: first_var, depth: depth + 1 });
                                                state = UninhabState::Eval(first_f, depth + 1);
                                            } else {
                                                state = UninhabState::Done(false);
                                            }
                                        } else {
                                            memo.push((t, true));
                                            state = UninhabState::Done(true);
                                        }
                                    }
                                }
                                AdtKind::Struct => {
                                    if let Some(&(start, end)) = v_field_ranges.first() {
                                        let mut rest: Vec<Ty, Alloc<'a>> =
                                            Vec::with_capacity_in(end.saturating_sub(start), self.alloc);
                                        let mut abort_unknown = false;
                                        for fi in (start..end).rev() {
                                            let Some(adt2) = self.reads.adt(k)? else {
                                                abort_unknown = true;
                                                break;
                                            };
                                            let Some(f) = adt2.fields.get(fi).copied() else { break };
                                            let ptys = adt2.types;
                                            let ft = self.lower(ptys, f.ty, Lower::Args(args), Cause::Body)?;
                                            rest.push(ft);
                                        }
                                        if abort_unknown {
                                            memo.push((t, false));
                                            state = UninhabState::Done(false);
                                        } else if let Some(first) = rest.pop() {
                                            active.push(t);
                                            steps.push(UninhabStep::Or { owner: Some(t), rest, depth: depth + 1 });
                                            state = UninhabState::Eval(first, depth + 1);
                                        } else {
                                            memo.push((t, false));
                                            state = UninhabState::Done(false);
                                        }
                                    } else {
                                        memo.push((t, false));
                                        state = UninhabState::Done(false);
                                    }
                                }
                                AdtKind::Union => {
                                    memo.push((t, false));
                                    state = UninhabState::Done(false);
                                }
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
                        | TyView::Foreign(_) => state = UninhabState::Done(false),
                    }
                }
                UninhabState::Done(val) => match steps.pop() {
                    None => return Ok(val),
                    Some(UninhabStep::Or { owner, mut rest, depth }) => {
                        if val {
                            if let Some(o) = owner {
                                if active.last() == Some(&o) {
                                    active.pop();
                                }
                                memo.push((o, true));
                            }
                            state = UninhabState::Done(true);
                        } else if let Some(next_ty) = rest.pop() {
                            steps.push(UninhabStep::Or { owner, rest, depth });
                            state = UninhabState::Eval(next_ty, depth);
                        } else {
                            if let Some(o) = owner {
                                if active.last() == Some(&o) {
                                    active.pop();
                                }
                                if !depth_truncated {
                                    memo.push((o, false));
                                }
                            }
                            state = UninhabState::Done(false);
                        }
                    }
                    Some(UninhabStep::And { owner, mut rest, depth }) => {
                        if !val {
                            if active.last() == Some(&owner) {
                                active.pop();
                            }
                            if !depth_truncated {
                                memo.push((owner, false));
                            }
                            state = UninhabState::Done(false);
                        } else if let Some(mut next_var) = rest.pop() {
                            steps.push(UninhabStep::And { owner, rest, depth });
                            if let Some(first_f) = next_var.pop() {
                                steps.push(UninhabStep::Or { owner: None, rest: next_var, depth });
                                state = UninhabState::Eval(first_f, depth);
                            } else {
                                state = UninhabState::Done(false);
                            }
                        } else {
                            if active.last() == Some(&owner) {
                                active.pop();
                            }
                            memo.push((owner, true));
                            state = UninhabState::Done(true);
                        }
                    }
                },
            }
        }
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
        rows: &[Vec<Cell, Alloc<'a>>],
    ) -> Result<Vec<Vec<Cell, Alloc<'a>>, Alloc<'a>>, Stop> {
        let mut out: Vec<Vec<Cell, Alloc<'a>>, Alloc<'a>> =
            Vec::with_capacity_in(rows.len(), self.alloc);
        let mut work: Vec<Cell, Alloc<'a>> = Vec::with_capacity_in(16, self.alloc);
        for row in rows {
            let Some(&c0) = row.first() else { continue };
            let rest = row.get(1..).unwrap_or(&[]);
            work.clear();
            work.push(c0);
            let mut expand_steps = 0usize;
            while let Some(cell) = work.pop() {
                expand_steps += 1;
                if expand_steps > 256 || out.len() >= MAX_STEPS {
                    break;
                }
                match cell {
                    Cell::Wild => {
                        let mut r: Vec<Cell, Alloc<'a>> =
                            Vec::with_capacity_in(1 + rest.len(), self.alloc);
                        r.push(Cell::Wild);
                        r.extend_from_slice(rest);
                        out.push(r);
                    }
                    Cell::Pat(pid) => match self.body.pat(pid)? {
                        Pat::Wild => {
                            let mut r: Vec<Cell, Alloc<'a>> =
                                Vec::with_capacity_in(1 + rest.len(), self.alloc);
                            r.push(Cell::Wild);
                            r.extend_from_slice(rest);
                            out.push(r);
                        }
                        Pat::Bind { sub: None, ty: None, .. }
                            if !matches!(self.union_pat_of(pid), Some(UnionPat::Variant(_))) =>
                        {
                            let mut r: Vec<Cell, Alloc<'a>> =
                                Vec::with_capacity_in(1 + rest.len(), self.alloc);
                            r.push(Cell::Wild);
                            r.extend_from_slice(rest);
                            out.push(r);
                        }
                        Pat::Bind { sub: Some(inner), ty: None, .. }
                            if self.union_pat_of(pid).is_none() =>
                        {
                            work.push(Cell::Pat(inner));
                        }
                        Pat::Ref { inner, .. } => {
                            work.push(Cell::Pat(inner));
                        }
                        Pat::Or { alts } => {
                            let list = self.body.pat_list(alts)?;
                            for &a in list.iter().rev() {
                                work.push(Cell::Pat(a));
                            }
                        }
                        Pat::Missing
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
                        | Pat::Regex { .. } => {
                            let mut r: Vec<Cell, Alloc<'a>> =
                                Vec::with_capacity_in(1 + rest.len(), self.alloc);
                            r.push(Cell::Pat(pid));
                            r.extend_from_slice(rest);
                            out.push(r);
                        }
                    },
                }
            }
        }
        Ok(out)
    }

    /// Returns `Ok(Some(witness_ty))` iff the pattern matrix `rows` leaves at least one inhabited
    /// value of `col_tys` uncovered (Maranget usefulness of the wildcard vector). For a top-level
    /// structural union scrutinee, `witness_ty` is the exact first missing union member; otherwise
    /// it is the scrutinee type.
    /// Uses an explicit iterative DFS worklist (zero direct recursion per Rule 18).
    fn matrix_has_uncovered(
        &mut self,
        init_rows: &[Vec<Cell, Alloc<'a>>],
        init_col_tys: &[Ty],
        init_depth: usize,
        steps: &mut usize,
    ) -> Result<Option<Ty>, Stop> {
        type MatrixTask<'a> = (Vec<Vec<Cell, Alloc<'a>>, Alloc<'a>>, Vec<Ty, Alloc<'a>>, usize, Option<Ty>);
        let root_ty = init_col_tys.first().copied().unwrap_or(self.common.never);
        let mut work: Vec<MatrixTask<'a>, Alloc<'a>> = Vec::with_capacity_in(16, self.alloc);
        let mut start_rows: Vec<Vec<Cell, Alloc<'a>>, Alloc<'a>> =
            Vec::with_capacity_in(init_rows.len(), self.alloc);
        for r in init_rows {
            let mut copy: Vec<Cell, Alloc<'a>> = Vec::with_capacity_in(r.len(), self.alloc);
            copy.extend_from_slice(r);
            start_rows.push(copy);
        }
        let mut start_tys: Vec<Ty, Alloc<'a>> = Vec::with_capacity_in(init_col_tys.len(), self.alloc);
        start_tys.extend_from_slice(init_col_tys);
        work.push((start_rows, start_tys, init_depth, None));

        while let Some((rows, col_tys, depth, witness)) = work.pop() {
            *steps += 1;
            if depth >= MAX_DEPTH || *steps > MAX_STEPS {
                // Bounded budget hit: conservatively do not emit a false positive.
                continue;
            }
            if col_tys.is_empty() {
                if rows.is_empty() {
                    return Ok(Some(witness.unwrap_or(root_ty)));
                }
                continue;
            }
            if rows.is_empty() {
                let mut any_uninhab = false;
                for &ct in &col_tys {
                    if self.is_uninhabited(ct, 0)? {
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
                                if !self.is_uninhabited(member_ty, 0)? {
                                    return Ok(Some(member_ty));
                                }
                            }
                            continue;
                        }
                    }
                    return Ok(Some(witness.unwrap_or(root_ty)));
                }
                continue;
            }

            let norm = self.normalize_col0(&rows)?;
            let ty0 = self.peel_refs_resolved(col_tys[0]);
            let rest_tys = &col_tys[1..];

            match self.view(ty0) {
                TyView::Error | TyView::Infer(_) | TyView::Never => {}

                TyView::Union(members) => {
                    self.push_union_col0(&norm, members, rest_tys, depth, witness, &mut work)?;
                }

                TyView::Bool => {
                    // If any arm uses a `const` bool path, skip conservatively (const value not in BodyView).
                    let mut has_const_path = false;
                    for r in &norm {
                        if let Some(&Cell::Pat(p)) = r.first()
                            && matches!(self.body.pat(p)?, Pat::Path(_))
                        {
                            has_const_path = true;
                            break;
                        }
                    }
                    if has_const_path {
                        continue;
                    }
                    for want in [true, false] {
                        let mut sub_bool = Vec::with_capacity_in(norm.len(), self.alloc);
                        for r in &norm {
                            let matched = match r.first().copied() {
                                Some(Cell::Wild) => true,
                                Some(Cell::Pat(p)) => {
                                    matches!(self.body.pat(p)?, Pat::Lit(Lit::Bool(b)) if b == want)
                                }
                                None => false,
                            };
                            if matched {
                                let mut nr = Vec::with_capacity_in(rest_tys.len(), self.alloc);
                                nr.extend_from_slice(r.get(1..).unwrap_or(&[]));
                                sub_bool.push(nr);
                            }
                        }
                        let mut next_tys = Vec::with_capacity_in(rest_tys.len(), self.alloc);
                        next_tys.extend_from_slice(rest_tys);
                        work.push((sub_bool, next_tys, depth + 1, witness));
                    }
                }

                TyView::Tuple(elems) => {
                    let arity = usize::try_from(self.ty.list_len(elems)).unwrap_or(0);
                    let mut next_tys_tup = Vec::with_capacity_in(arity + rest_tys.len(), self.alloc);
                    for i in 0..arity {
                        next_tys_tup.push(self.ty.list_get(elems, i as u32));
                    }
                    next_tys_tup.extend_from_slice(rest_tys);

                    let mut sub_tup = Vec::with_capacity_in(norm.len(), self.alloc);
                    for r in &norm {
                        let mut nr_tup = Vec::with_capacity_in(arity + rest_tys.len(), self.alloc);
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
                    work.push((sub_tup, next_tys_tup, depth + 1, witness));
                }

                TyView::Adt(adt_key, adt_args) => {
                    self.push_adt_col0(&norm, adt_key, adt_args, rest_tys, depth, witness, &mut work)?;
                }

                TyView::Record(_, _) => {
                    let mut fields: Vec<(Name, Ty), Alloc<'a>> = Vec::with_capacity_in(8, self.alloc);
                    let Some(flat) = self.flatten_record(ty0, &mut fields) else {
                        self.push_wildcards_only_col0(&norm, rest_tys, depth, witness, &mut work);
                        continue;
                    };
                    if let Some(tail_ty) = flat.tail
                        && self.is_uninhabited(tail_ty, 0)?
                    {
                        continue;
                    }
                    let arity = fields.len();
                    let mut next_tys_rec = Vec::with_capacity_in(arity + rest_tys.len(), self.alloc);
                    for &(_, fty) in &fields {
                        next_tys_rec.push(fty);
                    }
                    next_tys_rec.extend_from_slice(rest_tys);

                    let mut sub_rec = Vec::with_capacity_in(norm.len(), self.alloc);
                    for r in &norm {
                        let mut nr_rec = Vec::with_capacity_in(arity + rest_tys.len(), self.alloc);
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
                                        if let Some(pos) =
                                            fields.iter().position(|&(nm, _)| nm == fp.name)
                                            && let Some(slot) = nr_rec.get_mut(pos)
                                        {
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
                    work.push((sub_rec, next_tys_rec, depth + 1, witness));
                }

                TyView::Int(ity) => {
                    self.push_open_domain_col0(&norm, matches!(ity, IntTy::I8), rest_tys, depth, witness, &mut work)?;
                }
                TyView::Uint(uty) => {
                    self.push_open_domain_col0(&norm, matches!(uty, UintTy::U8), rest_tys, depth, witness, &mut work)?;
                }
                TyView::Char | TyView::Float(_) => {
                    self.push_open_domain_col0(&norm, false, rest_tys, depth, witness, &mut work)?;
                }
                #[cfg(not(feature = "regex"))]
                TyView::Str => {
                    self.push_open_domain_col0(&norm, false, rest_tys, depth, witness, &mut work)?;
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
                    for r in &norm {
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
                            continue;
                        }
                    }
                    if !col0_regex.is_empty() && !rest_tys.is_empty() {
                        let mut sub: Vec<Vec<Cell, Alloc<'a>>, Alloc<'a>> = Vec::with_capacity_in(norm.len(), self.alloc);
                        for r in &norm {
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
                                let mut nr: Vec<Cell, Alloc<'a>> =
                                    Vec::with_capacity_in(rest_tys.len(), self.alloc);
                                nr.extend_from_slice(r.get(1..).unwrap_or(&[]));
                                sub.push(nr);
                            }
                        }
                        let mut next_tys: Vec<Ty, Alloc<'a>> =
                            Vec::with_capacity_in(rest_tys.len(), self.alloc);
                        next_tys.extend_from_slice(rest_tys);
                        work.push((sub, next_tys, depth + 1, witness));
                    } else {
                        self.push_open_domain_col0(&norm, false, rest_tys, depth, witness, &mut work)?;
                    }
                }
                TyView::Slice(elem_ty) => {
                    const MAX_SLICE_LEN_CHECK: usize = 16;
                    let mut has_unbounded = false;
                    let mut max_needed_len = 0usize;
                    for r in &norm {
                        match r.first().copied() {
                            Some(Cell::Wild) => {
                                has_unbounded = true;
                            }
                            Some(Cell::Pat(p)) => match self.body.pat(p)? {
                                Pat::Slice { elems, rest: Some(_) } => {
                                    has_unbounded = true;
                                    let list = self.body.pat_list(elems)?;
                                    let min_len = list.len().saturating_sub(1);
                                    if min_len > max_needed_len {
                                        max_needed_len = min_len;
                                    }
                                }
                                Pat::Slice { elems, rest: None } => {
                                    let list = self.body.pat_list(elems)?;
                                    if list.len() > max_needed_len {
                                        max_needed_len = list.len();
                                    }
                                }
                                _ => {}
                            },
                            None => {}
                        }
                    }
                    if max_needed_len >= MAX_SLICE_LEN_CHECK {
                        continue;
                    }
                    let elem_uninhab = self.is_uninhabited(elem_ty, 0)?;
                    let upper = if elem_uninhab {
                        0
                    } else if has_unbounded {
                        max_needed_len
                    } else {
                        max_needed_len + 1
                    };
                    for len in (0..=upper).rev() {
                        let mut sub_tys: Vec<Ty, Alloc<'a>> =
                            Vec::with_capacity_in(len + rest_tys.len(), self.alloc);
                        for _ in 0..len {
                            sub_tys.push(elem_ty);
                        }
                        sub_tys.extend_from_slice(rest_tys);

                        let mut sub: Vec<Vec<Cell, Alloc<'a>>, Alloc<'a>> = Vec::with_capacity_in(norm.len(), self.alloc);
                        for r in &norm {
                            let tail = r.get(1..).unwrap_or(&[]);
                            match r.first().copied() {
                                Some(Cell::Wild) => {
                                    let mut nr: Vec<Cell, Alloc<'a>> =
                                        Vec::with_capacity_in(len + tail.len(), self.alloc);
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
                                            let mut nr: Vec<Cell, Alloc<'a>> =
                                                Vec::with_capacity_in(len + tail.len(), self.alloc);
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
                                            let mut nr: Vec<Cell, Alloc<'a>> =
                                                Vec::with_capacity_in(len + tail.len(), self.alloc);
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
                        work.push((sub, sub_tys, depth + 1, witness));
                    }
                }
                TyView::Array(_, _) => {
                    let mut has_slice_pat = false;
                    for r in &norm {
                        if let Some(&Cell::Pat(p)) = r.first()
                            && matches!(self.body.pat(p)?, Pat::Slice { .. })
                        {
                            has_slice_pat = true;
                            break;
                        }
                    }
                    if !has_slice_pat {
                        self.push_wildcards_only_col0(&norm, rest_tys, depth, witness, &mut work);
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
                    self.push_wildcards_only_col0(&norm, rest_tys, depth, witness, &mut work);
                }
            }
        }
        Ok(None)
    }

    fn push_union_col0(
        &mut self,
        norm: &[Vec<Cell, Alloc<'a>>],
        members: TyList,
        rest_tys: &[Ty],
        depth: usize,
        witness: Option<Ty>,
        work: &mut Vec<(Vec<Vec<Cell, Alloc<'a>>, Alloc<'a>>, Vec<Ty, Alloc<'a>>, usize, Option<Ty>), Alloc<'a>>,
    ) -> Result<(), Stop> {
        let count = self.ty.list_len(members);
        for vi in (0..count).rev() {
            let member_ty = self.ty.list_get(members, vi);
            if self.is_uninhabited(member_ty, 0)? {
                continue;
            }
            let mut next_tys: Vec<Ty, Alloc<'a>> =
                Vec::with_capacity_in(1 + rest_tys.len(), self.alloc);
            next_tys.push(member_ty);
            next_tys.extend_from_slice(rest_tys);

            let mut sub: Vec<Vec<Cell, Alloc<'a>>, Alloc<'a>> = Vec::with_capacity_in(norm.len(), self.alloc);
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
                let mut nr: Vec<Cell, Alloc<'a>> =
                    Vec::with_capacity_in(1 + rest_tys.len(), self.alloc);
                nr.push(payload_cell);
                nr.extend_from_slice(r.get(1..).unwrap_or(&[]));
                sub.push(nr);
            }
            let branch_witness = witness.or_else(|| (depth == 0).then_some(member_ty));
            work.push((sub, next_tys, depth + 1, branch_witness));
        }
        Ok(())
    }

    fn push_open_domain_col0(
        &mut self,
        norm: &[Vec<Cell, Alloc<'a>>],
        is_8bit: bool,
        rest_tys: &[Ty],
        depth: usize,
        witness: Option<Ty>,
        work: &mut Vec<(Vec<Vec<Cell, Alloc<'a>>, Alloc<'a>>, Vec<Ty, Alloc<'a>>, usize, Option<Ty>), Alloc<'a>>,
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
        self.push_wildcards_only_col0(norm, rest_tys, depth, witness, work);
        Ok(())
    }

    fn push_wildcards_only_col0(
        &self,
        norm: &[Vec<Cell, Alloc<'a>>],
        rest_tys: &[Ty],
        depth: usize,
        witness: Option<Ty>,
        work: &mut Vec<(Vec<Vec<Cell, Alloc<'a>>, Alloc<'a>>, Vec<Ty, Alloc<'a>>, usize, Option<Ty>), Alloc<'a>>,
    ) {
        let mut sub: Vec<Vec<Cell, Alloc<'a>>, Alloc<'a>> = Vec::with_capacity_in(norm.len(), self.alloc);
        for r in norm {
            if matches!(r.first(), Some(Cell::Wild)) {
                let mut nr: Vec<Cell, Alloc<'a>> = Vec::with_capacity_in(rest_tys.len(), self.alloc);
                nr.extend_from_slice(r.get(1..).unwrap_or(&[]));
                sub.push(nr);
            }
        }
        let mut next_tys: Vec<Ty, Alloc<'a>> = Vec::with_capacity_in(rest_tys.len(), self.alloc);
        next_tys.extend_from_slice(rest_tys);
        work.push((sub, next_tys, depth + 1, witness));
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
        norm: &[Vec<Cell, Alloc<'a>>],
        adt_key: ItemKey,
        adt_args: TyList,
        rest_tys: &[Ty],
        depth: usize,
        witness: Option<Ty>,
        work: &mut Vec<(Vec<Vec<Cell, Alloc<'a>>, Alloc<'a>>, Vec<Ty, Alloc<'a>>, usize, Option<Ty>), Alloc<'a>>,
    ) -> Result<(), Stop> {
        let Some(adt) = self.reads.adt(adt_key)? else { return Ok(()) };
        let kind = adt.kind;
        let v_count = adt.variants.len();
        let mut v_ranges: Vec<(usize, usize), Alloc<'a>> = Vec::with_capacity_in(v_count, self.alloc);
        for v in adt.variants {
            let r = v.fields.range();
            v_ranges.push((r.start, r.end));
        }

        match kind {
            AdtKind::Union => {
                // Rust `union` types have no discriminant; wildcard or any struct-field pattern matches.
                let mut sub: Vec<Vec<Cell, Alloc<'a>>, Alloc<'a>> = Vec::with_capacity_in(norm.len(), self.alloc);
                for r in norm {
                    let ok = match r.first().copied() {
                        Some(Cell::Wild) => true,
                        Some(Cell::Pat(p)) => matches!(self.body.pat(p)?, Pat::Struct { .. }),
                        None => false,
                    };
                    if ok {
                        let mut nr: Vec<Cell, Alloc<'a>> =
                            Vec::with_capacity_in(rest_tys.len(), self.alloc);
                        nr.extend_from_slice(r.get(1..).unwrap_or(&[]));
                        sub.push(nr);
                    }
                }
                let mut next_tys: Vec<Ty, Alloc<'a>> =
                    Vec::with_capacity_in(rest_tys.len(), self.alloc);
                next_tys.extend_from_slice(rest_tys);
                work.push((sub, next_tys, depth + 1, witness));
                Ok(())
            }
            AdtKind::Struct => {
                let (f_start, f_end) = v_ranges.first().copied().unwrap_or((0, 0));
                let arity = f_end.saturating_sub(f_start);
                // Fast check: if struct has an uninhabited field, no value exists!
                let mut field_tys: Vec<Ty, Alloc<'a>> = Vec::with_capacity_in(arity, self.alloc);
                for fi in f_start..f_end {
                    let Some(adt2) = self.reads.adt(adt_key)? else { return Ok(()) };
                    let Some(f) = adt2.fields.get(fi).copied() else { break };
                    let ptys = adt2.types;
                    let ft = self.lower(ptys, f.ty, Lower::Args(adt_args), Cause::Body)?;
                    if self.is_uninhabited(ft, 0)? {
                        return Ok(());
                    }
                    field_tys.push(ft);
                }
                // If any row uses a `Def::Const` path of struct type, conservatively accept.
                for r in norm {
                    if let Some(&Cell::Pat(p)) = r.first()
                        && matches!(self.body.pat(p)?, Pat::Path(_))
                        && self.pat_ctor_def(p).is_none()
                    {
                        return Ok(());
                    }
                }
                let mut next_tys: Vec<Ty, Alloc<'a>> =
                    Vec::with_capacity_in(field_tys.len() + rest_tys.len(), self.alloc);
                next_tys.extend_from_slice(&field_tys);
                next_tys.extend_from_slice(rest_tys);

                let mut sub: Vec<Vec<Cell, Alloc<'a>>, Alloc<'a>> =
                    Vec::with_capacity_in(norm.len(), self.alloc);
                for r in norm {
                    let mut nr: Vec<Cell, Alloc<'a>> =
                        Vec::with_capacity_in(next_tys.len(), self.alloc);
                    match r.first().copied() {
                        Some(Cell::Wild) => {
                            for _ in 0..field_tys.len() {
                                nr.push(Cell::Wild);
                            }
                        }
                        Some(Cell::Pat(p)) => {
                            if !self.push_ctor_subpats(p, adt_key, 0, f_start, field_tys.len(), &mut nr)? {
                                continue;
                            }
                        }
                        None => continue,
                    }
                    nr.extend_from_slice(r.get(1..).unwrap_or(&[]));
                    sub.push(nr);
                }
                work.push((sub, next_tys, depth + 1, witness));
                Ok(())
            }
            AdtKind::Enum => {
                if v_count == 0 {
                    return Ok(());
                }
                // If any arm uses a `Def::Const` path of enum type, skip conservatively.
                for r in norm {
                    if let Some(&Cell::Pat(p)) = r.first()
                        && matches!(self.body.pat(p)?, Pat::Path(_))
                        && self.pat_ctor_def(p).is_none()
                    {
                        return Ok(());
                    }
                }
                for (vi, &(f_start, f_end)) in v_ranges.iter().enumerate().rev() {
                    let v_u32 = u32::try_from(vi).unwrap_or(u32::MAX);
                    let arity = f_end.saturating_sub(f_start);

                    // Instantiate variant's field types and skip uninhabited variants (e.g. `Err(!)`).
                    let mut field_tys: Vec<Ty, Alloc<'a>> = Vec::with_capacity_in(arity, self.alloc);
                    let mut variant_uninhab = false;
                    for fi in f_start..f_end {
                        let Some(adt2) = self.reads.adt(adt_key)? else { return Ok(()) };
                        let Some(f) = adt2.fields.get(fi).copied() else { break };
                        let ptys = adt2.types;
                        let ft = self.lower(ptys, f.ty, Lower::Args(adt_args), Cause::Body)?;
                        if self.is_uninhabited(ft, 0)? {
                            variant_uninhab = true;
                            break;
                        }
                        field_tys.push(ft);
                    }
                    if variant_uninhab {
                        continue;
                    }

                    let mut next_tys: Vec<Ty, Alloc<'a>> =
                        Vec::with_capacity_in(field_tys.len() + rest_tys.len(), self.alloc);
                    next_tys.extend_from_slice(&field_tys);
                    next_tys.extend_from_slice(rest_tys);

                    let mut sub: Vec<Vec<Cell, Alloc<'a>>, Alloc<'a>> = Vec::with_capacity_in(norm.len(), self.alloc);
                    for r in norm {
                        let Some(cell) = r.first().copied() else { continue };
                        if let Cell::Pat(p) = cell
                            && self.pat_ctor_def(p) != Some((adt_key, v_u32))
                        {
                            continue;
                        }
                        let mut nr: Vec<Cell, Alloc<'a>> =
                            Vec::with_capacity_in(next_tys.len(), self.alloc);
                        match cell {
                            Cell::Wild => {
                                for _ in 0..field_tys.len() {
                                    nr.push(Cell::Wild);
                                }
                            }
                            Cell::Pat(p) => {
                                if !self.push_ctor_subpats(
                                    p,
                                    adt_key,
                                    v_u32,
                                    f_start,
                                    field_tys.len(),
                                    &mut nr,
                                )? {
                                    continue;
                                }
                            }
                        }
                        nr.extend_from_slice(r.get(1..).unwrap_or(&[]));
                        sub.push(nr);
                    }
                    work.push((sub, next_tys, depth + 1, witness));
                }
                Ok(())
            }
        }
    }

    fn push_ctor_subpats(
        &mut self,
        p: PatId,
        adt_key: ItemKey,
        variant: u32,
        f_start: usize,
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
                let Some(adt) = self.reads.adt(adt_key)? else { return Ok(false) };
                let declared = adt.fields.get(f_start..f_start + arity).unwrap_or(&[]);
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
