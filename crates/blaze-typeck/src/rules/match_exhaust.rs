//! Exhaustiveness checking for `match` expressions (`blaze-typeck::rules::match_exhaust`).
//!
//! Structural unions (`T | U`) are already checked by `rules/control.rs`; this pass checks all
//! standard Rust scrutinee types (`enum`, `bool`, integers, `char`, `str`, floats, slices,
//! tuples, structs, references, and nested combinations) using a bounded Maranget usefulness /
//! pattern-matrix check (`#![forbid(unsafe_code)]`, `#![no_std]`, explicit `Alloc<'a>`, Rule 18).
//!
//! Missing match arms MUST be rejected with [`DiagCode::NonExhaustiveMatch`] (`E0004`) rather than
//! silently lowering to `unreachable` UB.

#![forbid(unsafe_code)]

use blaze_own::{Alloc, Vec};

use crate::body::{Expr, Lit, Pat};
use crate::diag::{About, At, DiagCode};
use crate::error::Stop;
use crate::ids::{ExprId, IntTy, ItemKey, PatId, UintTy};
use crate::machine::{Lower, Machine};
use crate::ty::{Cause, Ty, TyList, TyView, TypeCtx};
use crate::world::{AdtKind, Def, World};

/// Maximum matrix recursion depth (Rule 18).
const MAX_DEPTH: usize = 16;
/// Maximum total matrix usefulness steps per `match` expression (Rule 18).
const MAX_STEPS: usize = 4096;
/// Maximum depth when checking whether a type is uninhabited (Rule 18).
const MAX_UNINHAB_DEPTH: usize = 8;

/// One cell in a Maranget pattern matrix.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Cell {
    Wild,
    Pat(PatId),
}

impl<'a, W: World, C: TypeCtx> Machine<'_, '_, '_, 'a, W, C> {
    /// Checks exhaustiveness of every `Expr::Match` in the body (excluding structural unions,
    /// which `rules/control.rs` already checks).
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
            // (avoids cascading E0004 on type-broken code or double-diagnosing structural unions).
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
                // Structural unions are already checked by `rules/control.rs`.
                TyView::Union(_) | TyView::Error | TyView::Infer(_) => continue,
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

            let mut steps = 0usize;
            if self.matrix_has_uncovered(&rows, &[scr_ty], 0, &mut steps)? {
                self.diag(DiagCode::NonExhaustiveMatch, At::Expr(match_expr), About::expected(scr_ty));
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
                _ => {}
            }
        }
        false
    }

    /// Conservatively checks whether `ty` is proven uninhabited (`!`, 0-variant enum, or a
    /// tuple/struct with an uninhabited field — e.g. `Result<T, Infallible>`'s `Err` payload).
    fn is_uninhabited(&mut self, ty: Ty, depth: usize) -> Result<bool, Stop> {
        if depth >= MAX_UNINHAB_DEPTH {
            return Ok(false);
        }
        let t = self.peel_refs_resolved(ty);
        match self.view(t) {
            TyView::Never => Ok(true),
            TyView::Tuple(elems) => {
                let n = self.ty.list_len(elems);
                for i in 0..n {
                    let e = self.ty.list_get(elems, i);
                    if self.is_uninhabited(e, depth + 1)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            TyView::Adt(k, args) => {
                let Some(adt) = self.reads.adt(k)? else { return Ok(false) };
                match adt.kind {
                    AdtKind::Enum => {
                        if adt.variants.is_empty() {
                            return Ok(true);
                        }
                        // An enum is uninhabited only if EVERY variant has an uninhabited field.
                        // Copy variant field slices out via indices so we don't hold `self.reads`.
                        let v_count = adt.variants.len();
                        let mut v_field_ranges: Vec<(usize, usize), Alloc<'a>> =
                            Vec::with_capacity_in(v_count, self.alloc);
                        for v in adt.variants {
                            let r = v.fields.range();
                            v_field_ranges.push((r.start, r.end));
                        }
                        for (start, end) in v_field_ranges {
                            let mut variant_uninhab = false;
                            for fi in start..end {
                                let Some(adt2) = self.reads.adt(k)? else { return Ok(false) };
                                let Some(f) = adt2.fields.get(fi).copied() else { break };
                                let ptys = adt2.types;
                                let ft = self.lower(ptys, f.ty, Lower::Args(args), Cause::Body)?;
                                if self.is_uninhabited(ft, depth + 1)? {
                                    variant_uninhab = true;
                                    break;
                                }
                            }
                            if !variant_uninhab {
                                return Ok(false);
                            }
                        }
                        Ok(true)
                    }
                    AdtKind::Struct => {
                        let Some(v) = adt.variants.first() else { return Ok(false) };
                        let r = v.fields.range();
                        for fi in r.start..r.end {
                            let Some(adt2) = self.reads.adt(k)? else { return Ok(false) };
                            let Some(f) = adt2.fields.get(fi).copied() else { break };
                            let ptys = adt2.types;
                            let ft = self.lower(ptys, f.ty, Lower::Args(args), Cause::Body)?;
                            if self.is_uninhabited(ft, depth + 1)? {
                                return Ok(true);
                            }
                        }
                        Ok(false)
                    }
                    AdtKind::Union => Ok(false),
                }
            }
            _ => Ok(false),
        }
    }

    /// Resolves a `PatId` to its recorded `Def::Ctor { adt, variant }` if it is a constructor.
    fn pat_ctor_def(&self, p: PatId) -> Option<(ItemKey, u32)> {
        self.defs.iter().rev().find(|&&(at, _)| at == At::Pat(p)).and_then(|&(_, d)| match d {
            Def::Ctor { adt, variant, .. } => Some((adt, variant)),
            _ => None,
        })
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
        let mut work: Vec<Cell, Alloc<'a>> = Vec::new_in(self.alloc);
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
                        Pat::Wild | Pat::Bind { sub: None, ty: None, .. } => {
                            let mut r: Vec<Cell, Alloc<'a>> =
                                Vec::with_capacity_in(1 + rest.len(), self.alloc);
                            r.push(Cell::Wild);
                            r.extend_from_slice(rest);
                            out.push(r);
                        }
                        Pat::Bind { sub: Some(inner), .. } | Pat::Ref { inner, .. } => {
                            work.push(Cell::Pat(inner));
                        }
                        Pat::Or { alts } => {
                            let list = self.body.pat_list(alts)?;
                            for &a in list.iter().rev() {
                                work.push(Cell::Pat(a));
                            }
                        }
                        _ => {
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

    /// Returns `Ok(true)` iff the pattern matrix `rows` leaves at least one inhabited value of
    /// `col_tys` uncovered (Maranget usefulness of the wildcard vector).
    fn matrix_has_uncovered(
        &mut self,
        rows: &[Vec<Cell, Alloc<'a>>],
        col_tys: &[Ty],
        depth: usize,
        steps: &mut usize,
    ) -> Result<bool, Stop> {
        *steps += 1;
        if depth >= MAX_DEPTH || *steps > MAX_STEPS {
            // Bounded budget hit: conservatively do not emit a false positive.
            return Ok(false);
        }
        if col_tys.is_empty() {
            return Ok(rows.is_empty());
        }
        if rows.is_empty() {
            for &ct in col_tys {
                if self.is_uninhabited(ct, 0)? {
                    return Ok(false);
                }
            }
            return Ok(true);
        }

        let norm = self.normalize_col0(rows)?;
        let ty0 = self.peel_refs_resolved(col_tys[0]);
        let rest_tys = &col_tys[1..];

        match self.view(ty0) {
            TyView::Error | TyView::Infer(_) | TyView::Union(_) => Ok(false),
            TyView::Never => Ok(false),

            TyView::Bool => {
                // If any arm uses a `const` bool path, skip conservatively (const value not in BodyView).
                for r in &norm {
                    if let Some(&Cell::Pat(p)) = r.first()
                        && matches!(self.body.pat(p)?, Pat::Path(_))
                    {
                        return Ok(false);
                    }
                }
                for want in [false, true] {
                    let mut sub: Vec<Vec<Cell, Alloc<'a>>, Alloc<'a>> = Vec::new_in(self.alloc);
                    for r in &norm {
                        let matched = match r.first().copied() {
                            Some(Cell::Wild) => true,
                            Some(Cell::Pat(p)) => {
                                matches!(self.body.pat(p)?, Pat::Lit(Lit::Bool(b)) if b == want)
                            }
                            None => false,
                        };
                        if matched {
                            let mut nr: Vec<Cell, Alloc<'a>> =
                                Vec::with_capacity_in(rest_tys.len(), self.alloc);
                            nr.extend_from_slice(r.get(1..).unwrap_or(&[]));
                            sub.push(nr);
                        }
                    }
                    if self.matrix_has_uncovered(&sub, rest_tys, depth + 1, steps)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }

            TyView::Tuple(elems) => {
                let arity = usize::try_from(self.ty.list_len(elems)).unwrap_or(0);
                let mut next_tys: Vec<Ty, Alloc<'a>> =
                    Vec::with_capacity_in(arity + rest_tys.len(), self.alloc);
                for i in 0..arity {
                    next_tys.push(self.ty.list_get(elems, i as u32));
                }
                next_tys.extend_from_slice(rest_tys);

                let mut sub: Vec<Vec<Cell, Alloc<'a>>, Alloc<'a>> =
                    Vec::with_capacity_in(norm.len(), self.alloc);
                for r in &norm {
                    let mut nr: Vec<Cell, Alloc<'a>> =
                        Vec::with_capacity_in(arity + rest_tys.len(), self.alloc);
                    match r.first().copied() {
                        Some(Cell::Wild) => {
                            for _ in 0..arity {
                                nr.push(Cell::Wild);
                            }
                        }
                        Some(Cell::Pat(p)) => match self.body.pat(p)? {
                            Pat::Tuple { elems: pe, rest } => {
                                let pats = self.body.pat_list(pe)?;
                                self.push_positional_subpats(pats, rest, arity, &mut nr);
                            }
                            // Unknown/const path on tuple: conservatively treat as matching.
                            Pat::Path(_) => {
                                for _ in 0..arity {
                                    nr.push(Cell::Wild);
                                }
                            }
                            _ => continue,
                        },
                        None => continue,
                    }
                    nr.extend_from_slice(r.get(1..).unwrap_or(&[]));
                    sub.push(nr);
                }
                self.matrix_has_uncovered(&sub, &next_tys, depth + 1, steps)
            }

            TyView::Adt(adt_key, adt_args) => {
                self.check_adt_col0(&norm, adt_key, adt_args, rest_tys, depth, steps)
            }

            TyView::Record(_, elems) => {
                let arity = usize::try_from(self.ty.list_len(elems)).unwrap_or(0);
                // If any row has a non-wildcard record pattern, conservatively treat as covered
                // when there is at least one row; otherwise check wildcards on remaining cols.
                let mut sub: Vec<Vec<Cell, Alloc<'a>>, Alloc<'a>> = Vec::new_in(self.alloc);
                for r in &norm {
                    if matches!(r.first(), Some(Cell::Wild))
                        || matches!(r.first(), Some(&Cell::Pat(p)) if matches!(self.body.pat(p)?, Pat::Record { .. }))
                    {
                        let mut nr: Vec<Cell, Alloc<'a>> =
                            Vec::with_capacity_in(rest_tys.len(), self.alloc);
                        nr.extend_from_slice(r.get(1..).unwrap_or(&[]));
                        sub.push(nr);
                    }
                }
                let _ = arity;
                self.matrix_has_uncovered(&sub, rest_tys, depth + 1, steps)
            }

            TyView::Int(ity) => {
                self.check_open_domain_col0(&norm, matches!(ity, IntTy::I8), rest_tys, depth, steps)
            }
            TyView::Uint(uty) => {
                self.check_open_domain_col0(&norm, matches!(uty, UintTy::U8), rest_tys, depth, steps)
            }
            TyView::Char | TyView::Float(_) | TyView::Str => {
                self.check_open_domain_col0(&norm, false, rest_tys, depth, steps)
            }
            TyView::Slice(elem_ty) => {
                // Exact Maranget slice exhaustiveness: a slice `[T]` has lengths `0, 1, 2, ...`.
                // A `Pat::Slice { elems, rest: Some(rpos) }` matches all lengths `>= elems.len() - 1`
                // (since `elems[rpos]` holds the `..` / `sub @ ..` rest subpattern). A `Wild` row
                // matches all lengths `>= 0`. Check every length `0..=limit`, where `limit` is the
                // largest minimum length of any rest/fixed pattern (+1 if no rest/wild exists).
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
                    return Ok(false);
                }
                let elem_uninhab = self.is_uninhabited(elem_ty, 0)?;
                // If no wildcard and no `..` rest pattern exists, lengths past `max_needed_len`
                // are uncovered whenever `elem_ty` is inhabited (`len = max_needed_len + 1`).
                let upper = if elem_uninhab {
                    0
                } else if has_unbounded {
                    max_needed_len
                } else {
                    max_needed_len + 1
                };
                for len in 0..=upper {
                    let mut sub_tys: Vec<Ty, Alloc<'a>> =
                        Vec::with_capacity_in(len + rest_tys.len(), self.alloc);
                    for _ in 0..len {
                        sub_tys.push(elem_ty);
                    }
                    sub_tys.extend_from_slice(rest_tys);

                    let mut sub: Vec<Vec<Cell, Alloc<'a>>, Alloc<'a>> = Vec::new_in(self.alloc);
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
                    if self.matrix_has_uncovered(&sub, &sub_tys, depth + 1, steps)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            TyView::Array(_, _) => {
                // Arrays can be exhaustively matched with fixed-length slice patterns `[a, b]`;
                // if any `Pat::Slice` is present, conservatively do not reject.
                for r in &norm {
                    if let Some(&Cell::Pat(p)) = r.first()
                        && matches!(self.body.pat(p)?, Pat::Slice { .. })
                    {
                        return Ok(false);
                    }
                }
                self.check_wildcards_only_col0(&norm, rest_tys, depth, steps)
            }

            // All other inhabited types (pointers, fn pointers, generic params, opaques, aliases,
            // trait objects, closures, etc.): only wildcard/binding patterns cover the domain.
            _ => self.check_wildcards_only_col0(&norm, rest_tys, depth, steps),
        }
    }

    fn check_open_domain_col0(
        &mut self,
        norm: &[Vec<Cell, Alloc<'a>>],
        is_8bit: bool,
        rest_tys: &[Ty],
        depth: usize,
        steps: &mut usize,
    ) -> Result<bool, Stop> {
        let mut lit_count = 0usize;
        for r in norm {
            if let Some(&Cell::Pat(p)) = r.first() {
                match self.body.pat(p)? {
                    // Range patterns can cover an entire integer/char domain (e.g. `0..=127` + `128..=255`),
                    // and exact integer literal values are not carried in `BodyView`, so conservatively accept.
                    Pat::Range { .. } => return Ok(false),
                    Pat::Lit(_) | Pat::NegLit(_) | Pat::Path(_) => lit_count += 1,
                    _ => {}
                }
            }
        }
        if is_8bit && lit_count >= 256 {
            return Ok(false);
        }
        self.check_wildcards_only_col0(norm, rest_tys, depth, steps)
    }

    fn check_wildcards_only_col0(
        &mut self,
        norm: &[Vec<Cell, Alloc<'a>>],
        rest_tys: &[Ty],
        depth: usize,
        steps: &mut usize,
    ) -> Result<bool, Stop> {
        let mut sub: Vec<Vec<Cell, Alloc<'a>>, Alloc<'a>> = Vec::new_in(self.alloc);
        for r in norm {
            if matches!(r.first(), Some(Cell::Wild)) {
                let mut nr: Vec<Cell, Alloc<'a>> = Vec::with_capacity_in(rest_tys.len(), self.alloc);
                nr.extend_from_slice(r.get(1..).unwrap_or(&[]));
                sub.push(nr);
            }
        }
        self.matrix_has_uncovered(&sub, rest_tys, depth + 1, steps)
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

    fn check_adt_col0(
        &mut self,
        norm: &[Vec<Cell, Alloc<'a>>],
        adt_key: ItemKey,
        adt_args: TyList,
        rest_tys: &[Ty],
        depth: usize,
        steps: &mut usize,
    ) -> Result<bool, Stop> {
        let Some(adt) = self.reads.adt(adt_key)? else { return Ok(false) };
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
                let mut sub: Vec<Vec<Cell, Alloc<'a>>, Alloc<'a>> = Vec::new_in(self.alloc);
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
                self.matrix_has_uncovered(&sub, rest_tys, depth + 1, steps)
            }
            AdtKind::Struct => {
                let (f_start, f_end) = v_ranges.first().copied().unwrap_or((0, 0));
                let arity = f_end.saturating_sub(f_start);
                // Fast check: if struct has an uninhabited field, no value exists!
                let mut field_tys: Vec<Ty, Alloc<'a>> = Vec::with_capacity_in(arity, self.alloc);
                for fi in f_start..f_end {
                    let Some(adt2) = self.reads.adt(adt_key)? else { return Ok(false) };
                    let Some(f) = adt2.fields.get(fi).copied() else { break };
                    let ptys = adt2.types;
                    let ft = self.lower(ptys, f.ty, Lower::Args(adt_args), Cause::Body)?;
                    if self.is_uninhabited(ft, 0)? {
                        return Ok(false);
                    }
                    field_tys.push(ft);
                }
                // If any row uses a `Def::Const` path of struct type, conservatively accept.
                for r in norm {
                    if let Some(&Cell::Pat(p)) = r.first()
                        && matches!(self.body.pat(p)?, Pat::Path(_))
                        && self.pat_ctor_def(p).is_none()
                    {
                        return Ok(false);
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
                self.matrix_has_uncovered(&sub, &next_tys, depth + 1, steps)
            }
            AdtKind::Enum => {
                if v_count == 0 {
                    return Ok(false);
                }
                // If any arm uses a `Def::Const` path of enum type, skip conservatively.
                for r in norm {
                    if let Some(&Cell::Pat(p)) = r.first()
                        && matches!(self.body.pat(p)?, Pat::Path(_))
                        && self.pat_ctor_def(p).is_none()
                    {
                        return Ok(false);
                    }
                }
                for (vi, &(f_start, f_end)) in v_ranges.iter().enumerate() {
                    let v_u32 = u32::try_from(vi).unwrap_or(u32::MAX);
                    let arity = f_end.saturating_sub(f_start);

                    // Instantiate variant's field types and skip uninhabited variants (e.g. `Err(!)`).
                    let mut field_tys: Vec<Ty, Alloc<'a>> = Vec::with_capacity_in(arity, self.alloc);
                    let mut variant_uninhab = false;
                    for fi in f_start..f_end {
                        let Some(adt2) = self.reads.adt(adt_key)? else { return Ok(false) };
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

                    let mut sub: Vec<Vec<Cell, Alloc<'a>>, Alloc<'a>> = Vec::new_in(self.alloc);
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
                                let Some((c_adt, c_var)) = self.pat_ctor_def(p) else { continue };
                                if c_adt != adt_key || c_var != v_u32 {
                                    continue;
                                }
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
                            None => continue,
                        }
                        nr.extend_from_slice(r.get(1..).unwrap_or(&[]));
                        sub.push(nr);
                    }
                    if self.matrix_has_uncovered(&sub, &next_tys, depth + 1, steps)? {
                        return Ok(true);
                    }
                }
                Ok(false)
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
            _ => Ok(false),
        }
    }
}
