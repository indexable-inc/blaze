//! Row-polymorphic structural records (`{ pos: Pos, vel: Vel, ..R }`) and `Lacks` disjointness
//! verification (`rules/row_poly.rs`).
//!
//! Representation (Rule 30 — one concept, one home):
//! - A closed record `{ a: A, b: B }` is `TyView::Record(closed_schema, [A, B])` with
//!   `list.len == record_names(closed_schema).len()`.
//! - An open record `{ a: A, b: B, ..R }` is `TyView::Record(open_schema, [A, B, R])` with
//!   `open_schema = RecordSchema::of_open_sorted_names(&[a, b])` and
//!   `list.len == record_names(open_schema).len() + 1`, where the final slot `list[n]` is the
//!   row tail type `R` (`Param`, `Infer`, or a substituted closed/open `Record`).
//!
//! Row unification delegates the O(N + M) sorted-merge + `Lacks` algebra directly to
//! [`blaze_ty::product_row::plan_row_unify`].

#![blaze::sans_io]

use blaze_own::{Alloc, Vec};
use blaze_ty::product_row::{RowPlanError, RowSide, plan_row_unify};

use crate::diag::{About, At, DiagCode};
use crate::error::Stop;
use crate::ids::{Name, RecordSchema};
use crate::machine::Machine;
use crate::ty::{Cause, Ty, TyList, TyView, TypeCtx};
use crate::world::World;

/// Maximum nested row-tail / structural-recursion depth (Rule 18).
const MAX_ROW_DEPTH: u32 = 64;

/// A flattened structural record after chasing any resolved row tail chain (`..{ hp: i32, ..R2 }`).
pub(crate) struct FlattenedRow<'a> {
    /// Explicit `(Name, Ty)` fields collected across the chain (no duplicates).
    pub fields: Vec<(Name, Ty), Alloc<'a>>,
    /// Unresolved open tail (`Param`, `Infer`, `Alias`, ...), or `None` if fully closed.
    pub tail: Option<Ty>,
    /// First duplicate field name discovered while flattening nested rows, if any.
    pub duplicate: Option<Name>,
    /// Whether the outermost record node originally carried an open tail slot.
    pub was_open: bool,
    /// Number of hops chased through resolved record tails (`0` = single-level record).
    pub hops: u32,
}

impl<'a, W: World, C: TypeCtx> Machine<'_, '_, '_, 'a, W, C> {
    /// Returns `true` iff `t` resolves shallowly to an open structural record (`list.len == names.len + 1`).
    pub(crate) fn is_open_record(&mut self, t: Ty) -> bool {
        let r = self.ty.shallow_resolve(t);
        let TyView::Record(schema, list) = self.view(r) else { return false };
        let Some(names) = self.record_names(schema) else { return false };
        RecordSchema::is_open_arity(names.len(), self.ty.list_len(list))
    }

    /// Returns the explicit field count and optional open tail type of `Record(schema, list)`.
    pub(crate) fn record_arity_and_tail(&self, schema: RecordSchema, list: TyList) -> Option<(usize, Option<Ty>)> {
        let names = self.record_names(schema)?;
        let n = names.len();
        let list_len = self.ty.list_len(list);
        if list_len as usize == n {
            Some((n, None))
        } else if RecordSchema::is_open_arity(n, list_len) {
            Some((n, Some(self.ty.list_get(list, list_len - 1))))
        } else {
            None
        }
    }

    /// Quick bounded check for whether `t` is or directly wraps a `TyView::Record` (used so
    /// [`Machine::diag`] only upgrades `DiagCode::Mismatch` with [`Machine::last_row_error`]
    /// when a record type is actually involved).
    pub(crate) fn ty_involves_record(&mut self, root: Ty) -> bool {
        let mut stack: Vec<Ty, Alloc<'a>> = Vec::new_in(self.alloc);
        stack.push(root);
        let mut steps = 0u32;
        while let Some(t) = stack.pop() {
            steps += 1;
            if steps > MAX_ROW_DEPTH {
                break;
            }
            let r = self.ty.shallow_resolve(t);
            match self.view(r) {
                TyView::Record(..) => return true,
                TyView::Ref(_, inner)
                | TyView::Ptr(_, inner)
                | TyView::OutRef(inner)
                | TyView::Slice(inner)
                | TyView::Array(inner, _) => stack.push(inner),
                TyView::Tuple(l) | TyView::Adt(_, l) | TyView::FnPtr(l, _) => {
                    for i in 0..self.ty.list_len(l) {
                        stack.push(self.ty.list_get(l, i));
                    }
                }
                _ => {}
            }
        }
        false
    }

    /// Flattens a `TyView::Record`, chasing any open row tail that has already resolved to
    /// another `TyView::Record` (closed or open).
    pub(crate) fn flatten_record(&mut self, root: Ty) -> Option<FlattenedRow<'a>> {
        let mut cur = self.ty.shallow_resolve(root);
        let TyView::Record(first_schema, first_list) = self.view(cur) else { return None };
        let (_, first_tail) = self.record_arity_and_tail(first_schema, first_list)?;
        let was_open = first_tail.is_some();

        let mut fields: Vec<(Name, Ty), Alloc<'a>> = Vec::new_in(self.alloc);
        let mut duplicate: Option<Name> = None;
        let mut tail: Option<Ty> = None;
        let mut hops = 0u32;

        loop {
            let TyView::Record(schema, list) = self.view(cur) else {
                tail = Some(cur);
                break;
            };
            let Some(names) = self.record_names(schema) else { break };
            let n = names.len();
            let list_len = self.ty.list_len(list);
            let next_tail = if list_len as usize == n {
                None
            } else if RecordSchema::is_open_arity(n, list_len) {
                Some(self.ty.list_get(list, list_len - 1))
            } else {
                break;
            };

            // Copy names out before mutating/borrowing `self`.
            let mut local_names: Vec<Name, Alloc<'a>> = Vec::with_capacity_in(n, self.alloc);
            local_names.extend_from_slice(names);
            for (i, &nm) in local_names.iter().enumerate() {
                let Ok(idx) = u32::try_from(i) else { break };
                let fty = self.ty.list_get(list, idx);
                if fields.iter().any(|&(existing, _)| existing == nm) {
                    if duplicate.is_none() {
                        duplicate = Some(nm);
                    }
                } else {
                    fields.push((nm, fty));
                }
            }

            match next_tail {
                None => {
                    tail = None;
                    break;
                }
                Some(raw_tail) => {
                    let resolved_tail = self.ty.shallow_resolve(raw_tail);
                    if hops < MAX_ROW_DEPTH && matches!(self.view(resolved_tail), TyView::Record(..)) {
                        cur = resolved_tail;
                        hops += 1;
                    } else {
                        tail = Some(resolved_tail);
                        break;
                    }
                }
            }
        }

        Some(FlattenedRow { fields, tail, duplicate, was_open, hops })
    }

    /// Looks up an existing registered `RecordSchema` whose field name set matches `fields`
    /// identically (open or closed according to `open`), returning `(schema, canonical_names)`.
    fn find_matching_registered_schema(&self, fields: &[(Name, Ty)], open: bool) -> Option<(RecordSchema, Vec<Name, Alloc<'a>>)> {
        let want_len = fields.len();
        for &(schema, list) in self.record_schemas.iter() {
            if list.len as usize != want_len {
                continue;
            }
            let names = if list.len == 0 {
                &[][..]
            } else {
                let Some(slice) = self.record_names.get(list.range()) else { continue };
                slice
            };
            let expected_schema = if open {
                RecordSchema::of_open_sorted_names(names)
            } else {
                RecordSchema::of_sorted_names(names)
            };
            if schema != expected_schema {
                continue;
            }
            if names.iter().all(|&nm| fields.iter().any(|&(fnm, _)| fnm == nm)) {
                let mut out = Vec::with_capacity_in(want_len, self.alloc);
                out.extend_from_slice(names);
                return Some((schema, out));
            }
        }
        None
    }

    /// Builds a closed (`tail == None`) or open (`tail == Some(tail_ty)`) `TyView::Record`
    /// from `(Name, Ty)` pairs, reusing any already-registered canonical schema with the same
    /// field set so UTF-8 field order is preserved seamlessly.
    ///
    /// When `preserve_order` is `true`, an unregistered schema preserves `fields`'s slice order
    /// (which is already UTF-8 sorted when sliced from a single source record); otherwise it
    /// sorts deterministically by `Name`.
    pub(crate) fn mk_record_from_fields(
        &mut self,
        fields: &[(Name, Ty)],
        tail: Option<Ty>,
        preserve_order: bool,
    ) -> Result<Ty, Stop> {
        let open = tail.is_some();
        if let Some((schema, canonical_names)) = self.find_matching_registered_schema(fields, open) {
            let mut tys = Vec::with_capacity_in(fields.len() + usize::from(open), self.alloc);
            for &nm in canonical_names.iter() {
                if let Some(&(_, fty)) = fields.iter().find(|&&(fnm, _)| fnm == nm) {
                    tys.push(fty);
                }
            }
            if let Some(tail_ty) = tail {
                tys.push(tail_ty);
            }
            let list = self.mk_list(&tys)?;
            return self.mk(TyView::Record(schema, list));
        }

        let mut ordered: Vec<(Name, Ty), Alloc<'a>> = Vec::with_capacity_in(fields.len(), self.alloc);
        ordered.extend_from_slice(fields);
        if !preserve_order {
            ordered.sort_unstable_by_key(|&(nm, _)| nm);
        }
        let mut names = Vec::with_capacity_in(ordered.len(), self.alloc);
        let mut tys = Vec::with_capacity_in(ordered.len() + usize::from(open), self.alloc);
        for &(nm, fty) in ordered.iter() {
            names.push(nm);
            tys.push(fty);
        }
        let schema = if open {
            RecordSchema::of_open_sorted_names(&names)
        } else {
            RecordSchema::of_sorted_names(&names)
        };
        self.register_record_schema(schema, &names)?;
        if let Some(tail_ty) = tail {
            tys.push(tail_ty);
        }
        let list = self.mk_list(&tys)?;
        self.mk(TyView::Record(schema, list))
    }

    /// Collects sorted deduplicated `Lacks<Name>` constraints currently active on `tail_ty`.
    fn lacks_for_tail(&mut self, tail_ty: Ty) -> Vec<Name, Alloc<'a>> {
        let root = self.ty.shallow_resolve(tail_ty);
        let mut out = Vec::new_in(self.alloc);
        for i in 0..self.required_row_lacks.len() {
            let (r, field, _) = self.required_row_lacks[i];
            if self.ty.shallow_resolve(r) == root {
                out.push(field);
            }
        }
        out.sort_unstable();
        out.dedup();
        out
    }

    /// Propagates `Lacks` constraints from `from_tail` onto `to_tail` (used when two open rows
    /// unify and introduce a shared residual tail).
    fn propagate_tail_lacks(&mut self, from_tail: Ty, to_tail: Ty, cause: Cause) {
        let from_root = self.ty.shallow_resolve(from_tail);
        let to_root = self.ty.shallow_resolve(to_tail);
        if from_root == to_root {
            return;
        }
        let n = self.required_row_lacks.len();
        let mut to_add: Vec<(Name, Cause), Alloc<'a>> = Vec::new_in(self.alloc);
        for i in 0..n {
            let (r, field, c) = self.required_row_lacks[i];
            if self.ty.shallow_resolve(r) == from_root {
                to_add.push((field, c));
            }
        }
        for (field, c) in to_add {
            let already = self.required_row_lacks.iter().any(|&(r, f, _)| f == field && r == to_root);
            if !already {
                let use_cause = if matches!(c, Cause::Body) { cause } else { c };
                self.required_row_lacks.push((to_root, field, use_cause));
            }
        }
    }

    /// Structural unification with first-class open row-polymorphic records.
    ///
    /// Called by [`Machine::unify_at`] only when fast-path `TypeCtx::unify_at` returns `false`.
    pub(crate) fn unify_with_rows(&mut self, a: Ty, b: Ty, cause: Cause, depth: u32) -> Result<bool, Stop> {
        if depth >= MAX_ROW_DEPTH {
            return Ok(false);
        }
        let a = self.ty.shallow_resolve(a);
        let b = self.ty.shallow_resolve(b);
        if a == b {
            return Ok(true);
        }
        if self.ty.unify_at(a, b, cause)? {
            return Ok(true);
        }
        match (self.view(a), self.view(b)) {
            (TyView::Record(..), TyView::Record(..)) => self.unify_records_row_poly(a, b, cause, depth + 1),
            (TyView::Ref(ma, ia), TyView::Ref(mb, ib)) if ma == mb => self.unify_with_rows(ia, ib, cause, depth + 1),
            (TyView::Ptr(ma, ia), TyView::Ptr(mb, ib)) if ma == mb => self.unify_with_rows(ia, ib, cause, depth + 1),
            (TyView::OutRef(ia), TyView::OutRef(ib)) | (TyView::Slice(ia), TyView::Slice(ib)) => {
                self.unify_with_rows(ia, ib, cause, depth + 1)
            }
            (TyView::Array(ea, la), TyView::Array(eb, lb)) => {
                let ok = self.commit_if(|m| -> Result<Option<()>, Stop> {
                    if m.unify_with_rows(ea, eb, cause, depth + 1)? && m.ty.unify_at(la, lb, cause)? {
                        Ok(Some(()))
                    } else {
                        Ok(None)
                    }
                })?;
                Ok(ok.is_some())
            }
            (TyView::Tuple(la), TyView::Tuple(lb)) => self.unify_lists_with_rows(la, lb, cause, depth + 1),
            (TyView::Adt(ka, la), TyView::Adt(kb, lb)) if ka == kb => self.unify_lists_with_rows(la, lb, cause, depth + 1),
            (TyView::FnPtr(la, ha), TyView::FnPtr(lb, hb)) if ha == hb => {
                self.unify_lists_with_rows(la, lb, cause, depth + 1)
            }
            _ => Ok(false),
        }
    }

    fn unify_lists_with_rows(&mut self, la: TyList, lb: TyList, cause: Cause, depth: u32) -> Result<bool, Stop> {
        let na = self.ty.list_len(la);
        if na != self.ty.list_len(lb) {
            return Ok(false);
        }
        let ok = self.commit_if(|m| -> Result<Option<()>, Stop> {
            for i in 0..na {
                let ta = m.ty.list_get(la, i);
                let tb = m.ty.list_get(lb, i);
                if !m.unify_with_rows(ta, tb, cause, depth)? {
                    return Ok(None);
                }
            }
            Ok(Some(()))
        })?;
        Ok(ok.is_some())
    }

    /// Unifies two structural records `a` and `b` (either or both open) using
    /// [`blaze_ty::product_row::plan_row_unify`].
    fn unify_records_row_poly(&mut self, a: Ty, b: Ty, cause: Cause, depth: u32) -> Result<bool, Stop> {
        let Some(fa) = self.flatten_record(a) else { return Ok(false) };
        let Some(fb) = self.flatten_record(b) else { return Ok(false) };

        if let Some(dup) = fa.duplicate.or(fb.duplicate) {
            self.last_row_error = Some((DiagCode::RowLacksViolated, dup));
            return Ok(false);
        }

        let mut lhs_sorted: Vec<(Name, Ty), Alloc<'a>> = Vec::with_capacity_in(fa.fields.len(), self.alloc);
        lhs_sorted.extend_from_slice(&fa.fields);
        lhs_sorted.sort_unstable_by_key(|&(nm, _)| nm);

        let mut rhs_sorted: Vec<(Name, Ty), Alloc<'a>> = Vec::with_capacity_in(fb.fields.len(), self.alloc);
        rhs_sorted.extend_from_slice(&fb.fields);
        rhs_sorted.sort_unstable_by_key(|&(nm, _)| nm);

        let lhs_lacks = match fa.tail {
            Some(ta) => self.lacks_for_tail(ta),
            None => Vec::new_in(self.alloc),
        };
        let rhs_lacks = match fb.tail {
            Some(tb) => self.lacks_for_tail(tb),
            None => Vec::new_in(self.alloc),
        };

        let plan = match plan_row_unify(
            RowSide { slots: &lhs_sorted, open: fa.tail.is_some(), lacks: &lhs_lacks },
            RowSide { slots: &rhs_sorted, open: fb.tail.is_some(), lacks: &rhs_lacks },
            self.alloc,
        ) {
            Ok(plan) => plan,
            Err(err) => {
                match err {
                    RowPlanError::MissingInLhs { key } | RowPlanError::MissingInRhs { key } => {
                        if fa.was_open || fb.was_open {
                            self.last_row_error = Some((DiagCode::RowMissingField, key));
                        }
                    }
                    RowPlanError::LacksViolatedOnLhs { key } | RowPlanError::LacksViolatedOnRhs { key } => {
                        self.last_row_error = Some((DiagCode::RowLacksViolated, key));
                    }
                }
                return Ok(false);
            }
        };

        // Preserve source UTF-8 field order when constructing residual slices from `fa.fields` / `fb.fields`.
        let mut lhs_only_ordered: Vec<(Name, Ty), Alloc<'a>> = Vec::with_capacity_in(plan.lhs_only.len(), self.alloc);
        for &(nm, fty) in fa.fields.iter() {
            if plan.lhs_only.iter().any(|&(k, _)| k == nm) {
                lhs_only_ordered.push((nm, fty));
            }
        }
        let mut rhs_only_ordered: Vec<(Name, Ty), Alloc<'a>> = Vec::with_capacity_in(plan.rhs_only.len(), self.alloc);
        for &(nm, fty) in fb.fields.iter() {
            if plan.rhs_only.iter().any(|&(k, _)| k == nm) {
                rhs_only_ordered.push((nm, fty));
            }
        }

        let unified = self.commit_if(|m| -> Result<Option<()>, Stop> {
            // 1. Unify every shared field's type.
            for &(_, lt, rt) in plan.matched.iter() {
                if !m.unify_with_rows(lt, rt, cause, depth)? {
                    return Ok(None);
                }
            }

            // 2. Bind row tails according to open/closed combination.
            match (fa.tail, fb.tail) {
                (None, None) => {}
                (Some(ta), None) => {
                    let res_ty = m.mk_record_from_fields(&rhs_only_ordered, None, true)?;
                    if !m.unify_with_rows(ta, res_ty, cause, depth)? {
                        return Ok(None);
                    }
                }
                (None, Some(tb)) => {
                    let res_ty = m.mk_record_from_fields(&lhs_only_ordered, None, true)?;
                    if !m.unify_with_rows(tb, res_ty, cause, depth)? {
                        return Ok(None);
                    }
                }
                (Some(ta), Some(tb)) => {
                    if lhs_only_ordered.is_empty() && rhs_only_ordered.is_empty() {
                        if !m.unify_with_rows(ta, tb, cause, depth)? {
                            return Ok(None);
                        }
                        m.propagate_tail_lacks(ta, tb, cause);
                        m.propagate_tail_lacks(tb, ta, cause);
                    } else if lhs_only_ordered.is_empty() {
                        let ext_ty = m.mk_record_from_fields(&rhs_only_ordered, Some(tb), true)?;
                        if !m.unify_with_rows(ta, ext_ty, cause, depth)? {
                            return Ok(None);
                        }
                        m.propagate_tail_lacks(ta, tb, cause);
                    } else if rhs_only_ordered.is_empty() {
                        let ext_ty = m.mk_record_from_fields(&lhs_only_ordered, Some(ta), true)?;
                        if !m.unify_with_rows(tb, ext_ty, cause, depth)? {
                            return Ok(None);
                        }
                        m.propagate_tail_lacks(tb, ta, cause);
                    } else {
                        let fresh_tail = m.fresh()?;
                        let ext_a = m.mk_record_from_fields(&rhs_only_ordered, Some(fresh_tail), true)?;
                        let ext_b = m.mk_record_from_fields(&lhs_only_ordered, Some(fresh_tail), true)?;
                        if !m.unify_with_rows(ta, ext_a, cause, depth)? || !m.unify_with_rows(tb, ext_b, cause, depth)? {
                            return Ok(None);
                        }
                        m.propagate_tail_lacks(ta, fresh_tail, cause);
                        m.propagate_tail_lacks(tb, fresh_tail, cause);
                    }
                }
            }
            Ok(Some(()))
        })?;

        if unified.is_some() {
            self.last_row_error = None;
            return Ok(true);
        }
        Ok(false)
    }

    /// Resolves field `want` through a resolved open record tail (e.g. `ret.hp` when
    /// `ret: { pos: f32, ..?R }` and `?R = { hp: i32 }`).
    pub(crate) fn open_record_tail_field(&mut self, rec_ty: Ty, want: Name) -> Result<Option<(Ty, u32)>, Stop> {
        let Some(flat) = self.flatten_record(rec_ty) else { return Ok(None) };
        if flat.hops == 0 {
            return Ok(None);
        }
        for (i, &(nm, fty)) in flat.fields.iter().enumerate() {
            if nm == want
                && let Ok(idx) = u32::try_from(i)
            {
                return Ok(Some((fty, idx)));
            }
        }
        Ok(None)
    }

    /// Flattens an open record whose tail has resolved to a concrete record for clean writeback.
    pub(crate) fn normalize_record_for_writeback(&mut self, rec_ty: Ty) -> Result<Ty, Stop> {
        let Some(flat) = self.flatten_record(rec_ty) else { return Ok(rec_ty) };
        if flat.hops == 0 || flat.duplicate.is_some() {
            return Ok(rec_ty);
        }
        self.mk_record_from_fields(&flat.fields, flat.tail, false)
    }

    /// Checks whether `param` has an assumed `Lacks<field>` bound in the current body's where-clauses.
    fn param_has_assumed_lacks(&mut self, param: Ty, field: Name) -> bool {
        let p = self.ty.shallow_resolve(param);
        for i in 0..self.assumed_row_lacks.len() {
            let (row, f) = self.assumed_row_lacks[i];
            if f == field && self.ty.shallow_resolve(row) == p {
                return true;
            }
        }
        false
    }

    /// Verifies that `row_ty` satisfies `Lacks<field>` once inference has settled, reporting
    /// [`DiagCode::RowLacksViolated`] or [`DiagCode::RowMissingLacksBound`] at `cause`.
    fn verify_single_lacks(&mut self, row_ty: Ty, field: Name, cause: Cause) {
        let r = self.ty.shallow_resolve(row_ty);
        match self.view(r) {
            TyView::Error => {}
            TyView::Record(..) => {
                let Some(flat) = self.flatten_record(r) else { return };
                if flat.fields.iter().any(|&(nm, _)| nm == field) {
                    self.diag(DiagCode::RowLacksViolated, At::of(cause), About::found_named(r, field));
                } else if let Some(tail) = flat.tail {
                    self.verify_single_lacks(tail, field, cause);
                }
            }
            TyView::Param(_) => {
                if !self.param_has_assumed_lacks(r, field) {
                    self.diag(DiagCode::RowMissingLacksBound, At::of(cause), About::found_named(r, field));
                }
            }
            _ => {}
        }
    }

    /// End-of-body row-polymorphism pass (`rules/fallback.rs` `end_sequence`):
    /// 1. Verifies every registered `PClause::RowLacks` / row-extension constraint against resolved
    ///    row tails (rejecting concrete violations with [`DiagCode::RowLacksViolated`] and
    ///    unproven generic tails with [`DiagCode::RowMissingLacksBound`]).
    /// 2. Checks that no open record's resolved tail duplicates an explicit field of the same row.
    pub(crate) fn check_row_lacks(&mut self) -> Result<(), Stop> {
        let n_req = self.required_row_lacks.len();
        for i in 0..n_req {
            let (row_ty, field, cause) = self.required_row_lacks[i];
            self.verify_single_lacks(row_ty, field, cause);
        }

        // Verify no expression's resolved open record type has a duplicate field collision after
        // tail resolution (e.g. `{ pos: f32, ..R }` where `R` unified with `{ pos: f32 }`).
        let n_exprs = self.expr_ty.len();
        for i in 0..n_exprs {
            let t = self.expr_ty[i];
            let r = self.ty.shallow_resolve(t);
            if matches!(self.view(r), TyView::Record(..))
                && let Some(flat) = self.flatten_record(r)
                && let Some(dup) = flat.duplicate
            {
                let Ok(eid) = u32::try_from(i) else { continue };
                self.diag(DiagCode::RowLacksViolated, At::Expr(crate::ids::ExprId(eid)), About::found_named(r, dup));
            }
        }
        Ok(())
    }
}
