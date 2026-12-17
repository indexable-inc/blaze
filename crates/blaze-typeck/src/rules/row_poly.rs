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

use blaze_own::blaze_int::{idx, len32};
use blaze_own::{Alloc, Vec};
use blaze_ty::product_row::{RowPlanError, RowSide, plan_row_unify};

use crate::diag::{About, At, DiagCode};
use crate::error::{CheckError, Limit, Stop, table_alloc};
use crate::ids::{Name, RecordSchema};
use crate::machine::Machine;
use crate::ty::{Cause, Ty, TyList, TyView, TypeCtx};
use crate::world::World;

/// Maximum structural-recursion depth (Rule 18).
const MAX_ROW_DEPTH: u32 = 64;

/// Maximum worklist steps in one iterative row unification pass (Rule 18).
const MAX_ROW_UNIFY_STEPS: u32 = 1024;

/// Only rigid leaves with no structural children can take this shortcut.
fn primitive_leaf(view: TyView) -> bool {
    matches!(
        view,
        TyView::Bool | TyView::Char | TyView::Int(_) | TyView::Uint(_) | TyView::Float(_) | TyView::Str | TyView::Never
    )
}

/// Metadata of a flattened structural record after chasing any resolved row tail chain
/// (`..{ hp: i32, ..R2 }`). Explicit `(Name, Ty)` fields are written into a caller-supplied
/// scratch buffer so this struct stores no allocator.
#[derive(Clone, Copy)]
pub(crate) struct FlattenedRow {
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
        let TyView::Record(schema, list) = self.view(t) else { return false };
        let Some(names) = self.record_names(schema) else { return false };
        RecordSchema::is_open_arity(names.len(), self.ty.list_len(list))
    }

    /// Returns the explicit field count and optional open tail type of `Record(schema, list)`.
    pub(crate) fn record_arity_and_tail(&self, schema: RecordSchema, list: TyList) -> Option<(usize, Option<Ty>)> {
        let names = self.record_names(schema)?;
        let n = names.len();
        let list_len = self.ty.list_len(list);
        if idx(list_len) == n {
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
        let mut stack: Vec<Ty, Alloc<'a>> = Vec::with_capacity_in(16, self.alloc);
        stack.push(root);
        let mut steps = 0u32;
        while let Some(t) = stack.pop() {
            steps += 1;
            if steps > MAX_ROW_DEPTH {
                break;
            }
            match self.view(t) {
                TyView::Record(..) => return true,
                TyView::Ref(_, inner)
                | TyView::Ptr(_, inner)
                | TyView::OutRef(inner)
                | TyView::Slice(inner)
                | TyView::Array(inner, _)
                | TyView::Pat(inner, _)
                | TyView::Closure(_, inner) => stack.push(inner),
                TyView::Tuple(l)
                | TyView::Union(l)
                | TyView::Adt(_, l)
                | TyView::FnDef(_, l)
                | TyView::FnPtr(l, _)
                | TyView::Opaque(_, l)
                | TyView::Alias { args: l, .. }
                | TyView::Dynamic(l)
                | TyView::ExTrait(_, l)
                | TyView::ExProj { args_term: l, .. } => {
                    let len = self.ty.list_len(l);
                    // Preserve the last-first order without queuing unreachable siblings.
                    for i in len.saturating_sub(MAX_ROW_DEPTH - steps)..len {
                        stack.push(self.ty.list_get(l, i));
                    }
                }
                TyView::ClosureOf { args, sig, upvars, .. } => {
                    stack.push(sig);
                    if let Some(u) = upvars {
                        stack.push(u);
                    }
                    let len = self.ty.list_len(args);
                    // Preserve the last-first order without queuing unreachable siblings.
                    for i in len.saturating_sub(MAX_ROW_DEPTH - steps)..len {
                        stack.push(self.ty.list_get(args, i));
                    }
                }
                TyView::CoroutineOf { args, output, interior, .. } => {
                    stack.push(output);
                    stack.push(interior);
                    let len = self.ty.list_len(args);
                    // Preserve the last-first order without queuing unreachable siblings.
                    for i in len.saturating_sub(MAX_ROW_DEPTH - steps)..len {
                        stack.push(self.ty.list_get(args, i));
                    }
                }
                TyView::Future(_, output, interior) => {
                    stack.push(output);
                    stack.push(interior);
                }
                TyView::Bool
                | TyView::Char
                | TyView::Int(_)
                | TyView::Uint(_)
                | TyView::Float(_)
                | TyView::Str
                | TyView::Never
                | TyView::Param(_)
                | TyView::Infer(_)
                | TyView::Error
                | TyView::ConstValue { .. }
                | TyView::ConstParam(_)
                | TyView::ConstInfer(_)
                | TyView::ExAuto(_)
                | TyView::Foreign(_) => {}
            }
        }
        false
    }

    /// Flattens a `TyView::Record`, chasing any open row tail that has already resolved to
    /// another `TyView::Record` (closed or open), writing deduplicated explicit fields into `fields`.
    /// Each resolved record has a single successor. Distinct tail IDs bound the walk
    /// without cutting off a closed chain or losing duplicate evidence at a depth limit.
    pub(crate) fn flatten_record(
        &mut self,
        root: Ty,
        fields: &mut Vec<(Name, Ty), Alloc<'a>>,
    ) -> Result<Option<FlattenedRow>, Stop> {
        fields.clear();
        let root = self.ty.shallow_resolve(root);
        let TyView::Record(mut schema, mut list) = self.ty.view(root) else { return Ok(None) };
        let mut tails = blaze_hash::HashSet::new_in(self.alloc);
        let mut seen = blaze_hash::HashSet::new_in(self.alloc);
        let mut duplicate: Option<Name> = None;
        let tail: Option<Ty>;
        let mut hops = 0u32;

        loop {
            let Some(names) = self.record_names(schema) else { return Ok(None) };
            let n = names.len();
            let list_len = self.ty.list_len(list);
            let next_tail = if idx(list_len) == n {
                None
            } else if RecordSchema::is_open_arity(n, list_len) {
                Some(self.ty.list_get(list, list_len - 1))
            } else {
                return Ok(None);
            };

            for (i, &nm) in names.iter().enumerate() {
                let field_idx = crate::table_index(i)?;
                let fty = self.ty.list_get(list, field_idx);
                if seen.try_replace(nm).map_err(|r| table_alloc(r.why))?.is_some() {
                    if duplicate.is_none() {
                        duplicate = Some(nm);
                    }
                } else {
                    fields.try_push((nm, fty)).map_err(|r| table_alloc(r.why))?;
                }
            }

            match next_tail {
                None => {
                    tail = None;
                    break;
                }
                Some(raw_tail) => {
                    let cur = self.ty.shallow_resolve(raw_tail);
                    let TyView::Record(next_schema, next_list) = self.ty.view(cur) else {
                        tail = Some(cur);
                        break;
                    };
                    if cur == root || tails.try_replace(cur).map_err(|r| table_alloc(r.why))?.is_some() {
                        return Err(CheckError::Limit(Limit::Steps).into());
                    }
                    schema = next_schema;
                    list = next_list;
                    hops = hops.checked_add(1).ok_or(CheckError::Limit(Limit::Steps))?;
                }
            }
        }

        let was_open = hops != 0 || tail.is_some();
        Ok(Some(FlattenedRow { tail, duplicate, was_open, hops }))
    }

    /// Looks up an existing registered `RecordSchema` whose field name set matches `fields`
    /// identically (open or closed according to `open`), returning `(schema, canonical_names)`.
    fn find_matching_registered_schema(
        &self,
        by_name: &blaze_hash::HashMap<Name, Ty, Alloc<'a>>,
        want_len: usize,
        open: bool,
    ) -> Option<(RecordSchema, Vec<Name, Alloc<'a>>)> {
        for &(schema, list) in self.record_schemas.iter() {
            if idx(list.len) != want_len {
                continue;
            }
            let names: &[Name] = if list.len == 0 {
                &[]
            } else {
                let Ok(slice) = crate::body::slice("record_names", &self.record_names, list) else { continue };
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
            if names.iter().all(|&nm| by_name.contains_key(&nm)) {
                let mut out = Vec::with_capacity_in(want_len.min(super::MAX_INITIAL_CAPACITY), self.alloc);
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
        let mut by_name = blaze_hash::HashMap::new_in(self.alloc);
        for &(nm, fty) in fields {
            by_name.entry(nm).or_insert(fty);
        }
        if let Some((schema, canonical_names)) = self.find_matching_registered_schema(&by_name, fields.len(), open) {
            let mut tys = Vec::with_capacity_in((fields.len() + usize::from(open)).min(super::MAX_INITIAL_CAPACITY), self.alloc);
            for &nm in canonical_names.iter() {
                if let Some(&fty) = by_name.get(&nm) {
                    tys.push(fty);
                }
            }
            if let Some(tail_ty) = tail {
                tys.push(tail_ty);
            }
            let list = self.mk_list(&tys)?;
            return self.mk(TyView::Record(schema, list));
        }

        let mut ordered: Vec<(Name, Ty), Alloc<'a>> = Vec::with_capacity_in(fields.len().min(super::MAX_INITIAL_CAPACITY), self.alloc);
        ordered.extend_from_slice(fields);
        if !preserve_order {
            ordered.sort_unstable_by_key(|&(nm, _)| nm);
        }
        let mut names = Vec::with_capacity_in(ordered.len().min(super::MAX_INITIAL_CAPACITY), self.alloc);
        let mut tys = Vec::with_capacity_in((ordered.len() + usize::from(open)).min(super::MAX_INITIAL_CAPACITY), self.alloc);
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
            let Some(&(r, field, _)) = self.required_row_lacks.get(i) else { break };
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
        let mut target_fields = blaze_hash::HashSet::new_in(self.alloc);
        for &(row, field, _) in self.required_row_lacks.iter() {
            if row == to_root {
                target_fields.insert(field);
            }
        }
        for i in 0..n {
            let Some(&(r, field, c)) = self.required_row_lacks.get(i) else { break };
            if self.ty.shallow_resolve(r) == from_root && target_fields.insert(field) {
                let use_cause = if matches!(c, Cause::Body) { cause } else { c };
                self.required_row_lacks.push((to_root, field, use_cause));
            }
        }
    }

    /// Iterative structural unification with first-class open row-polymorphic records.
    ///
    /// Called by [`Machine::unify_at`] only when fast-path `TypeCtx::unify_at` returns `false`.
    pub(crate) fn unify_rows_after_mismatch(&mut self, a: Ty, b: Ty, cause: Cause) -> Result<bool, Stop> {
        let a = self.ty.shallow_resolve(a);
        let b = self.ty.shallow_resolve(b);
        if a == b {
            return Ok(true);
        }
        if primitive_leaf(self.ty.view(b)) && primitive_leaf(self.ty.view(a)) {
            return Ok(false);
        }

        let lacks_mark = self.required_row_lacks.len();
        let unified = self.commit_if(|m| -> Result<Option<()>, Stop> {
            let mut work: Vec<(Ty, Ty, u32), Alloc<'a>> = Vec::with_capacity_in(16, m.alloc);
            work.push((a, b, 0));
            let mut steps = 0u32;
            while let Some((ta, tb, d)) = work.pop() {
                steps += 1;
                if d >= MAX_ROW_DEPTH || steps > MAX_ROW_UNIFY_STEPS {
                    return Ok(None);
                }
                // The root still counts as a step. Only children need a fresh
                // relation, after any bindings made by their earlier siblings.
                let (ta, tb) = if d == 0 {
                    (ta, tb)
                } else {
                    let ta = m.ty.shallow_resolve(ta);
                    let tb = m.ty.shallow_resolve(tb);
                    if ta == tb || m.ty.unify_at(ta, tb, cause)? {
                        continue;
                    }
                    (ta, tb)
                };
                let va = m.ty.view(ta);
                let vb = m.ty.view(tb);
                if !m.ty.same_region_header(ta, tb) {
                    // Retry only the lifetime relation, with identical children.
                    // The fast path rolled back its bindings on the row mismatch.
                    // A different function binder can never be repaired this way.
                    if !matches!((va, vb),
                        (TyView::Ref(..), TyView::Ref(..))
                        | (TyView::OutRef(..), TyView::OutRef(..))
                        | (TyView::Dynamic(..), TyView::Dynamic(..))
                        | (TyView::ExTrait(..), TyView::ExTrait(..))
                        | (TyView::ExProj { .. }, TyView::ExProj { .. })
                    ) {
                        return Ok(None);
                    }
                    let header = m.ty.rebuild_view(ta, vb)?;
                    if !m.ty.unify_at(header, tb, cause)? {
                        return Ok(None);
                    }
                }
                let (la, lb) = match va {
                    TyView::Record(..) => {
                        let TyView::Record(..) = vb else { return Ok(None) };
                        if !m.step_unify_records_row_poly(ta, tb, cause, d + 1, &mut work)? {
                            return Ok(None);
                        }
                        continue;
                    }
                    TyView::Ref(ma, ia) => {
                        let TyView::Ref(mb, ib) = vb else { return Ok(None) };
                        if ma != mb { return Ok(None) }
                        work.push((ia, ib, d + 1));
                        continue;
                    }
                    TyView::Ptr(ma, ia) => {
                        let TyView::Ptr(mb, ib) = vb else { return Ok(None) };
                        if ma != mb { return Ok(None) }
                        work.push((ia, ib, d + 1));
                        continue;
                    }
                    TyView::OutRef(ia) => {
                        let TyView::OutRef(ib) = vb else { return Ok(None) };
                        work.push((ia, ib, d + 1));
                        continue;
                    }
                    TyView::Slice(ia) => {
                        let TyView::Slice(ib) = vb else { return Ok(None) };
                        work.push((ia, ib, d + 1));
                        continue;
                    }
                    TyView::Array(ea, la) => {
                        let TyView::Array(eb, lb) = vb else { return Ok(None) };
                        if !m.ty.unify_at(la, lb, cause)? {
                            return Ok(None);
                        }
                        work.push((ea, eb, d + 1));
                        continue;
                    }
                    TyView::Pat(ba, ra) => {
                        let TyView::Pat(bb, rb) = vb else { return Ok(None) };
                        let na = m.ty.list_len(ra);
                        if na != m.ty.list_len(rb) {
                            return Ok(None);
                        }
                        for i in (0..na).rev() {
                            if !m.ty.unify_at(m.ty.list_get(ra, i), m.ty.list_get(rb, i), cause)? {
                                return Ok(None);
                            }
                        }
                        work.push((ba, bb, d + 1));
                        continue;
                    }
                    TyView::Tuple(la) => {
                        let TyView::Tuple(lb) = vb else { return Ok(None) };
                        (la, lb)
                    }
                    TyView::Union(la) => {
                        let TyView::Union(lb) = vb else { return Ok(None) };
                        (la, lb)
                    }
                    TyView::Adt(ka, la) => {
                        let TyView::Adt(kb, lb) = vb else { return Ok(None) };
                        if ka != kb { return Ok(None) }
                        (la, lb)
                    }
                    TyView::FnDef(ka, la) => {
                        let TyView::FnDef(kb, lb) = vb else { return Ok(None) };
                        if ka != kb { return Ok(None) }
                        (la, lb)
                    }
                    TyView::Opaque(ka, la) => {
                        let TyView::Opaque(kb, lb) = vb else { return Ok(None) };
                        if ka != kb { return Ok(None) }
                        (la, lb)
                    }
                    TyView::FnPtr(la, ha) => {
                        let TyView::FnPtr(lb, hb) = vb else { return Ok(None) };
                        if ha != hb { return Ok(None) }
                        (la, lb)
                    }
                    TyView::Alias { trait_: ta_tr, name: na_nm, args: la } => {
                        let TyView::Alias { trait_: tb_tr, name: nb_nm, args: lb } = vb else { return Ok(None) };
                        if ta_tr != tb_tr || na_nm != nb_nm { return Ok(None) }
                        (la, lb)
                    }
                    TyView::Dynamic(la) => {
                        let TyView::Dynamic(lb) = vb else { return Ok(None) };
                        (la, lb)
                    }
                    TyView::ExTrait(ka, la) => {
                        let TyView::ExTrait(kb, lb) = vb else { return Ok(None) };
                        if ka != kb { return Ok(None) }
                        (la, lb)
                    }
                    TyView::ExProj { trait_: ta_tr, name: na_nm, args_term: la } => {
                        let TyView::ExProj { trait_: tb_tr, name: nb_nm, args_term: lb } = vb else { return Ok(None) };
                        if ta_tr != tb_tr || na_nm != nb_nm { return Ok(None) }
                        (la, lb)
                    }
                    TyView::Bool
                    | TyView::Char
                    | TyView::Int(_)
                    | TyView::Uint(_)
                    | TyView::Float(_)
                    | TyView::Str
                    | TyView::Never
                    | TyView::Closure(_, _)
                    | TyView::ClosureOf { .. }
                    | TyView::CoroutineOf { .. }
                    | TyView::Future(_, _, _)
                    | TyView::Param(_)
                    | TyView::Infer(_)
                    | TyView::Error
                    | TyView::ConstValue { .. }
                    | TyView::ConstParam(_)
                    | TyView::ConstInfer(_)
                    | TyView::ExAuto(_)
                    | TyView::Foreign(_) => return Ok(None),
                };
                let len = m.ty.list_len(la);
                if len != m.ty.list_len(lb)
                    || idx(len) > idx(MAX_ROW_UNIFY_STEPS - steps).saturating_sub(work.len())
                {
                    return Ok(None);
                }
                for i in (0..len).rev() {
                    work.push((m.ty.list_get(la, i), m.ty.list_get(lb, i), d + 1));
                }
            }
            Ok(Some(()))
        })?;

        if unified.is_some() {
            self.last_row_error = None;
            Ok(true)
        } else {
            self.required_row_lacks.truncate(lacks_mark);
            Ok(false)
        }
    }

    /// Plans unification of two structural records `a` and `b` (either or both open) using
    /// [`blaze_ty::product_row::plan_row_unify`] and pushes resulting sub-obligations onto `work`.
    fn step_unify_records_row_poly(
        &mut self,
        a: Ty,
        b: Ty,
        cause: Cause,
        depth: u32,
        work: &mut Vec<(Ty, Ty, u32), Alloc<'a>>,
    ) -> Result<bool, Stop> {
        let mut fa_fields: Vec<(Name, Ty), Alloc<'a>> = Vec::with_capacity_in(8, self.alloc);
        let Some(fa) = self.flatten_record(a, &mut fa_fields)? else { return Ok(false) };
        let mut fb_fields: Vec<(Name, Ty), Alloc<'a>> = Vec::with_capacity_in(8, self.alloc);
        let Some(fb) = self.flatten_record(b, &mut fb_fields)? else { return Ok(false) };

        if let Some(dup) = fa.duplicate.or(fb.duplicate) {
            self.last_row_error = Some((DiagCode::RowLacksViolated, dup));
            return Ok(false);
        }

        let mut lhs_sorted: Vec<(Name, Ty), Alloc<'a>> = Vec::with_capacity_in(fa_fields.len().min(super::MAX_INITIAL_CAPACITY), self.alloc);
        lhs_sorted.extend_from_slice(&fa_fields);
        lhs_sorted.sort_unstable_by_key(|&(nm, _)| nm);

        let mut rhs_sorted: Vec<(Name, Ty), Alloc<'a>> = Vec::with_capacity_in(fb_fields.len().min(super::MAX_INITIAL_CAPACITY), self.alloc);
        rhs_sorted.extend_from_slice(&fb_fields);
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

        if plan.matched.len() > idx(MAX_ROW_UNIFY_STEPS).saturating_sub(work.len()) {
            return Ok(false);
        }

        // Preserve source UTF-8 field order when constructing residual slices from `fa_fields` / `fb_fields`.
        // `plan.lhs_only` and `plan.rhs_only` are strictly sorted ascending by `Name` (from `plan_row_unify`),
        // so membership checks run in O(log N) instead of O(N^2).
        let mut lhs_only_ordered: Vec<(Name, Ty), Alloc<'a>> = Vec::with_capacity_in(plan.lhs_only.len().min(super::MAX_INITIAL_CAPACITY), self.alloc);
        for &(nm, fty) in fa_fields.iter() {
            if plan.lhs_only.binary_search_by_key(&nm, |&(k, _)| k).is_ok() {
                lhs_only_ordered.push((nm, fty));
            }
        }
        let mut rhs_only_ordered: Vec<(Name, Ty), Alloc<'a>> = Vec::with_capacity_in(plan.rhs_only.len().min(super::MAX_INITIAL_CAPACITY), self.alloc);
        for &(nm, fty) in fb_fields.iter() {
            if plan.rhs_only.binary_search_by_key(&nm, |&(k, _)| k).is_ok() {
                rhs_only_ordered.push((nm, fty));
            }
        }

        // Push row-tail obligations first so LIFO pops shared fields first, then tails.
        match (fa.tail, fb.tail) {
            (None, None) => {}
            (Some(ta), None) => {
                let res_ty = self.mk_record_from_fields(&rhs_only_ordered, None, true)?;
                work.push((ta, res_ty, depth));
            }
            (None, Some(tb)) => {
                let res_ty = self.mk_record_from_fields(&lhs_only_ordered, None, true)?;
                work.push((tb, res_ty, depth));
            }
            (Some(ta), Some(tb)) => {
                if lhs_only_ordered.is_empty() && rhs_only_ordered.is_empty() {
                    self.propagate_tail_lacks(ta, tb, cause);
                    self.propagate_tail_lacks(tb, ta, cause);
                    work.push((ta, tb, depth));
                } else if lhs_only_ordered.is_empty() {
                    let ext_ty = self.mk_record_from_fields(&rhs_only_ordered, Some(tb), true)?;
                    self.propagate_tail_lacks(ta, tb, cause);
                    work.push((ta, ext_ty, depth));
                } else if rhs_only_ordered.is_empty() {
                    let ext_ty = self.mk_record_from_fields(&lhs_only_ordered, Some(ta), true)?;
                    self.propagate_tail_lacks(tb, ta, cause);
                    work.push((tb, ext_ty, depth));
                } else {
                    let fresh_tail = self.fresh()?;
                    let ext_a = self.mk_record_from_fields(&rhs_only_ordered, Some(fresh_tail), true)?;
                    let ext_b = self.mk_record_from_fields(&lhs_only_ordered, Some(fresh_tail), true)?;
                    self.propagate_tail_lacks(ta, fresh_tail, cause);
                    self.propagate_tail_lacks(tb, fresh_tail, cause);
                    work.push((tb, ext_b, depth));
                    work.push((ta, ext_a, depth));
                }
            }
        }

        // Push shared field pairs in reverse order so they unify in canonical order.
        for &(_, lt, rt) in plan.matched.iter().rev() {
            work.push((lt, rt, depth));
        }

        Ok(true)
    }

    /// Resolves field `want` through a resolved open record tail (e.g. `ret.hp` when
    /// `ret: { pos: f32, ..?R }` and `?R = { hp: i32 }`).
    pub(crate) fn open_record_tail_field(&mut self, rec_ty: Ty, want: Name) -> Result<Option<(Ty, u32)>, Stop> {
        let mut fields: Vec<(Name, Ty), Alloc<'a>> = Vec::new_in(self.alloc);
        let Some(flat) = self.flatten_record(rec_ty, &mut fields)? else { return Ok(None) };
        if flat.hops == 0 || flat.duplicate.is_some() {
            return Ok(None);
        }
        for (i, &(nm, fty)) in fields.iter().enumerate() {
            if nm == want {
                let Ok(field_idx) = len32(i) else { return Ok(None) };
                return Ok(Some((fty, field_idx)));
            }
        }
        Ok(None)
    }

    /// Flattens an open record whose tail has resolved to a concrete record for clean writeback.
    pub(crate) fn normalize_record_for_writeback(&mut self, rec_ty: Ty) -> Result<Ty, Stop> {
        let mut fields: Vec<(Name, Ty), Alloc<'a>> = Vec::new_in(self.alloc);
        let Some(flat) = self.flatten_record(rec_ty, &mut fields)? else { return Ok(rec_ty) };
        if flat.hops == 0 || flat.duplicate.is_some() {
            return Ok(rec_ty);
        }
        self.mk_record_from_fields(&fields, flat.tail, false)
    }

    /// Checks whether `param` has an assumed `Lacks<field>` bound in the current body's where-clauses.
    fn param_has_assumed_lacks(&mut self, param: Ty, field: Name) -> bool {
        let p = self.ty.shallow_resolve(param);
        for i in 0..self.assumed_row_lacks.len() {
            let Some(&(row, f)) = self.assumed_row_lacks.get(i) else { break };
            if f == field && self.ty.shallow_resolve(row) == p {
                return true;
            }
        }
        false
    }

    /// Verifies that `row_ty` satisfies `Lacks<field>` once inference has settled, reporting
    /// [`DiagCode::RowLacksViolated`] or [`DiagCode::RowMissingLacksBound`] at `cause`.
    fn verify_single_lacks(&mut self, row_ty: Ty, field: Name, cause: Cause) -> Result<(), Stop> {
        let r = self.ty.shallow_resolve(row_ty);
        let tail = if matches!(self.ty.view(r), TyView::Record(..)) {
            let mut fields = Vec::new_in(self.alloc);
            let Some(flat) = self.flatten_record(r, &mut fields)? else {
                self.diag(DiagCode::RowMissingLacksBound, At::of(cause), About::found_named(r, field));
                return Ok(());
            };
            if fields.iter().any(|&(nm, _)| nm == field) {
                self.diag(DiagCode::RowLacksViolated, At::of(cause), About::found_named(r, field));
                return Ok(());
            }
            let Some(tail) = flat.tail else { return Ok(()) };
            tail
        } else {
            r
        };
        if matches!(self.ty.view(tail), TyView::Param(_)) && !self.param_has_assumed_lacks(tail, field) {
            self.diag(DiagCode::RowMissingLacksBound, At::of(cause), About::found_named(tail, field));
        }
        Ok(())
    }

    /// End-of-body row-polymorphism pass (`rules/fallback.rs` `end_sequence`):
    /// 1. Verifies every registered `PClause::RowLacks` / row-extension constraint against resolved
    ///    row tails (rejecting concrete violations with [`DiagCode::RowLacksViolated`] and
    ///    unproven generic tails with [`DiagCode::RowMissingLacksBound`]).
    /// 2. Checks that no open record's resolved tail duplicates an explicit field of the same row.
    pub(crate) fn check_row_lacks(&mut self) -> Result<(), Stop> {
        let n_req = self.required_row_lacks.len();
        for i in 0..n_req {
            let Some(&(row_ty, field, cause)) = self.required_row_lacks.get(i) else { break };
            self.verify_single_lacks(row_ty, field, cause)?;
        }

        // Verify no expression's resolved open record type has a duplicate field collision after
        // tail resolution (e.g. `{ pos: f32, ..R }` where `R` unified with `{ pos: f32 }`).
        let n_exprs = self.expr_ty.len();
        let mut fields: Vec<(Name, Ty), Alloc<'a>> = Vec::new_in(self.alloc);
        for i in 0..n_exprs {
            let Some(&t) = self.expr_ty.get(i) else { break };
            let r = self.ty.shallow_resolve(t);
            if matches!(self.ty.view(r), TyView::Record(..)) {
                if let Some(flat) = self.flatten_record(r, &mut fields)? {
                    if let Some(dup) = flat.duplicate {
                        let eid = crate::table_index(i)?;
                        self.diag(DiagCode::RowLacksViolated, At::Expr(crate::ids::ExprId(eid)), About::found_named(r, dup));
                    }
                }
            }
        }
        Ok(())
    }
}

#[cfg(test)]
#[test]
fn row_expansion_cannot_erase_object_lifetimes() {
    use crate::tests::success;
    use crate::fixture::{Bb, Fx};
    use crate::ids::ItemKey;
    use crate::machine::Plant;
    use crate::world::Reads;

    let alloc = blaze_own::testing::heap().alloc();
    let world = Fx::new();
    let mut body = Bb::new();
    let root = body.bool();
    let mut cx = crate::InferCtx::new_in(alloc);
    let tys = &mut cx.terms.cx.tys;
    let param = tys.re_early_param(0);
    let a = Ty(tys.dynamic(blaze_ty::List::EMPTY, param).node().bits());
    let b = Ty(tys.dynamic(blaze_ty::List::EMPTY, blaze_ty::Region::STATIC).node().bits());
    let reads = Reads::new_in(&world, alloc);
    let mut m = success(Machine::new_in(body.view(ItemKey(42), root), reads, &mut cx, Plant::None, alloc));
    assert_eq!(m.unify_at(a, b, Cause::Expr(root)), Ok(false));
}

#[cfg(test)]
#[test]
fn primitive_mismatch_preserves_row_error_and_nested_rows_bind_children() {
    use crate::tests::{present, success};
    use crate::fixture::{Bb, Fx};
    use crate::ids::ItemKey;
    use crate::machine::Plant;
    use crate::world::Reads;

    let alloc = blaze_own::testing::heap().alloc();
    let world = Fx::new();
    let mut body = Bb::new();
    let root = body.bool();
    let mut cx = crate::InferCtx::new_in(alloc);
    let reads = Reads::new_in(&world, alloc);
    let mut m = success(Machine::new_in(body.view(ItemKey(42), root), reads, &mut cx, Plant::None, alloc));
    let cause = Cause::Expr(root);
    let (x, y) = (Name::of("x"), Name::of("y"));
    let (boolean, byte) = (m.common.bool_, m.common.u8_);
    let tail = success(m.fresh());
    let field = success(m.fresh());
    let open = success(m.mk_record_from_fields(&[(x, field)], Some(tail), true));
    let closed = success(m.mk_record_from_fields(&[(x, boolean), (y, byte)], None, true));
    let lhs = success(m.mk(TyView::Slice(open)));
    let rhs = success(m.mk(TyView::Slice(closed)));
    assert!(!primitive_leaf(m.view(lhs)));
    assert!(primitive_leaf(m.view(byte)));

    // A row mismatch rolls back the fast relation, including any lifetime
    // binding. Expansion must retry that binding inside its own transaction.
    let arena = &mut m.ty.terms.cx;
    let var = arena.next_region_var();
    let param = arena.tys.re_early_param(0);
    let left = present(arena.tys.node_at(lhs.0).and_then(|node| node.as_ty()));
    let right = present(arena.tys.node_at(rhs.0).and_then(|node| node.as_ty()));
    let lhs = Ty(arena.tys.reference(var, left, blaze_ty::Mutability::Not).node().bits());
    let rhs = Ty(arena.tys.reference(param, right, blaze_ty::Mutability::Not).node().bits());
    let lifetime = Ty(arena.next_region_var().node().bits());
    let left_args = success(m.mk_list(&[lifetime, lhs]));
    let right_args = success(m.mk_list(&[Ty(param.node().bits()), rhs]));
    let left_pred = success(m.mk(TyView::ExTrait(ItemKey(7), left_args)));
    let right_pred = success(m.mk(TyView::ExTrait(ItemKey(7), right_args)));
    let left_rows = success(m.mk_list(&[left_pred]));
    let right_rows = success(m.mk_list(&[right_pred]));
    let left_obj = success(m.mk(TyView::Dynamic(left_rows)));
    let right_obj = success(m.mk(TyView::Dynamic(right_rows)));
    m.required_row_lacks.push((tail, y, cause));
    assert_eq!(m.unify_at(left_obj, right_obj, cause), Ok(false));
    assert!(!m.ty.same_region_header(left_pred, right_pred));
    assert!(!m.ty.same_region_header(lhs, rhs));
    assert_eq!(m.last_row_error, Some((DiagCode::RowLacksViolated, y)));
    assert_eq!(m.unify_at(boolean, byte, cause), Ok(false));
    assert_eq!(m.last_row_error, Some((DiagCode::RowLacksViolated, y)));
    assert_eq!(m.required_row_lacks.as_slice(), &[(tail, y, cause)]);
    assert_eq!(m.ty.shallow_resolve(field), field);
    assert_eq!(m.ty.shallow_resolve(tail), tail);

    m.required_row_lacks.clear();
    assert_eq!(m.unify_at(left_obj, right_obj, cause), Ok(true));
    assert!(m.ty.same_region_header(left_pred, right_pred));
    assert!(m.ty.same_region_header(lhs, rhs));
    assert_eq!(m.last_row_error, None);
    assert_eq!(m.ty.shallow_resolve(field), boolean);
    let residual = success(m.mk_record_from_fields(&[(y, byte)], None, true));
    assert_eq!(m.ty.shallow_resolve(tail), residual);
}
