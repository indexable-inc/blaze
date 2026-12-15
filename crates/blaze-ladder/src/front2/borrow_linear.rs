//! The linearity check's driver (linear.md, errors-must-be-handled.md phase 2): what the check
//! in blaze-borrow linear.rs asks, answered from the head records, and its findings filed
//! into the body's borrow verdict as `linear` and `must_handle` findings, so a finding refuses
//! the item exactly as a borrow error does.
//!
//! **Summaries.** Each ADT the body's types reach through owned positions (fields, variants,
//! tuple and array elements, `Box` contents; never through a reference or a pointer) is made
//! once ([`ensure_fact`](super::ensure_fact), as the drop summary makes the ADTs it reaches)
//! and summarised: its mark (`#[blaze::linear]`, `#[blaze::must_handle]`, `#[blaze::holds]`,
//! [`super::super::heads::LinearMarks`]), and what each field holds, as kinds held at every
//! instantiation and type arguments whose values it holds ([`Holds`]), a least fixed point
//! over recursive types. `ManuallyDrop`, `PhantomData` and union ADTs hold nothing.
//! Structural unions carry their alternatives' obligations. Ordinary Drop guards own
//! their fields' linear teardown. `Box` holds its argument. A struct's field holds no
//! must-handle value (a move into a struct's field
//! consumes the error). One read row per ADT, `BorrowAdt` with [`LINEAR_DETAIL`], its answer
//! the summary's digest (rule 21).
//!
//! **Callees.** A callee is `Forgets` when it is `core::mem::forget`, `core::mem::drop`,
//! `ManuallyDrop::new` or `Box::leak`; `Discriminates` for `Option::is_none` / `is_some`; or
//! `Generic { unmarked_input_params }` computed directly from `FnHead::{linear_type_params,
//! consumes_params, qualifiers, inputs}` (zero hand-kept allow-tables: linear.md rule 4 / M5).
//! Any generic callee taking an unmarked type parameter in an owned or `&mut`/`*mut` input
//! position refuses marked instantiations with `LinearKind::GenericSink`.
//!
//! **Not read.** An ADT whose head could not be made is no answer: the body is not checked
//! (`FactUnread`), except in a body none of whose made ADTs carries a mark, where it is taken as
//! unmarked (rule 4: a program with no mark builds as before; the hole is a mark hidden behind
//! an ADT the store cannot make).
//!
//! **Behind references.** Once the owned ADTs carry a mark, the ADTs reached only behind a
//! reference or a pointer (of the body's types and the gathered ADTs' fields) are made too, where
//! they can be: a row behind a reference is never asked (`*self` of `self.field`: linear.rs
//! `Pass::is_struct`), but the lowering copies a `Copy` value out from behind one into an owned
//! temporary (`r.n()` with `n(self)`, the auto-deref copy `*r`), and that row asks its type.
//! One whose head cannot be made has no answer and refuses nothing until it is asked.
//!
//! **Asked past the gathering.** One the check asks about that has no answer is
//! [`BorrowRefused::LinearUngathered`], by the ADT's path and where it was met.

use core::cell::RefCell;
use core::fmt::Write as _;

use blaze_borrow::lower::linear::{
    Callee, DropWithCandidate, HOLDS_LINEAR, HOLDS_MUST_HANDLE, Holds, LinearAdt, LinearFacts,
    LinearFinding, LinearKind, LinearOutcome, Mark, NotChecked, check_linear,
};
use blaze_own::{Alloc, cap::Vec};
use blaze_typeck as tc;
use blaze_typeck::PNode as N;
use blaze_typeck::StableHasher;

use super::super::check::with_round_scratch;
use super::super::drop_with::{self, CandidateBinding, ImplPattern, MultiResolveOutcome};
use super::super::item_shown::ItemShown;
use super::super::keys::{MemberKind, member_key_of};
use super::super::reads::{Fact, FactKind};
use super::{AdtUnmade, Body, BorrowDiagnostic, BorrowFacts, BorrowLangs, BorrowRefused, BorrowVerdict, FactUnread, NamesSource, Origin, Read, Records, Want, Words, checker_of};
use crate::guarded::{Covariant, dedup_sorted, guard};

/// The `detail` of an ADT's linearity summary read.
pub const LINEAR_DETAIL: u64 = 18;
/// The `detail` of an ADT's `DropWith<C>` impl presence read (Rule 21).
pub const DROP_WITH_DETAIL: u64 = 19;
const LINEAR_DOMAIN: &str = "blaze-ladder front2 borrow linear adt v1";
const DROP_WITH_DOMAIN: &str = "blaze-ladder front2 borrow linear drop_with v1";

/// The most ADTs one body's summaries reach (rule 18).
const MOST_ADTS: usize = 4096;
/// The most type nodes one walk visits (rule 18).
const MOST_STEPS: usize = 1 << 16;
/// The most rounds of the summaries' fixed point (rule 18): each round adds a bit or stops.
const MOST_ROUNDS: usize = 512;

struct Node {
    key: tc::ItemKey,
    adt: LinearAdt,
    /// Its variants in [`Summaries::variants`]; `None`: its head was not made.
    variants: Option<(u32, u32)>,
    inert: bool,
}

/// The answers the check reads, for one body.
struct Summaries<'a> {
    nodes: Covariant<'a, Vec<Node>>,
    /// `(key, node)`, sorted by key.
    index: Covariant<'a, Vec<(tc::ItemKey, u32)>>,
    /// Per variant, its fields in `fields`.
    variants: Covariant<'a, Vec<(u32, u32)>>,
    /// Per field, its type (in the store's table) and what it holds.
    fields: Covariant<'a, Vec<(tc::PTy, Holds)>>,
    callees: Covariant<'a, Vec<(tc::ItemKey, Callee)>>,
    /// `(shape, start, len)` into `drop_with_patterns`, sorted by `shape`.
    drop_with_impls: Covariant<'a, Vec<(tc::Shape, u32, u32)>>,
    drop_with_patterns: Covariant<'a, Vec<ImplPattern>>,
    consumes: bool,
    linear_params: u64,
    consumes_params: u64,
}

impl Summaries<'_> {
    fn node(&self, k: tc::ItemKey) -> Option<&Node> {
        let i = self.index.binary_search_by_key(&k, |&(x, _)| x).ok()?;
        self.nodes.as_slice().get(self.index[i].1 as usize)
    }

    fn variant(&self, k: tc::ItemKey, v: u32) -> Option<(u32, u32)> {
        let (start, n) = self.node(k)?.variants?;
        if v >= n {
            return None;
        }
        self.variants.as_slice().get((start + v) as usize).copied()
    }

    fn drop_with_for(&self, shape: tc::Shape) -> &[ImplPattern] {
        match self.drop_with_impls.binary_search_by_key(&shape, |&(sh, _, _)| sh) {
            Ok(i) => {
                let (_, start, len) = self.drop_with_impls[i];
                let s = start as usize;
                let e = s.saturating_add(len as usize);
                self.drop_with_patterns.as_slice().get(s..e).unwrap_or(&[])
            }
            Err(_) => &[],
        }
    }
}

/// View of [`Summaries`] paired with the head store's type table so [`LinearFacts`] can match
/// multi-impl and structural composite `DropWith<C>` patterns cleanly.
struct LinearView<'a, 's> {
    s: &'a Summaries<'a>,
    using_params: &'a [tc::UsingParam],
    store_tys: tc::PTys<'s>,
    resolution: RefCell<Option<blaze_mem::Frame>>,
}

impl LinearView<'_, '_> {
    /// Whether `ty` (in `tys`) holds any linear value according to `self.s`.
    fn ty_holds_linear(&self, tys: tc::PTys<'_>, ty: tc::PTy, depth: u32) -> bool {
        if depth > 16 {
            return false;
        }
        match tys.node(ty) {
            Ok(tc::PNode::Adt(k, args)) => {
                let Some(n) = self.s.node(k) else {
                    return false;
                };
                if n.adt.mark == Mark::Linear || n.adt.holds.fixed & HOLDS_LINEAR != 0 {
                    return true;
                }
                if n.adt.holds.args != 0 {
                    let Ok(list) = tys.list(args) else { return false };
                    for (j, &a) in list.iter().enumerate().take(64) {
                        if n.adt.holds.args & (1u64 << j) != 0 && self.ty_holds_linear(tys, a, depth + 1) {
                            return true;
                        }
                    }
                }
                false
            }
            Ok(N::Tuple(l) | N::Record(_, l) | N::Union(l)) => {
                tys.list(l).is_ok_and(|sl| sl.iter().any(|&e| self.ty_holds_linear(tys, e, depth + 1)))
            }
            Ok(tc::PNode::Array(e, _) | tc::PNode::Slice(e) | tc::PNode::Pat(e, _)) => {
                self.ty_holds_linear(tys, e, depth + 1)
            }
            Ok(N::Bool | N::Char | N::Int(_) | N::Uint(_) | N::Float(_) | N::Str | N::Never
                | N::OutRef(_) | N::FnDef(..) | N::Closure { .. } | N::Future(..)
                | N::Coroutine { .. } | N::Alias { .. } | N::Opaque(..) | N::Infer | N::Error
                | N::ConstValue { .. } | N::ConstParam(_) | N::Dynamic(_) | N::ExTrait(..)
                | N::ExProj { .. } | N::ExAuto(_) | N::Foreign(_)
                | N::FnPtr(..) | N::Ref(..) | N::Ptr(..) | N::Param(_)) | Err(_) => false,
        }
    }

    /// Recursively resolves `DropWith<C>` (direct multi-impl or structural composite) for `ty` in
    /// `work_tys` against `candidates`.
    fn resolve_ty_in_work<'a>(
        &self,
        work_tys: &mut tc::PortableTys<'a>,
        ty: tc::PTy,
        candidates: &[&[CandidateBinding]],
        scratch: &mut Vec<tc::drop_with::ScopeBinding>,
        depth: u32,
    ) -> Option<Result<(), LinearKind>> using alloc: Alloc<'a> {
        if depth > 16 {
            return None;
        }
        let lookup = |shape: tc::Shape| self.s.drop_with_for(shape);
        let mut needs = guard(Vec::new(), alloc);
        drop_with::resolve_all_needs(&lookup, self.store_tys, work_tys.view(), ty, &mut needs.0);
        if !needs.0.is_empty() {
            // Resolve each leaf separately. A composite can need different capabilities
            // from different frames. A blocked or moved inner binding still shadows.
            let mut selected = MultiResolveOutcome::Missing;
            for &tier in candidates {
                selected = drop_with::select_need_for_candidates(
                    needs.0.as_slice(), tier, self.store_tys, work_tys.view(), scratch,
                );
                if !matches!(selected, MultiResolveOutcome::Missing) {
                    break;
                }
            }
            let direct = match selected {
                MultiResolveOutcome::Resolved { .. } => Ok(()),
                MultiResolveOutcome::Missing => Err(LinearKind::DropWithMissing),
                MultiResolveOutcome::Ambiguous { .. } => Err(LinearKind::DropWithAmbiguous),
                MultiResolveOutcome::BlockedByBorrow { .. } => Err(LinearKind::DropWithBlockedByBorrow),
                MultiResolveOutcome::Uninitialized { .. } => Err(LinearKind::DropWithUninitialized),
            };
            if let Err(k) = direct {
                return Some(Err(k));
            }
            // Gate G4 parametric `#[blaze::holds]` / `Box<T>` container check: if the container
            // carries `#[blaze::holds]` (or `Box`) and holds any linear element type argument `T`,
            // verify that `T` ALSO satisfies `DropWith<C>` against the live context bindings (so
            // `Vec<LinearNoDropWith>` is never silently dropped, while `Vec<u32>` stays normal and
            // `Vec<Buf>` / `Vec<Vec<Buf>>` verify element teardown recursively).
            if let Ok(tc::PNode::Adt(adt_k, args)) = work_tys.view().node(ty) {
                let n = self.s.node(adt_k)?;
                if !n.adt.holder && !n.adt.boxed {
                    return Some(Ok(()));
                }
                let mut elem_args = guard(Vec::new(), alloc);
                if let Ok(list) = work_tys.view().list(args) {
                    elem_args.0.extend_from_slice(list);
                }
                for &arg in elem_args.0.iter() {
                    if !self.ty_holds_linear(work_tys.view(), arg, 0) {
                        continue;
                    }
                    match self.resolve_ty_in_work(work_tys, arg, candidates, scratch, depth + 1)? {
                        Ok(()) => {}
                        Err(k) => return Some(Err(k)),
                    }
                }
            }
            return Some(Ok(()));
        }

        // Non-linear sibling field inside a composite needs no `DropWith` context.
        if !self.ty_holds_linear(work_tys.view(), ty, 0) {
            return if depth == 0 { None } else { Some(Ok(())) };
        }

        // Structural composite auto-`DropWith<C>`: decompose structs, enums, tuples, records, arrays.
        let node = work_tys.view().node(ty).ok()?;
        match node {
            N::Tuple(l) | N::Record(_, l) | N::Union(l) => {
                let mut elems = guard(Vec::new(), alloc);
                elems.0.extend_from_slice(work_tys.view().list(l).ok()?);
                let mut saw_linear = false;
                for &elem in elems.0.iter() {
                    if !self.ty_holds_linear(work_tys.view(), elem, 0) {
                        continue;
                    }
                    saw_linear = true;
                    match self.resolve_ty_in_work(work_tys, elem, candidates, scratch, depth + 1)? {
                        Ok(()) => {}
                        Err(k) => return Some(Err(k)),
                    }
                }
                if saw_linear { Some(Ok(())) } else { None }
            }
            tc::PNode::Array(elem, _) => {
                if !self.ty_holds_linear(work_tys.view(), elem, 0) {
                    return if depth == 0 { None } else { Some(Ok(())) };
                }
                self.resolve_ty_in_work(work_tys, elem, candidates, scratch, depth + 1)
            }
            tc::PNode::Adt(adt_k, args) => {
                let n = self.s.node(adt_k)?;
                if n.inert {
                    return if depth == 0 { None } else { Some(Ok(())) };
                }
                // A field's destructor cannot discharge an explicit linear mark on
                // its owner. Only the direct impl path above can do that.
                if n.adt.mark == Mark::Linear || n.adt.holder || n.adt.boxed || n.adt.drop_boundary {
                    return None;
                }
                let mut subst_args = guard(Vec::new(), alloc);
                subst_args.0.extend_from_slice(work_tys.view().list(args).ok()?);
                let (v_start, v_count) = n.variants?;
                let mut saw_linear = false;
                for v in v_start..v_start + v_count {
                    let (f_start, f_count) = self.s.variants[v as usize];
                    for f in f_start..f_start + f_count {
                        let (raw_fty, f_holds) = self.s.fields[f as usize];
                        if f_holds.fixed & HOLDS_LINEAR == 0 && f_holds.args == 0 {
                            continue;
                        }
                        let fty = drop_with::copy_ty_into_portable(
                            self.store_tys,
                            raw_fty,
                            subst_args.0.as_slice(),
                            work_tys,
                            alloc,
                            0,
                        )?;
                        if !self.ty_holds_linear(work_tys.view(), fty, 0) {
                            continue;
                        }
                        saw_linear = true;
                        match self.resolve_ty_in_work(work_tys, fty, candidates, scratch, depth + 1)? {
                            Ok(()) => {}
                            Err(k) => return Some(Err(k)),
                        }
                    }
                }
                if saw_linear { Some(Ok(())) } else { None }
            }
            N::Bool | N::Char | N::Int(_) | N::Uint(_) | N::Float(_) | N::Str | N::Never
            | N::OutRef(_) | N::FnDef(..) | N::Closure { .. } | N::Future(..)
            | N::Coroutine { .. } | N::Alias { .. } | N::Opaque(..) | N::Infer | N::Error
            | N::ConstValue { .. } | N::ConstParam(_) | N::Dynamic(_) | N::ExTrait(..)
            | N::ExProj { .. } | N::ExAuto(_) | N::Foreign(_)
            | N::FnPtr(..) | N::Ref(..) | N::Ptr(..) | N::Param(_) | N::Slice(_) | N::Pat(..) => None,
        }
    }
}

impl LinearFacts for LinearView<'_, '_> {
    fn adt(&self, adt: tc::ItemKey) -> Option<LinearAdt> {
        let n = self.s.node(adt)?;
        n.variants.map(|_| n.adt)
    }

    fn field(&self, adt: tc::ItemKey, variant: u32, field: u32) -> Option<Holds> {
        let (start, n) = self.s.variant(adt, variant)?;
        if field >= n {
            return None;
        }
        self.s.fields.as_slice().get((start + field) as usize).map(|&(_, h)| h)
    }

    fn field_count(&self, adt: tc::ItemKey, variant: u32) -> Option<u32> {
        self.s.variant(adt, variant).map(|(_, n)| n)
    }

    fn callee(&self, callee: tc::ItemKey) -> Callee {
        match self.s.callees.binary_search_by_key(&callee, |&(k, _)| k) {
            Ok(i) => self.s.callees[i].1,
            Err(_) => Callee::Plain,
        }
    }

    fn owner_consumes(&self) -> bool {
        self.s.consumes
    }

    fn owner_using_params(&self) -> &[tc::UsingParam] {
        self.using_params
    }

    fn owner_linear_params(&self) -> u64 {
        self.s.linear_params
    }

    fn owner_consumes_params(&self) -> u64 {
        self.s.consumes_params
    }

    fn may_have_drop_with(&self, _tys: tc::PTys<'_>, _self_ty: tc::PTy) -> bool {
        !self.s.drop_with_impls.is_empty()
    }

    fn resolve_drop_with(
        &self,
        tys: tc::PTys<'_>,
        self_ty: tc::PTy,
        candidates: &[DropWithCandidate],
    ) -> Option<Result<(), LinearKind>> {
        if self.s.drop_with_impls.is_empty() {
            return None;
        }
        // A drop can try every live binding. Only the decision survives this query,
        // so release all copied types and matching scratch before the next drop.
        with_round_scratch(&mut self.resolution.borrow_mut(), |alloc| with alloc = alloc {
            let mut work_tys = tc::PortableTys::new_in(alloc);
            let root_ty = drop_with::copy_ty_into_portable(tys, self_ty, &[], &mut work_tys, alloc, 0)?;
            let mut work_cands = guard(Vec::with_capacity(candidates.len()), alloc);
            for c in candidates {
                let base_ty = drop_with::copy_ty_into_portable(tys, c.base_ty, &[], &mut work_tys, alloc, 0)?;
                work_cands.0.push(CandidateBinding {
                    local: c.local, base_ty, form: c.form, initialized: c.initialized, borrow: c.borrow,
                });
            }
            let mut tiers = guard(Vec::new(), alloc);
            let mut rest = work_cands.0.as_slice();
            for tier in DropWithCandidate::tiers(candidates) {
                let (frame, tail) = rest.split_at(tier.len());
                tiers.0.push(frame);
                rest = tail;
            }
            let mut bindings = guard(Vec::new(), alloc);
            self.resolve_ty_in_work(&mut work_tys, root_ty, tiers.0.as_slice(), &mut bindings.0, 0)
        }).expect("borrow_linear: could not reserve scratch for DropWith resolution")
    }
}

/// The ADT keys `t` names in owned positions (`through`: behind references and pointers too),
/// pushed onto `out` once each.
fn adts_in(
    tys: tc::PTys<'_>,
    t: tc::PTy,
    through: bool,
    stack: &mut Vec<tc::PTy>,
    out: &mut Vec<tc::ItemKey>,
    steps: &mut usize,
) -> Result<(), ()> using alloc: Alloc<'_> {
    stack.clear();
    stack.push(t);
    while let Some(t) = stack.pop() {
        *steps += 1;
        if *steps > MOST_STEPS {
            return Err(());
        }
        match tys.node(t) {
            Ok(tc::PNode::Adt(k, args)) => {
                if !out.contains(&k) {
                    out.push(k);
                }
                stack.extend_from_slice(tys.list(args).map_err(|_| ())?);
            }
            Ok(N::Tuple(l) | N::Record(_, l) | N::Union(l)) => stack.extend_from_slice(tys.list(l).map_err(|_| ())?),
            Ok(tc::PNode::Array(e, _) | tc::PNode::Slice(e) | tc::PNode::Pat(e, _)) => stack.push(e),
            Ok(tc::PNode::Ref(_, e) | tc::PNode::Ptr(_, e)) if through => stack.push(e),
            Ok(N::Bool | N::Char | N::Int(_) | N::Uint(_) | N::Float(_) | N::Str | N::Never
                | N::OutRef(_) | N::FnDef(..) | N::Closure { .. } | N::Future(..)
                | N::Coroutine { .. } | N::Alias { .. } | N::Opaque(..) | N::Infer | N::Error
                | N::ConstValue { .. } | N::ConstParam(_) | N::Dynamic(_) | N::ExTrait(..)
                | N::ExProj { .. } | N::ExAuto(_) | N::Foreign(_)
                | N::FnPtr(..) | N::Ref(..) | N::Ptr(..) | N::Param(_)) => {}
            Err(_) => return Err(()),
        }
    }
    Ok(())
}

/// What `t` (a field's type, in the store's table) holds, under the summaries so far.
fn ty_holds(s: &Summaries<'_>, tys: tc::PTys<'_>, t: tc::PTy, depth: u32, unknown: &mut bool) -> Holds {
    if depth > 64 {
        *unknown = true;
        return Holds::default();
    }
    let mut h = Holds::default();
    match tys.node(t) {
        Ok(tc::PNode::Param(i)) if i < 64 => {
            h.args = 1u64 << i;
            h.args_m = 1u64 << i;
        }
        Ok(tc::PNode::Param(_)) => *unknown = true,
        Ok(tc::PNode::Adt(k, args)) => {
            // Not reached, or its head not made: no answer, never "holds nothing".
            let Some(n) = s.node(k).filter(|n| n.variants.is_some()) else {
                *unknown = true;
                return h;
            };
            let a = n.adt;
            h.fixed |= match a.mark {
                Mark::None => 0,
                Mark::Linear => HOLDS_LINEAR,
                Mark::MustHandle => HOLDS_MUST_HANDLE,
            } | a.holds.fixed;
            let args = tys.list(args).unwrap_or(&[]);
            for (j, &arg) in args.iter().enumerate().take(64) {
                let bit = 1u64 << j;
                if (a.holds.args | a.holds.args_m) & bit == 0 {
                    continue;
                }
                let mut sub = ty_holds(s, tys, arg, depth + 1, unknown);
                if a.holds.args & bit == 0 {
                    sub = sub.without_linear();
                }
                h = h.union(if a.holds.args_m & bit != 0 { sub } else { sub.without_must_handle() });
            }
        }
        Ok(N::Tuple(l) | N::Record(_, l) | N::Union(l)) => {
            for &e in tys.list(l).unwrap_or(&[]) {
                h = h.union(ty_holds(s, tys, e, depth + 1, unknown));
            }
        }
        Ok(tc::PNode::Array(e, _) | tc::PNode::Slice(e) | tc::PNode::Pat(e, _)) => h = ty_holds(s, tys, e, depth + 1, unknown),
        Ok(N::Bool | N::Char | N::Int(_) | N::Uint(_) | N::Float(_) | N::Str | N::Never
            | N::OutRef(_) | N::FnDef(..) | N::Closure { .. } | N::Future(..)
            | N::Coroutine { .. } | N::Alias { .. } | N::Opaque(..) | N::Infer | N::Error
            | N::ConstValue { .. } | N::ConstParam(_) | N::Dynamic(_) | N::ExTrait(..)
            | N::ExProj { .. } | N::ExAuto(_) | N::Foreign(_)
            | N::FnPtr(..) | N::Ref(..) | N::Ptr(..)) => {}
        Err(_) => *unknown = true,
    }
    h
}

fn holds_digest(h: &mut StableHasher, x: Holds) {
    h.tag(x.fixed);
    h.u64(x.args);
    h.u64(x.args_m);
}

/// The summaries of every ADT the body reaches and its callees' kinds: the ADTs of its
/// expression and pattern types, made and summarised. `Err`: a fact not read (the body is not
/// checked). `Ok(None)`: the body names no marked type at all (its reads filed). The check's
/// place rows add theirs later ([`check_body`], `Prepared::cover`).
fn summaries<'n, 'a, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    body: &Body<'n>,
    done: &tc::Checked<'_>,
    facts: &BorrowFacts<'_>,
    langs: BorrowLangs,
    reads: &mut Covariant<'a, Vec<Read>>,
) -> Result<Option<Gather<'a>>, FactUnread> using alloc: Alloc<'a> {
    let owner_head = r.store.fns.get(&body.owner);
    let owner_consumes = owner_head.is_some_and(|f| f.qualifiers.consumes());
    let owner_linear_params = owner_head.map_or(0, |f| f.linear_type_params);
    let owner_consumes_params = owner_head.map_or(0, |f| f.consumes_params);
    let mut g = Gather {
        s: Summaries {
            nodes: Covariant::new(Vec::new(), alloc),
            index: Covariant::new(Vec::new(), alloc),
            variants: Covariant::new(Vec::new(), alloc),
            fields: Covariant::new(Vec::new(), alloc),
            callees: Covariant::new(Vec::new(), alloc),
            drop_with_impls: Covariant::new(Vec::new(), alloc),
            drop_with_patterns: Covariant::new(Vec::new(), alloc),
            consumes: owner_consumes,
            linear_params: owner_linear_params,
            consumes_params: owner_consumes_params,
        },
        keys: Covariant::new(Vec::new(), alloc),
        stack: Covariant::new(Vec::new(), alloc),
        steps: 0,
        cursor: 0,
        any_mark: owner_linear_params != 0,
        unmade: None,
        soft_from: usize::MAX,
        owner: body.owner,
    };
    // Each distinct type once: the walk's step bound counts types, not their uses.
    let mut seen = guard(Vec::new(), alloc);
    seen.0.extend_from_iter(done.expr_ty.iter().chain(done.pat_ty.iter()).copied());
    seen.0.sort_unstable();
    dedup_sorted(&mut seen.0);
    let tys = done.types.view();
    for &t in seen.0.iter() {
        g.reach(tys, t)?;
    }
    g.make(r, langs)?;
    if !g.any_mark {
        // Read all the same: a mark added to any reached ADT changes its answer (rule 21).
        with alloc = reads.get().1 { file_reads(&g.s, reads) };
        return Ok(None);
    }
    if let Some(why) = g.unmade.take() {
        return Err(why);
    }
    // Then the ADTs reached only behind a reference or a pointer (`R` of `r: &R`), each made
    // where it can be: the lowering copies one out into an owned temporary (`r.n()` with
    // `n(self)` and `R: Copy`), and that row asks it. One whose head cannot be made, or past
    // the bounds, has no answer: asked, it is `LinearUngathered` by name; never asked (a row
    // behind a reference is not), it refuses nothing (it costs its making and its read row).
    g.soft_from = g.keys.len();
    let mut within = true;
    for &t in seen.0.iter() {
        if g.reach_through(tys, t).is_err() {
            within = false;
            break;
        }
    }
    let store_tys = r.store.tys.view();
    for i in 0..g.s.fields.len() {
        if !within {
            break;
        }
        let t = g.s.fields[i].0;
        within = g.reach_through(store_tys, t).is_ok();
    }
    g.make(r, langs)?;
    // Reuse the borrow pass's explicit Drop answer. The linear walk also reaches
    // nested field types without a place row. Ask the same whole-program trait
    // bucket for those, never structural needs_drop or an inherent method name.
    for (i, n) in g.s.nodes.iter_mut().enumerate() {
        if n.inert || n.adt.boxed || n.adt.holder || n.adt.mark == Mark::Linear || langs.drop.is_none() {
            continue;
        }
        let has_drop = match facts.adts.binary_search_by_key(&n.key.0, |&(k, _)| k) {
            Ok(j) => facts.adts[j].1.drop_impl,
            Err(_) => match super::has_impl(r, langs.drop, n.key) {
                Ok(found) => found,
                Err(_) if i >= g.soft_from => {
                    n.variants = None;
                    continue;
                }
                Err(why) => return Err(FactUnread::Impls { adt: n.key, fact: "Drop", why }),
            },
        };
        if !has_drop {
            continue;
        }
        let has_drop_with = match langs.drop_with {
            None => false,
            Some(tr) => match super::has_impl(r, Some(tr), n.key) {
                Ok(found) => found,
                Err(_) if i >= g.soft_from => {
                    n.variants = None;
                    continue;
                }
                Err(why) => return Err(FactUnread::Impls { adt: n.key, fact: "DropWith", why }),
            },
        };
        n.adt.drop_boundary = LinearAdt::drop_boundary(n.adt.mark, has_drop, has_drop_with);
    }
    g.solve(r.store.tys.view())?;
    // Gather `DropWith<C>` impl patterns for every reached ADT and 2-tuple so `check_linear` can
    // resolve contextual teardown via `blaze_typeck::rules::drop_with::resolve_drop_with_context`.
    if let Some(dw_tr) = langs.drop_with {
        let mut shapes = Covariant::new(Vec::with_capacity(g.s.nodes.len() + 4), alloc);
        for n in g.s.nodes.iter() {
            shapes.push(tc::Shape::Adt(n.key));
        }
        shapes.push(tc::Shape::Tuple(2));
        shapes.push(tc::Shape::Array);
        for &t in seen.0.iter() {
            let Ok(tc::PNode::Tuple(l)) = tys.node(t) else { continue };
            let Ok(sl) = tys.list(l) else { continue };
            if let Ok(arity) = u32::try_from(sl.len()) {
                shapes.push(tc::Shape::Tuple(arity));
            }
        }
        shapes.sort_unstable();
        dedup_sorted(&mut shapes);
        for &shape in shapes.iter() {
            if let Some(impl_keys) = super::answer_impls(r, dw_tr, shape) {
                let start = g.s.drop_with_patterns.len() as u32;
                let store_tys = r.store.tys.view();
                for &imp in impl_keys.iter() {
                    if let Some(h) = r.store.impls.get(&imp).filter(|h| h.trait_ == Some(dw_tr)) {
                        let clauses = r.store.preds.get(&imp).map_or(&[][..], |p| p.clauses.as_slice());
                        if let Some(pat) = drop_with::extract_pattern(
                            dw_tr,
                            store_tys,
                            h.generics,
                            h.self_ty,
                            h.trait_args,
                            clauses,
                        ) {
                            g.s.drop_with_patterns.push(pat);
                        }
                    }
                }
                let count = (g.s.drop_with_patterns.len() as u32) - start;
                if count > 0 {
                    g.s.drop_with_impls.push((shape, start, count));
                }
            }
        }
        g.s.drop_with_impls.sort_unstable_by_key(|&(sh, _, _)| sh);
    }
    with alloc = reads.get().1 { file_reads(&g.s, reads) };
    let some_variant = r.index.lang("Some").map(checker_of);
    let mut desugar_containers = Covariant::new(Vec::new(), alloc);
    for lang in [
        "Try",
        "From",
        "future_trait",
        "fn",
        "fn_mut",
        "fn_once",
        "async_fn",
        "async_fn_mut",
        "async_fn_once",
        "deref",
        "deref_mut",
        "index",
        "index_mut",
    ] {
        if let Some(lib) = r.index.lang(lang) {
            desugar_containers.push(checker_of(lib));
        }
    }
    for lang in ["branch", "from_output", "from_residual", "from_yeet", "from", "into_future", "poll"] {
        if let Some(lib) = r.index.lang(lang) {
            desugar_containers.push(checker_of(lib));
            if let Some((owner, name)) = r.names.member_owner(lib) {
                let owner_ck = checker_of(owner);
                desugar_containers.push(owner_ck);
                desugar_containers.push(member_key_of(owner_ck, MemberKind::Fn, name));
            }
        }
    }
    for &k in done.callees.column::<1>().iter() {
        if g.s.callees.iter().any(|&(x, _)| x == k) {
            continue;
        }
        let c = callee_kind(r, langs, some_variant, desugar_containers.as_slice(), k, alloc)?;
        if c != Callee::Plain {
            g.s.callees.push((k, c));
        }
    }
    g.s.callees.sort_unstable_by_key(|&(k, _)| k);
    Ok(Some(g))
}

/// One body's gathering: the ADTs reached so far (in owned positions), each made once and
/// summarised, and the walk's state. Grown by [`Gather::reach`] then [`Gather::make`], solved
/// by [`Gather::solve`]; its summaries answer the check ([`LinearFacts`]).
struct Gather<'a> {
    s: Summaries<'a>,
    /// Every ADT reached, in order; `keys[i]` is `s.nodes[i]` once made.
    keys: Covariant<'a, Vec<tc::ItemKey>>,
    stack: Covariant<'a, Vec<tc::PTy>>,
    steps: usize,
    /// The first key not yet made.
    cursor: usize,
    /// A made ADT carries a mark (`#[blaze::holds]` included).
    any_mark: bool,
    /// The first reached ADT whose head was not made (an owned one's: those are asked).
    unmade: Option<FactUnread>,
    /// The keys from here on were reached only behind a reference or a pointer: made where
    /// they can be, no answer where not (`summaries`); `usize::MAX` while none is.
    soft_from: usize,
    owner: tc::ItemKey,
}

impl<'a> Gather<'a> {
    /// The ADTs in owned positions of `t` (a type of `tys`) reached.
    fn reach(&mut self, tys: tc::PTys<'_>, t: tc::PTy) -> Result<(), FactUnread> using alloc: Alloc<'_> {
        let owner = self.owner;
        adts_in(tys, t, false, &mut self.stack, &mut self.keys, &mut self.steps)
            .map_err(|()| FactUnread::Bound { item: owner, what: "the linearity check's walk of the body's types", most: MOST_STEPS as u32 })
    }

    /// The ADTs anywhere in `t`, behind references and pointers too, reached. `Err`: the walk's
    /// bound (the ADTs it did not reach have no answer).
    fn reach_through(&mut self, tys: tc::PTys<'_>, t: tc::PTy) -> Result<(), ()> using alloc: Alloc<'_> {
        adts_in(tys, t, true, &mut self.stack, &mut self.keys, &mut self.steps)
    }

    /// Each reached ADT not yet made, made and summarised, its fields' ADTs reached in turn. An
    /// owned one whose head cannot be made is a node with no answer, the first one kept in
    /// `unmade`; one past `soft_from` is a node with no answer and nothing more, and past the
    /// bounds the rest are not made (no answer either).
    fn make<'n, S: NamesSource<'n>>(
        &mut self,
        r: &mut Records<'_, 'n, S>,
        langs: BorrowLangs,
    ) -> Result<(), FactUnread> using alloc: Alloc<'_> {
        while let Some(&key) = self.keys.as_slice().get(self.cursor) {
            let soft = self.cursor >= self.soft_from;
            self.cursor += 1;
            if self.keys.len() > MOST_ADTS {
                if soft {
                    self.keys.truncate(self.cursor - 1);
                    break;
                }
                return Err(FactUnread::Bound { item: self.owner, what: "the ADTs the linearity check reaches", most: MOST_ADTS as u32 });
            }
            if !r.store.adts.contains_key(&key) {
                let made = match r.keys.library_in(r.names, key) {
                    Some(lib) => super::ensure_fact(r, key, Want::Adt(lib), "an ADT the linearity check reaches"),
                    None => Err(FactUnread::Unmade { item: key, why: AdtUnmade::NoLibraryKey, what: "an ADT the linearity check reaches" }),
                };
                if let Err(why) = made {
                    if !soft && self.unmade.is_none() {
                        self.unmade = Some(why);
                    }
                    self.s.nodes.push(Node { key, adt: unmarked(), variants: None, inert: true });
                    continue;
                }
            }
            let Some(row) = r.store.adts.get(&key) else {
                if !soft && self.unmade.is_none() {
                    self.unmade = Some(FactUnread::Unmade { item: key, why: AdtUnmade::NoRow, what: "an ADT the linearity check reaches" });
                }
                self.s.nodes.push(Node { key, adt: unmarked(), variants: None, inert: true });
                continue;
            };
            let s = &mut self.s;
            let marks = row.linear;
            let mark = if marks.linear() {
                Mark::Linear
            } else if marks.must_handle() {
                Mark::MustHandle
            } else {
                Mark::None
            };
            self.any_mark |= mark != Mark::None || marks.holds();
            let boxed = langs.owned_box == Some(key);
            let inert = row.kind == tc::AdtKind::Union || langs.manually_drop == Some(key) || langs.phantom_data == Some(key);
            let is_enum = row.kind == tc::AdtKind::Enum;
            let start = s.variants.len() as u32;
            let field_start = s.fields.len() as u32;
            for v in row.variants.iter() {
                let Some(fs) = row.fields.get(v.fields.range()) else {
                    return Err(FactUnread::Malformed { item: key, what: "a variant's fields, past the ADT's field rows (the linearity summaries)" });
                };
                s.variants.push((s.fields.len() as u32, fs.len() as u32));
                for f in fs {
                    s.fields.push((f.ty, Holds::default()));
                }
            }
            let variants = (start, row.variants.len() as u32);
            let holds = if boxed { Holds { fixed: 0, args: 1, args_m: 1 } } else { Holds::default() };
            let adt = LinearAdt { mark, drop_boundary: false, holds, is_enum, variants: variants.1, boxed, holder: marks.holds() };
            s.nodes.push(Node { key, adt, variants: Some(variants), inert });
            if inert || boxed {
                // `Box`'s argument is reached through the body's own types; its fields are not.
                continue;
            }
            let tys = r.store.tys.view();
            for i in field_start..self.s.fields.len() as u32 {
                let t = self.s.fields[i as usize].0;
                if !soft {
                    self.reach(tys, t)?;
                } else if self.reach_through(tys, t).is_err() {
                    // Past the walk's bound: the ADTs not reached have no answer.
                    break;
                }
            }
        }
        Ok(())
    }

    /// The index over every node made, then the least fixed point: every new summary starts
    /// holding nothing, and each round adds what its fields hold under the last round's
    /// summaries (a node solved before holds the same: its fields reach only nodes made with
    /// it). `tys`: the store's table, where the fields' types are.
    fn solve(&mut self, tys: tc::PTys<'_>) -> Result<(), FactUnread> using alloc: Alloc<'_> {
        let s = &mut self.s;
        s.index.clear();
        for (i, n) in s.nodes.iter().enumerate() {
            s.index.push((n.key, i as u32));
        }
        s.index.sort_unstable_by_key(|&(k, _)| k);
        let mut unknown = false;
        let mut rounds = 0usize;
        loop {
            rounds += 1;
            if rounds > MOST_ROUNDS {
                return Err(FactUnread::Bound { item: self.owner, what: "the rounds of the linearity summaries' fixed point", most: MOST_ROUNDS as u32 });
            }
            let mut changed = false;
            for i in 0..s.nodes.len() {
                let n = &s.nodes[i];
                let Some((vs, vn)) = n.variants else { continue };
                if n.inert || n.adt.boxed {
                    continue;
                }
                let is_struct = !n.adt.is_enum;
                let drop_boundary = n.adt.drop_boundary;
                let mut whole = if n.adt.holder { Holds::ALL_ARGS } else { Holds::default() };
                // A field of this node not read: the body's refusal for an owned node; for one
                // reached only behind a reference, the node has no answer (asked, it is
                // `LinearUngathered`), and the nodes that hold it lose theirs next round.
                let mut here_unknown = false;
                for v in vs..vs + vn {
                    let (fs, fnn) = s.variants[v as usize];
                    for f in fs..fs + fnn {
                        let t = s.fields[f as usize].0;
                        let mut h = ty_holds(s, tys, t, 0, &mut here_unknown);
                        if is_struct {
                            h = h.without_must_handle();
                        }
                        if drop_boundary {
                            h = h.without_linear();
                        }
                        let old = s.fields[f as usize].1;
                        let new = old.union(h);
                        if new != old {
                            s.fields[f as usize].1 = new;
                            changed = true;
                        }
                        whole = whole.union(new);
                    }
                }
                if here_unknown {
                    if i >= self.soft_from {
                        s.nodes[i].variants = None;
                        changed = true;
                        continue;
                    }
                    unknown = true;
                }
                let old = s.nodes[i].adt.holds;
                let new = old.union(whole);
                if new != old {
                    s.nodes[i].adt.holds = new;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        if unknown {
            return Err(FactUnread::Bound { item: self.owner, what: "a field type the linearity summaries could not read (a parameter past 64, a node, or nesting past 64)", most: 64 });
        }
        Ok(())
    }
}

/// The kinds `fixed` (`HOLDS_LINEAR`, `HOLDS_MUST_HANDLE`) names, as the dump writes them.
fn held_word(fixed: u8) -> &'static str {
    match (fixed & HOLDS_LINEAR != 0, fixed & HOLDS_MUST_HANDLE != 0) {
        (false, false) => "-",
        (true, false) => "L",
        (false, true) => "M",
        (true, true) => "LM",
    }
}

/// The marked types the body reaches and the types that HOLD one, into `w` (the borrow
/// check's `check_borrows_shown` sink): one line per such ADT, `marked <path>: mark <linear |
/// must_handle | ->, holds <L|M|LM|->`, then why it holds: `#[blaze::holds]` (its type
/// arguments), and each field that holds as `v<variant>.f<field>` with what it holds and the
/// first marked or holding ADT its type names (`via v0.f2 L (blaze_std::fs::txn::Txn)`), or
/// `args <bits>` for a field that holds a type parameter. An ADT with no answer (head not made)
/// is `unread <path>`.
fn show_marked<'n, 'a, S: NamesSource<'n>>(w: &mut (dyn core::fmt::Write + '_), r: &Records<'_, 'n, S>, s: &Summaries<'_>, alloc: Alloc<'a>) -> core::fmt::Result {
    writeln!(w, "linear marks of the types the body reaches ({} ADTs):", s.nodes.len())?;
    let tys = r.store.tys.view();
    let mut stack = guard(Vec::new(), alloc);
    let mut keys = guard(Vec::new(), alloc);
    for n in s.nodes.iter() {
        let Some((vs, vn)) = n.variants else {
            writeln!(w, "  unread {}", ItemShown::of_in(r.names, &*r.keys, &*r.store, n.key))?;
            continue;
        };
        let held = n.adt.holds.fixed;
        if n.adt.mark == Mark::None && n.adt.holds == Holds::default() && !n.adt.holder {
            continue;
        }
        let mark = match n.adt.mark {
            Mark::None => "-",
            Mark::Linear => "linear",
            Mark::MustHandle => "must_handle",
        };
        write!(w, "  marked {}: mark {mark}, holds {}", ItemShown::of_in(r.names, &*r.keys, &*r.store, n.key), held_word(held))?;
        if n.adt.holder {
            write!(w, ", #[blaze::holds] (its type arguments)")?;
        }
        for v in vs..vs + vn {
            let (fs, fnn) = s.variants[v as usize];
            for f in fs..fs + fnn {
                let (t, h) = s.fields[f as usize];
                if h == Holds::default() {
                    continue;
                }
                write!(w, ", via v{}.f{}", v - vs, f - fs)?;
                if h.fixed != 0 {
                    write!(w, " {}", held_word(h.fixed))?;
                }
                if h.args != 0 {
                    write!(w, " args {:#x}", h.args)?;
                }
                if h.args_m != 0 {
                    write!(w, " must_handle args {:#x}", h.args_m)?;
                }
                keys.0.clear();
                let mut steps = 0usize;
                let reached = with alloc = alloc {
                    adts_in(tys, t, false, &mut stack.0, &mut keys.0, &mut steps)
                };
                if reached.is_err() {
                    continue;
                }
                if let Some(k) = keys.0.iter().copied().find(|&k| s.node(k).is_some_and(|m| m.adt.mark != Mark::None || m.adt.holds.fixed != 0)) {
                    write!(w, " ({})", ItemShown::of_in(r.names, &*r.keys, &*r.store, k))?;
                }
            }
        }
        writeln!(w)?;
    }
    Ok(())
}

/// One `BorrowAdt` read per reached ADT, detail [`LINEAR_DETAIL`]: its summary's digest, or no
/// answer for an ADT whose head was not made.
fn file_reads(s: &Summaries<'_>, reads: &mut Vec<Read>) using alloc: Alloc<'_> {
    for n in s.nodes.iter() {
        let fact = Fact { kind: FactKind::BorrowAdt, key: n.key.0, detail: LINEAR_DETAIL };
        let Some((vs, vn)) = n.variants else {
            reads.push(Read { fact, answer: None });
            continue;
        };
        let mut h = StableHasher::new(LINEAR_DOMAIN);
        h.tag(n.adt.mark as u8);
        h.tag(u8::from(n.adt.drop_boundary));
        h.tag(u8::from(n.adt.boxed) | u8::from(n.adt.holder) << 1 | u8::from(n.inert) << 2 | u8::from(n.adt.is_enum) << 3);
        holds_digest(&mut h, n.adt.holds);
        h.u32(vn);
        for v in vs..vs + vn {
            let (fs, fnn) = s.variants[v as usize];
            h.u32(fnn);
            for f in fs..fs + fnn {
                holds_digest(&mut h, s.fields[f as usize].1);
            }
        }
        reads.push(Read { fact, answer: Some(h.finish()) });
        let dw_pats = s.drop_with_for(tc::Shape::Adt(n.key));
        let mut dh = StableHasher::new(DROP_WITH_DOMAIN);
        dh.u32(dw_pats.len() as u32);
        for p in dw_pats {
            dh.u32(p.generics);
            dh.u32(p.self_ty.0);
            dh.u32(p.ctx_ty.0);
            for d in p.delegates {
                dh.u32(d.map_or(u32::MAX, |t| t.0));
            }
        }
        reads.push(Read {
            fact: Fact { kind: FactKind::BorrowAdt, key: n.key.0, detail: DROP_WITH_DETAIL },
            answer: Some(dh.finish()),
        });
    }
}

fn unmarked() -> LinearAdt {
    LinearAdt { mark: Mark::None, drop_boundary: false, holds: Holds::default(), is_enum: false, variants: 0, boxed: false, holder: false }
}

/// Bitmask of generic parameter indices (`0..64`) appearing in owned or `&mut`/`*mut` positions
/// within `ty` (stopping at shared references `&T` / `*const T`, `PhantomData`, `ManuallyDrop`,
/// and `fn` pointers). Bounded by [`MOST_STEPS`] (rule 18).
fn owned_or_mut_params(
    tys: tc::PTys<'_>,
    langs: BorrowLangs,
    ty: tc::PTy,
    stack: &mut Vec<tc::PTy>,
) -> u64 using alloc: Alloc<'_> {
    stack.clear();
    stack.push(ty);
    let mut mask = 0u64;
    let mut steps = 0usize;
    while let Some(cur) = stack.pop() {
        steps += 1;
        if steps > MOST_STEPS {
            return u64::MAX;
        }
        match tys.node(cur) {
            Ok(tc::PNode::Param(i)) if i < 64 => mask |= 1u64 << i,
            Ok(tc::PNode::Ref(tc::Mutbl::Not, _) | tc::PNode::Ptr(tc::Mutbl::Not, _) | tc::PNode::FnPtr(..)) => {}
            Ok(tc::PNode::Ref(tc::Mutbl::Mut, inner) | tc::PNode::Ptr(tc::Mutbl::Mut, inner)) => stack.push(inner),
            Ok(tc::PNode::Adt(adt_k, args)) => {
                if langs.phantom_data == Some(adt_k) || langs.manually_drop == Some(adt_k) {
                    continue;
                }
                if let Ok(list) = tys.list(args) {
                    stack.extend_from_slice(list);
                }
            }
            Ok(N::Tuple(l) | N::Record(_, l) | N::Union(l)) => {
                if let Ok(list) = tys.list(l) {
                    stack.extend_from_slice(list);
                }
            }
            Ok(tc::PNode::Array(e, _) | tc::PNode::Slice(e) | tc::PNode::Pat(e, _)) => stack.push(e),
            Ok(N::Bool | N::Char | N::Int(_) | N::Uint(_) | N::Float(_) | N::Str | N::Never
                | N::OutRef(_) | N::FnDef(..) | N::Closure { .. } | N::Future(..)
                | N::Coroutine { .. } | N::Alias { .. } | N::Opaque(..) | N::Infer | N::Error
                | N::ConstValue { .. } | N::ConstParam(_) | N::Dynamic(_) | N::ExTrait(..)
                | N::ExProj { .. } | N::ExAuto(_) | N::Foreign(_)
                | N::Param(_)) | Err(_) => {}
        }
    }
    mask
}

/// What callee `k` does to a marked value it is given by value or behind `&mut`, computed
/// purely from its head record (zero hand-kept allow-tables; linear.md rule 4 / M5):
/// - `Forgets` for `core::mem::forget`, `core::mem::drop`, `ManuallyDrop::new`, `Box::leak`;
/// - `Discriminates` for `Option::is_none` / `Option::is_some` (control-flow narrowing);
/// - `Plain` for tuple constructors, syntax-desugaring lang trait methods (`?`, `.await`,
///   `Fn*`, `DerefMut`, `IndexMut`), `#[blaze::consumes]` functions, and non-generic functions;
/// - `Generic { unmarked_input_params }` for any generic function whose non-`#[blaze::consumes]`
///   inputs reference type parameters lacking `#[blaze::linear]` in owned or `&mut`/`*mut`
///   positions.
fn callee_kind<'n, 'a, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    langs: BorrowLangs,
    some_variant: Option<tc::ItemKey>,
    desugar_containers: &[tc::ItemKey],
    k: tc::ItemKey,
    alloc: Alloc<'a>,
) -> Result<Callee, FactUnread> {
    if r.store.ctors.contains_key(&k) {
        return Ok(Callee::Plain);
    }
    if matches!(ItemShown::of(r.names, &*r.keys, k).path(), Some("core::mem::forget" | "core::mem::drop")) {
        return Ok(Callee::Forgets);
    }
    if let Some(Origin::Member { container, kind, name }) = r.keys.origin(k) {
        let (container, kind) = (*container, *kind);
        let name: &str = name;
        if desugar_containers.contains(&container) || desugar_containers.contains(&k) {
            return Ok(Callee::Plain);
        }
        let into = name == "into";
        let leak = name == "leak";
        let new = name == "new";
        let tests = match name {
            "is_none" => Some(true),
            "is_some" => Some(false),
            _ => None,
        };
        if kind == MemberKind::Fn {
            // `core::convert::Into::into` is the blanket forwarder to `From::from` (which carries
            // `#[lang = "From"]` / `#[lang = "from"]`, whereas `Into` has no `#[lang]` attribute).
            if into && matches!(ItemShown::of(r.names, &*r.keys, container).path(), Some("core::convert::Into")) {
                return Ok(Callee::Plain);
            }
            if !crate::front2::heads::is_trait_container(r.names, r.keys, r.store, container) {
                if !r.store.impls.contains_key(&container) {
                    let lib = r.keys.library_in(r.names, container);
                    if let Some(lib) = lib.filter(|&id| r.names.kind_of_item(id) == Some(blaze_surface::ItemKind::Impl)) {
                        super::ensure_fact(r, container, Want::Impl(lib), "the impl of a callee the linearity check classifies")?;
                    }
                }
                if let Some(imp) = r.store.impls.get(&container) {
                    if let Some(tr) = imp.trait_ {
                        if desugar_containers.contains(&tr)
                            || (into && matches!(ItemShown::of(r.names, &*r.keys, tr).path(), Some("core::convert::Into")))
                        {
                            return Ok(Callee::Plain);
                        }
                    } else if let Ok(tc::PNode::Adt(self_adt, _)) = r.store.tys.view().node(imp.self_ty) {
                        if (leak && langs.owned_box == Some(self_adt)) || (new && langs.manually_drop == Some(self_adt)) {
                            return Ok(Callee::Forgets);
                        }
                        if let (Some(none_if_true), Some(some)) = (tests, some_variant) {
                            if !r.store.adts.contains_key(&self_adt) {
                                if let Some(lib) = r.keys.library_in(r.names, self_adt) {
                                    super::ensure_fact(r, self_adt, Want::Adt(lib), "the self type of a callee the linearity check classifies")?;
                                }
                            }
                            let pos = r.store.adts.get(&self_adt).filter(|row| row.variants.len() == 2)
                                .and_then(|row| row.variants.iter().position(|x| x.key == some));
                            if let Some(s) = pos {
                                let (s, n) = (s as u32, 1 - s as u32);
                                return Ok(if none_if_true {
                                    Callee::Discriminates { on_true: n, on_false: s }
                                } else {
                                    Callee::Discriminates { on_true: s, on_false: n }
                                });
                            }
                        }
                    }
                }
            }
        }
    }
    let Some(f) = r.store.fns.get(&k) else {
        return Ok(Callee::Plain);
    };
    if f.qualifiers.consumes() || f.parent + f.own == 0 {
        return Ok(Callee::Plain);
    }
    let tys = r.store.tys.view();
    let mut stack = guard(Vec::new(), alloc);
    let mut used_in_input = 0u64;
    for (inp_idx, &inp_ty) in f.inputs.iter().enumerate() {
        if inp_idx < 64 && (f.consumes_params & (1u64 << inp_idx)) != 0 {
            continue;
        }
        used_in_input |= with alloc = alloc {
            owned_or_mut_params(tys, langs, inp_ty, &mut stack.0)
        };
    }
    let unmarked = used_in_input & !f.linear_type_params;
    if unmarked != 0 {
        Ok(Callee::Generic { unmarked_input_params: unmarked })
    } else {
        Ok(Callee::Plain)
    }
}

fn words(kind: LinearKind, must_handle: bool) -> &'static str {
    match (kind, must_handle) {
        (LinearKind::Dropped, false) => {
            "a linear value is dropped here (its scope, a temporary, an overwrite's old value or an early exit such as `?` ends while it is live); it must be consumed (a `#[blaze::consumes]` method of its type), returned, or implement `DropWith<C>` with a unique live context binding in scope"
        }
        (LinearKind::Dropped, true) => {
            "a must-handle error is dropped here; propagate it (`?`, `return Err(e)`), match it by variant, or give it to `bstd::error::ignored`"
        }
        (LinearKind::Overwritten, _) => "a value is overwritten while it holds a linear or must-handle value: the old value is dropped; consume it first",
        (LinearKind::BehindRef, _) => {
            "a value holding a linear or must-handle value is written or dropped behind a reference: the old value is dropped where the check cannot follow it"
        }
        (LinearKind::Forgotten, _) => {
            "a linear or must-handle value is given to `mem::forget`, `mem::drop`, `ManuallyDrop::new` or `Box::leak`, which drop or leak it on purpose; consume it"
        }
        (LinearKind::Discarded, _) => {
            "a linear or must-handle value is given to a callee that may drop it without returning it; consume it explicitly or pass it to a `#[blaze::linear]`-admitting function (linear.md rule 4)"
        }
        (LinearKind::GenericSink, _) => {
            "a linear or must-handle value is passed to a generic function whose type parameter lacks `#[blaze::linear]`, which may drop it without returning it; mark the type parameter `#[blaze::linear]` or the value parameter `#[blaze::consumes]`, or consume it here (linear.md rule 4)"
        }
        (LinearKind::CopyMarked, _) => {
            "a linear or must-handle type is `Copy`: each read of it makes a second value, where nothing is moved, so no check can hold it to being ended once (`return Err(E::A)` leaves a copy behind); remove `Copy` (and a derived `Clone`, if nothing needs it) from the type's definition (linear.md \"Copy\")"
        }
        (LinearKind::HeldByFnClosure, _) => {
            "a linear or must-handle value is captured by value into an `Fn`/`FnMut` closure: its body reaches the value through `&self` and cannot consume it, so the closure's drop drops it; move it in an `FnOnce` closure that consumes it, or capture it by reference (linear.md rule 8)"
        }
        (LinearKind::InCoroutine, _) => {
            "a linear value is live at this `.await`: the future may be dropped here, where no code of the body runs to consume it (linear.md rule 5); consume it before the `.await`"
        }
        (LinearKind::InAsyncBlock, _) => {
            "a linear or must-handle value is named in an `async` closure: its body is not checked for linearity yet, so this is refused (an `async` block is checked as its own flow)"
        }
        (LinearKind::FromConst, _) => "a linear or must-handle value is read from a `const` or `static`, or made by an inline `const { .. }` block: each evaluation is a new value no code consumes",
        (LinearKind::DropWithMissing, _) => {
            "a linear `DropWith` value is dropped here with no matching live lexical context binding in scope (missing); bring a unique context binding into scope or consume it explicitly"
        }
        (LinearKind::DropWithAmbiguous, _) => {
            "a linear `DropWith` value is dropped here with multiple matching live lexical context bindings in scope (ambiguous); use distinct lifetime brands or consume it explicitly"
        }
        (LinearKind::DropWithBlockedByBorrow, _) => {
            "a linear `DropWith` value is dropped here, but its sole matching context binding is blocked by an active borrow; end the borrow before the value drops or consume it explicitly"
        }
        (LinearKind::DropWithUninitialized, _) => {
            "a linear `DropWith` value is dropped here, but its sole matching context binding is uninitialized or moved out; keep the context initialized until after the value drops or consume it explicitly"
        }
    }
}

/// The linearity check of the body's own flow and of each closure naming a marked value, filed
/// into `verdict`: its findings as `linear` and `must_handle`, or the one reason it did not run
/// to its end as the refusal. Nothing when the gathered facts already refuse the body (the
/// caller files that refusal next) or the body names no marked type. `show` (the borrow
/// check's `check_borrows_shown`): each flow's rows and their bits per statement, as the pass
/// saw them (linear.rs `Pass::show_rows`).
#[expect(clippy::too_many_arguments, reason = "the records, the body and its types, the gathered facts and lang items, the three outputs and the allocator")]
pub(super) fn check_body<'n, 'a, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    body: &Body<'n>,
    done: &tc::Checked<'_>,
    facts: &BorrowFacts<'a>,
    langs: BorrowLangs,
    reads: &mut Covariant<'a, Vec<Read>>,
    verdict: &mut BorrowVerdict<'a>,
    show: Option<&mut (dyn core::fmt::Write + '_)>,
    alloc: Alloc<'a>,
) {
    if !facts.unknown().is_empty() || facts.unread().is_some() {
        return;
    }
    let gathered = with alloc = alloc {
        summaries(r, body, done, facts, langs, reads)
    };
    let s = match gathered {
        Ok(Some(g)) => g.s,
        Ok(None) => return,
        Err(why) => {
            if verdict.refused.is_none() {
                verdict.refused = Some(BorrowRefused::FactUnread(why));
            }
            return;
        }
    };
    let mut show = show;
    if let Some(w) = show.as_deref_mut() {
        // The dump is a view; a failed write loses only the view, never a finding.
        let _ = show_marked(w, r, &s, alloc);
    }
    let reader = r.store.regions.reader(alloc);
    // The owner's flow again, then each closure naming a marked value as its own flow (linear.rs
    // rule 8), and each nested async block naming one; an `async` closure's body is flagged
    // by kind (`LinearKind::InAsyncBlock`).
    // `borrows_of` checks each nested body's borrows in this same verdict, so the lowering lays
    // their values instead of refusing the body (`Form::Closure { why: BodiesUnchecked }`: 1,031
    // bodies of check-13, and the one `Form::AsyncBlock`).
    let lowering = super::super::borrows_nested::NestedFacts::new(facts.read_by(&reader, r.store.tys.view()));
    let tys = match body.tys.view(&r.store.tys) {
        Ok(t) => t,
        Err(e) => {
            if verdict.refused.is_none() {
                verdict.refused = Some(BorrowRefused::TypeTable(e));
            }
            return;
        }
    };
    let view = body.typeck.view(tys);
    let linear_view = LinearView {
        s: &s,
        using_params: r.store.fns.get(&body.owner).map_or(&[][..], |f| f.using_params.as_slice()),
        store_tys: r.store.tys.view(),
        resolution: RefCell::new(r.store.round_scratch.take()),
    };
    let outcome = check_linear(&view, done, &lowering, &linear_view, show, alloc);
    r.store.round_scratch = linear_view.resolution.into_inner();
    let refused = match outcome {
        Ok(LinearOutcome::NoLinear) => None,
        Ok(LinearOutcome::Checked(found)) => {
            for &LinearFinding { lo, hi, kind, must_handle } in found.iter() {
                let code = if must_handle { "must_handle" } else { "linear" };
                with alloc = verdict.findings.get().1 {
                    verdict.findings.push(BorrowDiagnostic { start: lo, end: hi, code, text: words(kind, must_handle), borrowed: None, kept: None });
                }
            }
            None
        }
        Err(NotChecked::Lowering(refusal)) => Some(BorrowRefused::Lower(refusal)),
        // An ADT asked past what was gathered, or reached only behind a reference and not made
        // (`summaries` refuses an owned one before the check), named by its path and where it
        // was met.
        Err(NotChecked::Fact { adt, at }) => {
            let mut path = Words::EMPTY;
            let _ = write!(path, "{}", ItemShown::of_in(r.names, &*r.keys, &*r.store, adt));
            Some(BorrowRefused::LinearUngathered { adt, path, at })
        }
        Err(NotChecked::Bound { what, limit }) => Some(BorrowRefused::Bound(blaze_flow::Bound::Passes { what, limit })),
        Err(NotChecked::Untyped(_)) => Some(BorrowRefused::FactUnread(FactUnread::Malformed { item: body.owner, what: "a place row the linearity check reads, with no type" })),
    };
    if verdict.refused.is_none() {
        verdict.refused = refused;
    }
}
