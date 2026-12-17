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
//! `ManuallyDrop::new` or `Box::leak`; `Discriminates` for Option and Result predicates; or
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
const MOST_ADTS: u32 = 4096;
/// The most type nodes one walk visits (rule 18).
const MOST_STEPS: u32 = 1 << 16;
/// The most rounds of the summaries' fixed point (rule 18): each round adds a bit or stops.
const MOST_ROUNDS: u32 = 512;

struct Node {
    key: tc::ItemKey,
    adt: LinearAdt,
    /// Its variants in [`Summaries::variants`]; `None`: its head was not made.
    variants: Option<(u32, u32)>,
    inert: bool,
}

/// The answers the check reads, for one body.
pub(super) struct Summaries<'a> {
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
    scratch_error: core::cell::Cell<Option<&'static str>>,
    consumes: bool,
    linear_params: u64,
    consumes_params: u64,
}

impl<'a> Summaries<'a> {
    fn new(alloc: Alloc<'a>, consumes: bool, linear_params: u64, consumes_params: u64) -> Self {
        Self {
            nodes: Covariant::new(Vec::new(), alloc),
            index: Covariant::new(Vec::new(), alloc),
            variants: Covariant::new(Vec::new(), alloc),
            fields: Covariant::new(Vec::new(), alloc),
            callees: Covariant::new(Vec::new(), alloc),
            drop_with_impls: Covariant::new(Vec::new(), alloc),
            drop_with_patterns: Covariant::new(Vec::new(), alloc),
            scratch_error: core::cell::Cell::new(None),
            consumes,
            linear_params,
            consumes_params,
        }
    }

    fn node(&self, k: tc::ItemKey) -> Option<&Node> {
        let i = self.index.binary_search_by_key(&k, |&(x, _)| x).ok()?;
        self.nodes.as_slice().get(blaze_own::blaze_int::idx(self.index.as_slice().get(i)?.1))
    }

    fn variant(&self, k: tc::ItemKey, v: u32) -> Option<(u32, u32)> {
        let (start, n) = self.node(k)?.variants?;
        if v >= n {
            return None;
        }
        self.variants.as_slice().get(blaze_own::blaze_int::idx(start.checked_add(v)?)).copied()
    }

    fn drop_with_for(&self, shape: tc::Shape) -> &[ImplPattern] {
        match self.drop_with_impls.binary_search_by_key(&shape, |&(sh, _, _)| sh) {
            Ok(i) => {
                let Some(&(_, start, len)) = self.drop_with_impls.as_slice().get(i) else { return &[] };
                let s = blaze_own::blaze_int::idx(start);
                let e = s.saturating_add(blaze_own::blaze_int::idx(len));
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
    regions: Option<super::CallRegions<'a>>,
    using_params: &'a [tc::UsingParam],
    store_tys: tc::PTys<'s>,
    resolution: RefCell<Option<blaze_mem::Frame>>,
}

/// Owned edges shared by gathering, field summaries and contextual teardown.
/// Future output is produced by polling. Only the interior stores values.
enum Payload<'a> {
    Adt(tc::ItemKey, &'a [tc::PTy]),
    Param(u32),
    Parts(&'a [tc::PTy], Option<tc::PTy>),
}

fn payload<'a>(tys: tc::PTys<'a>, t: tc::PTy, through: bool) -> Result<Payload<'a>, tc::CheckError> {
    Ok(match tys.node(t)? {
        N::Adt(k, args) => Payload::Adt(k, tys.list(args)?),
        N::Param(i) => Payload::Param(i),
        N::Tuple(l) | N::Record(_, l) | N::Union(l) | N::Opaque(_, l) | N::Dynamic(l)
        | N::ExTrait(_, l) | N::Closure { args: l, .. } | N::Coroutine { args: l, .. }
        | N::Alias { args: l, .. } => Payload::Parts(tys.list(l)?, None),
        N::ExProj { args, term, .. } => Payload::Parts(tys.list(args)?, Some(term)),
        N::Array(e, _) | N::Slice(e) | N::Pat(e, _) | N::Future(_, _, e) => Payload::Parts(&[], Some(e)),
        N::Ref(_, e) | N::Ptr(_, e) | N::OutRef(e) => Payload::Parts(&[], through.then_some(e)),
        N::Bool | N::Char | N::Int(_) | N::Uint(_) | N::Float(_) | N::Str | N::Never
        | N::FnDef(..) | N::Infer | N::Error | N::ConstValue { .. } | N::ConstParam(_)
        | N::ExAuto(_) | N::Foreign(_) | N::FnPtr(..) => Payload::Parts(&[], None),
    })
}

struct CandidateTier<'a> {
    bindings: &'a [CandidateBinding],
    converted: bool,
}

const MAX_DROP_DEPTH: u32 = 16;

fn held_argument(adt: LinearAdt, index: usize) -> bool {
    adt.holder || adt.boxed || (index < 64 && adt.holds.args & (1u64 << index) != 0)
}

/// Replay one use per local at a join, plus a second use if any one path
/// reads it after moving it. Only the caller knows whether that move is Copy.
struct AlternativeUse {
    local: u32,
    moved_in: Option<usize>,
    reused: bool,
}

fn alternatives(
    count: usize,
    used: &mut dyn FnMut(u32, bool) -> Result<(), LinearKind>,
    mut visit: impl FnMut(usize, &mut dyn FnMut(u32, bool) -> Result<(), LinearKind>) -> Option<Result<(), LinearKind>>,
) -> Option<Result<(), LinearKind>> using alloc: Alloc<'_> {
    if count == 1 {
        return visit(0, used);
    }
    let mut uses = guard(Vec::<AlternativeUse>::new(), alloc);
    for branch in 0..count {
        let result = visit(branch, &mut |local, consumes| {
            if let Some(entry) = uses.0.iter_mut().find(|entry| entry.local == local) {
                entry.reused |= entry.moved_in == Some(branch);
                if consumes {
                    entry.moved_in = Some(branch);
                }
            } else {
                with alloc = alloc {
                    uses.0.push(AlternativeUse { local, moved_in: consumes.then_some(branch), reused: false });
                }
            }
            Ok(())
        })?;
        if let Err(kind) = result {
            return Some(Err(kind));
        }
    }
    for entry in uses.0.iter() {
        if let Err(kind) = used(entry.local, entry.moved_in.is_some()) {
            return Some(Err(kind));
        }
        if entry.reused {
            if let Err(kind) = used(entry.local, false) {
                return Some(Err(kind));
            }
        }
    }
    Some(Ok(()))
}

impl LinearView<'_, '_> {
    /// A negative answer skips teardown. Require a complete walk to give it.
    fn ty_holds_linear(&self, tys: tc::PTys<'_>, ty: tc::PTy, depth: u32) -> bool {
        if depth > MAX_DROP_DEPTH {
            return true;
        }
        match payload(tys, ty, false) {
            Ok(Payload::Adt(k, args)) => {
                let Some(adt) = self.adt(k) else { return true };
                adt.mark == Mark::Linear || adt.holds.fixed & HOLDS_LINEAR != 0
                    || (args.len() > 64 && (adt.holder || adt.boxed || adt.holds.args != 0))
                    || args.iter().enumerate().any(|(j, &arg)| {
                        held_argument(adt, j) && self.ty_holds_linear(tys, arg, depth + 1)
                    })
            }
            Ok(Payload::Parts(args, term)) => args.iter().copied().chain(term)
                .any(|arg| self.ty_holds_linear(tys, arg, depth + 1)),
            Ok(Payload::Param(i)) => i >= 64 || self.s.linear_params & (1u64 << i) != 0,
            Err(_) => true,
        }
    }

    /// Recursively resolves `DropWith<C>` (direct multi-impl or structural composite) for `ty` in
    /// `work_tys` against `candidates`.
    fn resolve_ty_in_work<'a>(
        &self,
        work_tys: &mut tc::PortableTys<'a>,
        ty: tc::PTy,
        candidates: &[CandidateTier<'_>],
        scratch: &mut Vec<tc::drop_with::ScopeBinding>,
        used: &mut dyn FnMut(u32, bool) -> Result<(), LinearKind>,
        depth: u32,
    ) -> Option<Result<(), LinearKind>> using alloc: Alloc<'a> {
        if depth > MAX_DROP_DEPTH {
            return None;
        }
        let lookup = |shape: tc::Shape| self.s.drop_with_for(shape);
        let mut needs = guard(Vec::new(), alloc);
        let Ok(()) = drop_with::resolve_all_needs(&lookup, self.store_tys, work_tys, ty, &mut needs.0) else {
            return None;
        };
        if !needs.0.is_empty() {
            // Resolve each leaf separately. A blocked or moved inner binding still shadows.
            let mut binding = None;
            for tier in candidates {
                match drop_with::select_need_for_candidates(
                    needs.0.as_slice(), tier.bindings, self.store_tys, work_tys.view(), scratch,
                ) {
                    MultiResolveOutcome::Resolved { need_idx, local } => {
                        let &need = needs.0.as_slice().get(need_idx)?;
                        let by_value = need.kind == drop_with::NeedKind::ByValue;
                        binding = Some((local, by_value && !tier.converted, need));
                        break;
                    }
                    MultiResolveOutcome::Missing => {}
                    MultiResolveOutcome::Ambiguous { .. } => return Some(Err(LinearKind::DropWithAmbiguous)),
                    MultiResolveOutcome::BlockedByBorrow { .. } => return Some(Err(LinearKind::DropWithBlockedByBorrow)),
                    MultiResolveOutcome::Uninitialized { .. } => return Some(Err(LinearKind::DropWithUninitialized)),
                }
            }
            let Some((local, consumes, selected)) = binding else { return Some(Err(LinearKind::DropWithMissing)) };
            // A direct impl may delegate just one arm of Result<T, E>. Prove teardown
            // for every held argument. These are proofs for one outer call, not
            // additional calls that each move the same lexical context.
            if let N::Adt(k, args) = work_tys.view().node(ty).ok()? {
                let adt = self.adt(k)?;
                let list = work_tys.view().list(args).ok()?;
                if list.len() > 64 {
                    return None;
                }
                let mut elems = guard(Vec::new(), alloc);
                let mut held = 0u64;
                for (j, &arg) in list.iter().enumerate() {
                    if held_argument(adt, j) && self.ty_holds_linear(work_tys.view(), arg, 0) {
                        held |= 1u64 << j;
                        elems.0.push(arg);
                    }
                }
                if held != 0 && !adt.holder && !adt.boxed && adt.mark != Mark::Linear {
                    let patterns = lookup(tc::Shape::Adt(k));
                    for pattern in patterns {
                        let N::Adt(_, params) = self.store_tys.node(pattern.self_ty).ok()? else { return None };
                        let params = self.store_tys.list(params).ok()?;
                        let mut covered = true;
                        for (j, &param) in params.iter().enumerate().take(64) {
                            if held & (1u64 << j) != 0 && matches!(self.store_tys.node(param).ok()?, N::Param(_))
                                && !pattern.delegates.contains(&Some(param))
                            {
                                covered = false;
                                break;
                            }
                        }
                        if covered {
                            continue;
                        }
                        // A delegated need identifies the inner context, not its outer
                        // impl. With multiple impls, isolate just this root and keep
                        // the full lookup for recursive delegates (including nested Self).
                        if patterns.len() == 1 {
                            return None;
                        }
                        let root = core::cell::Cell::new(true);
                        needs.0.clear();
                        let Ok(()) = drop_with::resolve_all_needs(
                            &|shape| if root.replace(false) { core::slice::from_ref(pattern) } else { lookup(shape) },
                            self.store_tys, work_tys, ty, &mut needs.0,
                        ) else {
                            return None;
                        };
                        if needs.0.iter().any(|n| n.same_context(&selected, self.store_tys, work_tys.view()))
                        {
                            return None;
                        }
                    }
                }
                for &arg in elems.0.iter() {
                    if let Err(kind) = self.resolve_ty_in_work(
                        work_tys, arg, candidates, scratch, &mut |_, _| Ok(()), depth + 1,
                    )? {
                        return Some(Err(kind));
                    }
                }
            }
            return Some(used(local, consumes));
        }

        // Non-linear sibling field inside a composite needs no `DropWith` context.
        if !self.ty_holds_linear(work_tys.view(), ty, 0) {
            return if depth == 0 { None } else { Some(Ok(())) };
        }

        // Structural composite auto-`DropWith<C>`: decompose structs, enums, tuples, records, arrays.
        let node = work_tys.view().node(ty).ok()?;
        match node {
            N::Union(l) => {
                let mut elems = guard(Vec::new(), alloc);
                elems.0.extend_from_slice(work_tys.view().list(l).ok()?);
                alternatives(elems.0.len(), used, |i, branch| {
                    let &elem = elems.0.as_slice().get(i)?;
                    if !self.ty_holds_linear(work_tys.view(), elem, 0) {
                        return Some(Ok(()));
                    }
                    with alloc = alloc {
                        self.resolve_ty_in_work(work_tys, elem, candidates, scratch, branch, depth + 1)
                    }
                })
            }
            N::Tuple(l) | N::Record(_, l) => {
                let mut elems = guard(Vec::new(), alloc);
                elems.0.extend_from_slice(work_tys.view().list(l).ok()?);
                let mut saw_linear = false;
                for &elem in elems.0.iter() {
                    if !self.ty_holds_linear(work_tys.view(), elem, 0) {
                        continue;
                    }
                    saw_linear = true;
                    match self.resolve_ty_in_work(work_tys, elem, candidates, scratch, used, depth + 1)? {
                        Ok(()) => {}
                        Err(k) => return Some(Err(k)),
                    }
                }
                if saw_linear { Some(Ok(())) } else { None }
            }
            tc::PNode::Array(elem, len) => {
                if !self.ty_holds_linear(work_tys.view(), elem, 0) {
                    return if depth == 0 { None } else { Some(Ok(())) };
                }
                // One structural call per element. The second by-value use suffices
                // to disprove a non-Copy context, regardless of the array length.
                let count = work_tys.view().value_u64(len);
                let mut elements = |local, consumes| {
                    if count != Some(0) {
                        used(local, consumes)?;
                        if consumes && count != Some(1) {
                            used(local, consumes)?;
                        }
                    }
                    Ok(())
                };
                self.resolve_ty_in_work(work_tys, elem, candidates, scratch, &mut elements, depth + 1)
            }
            tc::PNode::Adt(adt_k, args) => {
                let n = self.s.node(adt_k)?;
                let (v_start, v_count) = n.variants?;
                if n.inert {
                    return None;
                }
                // A field's destructor cannot discharge an explicit linear mark on
                // its owner. Only the direct impl path above can do that.
                if n.adt.mark == Mark::Linear || n.adt.holder || n.adt.boxed || n.adt.drop_boundary {
                    return None;
                }
                let mut subst_args = guard(Vec::new(), alloc);
                let list = work_tys.view().list(args).ok()?;
                if list.len() > 64 {
                    return None;
                }
                subst_args.0.extend_from_slice(list);
                let mut saw_linear = false;
                let result = alternatives(blaze_own::blaze_int::idx(v_count), used, |v, branch| with alloc = alloc {
                    let &(f_start, f_count) = self.s.variants.as_slice().get(blaze_own::blaze_int::idx(v_start).checked_add(v)?)?;
                    let fields = self.s.fields.as_slice().get(blaze_own::blaze_int::idx(f_start)..blaze_own::blaze_int::idx(f_start.checked_add(f_count)?))?;
                    for &(raw_fty, f_holds) in fields {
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
                        match self.resolve_ty_in_work(work_tys, fty, candidates, scratch, branch, depth + 1)? {
                            Ok(()) => {}
                            Err(k) => return Some(Err(k)),
                        }
                    }
                    Some(Ok(()))
                })?;
                saw_linear.then_some(result)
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
        self.s.fields.as_slice().get(blaze_own::blaze_int::idx(start.checked_add(field)?)).map(|&(_, h)| h)
    }

    fn field_count(&self, adt: tc::ItemKey, variant: u32) -> Option<u32> {
        self.s.variant(adt, variant).map(|(_, n)| n)
    }

    fn callee(&self, callee: tc::ItemKey) -> Callee {
        let callee = self.regions.map_or(callee, |regions| regions.original(callee));
        match self.s.callees.binary_search_by_key(&callee, |&(k, _)| k) {
            Ok(i) => self.s.callees.as_slice().get(i).map_or(Callee::Plain, |row| row.1),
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
        self.resolve_drop_with_tracking(tys, self_ty, candidates, &mut |_, _| Ok(()))
    }

    fn resolve_drop_with_tracking(
        &self,
        tys: tc::PTys<'_>,
        self_ty: tc::PTy,
        candidates: &[DropWithCandidate],
        used: &mut dyn FnMut(u32, bool) -> Result<(), LinearKind>,
    ) -> Option<Result<(), LinearKind>> {
        if self.s.drop_with_impls.is_empty() {
            return None;
        }
        // A drop can try every live binding. Only the decision survives this query,
        // so release all copied types and matching scratch before the next drop.
        let Ok(mut scratch) = self.resolution.try_borrow_mut() else {
            self.s.scratch_error.set(Some("DropWith resolution scratch is already borrowed"));
            return None;
        };
        match with_round_scratch(&mut scratch, |alloc| with alloc = alloc {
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
                let frame = rest.get(..tier.len())?;
                tiers.0.push(CandidateTier { bindings: frame, converted: tier.first()?.converted });
                rest = rest.get(tier.len()..)?;
            }
            let mut bindings = guard(Vec::new(), alloc);
            self.resolve_ty_in_work(&mut work_tys, root_ty, tiers.0.as_slice(), &mut bindings.0, used, 0)
        }) {
            Ok(answer) => answer,
            Err(_) => {
                self.s.scratch_error.set(Some("could not reserve scratch for DropWith resolution"));
                None
            }
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum WalkError {
    Malformed(tc::CheckError),
    FuelExhausted,
}

impl WalkError {
    fn unread(self, item: tc::ItemKey) -> FactUnread {
        let what = "the linearity check's walk of the body's types";
        match self {
            Self::Malformed(error) => FactUnread::Table { item: Some(item), what, error },
            Self::FuelExhausted => FactUnread::Bound { item, what, most: MOST_STEPS },
        }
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
) -> Result<(), WalkError> using alloc: Alloc<'_> {
    stack.clear();
    stack.push(t);
    while let Some(t) = stack.pop() {
        *steps += 1;
        if *steps > blaze_own::blaze_int::idx(MOST_STEPS) {
            return Err(WalkError::FuelExhausted);
        }
        match payload(tys, t, through).map_err(WalkError::Malformed)? {
            Payload::Adt(k, args) => {
                if !out.contains(&k) {
                    out.push(k);
                }
                stack.extend_from_slice(args);
            }
            Payload::Parts(args, term) => {
                stack.extend_from_slice(args);
                if let Some(e) = term {
                    stack.push(e);
                }
            }
            Payload::Param(_) => {}
        }
    }
    Ok(())
}

/// What `t` (a field's type, in the store's table) holds, under the summaries so far.
fn ty_holds(s: &Summaries<'_>, tys: tc::PTys<'_>, t: tc::PTy, depth: u32, item: tc::ItemKey) -> Result<Holds, FactUnread> {
    let bound = FactUnread::Bound { item, what: "a linearity field's parameter count or nesting depth", most: 64 };
    if depth > 64 {
        return Err(bound);
    }
    let mut h = Holds::default();
    match payload(tys, t, false).map_err(|error| FactUnread::Table {
        item: Some(item), what: "a field type in a linearity summary", error,
    })? {
        Payload::Param(i) => {
            h.args = 1u64.checked_shl(i).ok_or(bound)?;
            h.args_m = h.args;
        }
        Payload::Adt(k, args) => {
            let a = s.node(k).filter(|n| n.variants.is_some()).ok_or(FactUnread::Malformed {
                item: k, what: "a missing ADT summary for a linearity field",
            })?.adt;
            h.fixed = match a.mark {
                Mark::None => 0,
                Mark::Linear => HOLDS_LINEAR,
                Mark::MustHandle => HOLDS_MUST_HANDLE,
            } | a.holds.fixed;
            if args.len() > 64 && (a.holds.args | a.holds.args_m) != 0 {
                return Err(bound);
            }
            for (j, &arg) in args.iter().enumerate().take(64) {
                let bit = 1u64 << j;
                if (a.holds.args | a.holds.args_m) & bit == 0 {
                    continue;
                }
                let mut sub = ty_holds(s, tys, arg, depth + 1, item)?;
                if a.holds.args & bit == 0 {
                    sub = sub.without_linear();
                }
                h = h.union(if a.holds.args_m & bit != 0 { sub } else { sub.without_must_handle() });
            }
        }
        Payload::Parts(args, term) => {
            for e in args.iter().copied().chain(term) {
                h = h.union(ty_holds(s, tys, e, depth + 1, item)?);
            }
        }
    }
    Ok(h)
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
pub(super) fn summaries<'n, 'a, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    body: &Body<'n>,
    done: &tc::Checked<'_>,
    facts: &BorrowFacts<'_>,
    langs: BorrowLangs,
    reads: &mut Covariant<'a, Vec<Read>>,
) -> Result<Option<Summaries<'a>>, FactUnread> using alloc: Alloc<'a> {
    let owner_head = r.store.fns.get(&body.owner).ok_or(FactUnread::Malformed {
        item: body.owner,
        what: "missing function head for linear capability parameters",
    })?;
    let owner_consumes = owner_head.qualifiers.consumes();
    let owner_linear_params = owner_head.linear_type_params;
    let owner_consumes_params = owner_head.consumes_params;
    let mut g = Gather {
        s: Summaries::new(alloc, owner_consumes, owner_linear_params, owner_consumes_params),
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
        with alloc = reads.get().1 { file_reads(&g.s, reads) }?;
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
        if !g.reach_through(tys, t)? {
            within = false;
            break;
        }
    }
    let store_tys = r.store.tys.view();
    for i in 0..g.s.fields.len() {
        if !within {
            break;
        }
        let &(t, _) = g.s.fields.as_slice().get(i).ok_or(FactUnread::Malformed {
            item: body.owner, what: "a missing linearity field",
        })?;
        within = g.reach_through(store_tys, t)?;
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
            Ok(j) => facts.adts.as_slice().get(j).ok_or(FactUnread::Malformed {
                item: n.key, what: "a missing Drop fact",
            })?.1.drop_impl,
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
                let bound = FactUnread::Bound { item: body.owner, what: "DropWith patterns", most: u32::MAX };
                let start = u32::try_from(g.s.drop_with_patterns.len()).map_err(|_| bound)?;
                let store_tys = r.store.tys.view();
                for &imp in impl_keys.iter() {
                    if let Some(h) = r.store.impls.get(&imp).filter(|h| h.trait_ == Some(dw_tr)) {
                        let clauses = r.store.preds.get(&imp).map(|p| p.clauses.as_slice()).unwrap_or(&[]);
                        let pat = drop_with::extract_pattern(
                            dw_tr,
                            store_tys,
                            h.generics,
                            h.self_ty,
                            h.trait_args,
                            clauses,
                        ).map_err(|error| FactUnread::Table {
                            item: Some(imp), what: "DropWith pattern", error,
                        })?;
                        g.s.drop_with_patterns.push(pat);
                    }
                }
                let count = u32::try_from(g.s.drop_with_patterns.len()).map_err(|_| bound)? - start;
                if count > 0 {
                    g.s.drop_with_impls.push((shape, start, count));
                }
            }
        }
        g.s.drop_with_impls.sort_unstable_by_key(|&(sh, _, _)| sh);
    }
    with alloc = reads.get().1 { file_reads(&g.s, reads) }?;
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
        let c = callee_kind(r, langs, desugar_containers.as_slice(), k, alloc)?;
        if c != Callee::Plain {
            g.s.callees.push((k, c));
        }
    }
    g.s.callees.sort_unstable_by_key(|&(k, _)| k);
    Ok(Some(g.s))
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
            .map_err(|why| why.unread(owner))
    }

    /// Only fuel exhaustion can truncate this optional walk behind references.
    fn reach_through(&mut self, tys: tc::PTys<'_>, t: tc::PTy) -> Result<bool, FactUnread> using alloc: Alloc<'_> {
        match adts_in(tys, t, true, &mut self.stack, &mut self.keys, &mut self.steps) {
            Ok(()) => Ok(true),
            Err(WalkError::FuelExhausted) => Ok(false),
            Err(why @ WalkError::Malformed(_)) => Err(why.unread(self.owner)),
        }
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
            if self.keys.len() > blaze_own::blaze_int::idx(MOST_ADTS) {
                if soft {
                    self.keys.truncate(self.cursor - 1);
                    break;
                }
                return Err(FactUnread::Bound { item: self.owner, what: "the ADTs the linearity check reaches", most: MOST_ADTS });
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
            let bound = FactUnread::Bound { item: key, what: "linearity variant or field rows", most: u32::MAX };
            let start = u32::try_from(s.variants.len()).map_err(|_| bound)?;
            let field_start = s.fields.len();
            for v in row.variants.iter() {
                let Some(fs) = row.fields.as_slice().get(v.fields.range()) else {
                    return Err(FactUnread::Malformed { item: key, what: "a variant's fields, past the ADT's field rows (the linearity summaries)" });
                };
                let offset = u32::try_from(s.fields.len()).map_err(|_| bound)?;
                let count = u32::try_from(fs.len()).map_err(|_| bound)?;
                offset.checked_add(count).ok_or(bound)?;
                s.variants.push((offset, count));
                for f in fs {
                    s.fields.push((f.ty, Holds::default()));
                }
            }
            let count = u32::try_from(row.variants.len()).map_err(|_| bound)?;
            start.checked_add(count).ok_or(bound)?;
            let variants = (start, count);
            let holds = if boxed { Holds { fixed: 0, args: 1, args_m: 1 } } else { Holds::default() };
            let adt = LinearAdt { mark, drop_boundary: false, holds, is_enum, variants: variants.1, boxed, holder: marks.holds() };
            s.nodes.push(Node { key, adt, variants: Some(variants), inert });
            if inert || boxed {
                // `Box`'s argument is reached through the body's own types; its fields are not.
                continue;
            }
            let tys = r.store.tys.view();
            for i in field_start..self.s.fields.len() {
                let &(t, _) = self.s.fields.as_slice().get(i).ok_or(FactUnread::Malformed {
                    item: key, what: "a missing field in a linearity summary",
                })?;
                if !soft {
                    self.reach(tys, t)?;
                } else if !self.reach_through(tys, t)? {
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
            let index = u32::try_from(i).map_err(|_| FactUnread::Bound {
                item: n.key, what: "linearity node index", most: u32::MAX,
            })?;
            s.index.push((n.key, index));
        }
        s.index.sort_unstable_by_key(|&(k, _)| k);
        let mut rounds = 0usize;
        loop {
            rounds += 1;
            if rounds > blaze_own::blaze_int::idx(MOST_ROUNDS) {
                return Err(FactUnread::Bound { item: self.owner, what: "the rounds of the linearity summaries' fixed point", most: MOST_ROUNDS });
            }
            let mut changed = false;
            for i in 0..s.nodes.len() {
                let missing = FactUnread::Malformed { item: self.owner, what: "a missing linearity summary row" };
                let n = s.nodes.as_slice().get(i).ok_or(missing)?;
                let Some((vs, vn)) = n.variants else { continue };
                if n.inert || n.adt.boxed {
                    continue;
                }
                let key = n.key;
                let is_struct = !n.adt.is_enum;
                let drop_boundary = n.adt.drop_boundary;
                let mut whole = if n.adt.holder { Holds::ALL_ARGS } else { Holds::default() };
                // A field of this node not read: the body's refusal for an owned node; for one
                // reached only behind a reference, the node has no answer (asked, it is
                // `LinearUngathered`), and the nodes that hold it lose theirs next round.
                let mut here_unknown = false;
                for v in vs..vs + vn {
                    let &(fs, fnn) = s.variants.as_slice().get(blaze_own::blaze_int::idx(v)).ok_or(missing)?;
                    for f in fs..fs + fnn {
                        let &(t, old) = s.fields.as_slice().get(blaze_own::blaze_int::idx(f)).ok_or(missing)?;
                        let mut h = match ty_holds(s, tys, t, 0, key) {
                            Ok(h) => h,
                            Err(FactUnread::Bound { .. } | FactUnread::Malformed { .. }) if i >= self.soft_from => {
                                here_unknown = true;
                                break;
                            }
                            Err(why) => return Err(why),
                        };
                        if is_struct {
                            h = h.without_must_handle();
                        }
                        if drop_boundary {
                            h = h.without_linear();
                        }
                        let new = old.union(h);
                        if new != old {
                            s.fields.as_mut_slice().get_mut(blaze_own::blaze_int::idx(f)).ok_or(missing)?.1 = new;
                            changed = true;
                        }
                        whole = whole.union(new);
                    }
                }
                let node = s.nodes.as_mut_slice().get_mut(i).ok_or(missing)?;
                if here_unknown {
                    node.variants = None;
                    changed = true;
                    continue;
                }
                let old = node.adt.holds;
                let new = old.union(whole);
                if new != old {
                    node.adt.holds = new;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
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
            let &(fs, fnn) = s.variants.as_slice().get(blaze_own::blaze_int::idx(v)).ok_or(core::fmt::Error)?;
            for f in fs..fs + fnn {
                let &(t, h) = s.fields.as_slice().get(blaze_own::blaze_int::idx(f)).ok_or(core::fmt::Error)?;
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
fn file_reads(s: &Summaries<'_>, reads: &mut Vec<Read>) -> Result<(), FactUnread> using alloc: Alloc<'_> {
    for n in s.nodes.iter() {
        let fact = Fact { kind: FactKind::BorrowAdt, key: n.key.0, detail: LINEAR_DETAIL };
        let Some((vs, vn)) = n.variants else {
            reads.push(Read { fact, answer: None });
            continue;
        };
        let mut h = StableHasher::new(LINEAR_DOMAIN);
        h.tag(match n.adt.mark { Mark::None => 0, Mark::Linear => 1, Mark::MustHandle => 2 });
        h.tag(u8::from(n.adt.drop_boundary));
        h.tag(u8::from(n.adt.boxed) | u8::from(n.adt.holder) << 1 | u8::from(n.inert) << 2 | u8::from(n.adt.is_enum) << 3);
        holds_digest(&mut h, n.adt.holds);
        h.u32(vn);
        let missing = FactUnread::Malformed { item: n.key, what: "a missing row in a linearity digest" };
        let variants = s.variants.as_slice().get(blaze_own::blaze_int::idx(vs)..blaze_own::blaze_int::idx(vs.checked_add(vn).ok_or(missing)?)).ok_or(missing)?;
        for &(fs, fnn) in variants {
            h.u32(fnn);
            let fields = s.fields.as_slice().get(blaze_own::blaze_int::idx(fs)..blaze_own::blaze_int::idx(fs.checked_add(fnn).ok_or(missing)?)).ok_or(missing)?;
            for &(_, holds) in fields {
                holds_digest(&mut h, holds);
            }
        }
        reads.push(Read { fact, answer: Some(h.finish()) });
        let dw_pats = s.drop_with_for(tc::Shape::Adt(n.key));
        let mut dh = StableHasher::new(DROP_WITH_DOMAIN);
        dh.u32(u32::try_from(dw_pats.len()).map_err(|_| FactUnread::Bound {
            item: n.key, what: "DropWith patterns", most: u32::MAX,
        })?);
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
    Ok(())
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
        if steps > blaze_own::blaze_int::idx(MOST_STEPS) {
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
/// - `Discriminates` for Option and Result predicates (control-flow narrowing);
/// - `Plain` for tuple constructors, syntax-desugaring lang trait methods (`?`, `.await`,
///   `Fn*`, `DerefMut`, `IndexMut`), `#[blaze::consumes]` functions, and non-generic functions;
/// - `Generic { unmarked_input_params }` for any generic function whose non-`#[blaze::consumes]`
///   inputs reference type parameters lacking `#[blaze::linear]` in owned or `&mut`/`*mut`
///   positions.
fn callee_kind<'n, 'a, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    langs: BorrowLangs,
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
            "is_none" => Some("None"),
            "is_some" => Some("Some"),
            "is_ok" => Some("Ok"),
            "is_err" => Some("Err"),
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
                        if let Some(variant) = tests {
                            if !r.store.adts.contains_key(&self_adt) {
                                if let Some(lib) = r.keys.library_in(r.names, self_adt) {
                                    super::ensure_fact(r, self_adt, Want::Adt(lib), "the self type of a callee the linearity check classifies")?;
                                }
                            }
                            let pos = r.index.lang(variant).map(checker_of).and_then(|v| {
                                r.store.adts.get(&self_adt).filter(|row| row.variants.len() == 2)
                                    .and_then(|row| row.variants.iter().position(|x| x.key == v))
                            });
                            if let Some(s) = pos {
                                let on_true = u32::from(s == 1);
                                return Ok(Callee::Discriminates { adt: self_adt, on_true, on_false: 1 - on_true });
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
#[expect(clippy::too_many_arguments, reason = "the records, bound body, summaries, resolution frame, outputs and allocator")]
pub(super) fn check_body<'n, 'a, S: NamesSource<'n>>(
    r: &Records<'_, 'n, S>,
    view: &tc::BodyView<'_>,
    done: &tc::Checked<'_>,
    lowering: super::ReadBy<'_, '_>,
    s: Summaries<'a>,
    resolution: &mut Option<blaze_mem::Frame>,
    verdict: &mut BorrowVerdict<'a>,
    show: Option<&mut (dyn core::fmt::Write + '_)>,
    alloc: Alloc<'a>,
) {
    let mut show = show;
    if let Some(w) = show.as_deref_mut() {
        // The dump is a view; a failed write loses only the view, never a finding.
        let _ = show_marked(w, r, &s, alloc);
    }
    let Some(owner) = r.store.fns.get(&view.owner) else {
        verdict.refused = Some(BorrowRefused::FactUnread(FactUnread::Malformed {
            item: view.owner,
            what: "missing function head for linear capability parameters",
        }));
        return;
    };
    let linear_view = LinearView {
        s: &s,
        regions: Some(lowering.regions),
        using_params: owner.authority.using_params(),
        store_tys: r.store.tys.view(),
        resolution: RefCell::new(resolution.take()),
    };
    let nested = super::super::borrows_nested::NestedFacts::new(lowering);
    let outcome = check_linear(view, done, &nested, &linear_view, show, alloc);
    *resolution = linear_view.resolution.into_inner();
    if let Some(what) = s.scratch_error.get() {
        if verdict.refused.is_none() {
            verdict.refused = Some(BorrowRefused::FactUnread(FactUnread::Malformed { item: view.owner, what }));
        }
        return;
    }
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
        Err(NotChecked::Lowering(refusal)) => Some(BorrowRefused::Lower(lowering.regions.original_refusal(refusal))),
        // An ADT asked past what was gathered, or reached only behind a reference and not made
        // (`summaries` refuses an owned one before the check), named by its path and where it
        // was met.
        Err(NotChecked::Fact { adt, at }) => {
            let mut path = Words::EMPTY;
            let _ = write!(path, "{}", ItemShown::of_in(r.names, &*r.keys, &*r.store, adt));
            Some(BorrowRefused::LinearUngathered { adt, path, at })
        }
        Err(NotChecked::Bound { what, limit }) => Some(BorrowRefused::Bound(blaze_flow::Bound::Passes { what, limit })),
        Err(NotChecked::Untyped(_)) => Some(BorrowRefused::FactUnread(FactUnread::Malformed { item: view.owner, what: "a place row the linearity check reads, with no type" })),
    };
    if verdict.refused.is_none() {
        verdict.refused = refused;
    }
}

#[cfg(test)]
mod tests {
    use super::{
        DropWithCandidate, HOLDS_LINEAR, Holds, ImplPattern, LinearAdt, LinearFacts, LinearKind,
        LinearView, Mark, N, Node, RefCell, Summaries, Vec, adts_in, drop_with, guard, tc, ty_holds,
        FactUnread, MOST_STEPS, unmarked,
    };
    use tc::drop_with::{BindingForm, BorrowState};

    const CAP_VEC: tc::ItemKey = tc::ItemKey(1);
    const TOK: tc::ItemKey = tc::ItemKey(2);
    const RESULT: tc::ItemKey = tc::ItemKey(3);

    fn result_teardown(direct: bool) {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let mut store = tc::PortableTys::new_in(alloc);
        let mut s = Summaries::new(alloc, false, 0, 0);
        let cap = crate::must_ok(store.intern(N::Adt(CAP_VEC, tc::List::EMPTY)), "intern cap");
        let tok = crate::must_ok(store.intern(N::Adt(TOK, tc::List::EMPTY)), "intern tok");
        let ctx = crate::must_ok(store.intern(N::Adt(tc::ItemKey(4), tc::List::EMPTY)), "intern ctx");
        let plain = crate::must_ok(store.intern(N::Uint(tc::UintTy::U32)), "intern plain");
        let t = crate::must_ok(store.intern(N::Param(0)), "intern t");
        let e = crate::must_ok(store.intern(N::Param(1)), "intern e");
        let c = crate::must_ok(store.intern(N::Param(2)), "intern c");
        let params = crate::must_ok(store.intern_list(&[t, e]), "intern params");
        let pattern = crate::must_ok(store.intern(N::Adt(RESULT, params)), "intern pattern");
        let good_args = crate::must_ok(store.intern_list(&[cap, plain]), "intern good_args");
        let good = crate::must_ok(store.intern(N::Adt(RESULT, good_args)), "intern good");
        let bad_args = crate::must_ok(store.intern_list(&[cap, tok]), "intern bad_args");
        let bad = crate::must_ok(store.intern(N::Adt(RESULT, bad_args)), "intern bad");
        let both_args = crate::must_ok(store.intern_list(&[cap, cap]), "intern both_args");
        let both = crate::must_ok(store.intern(N::Adt(RESULT, both_args)), "intern both");
        let usize_ty = crate::must_ok(store.intern(N::Uint(tc::UintTy::Usize)), "intern usize_ty");
        let two = crate::must_ok(store.intern(N::ConstValue { ty: usize_ty, bits: 2 }), "intern two");
        let pair = crate::must_ok(store.intern(N::Array(good, two)), "intern pair");
        let mut needs = guard(Vec::new(), alloc);
        with alloc = alloc {
            for key in [CAP_VEC, TOK] {
                let adt = LinearAdt { mark: Mark::Linear, ..unmarked() };
                let index = crate::must_ok(u32::try_from(s.nodes.len()), "nodes index fits u32");
                s.index.push((key, index));
                s.nodes.push(Node { key, adt, variants: Some((0, 0)), inert: false });
            }
            let mut holds = Holds::default();
            for param in [t, e] {
                let field = crate::must_ok(ty_holds(&s, store.view(), param, 0, RESULT), "compute held kinds");
                holds = holds.union(field);
                s.variants.push((crate::must_ok(u32::try_from(s.fields.len()), "fields index fits u32"), 1));
                s.fields.push((param, field));
            }
            let adt = LinearAdt { is_enum: true, variants: 2, holds, ..unmarked() };
            s.index.push((RESULT, 2));
            s.nodes.push(Node { key: RESULT, adt, variants: Some((0, 2)), inert: false });
            s.drop_with_impls.push((tc::Shape::Adt(CAP_VEC), 0, 1));
            s.drop_with_patterns.push(ImplPattern {
                generics: 0, self_ty: cap, ctx_ty: ctx, delegates: [None; drop_with::MAX_DELEGATES],
            });
            if direct {
                // impl<T: DropWith<C>, E, C> DropWith<C> for Result<T, E>
                let mut delegates = [None; drop_with::MAX_DELEGATES];
                delegates[0] = Some(t);
                s.drop_with_impls.push((tc::Shape::Adt(RESULT), 1, 1));
                s.drop_with_patterns.push(ImplPattern {
                    generics: 3, self_ty: pattern, ctx_ty: c, delegates,
                });
            }
            let mut work = crate::must_ok(tc::PortableTys::over(&store, alloc), "body types");
            crate::must_ok(drop_with::resolve_all_needs(
                &|shape| s.drop_with_for(shape), store.view(), &mut work, bad, &mut needs.0,
            ), "resolve result delegates");
        }
        assert_eq!(!needs.0.is_empty(), direct);
        let view = LinearView { s: &s, regions: None, using_params: &[], store_tys: store.view(), resolution: RefCell::new(None) };
        let candidate = DropWithCandidate {
            local: 1, depth: 0, converted: false, base_ty: ctx, form: BindingForm::Owned,
            initialized: true, borrow: BorrowState::Unborrowed,
        };
        for converted in [false, true] {
            let candidates = [DropWithCandidate { converted, ..candidate }];
            let mut binding = None;
            let ok = view.resolve_drop_with_tracking(store.view(), good, &candidates, &mut |local, consumes| {
                assert!(binding.replace((local, consumes)).is_none());
                Ok(())
            });
            assert_eq!(ok, Some(Ok(())));
            assert_eq!(binding, Some((1, !converted)));
            assert_eq!(view.resolve_drop_with(store.view(), bad, &candidates), None);
            // A second independent CapVec proof cannot supply the missing E delegate.
            assert_eq!(view.resolve_drop_with(store.view(), both, &candidates), (!direct).then_some(Ok(())));
            let mut moved = false;
            let twice = view.resolve_drop_with_tracking(store.view(), pair, &candidates, &mut |_, consumes| {
                if moved {
                    return Err(LinearKind::DropWithUninitialized);
                }
                moved = consumes;
                Ok(())
            });
            assert_eq!(twice, Some(if converted { Ok(()) } else { Err(LinearKind::DropWithUninitialized) }));
        }
    }

    #[test]
    fn borrow_linear_direct_result_impl_delegating_ok_cannot_discard_linear_err() {
        result_teardown(true);
    }

    #[test]
    fn borrow_linear_structural_result_checks_both_variants() {
        result_teardown(false);
    }

    #[test]
    fn borrow_linear_exclusive_variants_share_one_move_but_sibling_fields_cannot() {
        const EITHER: tc::ItemKey = tc::ItemKey(3);
        const PAIR: tc::ItemKey = tc::ItemKey(4);
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let mut store = tc::PortableTys::new_in(alloc);
        let mut s = Summaries::new(alloc, false, 0, 0);
        let cap = crate::must_ok(store.intern(N::Adt(CAP_VEC, tc::List::EMPTY)), "intern cap");
        let tok = crate::must_ok(store.intern(N::Adt(TOK, tc::List::EMPTY)), "intern tok");
        let ctx = crate::must_ok(store.intern(N::Adt(tc::ItemKey(5), tc::List::EMPTY)), "intern ctx");
        let either = crate::must_ok(store.intern(N::Adt(EITHER, tc::List::EMPTY)), "intern either");
        let pair = crate::must_ok(store.intern(N::Adt(PAIR, tc::List::EMPTY)), "intern pair");
        let arms = crate::must_ok(store.intern_list(&[cap, tok]), "intern arms");
        let union = crate::must_ok(store.intern(N::Union(arms)), "intern union");
        let fields = crate::must_ok(store.intern_list(&[either, tok]), "intern fields");
        let after = crate::must_ok(store.intern(N::Tuple(fields)), "intern after");
        with alloc = alloc {
            let holds = Holds { fixed: HOLDS_LINEAR, ..Holds::default() };
            for (key, self_ty) in [(CAP_VEC, cap), (TOK, tok)] {
                let index = crate::must_ok(u32::try_from(s.nodes.len()), "nodes index fits u32");
                let adt = LinearAdt { mark: Mark::Linear, ..unmarked() };
                s.index.push((key, index));
                s.nodes.push(Node { key, adt, variants: Some((0, 0)), inert: false });
                s.fields.push((self_ty, holds));
                s.drop_with_impls.push((tc::Shape::Adt(key), index, 1));
                s.drop_with_patterns.push(ImplPattern {
                    generics: 0, self_ty, ctx_ty: ctx, delegates: [None; drop_with::MAX_DELEGATES],
                });
            }
            // Either::A(CapVec), Either::B(Tok), Pair::Both(CapVec, Tok).
            s.variants.extend_from_slice(&[(0, 1), (1, 1), (0, 2)]);
            for (key, start, variants) in [(EITHER, 0, 2), (PAIR, 2, 1)] {
                let adt = LinearAdt { is_enum: true, variants, holds, ..unmarked() };
                s.index.push((key, crate::must_ok(u32::try_from(s.nodes.len()), "nodes index fits u32")));
                s.nodes.push(Node { key, adt, variants: Some((start, variants)), inert: false });
            }
        }
        let view = LinearView { s: &s, regions: None, using_params: &[], store_tys: store.view(), resolution: RefCell::new(None) };
        let candidates = [DropWithCandidate {
            local: 1, depth: 0, converted: false, base_ty: ctx, form: BindingForm::Owned,
            initialized: true, borrow: BorrowState::Unborrowed,
        }];
        for ty in [either, union, pair, after] {
            let mut moved = false;
            let result = view.resolve_drop_with_tracking(store.view(), ty, &candidates, &mut |local, consumes| {
                assert_eq!(local, 1);
                if moved {
                    return Err(LinearKind::DropWithUninitialized);
                }
                moved = consumes;
                Ok(())
            });
            assert!(moved);
            let expected = if ty == pair || ty == after { Err(LinearKind::DropWithUninitialized) } else { Ok(()) };
            assert_eq!(result, Some(expected));
        }
    }

    #[test]
    fn borrow_linear_gathering_and_teardown_agree_on_stored_payloads() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let mut s = Summaries::new(alloc, false, 0, 0);
        let adt = LinearAdt { mark: Mark::Linear, ..unmarked() };
        with alloc = alloc {
            s.index.push((TOK, 0));
            s.nodes.push(Node { key: TOK, adt, variants: Some((0, 0)), inert: false });
        }
        let token = tc::PTy(0);
        let plain = tc::PTy(1);
        let args = tc::List { start: 0, len: 1 };
        let name = tc::Name::of("Item");
        let nodes = [
            N::Adt(TOK, tc::List::EMPTY),
            N::Bool,
            N::Opaque(RESULT, args),
            N::Alias { trait_: RESULT, name, args },
            N::Closure { owner: RESULT, ordinal: 0, args },
            N::Coroutine { owner: RESULT, ordinal: 0, args },
            N::Future(tc::ExprId(0), plain, token),
            N::ExTrait(RESULT, args),
            N::ExProj { trait_: RESULT, name, args: tc::List::EMPTY, term: token },
            N::Dynamic(tc::List { start: 1, len: 1 }),
            N::Future(tc::ExprId(1), token, plain),
        ];
        let lists = [token, tc::PTy(8)];
        let tys = tc::PTys::flat(&nodes, &lists);
        let view = LinearView { s: &s, regions: None, using_params: &[], store_tys: tys, resolution: RefCell::new(None) };
        let mut stack = guard(Vec::new(), alloc);
        let mut keys = guard(Vec::new(), alloc);
        for i in 2..=10 {
            let ty = tc::PTy(i);
            let stored = i != 10;
            let mut steps = 0;
            keys.0.clear();
            with alloc = alloc {
                crate::must_ok(adts_in(tys, ty, false, &mut stack.0, &mut keys.0, &mut steps), "gather stored ADTs");
            }
            assert_eq!(keys.0.contains(&TOK), stored);
            assert_eq!(crate::must_ok(ty_holds(&s, tys, ty, 0, TOK), "compute held kinds").fixed == HOLDS_LINEAR, stored);
            assert_eq!(view.ty_holds_linear(tys, ty, 0), stored);
        }
    }

    #[test]
    fn borrow_linear_bad_type_rows_are_distinct_from_walk_exhaustion() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let s = Summaries::new(alloc, false, 0, 0);
        let nodes = [N::Bool, N::Tuple(tc::List { start: 0, len: 1 })];
        let tys = tc::PTys::flat(&nodes, &[]);
        let mut stack = guard(Vec::new(), alloc);
        let mut keys = guard(Vec::new(), alloc);
        with alloc = alloc {
            for ty in [tc::PTy(1), tc::PTy(2)] {
                let mut steps = 0;
                let walk = adts_in(tys, ty, false, &mut stack.0, &mut keys.0, &mut steps);
                let field = ty_holds(&s, tys, ty, 0, TOK);
                assert!(matches!((walk.map_err(|why| why.unread(TOK)), field),
                    (Err(FactUnread::Table { item: Some(TOK), error, .. }),
                     Err(FactUnread::Table { item: Some(TOK), error: cause, .. })) if cause == error));
            }
            let mut steps = blaze_own::blaze_int::idx(MOST_STEPS);
            let walk = adts_in(tys, tc::PTy(0), false, &mut stack.0, &mut keys.0, &mut steps);
            assert!(matches!(walk.map_err(|why| why.unread(TOK)),
                Err(FactUnread::Bound { item: TOK, most: MOST_STEPS, .. })));
        }
    }

    #[test]
    fn borrow_linear_incomplete_payload_walk_never_proves_a_field_inert() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let mut s = Summaries::new(alloc, false, 0, 0);
        let adt = LinearAdt { holder: true, ..unmarked() };
        with alloc = alloc {
            s.index.push((CAP_VEC, 0));
            s.nodes.push(Node { key: CAP_VEC, adt, variants: Some((0, 0)), inert: false });
        }
        let nodes = [
            N::Bool,
            N::Adt(TOK, tc::List::EMPTY),
            N::Adt(CAP_VEC, tc::List { start: 0, len: 65 }),
            N::Tuple(tc::List { start: 65, len: 1 }),
            N::Adt(CAP_VEC, tc::List { start: 65, len: 1 }),
        ];
        let args = [tc::PTy(0); 65];
        let tys = tc::PTys::flat(&nodes, &args);
        let view = LinearView { s: &s, regions: None, using_params: &[], store_tys: tys, resolution: RefCell::new(None) };
        assert!(!view.ty_holds_linear(tys, tc::PTy(0), 16));
        assert!(view.ty_holds_linear(tys, tc::PTy(0), 17));
        for i in 1..=5 {
            assert!(view.ty_holds_linear(tys, tc::PTy(i), 0), "unknown or oversized type {i}");
        }
    }
}
