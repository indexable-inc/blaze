//! Shared sans-IO `DropWith<C>` impl matcher and unique-binding resolution helper
//! (`docs/plan/design/drop-with.md`, section 1).
//!
//! One home (Rule 30) shared by:
//! - the linearity check (`front2/borrow_linear.rs` + `blaze_flow_lower::linear`), and
//! - drop elaboration (`front2/tables/task.rs` `FlowDropFacts`, `run/make_one.rs`, `run.rs`).
//!
//! Zero stored allocators; every pattern struct is `Copy` and all transient buffers live in the
//! caller's explicit allocator.

#![blaze::sans_io]

use blaze_body as bd;
use blaze_body_drops::{
    DropWithCallee, DropWithCtxTy, DropWithPlan, StructuralArm, StructuralDropNode,
    StructuralDropTree, StructuralField, StructuralProj,
};
use blaze_flow as fl;
use blaze_own::cap::Vec;
use blaze_own::{AVec, Alloc};
use blaze_typeck as tc;
use blaze_typeck::drop_with::{
    BindingForm, BorrowState, ContextNeed, DropWithResolveError, ScopeBinding, TyId,
    resolve_drop_with_context,
};

use crate::guarded::{Covariant, Guarded, guard};

/// Maximum number of generic parameters supported on a `DropWith` impl header.
pub const MAX_IMPL_PARAMS: usize = 16;

/// Maximum number of `where Inner: DropWith<C>` delegate clauses extracted per impl header.
pub const MAX_DELEGATES: usize = 8;

/// Maximum recursion depth for composite `DropWith` wrappers (`Option<T>`, `Result<T, E>`, `(T, U)`).
const MAX_DELEGATE_DEPTH: u32 = 8;

/// Maximum recursion depth for structural composite auto-`DropWith` elaboration.
const MAX_STRUCTURAL_DEPTH: u32 = 16;

/// Maximum recursion depth for structural `PTy` unification / comparison.
const MAX_TY_DEPTH: u32 = 64;

/// Context passing shape demanded by a `DropWith<C>` impl's `C` parameter.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum NeedKind {
    /// `C = &X` (satisfied by `X`, `&X`, or `&mut X`).
    Shared,
    /// `C = &mut X` / `&uniq X` (satisfied by `X` or `&mut X`).
    Exclusive,
    /// `C = X` (satisfied by owned `Copy` `X`).
    ByValue,
}

impl NeedKind {
    /// Converts into a [`ContextNeed`] tagged with `ty`.
    #[inline]
    pub const fn to_context_need(self, ty: TyId) -> ContextNeed {
        match self {
            NeedKind::Shared => ContextNeed::Shared(ty),
            NeedKind::Exclusive => ContextNeed::Exclusive(ty),
            NeedKind::ByValue => ContextNeed::ByValue(ty),
        }
    }
}

/// One `DropWith<C>` impl header extracted from the head store (all `PTy` handles live in
/// `store_tys`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ImplPattern {
    pub generics: u32,
    /// The impl's `Self` type in `store_tys`.
    pub self_ty: tc::PTy,
    /// The impl's `C` argument in `DropWith<C>`, in `store_tys`.
    pub ctx_ty: tc::PTy,
    /// When `ctx_ty` is a bare `PNode::Param(c)` (e.g. `impl<T: DropWith<C>, C> DropWith<C> for
    /// Option<T>`), up to [`MAX_DELEGATES`] inner delegated types (`T`, `U`, ...) from
    /// `where Inner: DropWith<C>` clauses, in `store_tys`.
    pub delegates: [Option<tc::PTy>; MAX_DELEGATES],
}

/// A matched `DropWith<C>` requirement for a concrete or generic body type `self_ty`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MatchedNeed {
    /// Whether `C` is `&X`, `&mut X`, or `X`.
    pub kind: NeedKind,
    /// The peeled inner context pattern `X` in `store_tys`.
    pub base_pat: tc::PTy,
    /// Impl generic substitutions bound by matching `Self` against `self_ty` (handles in `body_tys`).
    pub subst: [Option<tc::PTy>; MAX_IMPL_PARAMS],
}

/// One live lexical candidate binding visible at a `DropWith<C>` drop point.
#[derive(Clone, Copy, Debug)]
pub struct CandidateBinding {
    pub local: u32,
    /// Peeled base type (`X` for `X`, `&X`, `&mut X`) in the caller's `body_tys` table.
    pub base_ty: tc::PTy,
    pub form: BindingForm,
    pub initialized: bool,
    pub borrow: BorrowState,
}

/// Result of resolving a type's candidate `DropWith<C>` impls against live lexical bindings.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MultiResolveOutcome {
    /// Exactly one `(impl, binding)` pair matched cleanly.
    Resolved { need_idx: usize, local: u32 },
    /// No live initialized binding matched any `DropWith<C>` impl.
    Missing,
    /// Two or more live bindings (or distinct impls) matched without disambiguation.
    Ambiguous { first: u32, second: u32 },
    /// A matching binding is currently blocked by an active conflicting borrow.
    BlockedByBorrow { local: u32 },
    /// A matching binding is uninitialized or moved out at the drop point.
    Uninitialized { local: u32 },
}

/// Per-statement `DropWith<C>` elaboration plans plus the flat structural teardown arena
/// (for compiler-synthesized composite struct/enum/tuple/array teardown).
pub struct BodyDropWithPlans<'a> {
    pub plans: AVec<'a, (bd::Stmt, DropWithPlan)>,
    pub nodes: AVec<'a, StructuralDropNode>,
    pub fields: AVec<'a, StructuralField>,
    pub arms: AVec<'a, StructuralArm>,
    pub tys: tc::PortableTys<'a>,
}

impl<'a> BodyDropWithPlans<'a> {
    pub fn empty_in(alloc: Alloc<'a>) -> Self {
        Self {
            plans: AVec::new_in(alloc),
            nodes: AVec::new_in(alloc),
            fields: AVec::new_in(alloc),
            arms: AVec::new_in(alloc),
            tys: tc::PortableTys::new_in(alloc),
        }
    }

    pub fn is_empty(&self) -> bool {
        self.plans.is_empty()
    }

    pub fn plan_for(&self, stmt: bd::Stmt) -> DropWithPlan {
        match self.plans.binary_search_by_key(&stmt.0, |&(s, _)| s.0) {
            Ok(idx) => self.plans[idx].1,
            Err(_) => DropWithPlan::Normal,
        }
    }

    pub fn tree(&self) -> StructuralDropTree<'_> {
        StructuralDropTree {
            nodes: self.nodes.as_slice(),
            fields: self.fields.as_slice(),
            arms: self.arms.as_slice(),
            types: if self.nodes.is_empty() { None } else { Some(self.tys.view()) },
        }
    }
}

/// Extracts an [`ImplPattern`] from an impl's header and where-clauses.
pub fn extract_pattern(
    drop_with_tr: tc::ItemKey,
    store_tys: tc::PTys<'_>,
    generics: u32,
    self_ty: tc::PTy,
    trait_args: tc::ArgsAfterSelf,
    clauses: &[tc::PClause],
) -> Option<ImplPattern> {
    let args = store_tys.list(trait_args.list()).ok()?;
    let &ctx_ty = args.first()?;
    let mut delegates = [None; MAX_DELEGATES];
    let mut count = 0usize;
    for clause in clauses {
        if let tc::PClause::Trait { trait_, args: cargs } = *clause
            && trait_ == drop_with_tr
            && let Ok(list) = store_tys.list(cargs)
            && list.len() >= 2
            && ptys_equal(store_tys, list[1], store_tys, ctx_ty, 0)
        {
            if count < delegates.len() {
                delegates[count] = Some(list[0]);
                count += 1;
            }
        }
    }
    Some(ImplPattern { generics, self_ty, ctx_ty, delegates })
}

/// The impl-bucket [`tc::Shape`] of `ty` in `tys`, if `ty` can have a `DropWith` impl.
pub fn shape_of(tys: tc::PTys<'_>, ty: tc::PTy) -> Option<tc::Shape> {
    match tys.node(ty).ok()? {
        tc::PNode::Adt(k, _) => Some(tc::Shape::Adt(k)),
        tc::PNode::Tuple(l) => Some(tc::Shape::Tuple(u32::try_from(tys.list(l).ok()?.len()).ok()?)),
        tc::PNode::Array(_, _) => Some(tc::Shape::Array),
        tc::PNode::Slice(_) => Some(tc::Shape::Slice),
        tc::PNode::Ref(m, _) => Some(tc::Shape::Ref(m)),
        tc::PNode::Ptr(m, _) => Some(tc::Shape::Ptr(m)),
        _ => None,
    }
}

/// Peels at most one top-level reference from `ty` in `tys`, returning `(base_ty, BindingForm)`.
pub fn peel_binding_ty(tys: tc::PTys<'_>, ty: tc::PTy) -> (tc::PTy, BindingForm) {
    match tys.node(ty) {
        Ok(tc::PNode::Ref(tc::Mutbl::Not, inner)) => (inner, BindingForm::SharedRef),
        Ok(tc::PNode::Ref(tc::Mutbl::Mut, inner)) => (inner, BindingForm::MutRef),
        _ => (ty, BindingForm::Owned),
    }
}

/// Maps a resolved binding's `(BindingForm, NeedKind)` to the [`blaze_body_drops::DropWithContextPass`]
/// needed by `blaze-body-drops`.
pub fn context_pass_for(
    form: BindingForm,
    need: NeedKind,
    ctx_ref_ty: Option<tc::PTy>,
) -> Option<blaze_body_drops::DropWithContextPass> {
    use blaze_body_drops::DropWithContextPass;
    match (form, need) {
        (BindingForm::Owned, NeedKind::Shared) => {
            Some(DropWithContextPass::Borrow { borrow_mut: false, context_ref_ty: ctx_ref_ty })
        }
        (BindingForm::Owned, NeedKind::Exclusive) => {
            Some(DropWithContextPass::Borrow { borrow_mut: true, context_ref_ty: ctx_ref_ty })
        }
        (BindingForm::Owned, NeedKind::ByValue) => Some(DropWithContextPass::CopyLocal),
        (BindingForm::SharedRef, NeedKind::Shared) => Some(DropWithContextPass::CopyLocal),
        (BindingForm::MutRef, NeedKind::Shared) => {
            Some(DropWithContextPass::Reborrow { borrow_mut: false, context_ref_ty: ctx_ref_ty })
        }
        (BindingForm::MutRef, NeedKind::Exclusive) => {
            Some(DropWithContextPass::Reborrow { borrow_mut: true, context_ref_ty: ctx_ref_ty })
        }
        (BindingForm::SharedRef, NeedKind::Exclusive | NeedKind::ByValue)
        | (BindingForm::MutRef, NeedKind::ByValue) => None,
    }
}

/// Structural equality between two `PTy` handles in `tys_a` and `tys_b`.
pub fn ptys_equal(
    tys_a: tc::PTys<'_>,
    a: tc::PTy,
    tys_b: tc::PTys<'_>,
    b: tc::PTy,
    depth: u32,
) -> bool {
    if depth > MAX_TY_DEPTH {
        return false;
    }
    let (Ok(na), Ok(nb)) = (tys_a.node(a), tys_b.node(b)) else {
        return false;
    };
    match (na, nb) {
        (tc::PNode::Bool, tc::PNode::Bool)
        | (tc::PNode::Char, tc::PNode::Char)
        | (tc::PNode::Str, tc::PNode::Str)
        | (tc::PNode::Never, tc::PNode::Never) => true,
        (tc::PNode::Int(x), tc::PNode::Int(y)) => x == y,
        (tc::PNode::Uint(x), tc::PNode::Uint(y)) => x == y,
        (tc::PNode::Float(x), tc::PNode::Float(y)) => x == y,
        (tc::PNode::Param(x), tc::PNode::Param(y)) => x == y,
        (tc::PNode::ConstParam(x), tc::PNode::ConstParam(y)) => x == y,
        (
            tc::PNode::ConstValue { ty: ta, bits: ba },
            tc::PNode::ConstValue { ty: tb, bits: bb },
        ) => ba == bb && ptys_equal(tys_a, ta, tys_b, tb, depth + 1),
        (tc::PNode::Ref(ma, ia), tc::PNode::Ref(mb, ib))
        | (tc::PNode::Ptr(ma, ia), tc::PNode::Ptr(mb, ib)) => {
            ma == mb && ptys_equal(tys_a, ia, tys_b, ib, depth + 1)
        }
        (tc::PNode::Slice(ia), tc::PNode::Slice(ib)) => ptys_equal(tys_a, ia, tys_b, ib, depth + 1),
        (tc::PNode::Array(ea, ca), tc::PNode::Array(eb, cb)) => {
            ptys_equal(tys_a, ea, tys_b, eb, depth + 1)
                && ptys_equal(tys_a, ca, tys_b, cb, depth + 1)
        }
        (tc::PNode::Adt(ka, la), tc::PNode::Adt(kb, lb)) => {
            if ka != kb {
                return false;
            }
            let (Ok(sa), Ok(sb)) = (tys_a.list(la), tys_b.list(lb)) else {
                return false;
            };
            sa.len() == sb.len()
                && sa
                    .iter()
                    .zip(sb.iter())
                    .all(|(&x, &y)| ptys_equal(tys_a, x, tys_b, y, depth + 1))
        }
        (tc::PNode::Tuple(la), tc::PNode::Tuple(lb)) => {
            let (Ok(sa), Ok(sb)) = (tys_a.list(la), tys_b.list(lb)) else {
                return false;
            };
            sa.len() == sb.len()
                && sa
                    .iter()
                    .zip(sb.iter())
                    .all(|(&x, &y)| ptys_equal(tys_a, x, tys_b, y, depth + 1))
        }
        (tc::PNode::Opaque(ka, la), tc::PNode::Opaque(kb, lb)) => {
            if ka != kb {
                return false;
            }
            let (Ok(sa), Ok(sb)) = (tys_a.list(la), tys_b.list(lb)) else {
                return false;
            };
            sa.len() == sb.len()
                && sa
                    .iter()
                    .zip(sb.iter())
                    .all(|(&x, &y)| ptys_equal(tys_a, x, tys_b, y, depth + 1))
        }
        _ => false,
    }
}

/// Unifies pattern `pat` (in `pat_tys`, where `PNode::Param(i)` / `PNode::ConstParam(i)` are
/// pattern variables) against `val` (in `val_tys`), recording bindings in `subst`.
pub fn unify_pattern(
    pat_tys: tc::PTys<'_>,
    pat: tc::PTy,
    val_tys: tc::PTys<'_>,
    val: tc::PTy,
    subst: &mut [Option<tc::PTy>; MAX_IMPL_PARAMS],
    depth: u32,
) -> bool {
    if depth > MAX_TY_DEPTH {
        return false;
    }
    let Ok(pn) = pat_tys.node(pat) else {
        return false;
    };
    match pn {
        tc::PNode::Param(i) | tc::PNode::ConstParam(i) => {
            let idx = i as usize;
            if idx >= MAX_IMPL_PARAMS {
                return false;
            }
            match subst[idx] {
                Some(prev) => ptys_equal(val_tys, prev, val_tys, val, depth + 1),
                None => {
                    subst[idx] = Some(val);
                    true
                }
            }
        }
        tc::PNode::Bool => matches!(val_tys.node(val), Ok(tc::PNode::Bool)),
        tc::PNode::Char => matches!(val_tys.node(val), Ok(tc::PNode::Char)),
        tc::PNode::Str => matches!(val_tys.node(val), Ok(tc::PNode::Str)),
        tc::PNode::Never => matches!(val_tys.node(val), Ok(tc::PNode::Never)),
        tc::PNode::Int(x) => matches!(val_tys.node(val), Ok(tc::PNode::Int(y)) if x == y),
        tc::PNode::Uint(x) => matches!(val_tys.node(val), Ok(tc::PNode::Uint(y)) if x == y),
        tc::PNode::Float(x) => matches!(val_tys.node(val), Ok(tc::PNode::Float(y)) if x == y),
        tc::PNode::ConstValue { ty: ta, bits: ba } => {
            matches!(val_tys.node(val), Ok(tc::PNode::ConstValue { ty: tb, bits: bb }) if ba == bb && unify_pattern(pat_tys, ta, val_tys, tb, subst, depth + 1))
        }
        tc::PNode::Ref(mp, ip) => {
            matches!(val_tys.node(val), Ok(tc::PNode::Ref(mv, iv)) if mp == mv && unify_pattern(pat_tys, ip, val_tys, iv, subst, depth + 1))
        }
        tc::PNode::Ptr(mp, ip) => {
            matches!(val_tys.node(val), Ok(tc::PNode::Ptr(mv, iv)) if mp == mv && unify_pattern(pat_tys, ip, val_tys, iv, subst, depth + 1))
        }
        tc::PNode::Slice(ip) => {
            matches!(val_tys.node(val), Ok(tc::PNode::Slice(iv)) if unify_pattern(pat_tys, ip, val_tys, iv, subst, depth + 1))
        }
        tc::PNode::Array(ep, cp) => {
            matches!(val_tys.node(val), Ok(tc::PNode::Array(ev, cv)) if unify_pattern(pat_tys, ep, val_tys, ev, subst, depth + 1) && unify_pattern(pat_tys, cp, val_tys, cv, subst, depth + 1))
        }
        tc::PNode::Adt(kp, lp) => {
            let Ok(tc::PNode::Adt(kv, lv)) = val_tys.node(val) else {
                return false;
            };
            if kp != kv {
                return false;
            }
            let (Ok(sp), Ok(sv)) = (pat_tys.list(lp), val_tys.list(lv)) else {
                return false;
            };
            sp.len() == sv.len()
                && sp
                    .iter()
                    .zip(sv.iter())
                    .all(|(&x, &y)| unify_pattern(pat_tys, x, val_tys, y, subst, depth + 1))
        }
        tc::PNode::Tuple(lp) => {
            let Ok(tc::PNode::Tuple(lv)) = val_tys.node(val) else {
                return false;
            };
            let (Ok(sp), Ok(sv)) = (pat_tys.list(lp), val_tys.list(lv)) else {
                return false;
            };
            sp.len() == sv.len()
                && sp
                    .iter()
                    .zip(sv.iter())
                    .all(|(&x, &y)| unify_pattern(pat_tys, x, val_tys, y, subst, depth + 1))
        }
        _ => false,
    }
}

/// Collects ALL matching [`MatchedNeed`]s for `self_ty` (in `body_tys`) across all `DropWith<C>`
/// impls returned by `lookup_impls(shape)` (pattern `PTy` handles in `store_tys`).
///
/// Unlike single-match lookup, this tests every impl header whose `Self` pattern unifies with
/// `self_ty`, enabling a type like `Vec<T>` to implement both `DropWith<&BumpArena>` and
/// `DropWith<Alloc<'_>>` and disambiguate against the live context or pinned region.
pub fn resolve_all_needs<'a, 'p, F>(
    lookup_impls: &F,
    store_tys: tc::PTys<'_>,
    body_tys: tc::PTys<'_>,
    self_ty: tc::PTy,
    out: &mut AVec<'a, MatchedNeed>,
    alloc: Alloc<'a>,
) where
    F: Fn(tc::Shape) -> &'p [ImplPattern],
{
    with alloc = alloc {
        resolve_all_needs_depth(lookup_impls, store_tys, body_tys, self_ty, NeedSink::Stored(out), 0);
    }
}

pub(super) fn resolve_needs_in<'p, F>(
    lookup_impls: &F,
    store_tys: tc::PTys<'_>,
    body_tys: tc::PTys<'_>,
    self_ty: tc::PTy,
    out: &mut Vec<MatchedNeed>,
) using alloc: Alloc<'_>
where
    F: Fn(tc::Shape) -> &'p [ImplPattern],
{
    resolve_all_needs_depth(lookup_impls, store_tys, body_tys, self_ty, NeedSink::Capability(out), 0);
}

enum NeedSink<'s, 'a> {
    Stored(&'s mut AVec<'a, MatchedNeed>),
    Capability(&'s mut Vec<MatchedNeed>),
}

impl NeedSink<'_, '_> {
    fn push_unique(&mut self, store_tys: tc::PTys<'_>, need: MatchedNeed) using alloc: Alloc<'_> {
        let current = match self {
            Self::Stored(out) => out.as_slice(),
            Self::Capability(out) => out.as_slice(),
        };
        if current.iter().any(|prev| {
            prev.kind == need.kind
                && ptys_equal(store_tys, prev.base_pat, store_tys, need.base_pat, 0)
                && prev.subst == need.subst
        }) {
            return;
        }
        match self {
            Self::Stored(out) => out.push(need),
            Self::Capability(out) => out.push(need),
        }
    }
}

fn resolve_all_needs_depth<'p, F>(
    lookup_impls: &F,
    store_tys: tc::PTys<'_>,
    body_tys: tc::PTys<'_>,
    self_ty: tc::PTy,
    mut out: NeedSink<'_, '_>,
    depth: u32,
) using alloc: Alloc<'_>
where
    F: Fn(tc::Shape) -> &'p [ImplPattern],
{
    if depth > MAX_DELEGATE_DEPTH {
        return;
    }
    let Some(shape) = shape_of(body_tys, self_ty) else {
        return;
    };
    for pat in lookup_impls(shape) {
        let mut subst = [None; MAX_IMPL_PARAMS];
        if !unify_pattern(store_tys, pat.self_ty, body_tys, self_ty, &mut subst, 0) {
            continue;
        }
        // If `ctx_ty` is a bare `Param(c)` delegated via `where Inner: DropWith<C>` (e.g.
        // `Option<T>`, `Result<T, E>`, `(T, U)`), resolve through all delegated inner types and
        // intersect their candidate needs.
        if matches!(store_tys.node(pat.ctx_ty), Ok(tc::PNode::Param(_))) {
            let mut acc = guard(Vec::<MatchedNeed>::new(), alloc);
            let mut first = true;
            let mut ok = false;
            for del_pat in pat.delegates.into_iter().flatten() {
                let Ok(tc::PNode::Param(p_idx)) = store_tys.node(del_pat) else {
                    ok = false;
                    break;
                };
                let Some(inner_ty) = subst.get(p_idx as usize).copied().flatten() else {
                    ok = false;
                    break;
                };
                let mut inner_needs = guard(Vec::new(), alloc);
                resolve_all_needs_depth(
                    lookup_impls,
                    store_tys,
                    body_tys,
                    inner_ty,
                    NeedSink::Capability(&mut inner_needs.0),
                    depth + 1,
                );
                if inner_needs.0.is_empty() {
                    ok = false;
                    break;
                }
                if first {
                    acc = inner_needs;
                    first = false;
                    ok = true;
                } else {
                    let mut kept = 0;
                    for read in 0..acc.0.len() {
                        let a = acc.0[read];
                        if inner_needs.0.iter().any(|b| {
                            a.kind == b.kind
                                && ptys_equal(store_tys, a.base_pat, store_tys, b.base_pat, 0)
                        }) {
                            acc.0[kept] = a;
                            kept += 1;
                        }
                    }
                    acc.0.truncate(kept);
                    if acc.0.is_empty() {
                        ok = false;
                        break;
                    }
                }
            }
            if ok {
                for n in acc.0.iter().copied() {
                    out.push_unique(store_tys, n);
                }
            }
            continue;
        }
        let Ok(ctx_node) = store_tys.node(pat.ctx_ty) else {
            continue;
        };
        let (kind, base_pat) = match ctx_node {
            tc::PNode::Ref(tc::Mutbl::Not, inner) => (NeedKind::Shared, inner),
            tc::PNode::Ref(tc::Mutbl::Mut, inner) => (NeedKind::Exclusive, inner),
            _ => (NeedKind::ByValue, pat.ctx_ty),
        };
        // If this concrete-context impl carries `where T: DropWith<ctx_ty>` delegate bounds
        // (e.g. `impl<'a, T: DropWith<&'a Ctx>> DropWith<&'a Ctx> for Vec<T>`), verify every
        // delegated inner type also resolves a compatible need.
        let mut delegates_ok = true;
        for del_pat in pat.delegates.into_iter().flatten() {
            let Ok(tc::PNode::Param(p_idx)) = store_tys.node(del_pat) else {
                delegates_ok = false;
                break;
            };
            let Some(inner_ty) = subst.get(usize::try_from(p_idx).unwrap_or(usize::MAX)).copied().flatten() else {
                delegates_ok = false;
                break;
            };
            let mut inner_needs = guard(Vec::new(), alloc);
            resolve_all_needs_depth(
                lookup_impls,
                store_tys,
                body_tys,
                inner_ty,
                NeedSink::Capability(&mut inner_needs.0),
                depth + 1,
            );
            let matched_inner = inner_needs.0.iter().any(|n| {
                n.kind == kind && ptys_equal(store_tys, n.base_pat, store_tys, base_pat, 0)
            });
            if !matched_inner {
                delegates_ok = false;
                break;
            }
        }
        if delegates_ok {
            out.push_unique(store_tys, MatchedNeed { kind, base_pat, subst });
        }
    }
}

/// Selects the unique `(need_idx, local)` pair across all `needs` matching `self_ty` against live
/// lexical `candidates` in scope (shared by both linearity checking and drop elaboration).
pub fn select_need_for_candidates(
    needs: &[MatchedNeed],
    candidates: &[CandidateBinding],
    store_tys: tc::PTys<'_>,
    body_tys: tc::PTys<'_>,
    scratch_bindings: &mut AVec<'_, ScopeBinding>,
) -> MultiResolveOutcome {
    select_need(needs, |need| {
        scratch_bindings.clear();
        scratch_bindings.extend(scope_bindings(candidates, store_tys, body_tys, need));
        resolve_drop_with_context(scratch_bindings.as_slice(), need.kind.to_context_need(MATCH_TY))
    })
}

const MATCH_TY: TyId = TyId(1);
const OTHER_TY: TyId = TyId(0);

fn scope_bindings<'s>(
    candidates: &'s [CandidateBinding],
    store_tys: tc::PTys<'s>,
    body_tys: tc::PTys<'s>,
    need: &'s MatchedNeed,
) -> impl Iterator<Item = ScopeBinding> + 's {
    candidates.iter().map(move |c| ScopeBinding {
        local: c.local,
        ty: if binding_matches(need, store_tys, body_tys, c.base_ty) { MATCH_TY } else { OTHER_TY },
        form: c.form,
        initialized: c.initialized,
        borrow: c.borrow,
        depth: 0,
    })
}

pub(super) fn select_need_in(
    needs: &[MatchedNeed],
    candidates: &[CandidateBinding],
    store_tys: tc::PTys<'_>,
    body_tys: tc::PTys<'_>,
    scratch: &mut Vec<ScopeBinding>,
) -> MultiResolveOutcome using alloc: Alloc<'_> {
    select_need(needs, |need| {
        scratch.clear();
        with alloc = alloc {
            for binding in scope_bindings(candidates, store_tys, body_tys, need) {
                scratch.push(binding);
            }
        }
        resolve_drop_with_context(scratch.as_slice(), need.kind.to_context_need(MATCH_TY))
    })
}

fn select_need(
    needs: &[MatchedNeed],
    mut resolve: impl FnMut(&MatchedNeed) -> Result<tc::drop_with::ResolvedContext, DropWithResolveError>,
) -> MultiResolveOutcome {

    let mut ok_match: Option<(usize, u32)> = None;
    let mut ambig: Option<(u32, u32)> = None;
    let mut blocked: Option<u32> = None;
    let mut uninit: Option<u32> = None;

    for (idx, need) in needs.iter().enumerate() {
        match resolve(need) {
            Ok(res) => {
                if let Some((_, prev_local)) = ok_match {
                    return MultiResolveOutcome::Ambiguous { first: prev_local, second: res.local };
                }
                ok_match = Some((idx, res.local));
            }
            Err(DropWithResolveError::Ambiguous { first, second, .. }) => {
                if ambig.is_none() {
                    ambig = Some((first, second));
                }
            }
            Err(DropWithResolveError::BlockedByBorrow { local, .. }) => {
                if blocked.is_none() {
                    blocked = Some(local);
                }
            }
            Err(DropWithResolveError::Uninitialized { local, .. }) => {
                if uninit.is_none() {
                    uninit = Some(local);
                }
            }
            Err(DropWithResolveError::Missing { .. }) => {}
        }
    }

    if let Some((first, second)) = ambig {
        return MultiResolveOutcome::Ambiguous { first, second };
    }
    if let Some((need_idx, local)) = ok_match {
        if let Some(b_loc) = blocked
            && b_loc != local
        {
            return MultiResolveOutcome::Ambiguous { first: local, second: b_loc };
        }
        return MultiResolveOutcome::Resolved { need_idx, local };
    }
    if let Some(local) = blocked {
        return MultiResolveOutcome::BlockedByBorrow { local };
    }
    if let Some(local) = uninit {
        return MultiResolveOutcome::Uninitialized { local };
    }
    MultiResolveOutcome::Missing
}

/// Returns `true` iff a lexical binding whose peeled base type is `binding_base_ty` (in `body_tys`)
/// satisfies `need`'s context pattern `base_pat` (in `store_tys`).
pub fn binding_matches(
    need: &MatchedNeed,
    store_tys: tc::PTys<'_>,
    body_tys: tc::PTys<'_>,
    binding_base_ty: tc::PTy,
) -> bool {
    let mut subst = need.subst;
    unify_pattern(store_tys, need.base_pat, body_tys, binding_base_ty, &mut subst, 0)
}

/// Whether ADT `adt` is `#[blaze::linear]` itself or holds a `#[blaze::linear]` ADT inside any
/// owned field (transitively through structs, enums, tuples, arrays, and records).
pub fn adt_holds_linear<P: crate::seam::FrontEnd>(
    program: &P,
    adt: tc::ItemKey,
    depth: u32,
) -> bool {
    if depth > MAX_STRUCTURAL_DEPTH {
        return false;
    }
    if program.adt_is_linear(adt) {
        return true;
    }
    if program.lang_item(tc::LangItem::ManuallyDrop).ok().flatten() == Some(adt)
        || program.lang_item(tc::LangItem::PhantomData).ok().flatten() == Some(adt)
    {
        return false;
    }
    let Some(info) = program.adt(adt) else {
        return false;
    };
    if matches!(info.kind, tc::AdtKind::Union) {
        return false;
    }
    for f in info.fields {
        if ptys_holds_linear(program, info.types, f.ty, depth + 1) {
            return true;
        }
    }
    false
}

/// Whether `ty` in a plain `PTys` table is or transitively contains a `#[blaze::linear]` ADT in an
/// owned position.
pub fn ptys_holds_linear<P: crate::seam::FrontEnd>(
    program: &P,
    tys: tc::PTys<'_>,
    ty: tc::PTy,
    depth: u32,
) -> bool {
    if depth > MAX_STRUCTURAL_DEPTH {
        return false;
    }
    let Ok(node) = tys.node(ty) else {
        return false;
    };
    match node {
        tc::PNode::Adt(k, args) => {
            if program.adt_is_linear(k) {
                return true;
            }
            if program.lang_item(tc::LangItem::ManuallyDrop).ok().flatten() == Some(k)
                || program.lang_item(tc::LangItem::PhantomData).ok().flatten() == Some(k)
            {
                return false;
            }
            if let Ok(list) = tys.list(args) {
                for &a in list {
                    if ptys_holds_linear(program, tys, a, depth + 1) {
                        return true;
                    }
                }
            }
            adt_holds_linear(program, k, depth + 1)
        }
        tc::PNode::Tuple(l) | tc::PNode::Record(_, l) => {
            if let Ok(list) = tys.list(l) {
                for &a in list {
                    if ptys_holds_linear(program, tys, a, depth + 1) {
                        return true;
                    }
                }
            }
            false
        }
        tc::PNode::Array(e, _) | tc::PNode::Slice(e) | tc::PNode::Pat(e, _) => {
            ptys_holds_linear(program, tys, e, depth + 1)
        }
        _ => false,
    }
}

/// O(N_types) fast check: `true` iff `program` declares `#[blaze::drop_with]` and `done.types`
/// mentions at least one `#[blaze::linear]` ADT (directly or inside a composite struct/enum).
pub fn body_may_use_drop_with<P: crate::seam::FrontEnd>(
    program: &P,
    done: &tc::Checked<'_>,
) -> bool {
    if program.drop_with_trait().is_none() {
        return false;
    }
    let tys = done.types.view();
    for node in tys.nodes() {
        if let tc::PNode::Adt(k, _) = *node
            && adt_holds_linear(program, k, 0)
        {
            return true;
        }
    }
    false
}

/// Whether `ty` (in `body` / `tys`) is or transitively contains a `#[blaze::linear]` ADT (through
/// type arguments OR owned ADT fields).
fn ty_mentions_linear<P: crate::seam::FrontEnd>(
    program: &P,
    body: bd::Verified<'_>,
    tys: tc::PTys<'_>,
    ty: tc::PTy,
    depth: u32,
) -> bool {
    if depth > MAX_STRUCTURAL_DEPTH {
        return false;
    }
    let Ok(node) = body.body().ty(&tys, ty) else {
        return false;
    };
    match node {
        tc::PNode::Adt(k, args) => {
            if program.adt_is_linear(k) {
                return true;
            }
            if program.lang_item(tc::LangItem::ManuallyDrop).ok().flatten() == Some(k)
                || program.lang_item(tc::LangItem::PhantomData).ok().flatten() == Some(k)
            {
                return false;
            }
            if let Ok(list) = body.body().ty_list(&tys, args) {
                for a in list.iter() {
                    if ty_mentions_linear(program, body, tys, a, depth + 1) {
                        return true;
                    }
                }
            }
            adt_holds_linear(program, k, depth + 1)
        }
        tc::PNode::Tuple(l) | tc::PNode::Record(_, l) => {
            if let Ok(list) = body.body().ty_list(&tys, l) {
                for a in list.iter() {
                    if ty_mentions_linear(program, body, tys, a, depth + 1) {
                        return true;
                    }
                }
            }
            false
        }
        tc::PNode::Array(e, _) | tc::PNode::Slice(e) | tc::PNode::Pat(e, _) => {
            ty_mentions_linear(program, body, tys, e, depth + 1)
        }
        _ => false,
    }
}

/// Copies a `PTy` from `(src_body, src_tys)` (or plain `src_tys` when `src_body` is `None`) into
/// `dst`, substituting `PNode::Param(i)` / `PNode::ConstParam(i)` from `subst_args` (whose handles
/// already live in `dst`).
pub(crate) fn copy_ty_into_portable<'a>(
    src_body: Option<bd::Verified<'_>>,
    src_tys: tc::PTys<'_>,
    ty: tc::PTy,
    subst_args: &[tc::PTy],
    dst: &mut tc::PortableTys<'a>,
    alloc: Alloc<'a>,
    depth: u32,
) -> Option<tc::PTy> {
    if depth > MAX_TY_DEPTH {
        return None;
    }
    let node = match src_body {
        Some(b) => b.body().ty(&src_tys, ty).ok()?,
        None => src_tys.node(ty).ok()?,
    };
    let copy_list = |list: tc::List, dst: &mut tc::PortableTys<'a>| -> Option<tc::List> {
        let mut items = guard(Vec::new(), alloc);
        with alloc = alloc {
            match src_body {
                Some(b) => {
                    let it = b.body().ty_list(&src_tys, list).ok()?;
                    for t in it.iter() {
                        items.0.push(copy_ty_into_portable(src_body, src_tys, t, subst_args, dst, alloc, depth + 1)?);
                    }
                }
                None => {
                    let sl = src_tys.list(list).ok()?;
                    for &t in sl {
                        items.0.push(copy_ty_into_portable(None, src_tys, t, subst_args, dst, alloc, depth + 1)?);
                    }
                }
            }
        }
        dst.intern_list(items.0.as_slice()).ok()
    };
    let mapped = match node {
        tc::PNode::Param(i) | tc::PNode::ConstParam(i) => {
            if let Some(&rep) = subst_args.get(i as usize) {
                return Some(rep);
            }
            node
        }
        tc::PNode::Bool
        | tc::PNode::Char
        | tc::PNode::Int(_)
        | tc::PNode::Uint(_)
        | tc::PNode::Float(_)
        | tc::PNode::Str
        | tc::PNode::Never
        | tc::PNode::Infer
        | tc::PNode::Error
        | tc::PNode::ExAuto(_)
        | tc::PNode::Foreign(_) => node,
        tc::PNode::Ref(m, inner) => {
            tc::PNode::Ref(m, copy_ty_into_portable(src_body, src_tys, inner, subst_args, dst, alloc, depth + 1)?)
        }
        tc::PNode::OutRef(inner) => {
            tc::PNode::OutRef(copy_ty_into_portable(src_body, src_tys, inner, subst_args, dst, alloc, depth + 1)?)
        }
        tc::PNode::Ptr(m, inner) => {
            tc::PNode::Ptr(m, copy_ty_into_portable(src_body, src_tys, inner, subst_args, dst, alloc, depth + 1)?)
        }
        tc::PNode::Slice(inner) => {
            tc::PNode::Slice(copy_ty_into_portable(src_body, src_tys, inner, subst_args, dst, alloc, depth + 1)?)
        }
        tc::PNode::Array(elem, len) => {
            let elem = copy_ty_into_portable(src_body, src_tys, elem, subst_args, dst, alloc, depth + 1)?;
            let len = copy_ty_into_portable(src_body, src_tys, len, subst_args, dst, alloc, depth + 1)?;
            tc::PNode::Array(elem, len)
        }
        tc::PNode::ConstValue { ty: ct, bits } => {
            let ct = copy_ty_into_portable(src_body, src_tys, ct, subst_args, dst, alloc, depth + 1)?;
            tc::PNode::ConstValue { ty: ct, bits }
        }
        tc::PNode::Future(e, a, b) => {
            let a = copy_ty_into_portable(src_body, src_tys, a, subst_args, dst, alloc, depth + 1)?;
            let b = copy_ty_into_portable(src_body, src_tys, b, subst_args, dst, alloc, depth + 1)?;
            tc::PNode::Future(e, a, b)
        }
        tc::PNode::Pat(base, list) => {
            let base = copy_ty_into_portable(src_body, src_tys, base, subst_args, dst, alloc, depth + 1)?;
            let list = copy_list(list, dst)?;
            tc::PNode::Pat(base, list)
        }
        tc::PNode::Tuple(list) => tc::PNode::Tuple(copy_list(list, dst)?),
        tc::PNode::Record(s, list) => tc::PNode::Record(s, copy_list(list, dst)?),
        tc::PNode::Union(list) => tc::PNode::Union(copy_list(list, dst)?),
        tc::PNode::Adt(k, list) => tc::PNode::Adt(k, copy_list(list, dst)?),
        tc::PNode::FnDef(k, list) => tc::PNode::FnDef(k, copy_list(list, dst)?),
        tc::PNode::FnPtr(list, hdr) => tc::PNode::FnPtr(copy_list(list, dst)?, hdr),
        tc::PNode::Closure { owner, ordinal, args } => tc::PNode::Closure {
            owner,
            ordinal,
            args: copy_list(args, dst)?,
        },
        tc::PNode::Coroutine { owner, ordinal, args } => tc::PNode::Coroutine {
            owner,
            ordinal,
            args: copy_list(args, dst)?,
        },
        tc::PNode::Alias { trait_, name, args } => tc::PNode::Alias {
            trait_,
            name,
            args: copy_list(args, dst)?,
        },
        tc::PNode::Opaque(k, list) => tc::PNode::Opaque(k, copy_list(list, dst)?),
        tc::PNode::Dynamic(list) => tc::PNode::Dynamic(copy_list(list, dst)?),
        tc::PNode::ExTrait(k, list) => tc::PNode::ExTrait(k, copy_list(list, dst)?),
        tc::PNode::ExProj { trait_, name, args, term } => {
            let args = copy_list(args, dst)?;
            let term = copy_ty_into_portable(src_body, src_tys, term, subst_args, dst, alloc, depth + 1)?;
            tc::PNode::ExProj { trait_, name, args, term }
        }
    };
    dst.intern(mapped).ok()
}

/// Checks whether a `DropWith`-droppable type `ty` (in `tys`) has any element/payload that needs
/// drop (`Drop` impl, `OwnedBox`, or nested linear payload) — used by the 0-instruction
/// `#[blaze::bump_alloc]` elision fast path.
///
/// - For `Vec<u32>` (`fields: ptr: *mut u32, len: usize`, arg `u32`): returns `NeedsDrop::No`
///   -> safe to elide `DropWith` on a `#[blaze::bump_alloc]` region!
/// - For `Vec<HasDrop>` (arg `HasDrop: Drop`): returns `NeedsDrop::Yes` -> MUST run `DropWith`!
/// - For `Vec<T>` (generic param `T`): returns `NeedsDrop::Generic` -> MUST NOT elide!
fn payload_needs_drop<P: crate::seam::FrontEnd>(
    program: &P,
    fn_index: usize,
    tys: tc::PTys<'_>,
    ty: tc::PTy,
    alloc: Alloc<'_>,
    depth: u32,
) -> blaze_body_drops::NeedsDrop {
    use blaze_body_drops::NeedsDrop;
    if depth > 32 {
        return NeedsDrop::Yes;
    }
    let Ok(node) = tys.node(ty) else {
        return NeedsDrop::Yes;
    };
    match node {
        tc::PNode::Bool
        | tc::PNode::Char
        | tc::PNode::Int(_)
        | tc::PNode::Uint(_)
        | tc::PNode::Float(_)
        | tc::PNode::Never
        | tc::PNode::Ref(..)
        | tc::PNode::Ptr(..)
        | tc::PNode::FnDef(..)
        | tc::PNode::FnPtr(..)
        | tc::PNode::Str
        | tc::PNode::ConstValue { .. } => NeedsDrop::No,
        tc::PNode::Param(_) | tc::PNode::Alias { .. } | tc::PNode::Opaque(..) | tc::PNode::ConstParam(_) => {
            NeedsDrop::Generic
        }
        tc::PNode::Tuple(l) | tc::PNode::Record(_, l) => {
            let Ok(entries) = tys.list(l) else {
                return NeedsDrop::Yes;
            };
            let mut generic = false;
            for &sub in entries {
                match payload_needs_drop(program, fn_index, tys, sub, alloc, depth + 1) {
                    NeedsDrop::Yes => return NeedsDrop::Yes,
                    NeedsDrop::Generic => generic = true,
                    NeedsDrop::No => {}
                }
            }
            if generic { NeedsDrop::Generic } else { NeedsDrop::No }
        }
        tc::PNode::Array(elem, _) | tc::PNode::Slice(elem) | tc::PNode::Pat(elem, _) => {
            payload_needs_drop(program, fn_index, tys, elem, alloc, depth + 1)
        }
        tc::PNode::Adt(k, args) => {
            if program.lang_item(tc::LangItem::ManuallyDrop).ok().flatten() == Some(k)
                || program.lang_item(tc::LangItem::PhantomData).ok().flatten() == Some(k)
            {
                return NeedsDrop::No;
            }
            if program.lang_item(tc::LangItem::OwnedBox).ok().flatten() == Some(k) {
                return NeedsDrop::Yes;
            }
            // A nested linear type inside a container's element/field conservatively needs drop
            // unless it is the top-level `DropWith` container (`depth == 0`) itself.
            if depth > 0 && program.adt_is_linear(k) {
                return NeedsDrop::Yes;
            }
            if let Some((drop_trait, _)) = program.drop_trait()
                && program.adt_drop_impl(fn_index, drop_trait, k, alloc).ok().flatten().is_some()
            {
                return NeedsDrop::Yes;
            }
            let Some(info) = program.adt(k) else {
                return NeedsDrop::Yes;
            };
            if matches!(info.kind, tc::AdtKind::Union) {
                return NeedsDrop::No;
            }
            let mut generic = false;
            let arg_slice = tys.list(args).unwrap_or(&[]);
            for &a in arg_slice {
                if matches!(tys.node(a), Ok(tc::PNode::ConstValue { .. } | tc::PNode::ConstParam(_))) {
                    continue;
                }
                match payload_needs_drop(program, fn_index, tys, a, alloc, depth + 1) {
                    NeedsDrop::Yes => return NeedsDrop::Yes,
                    NeedsDrop::Generic => generic = true,
                    NeedsDrop::No => {}
                }
            }
            for f in info.fields {
                if let Ok(tc::PNode::Param(_)) = info.types.node(f.ty) {
                    // Already checked via `arg_slice` above.
                    continue;
                }
                match payload_needs_drop(program, fn_index, info.types, f.ty, alloc, depth + 1) {
                    NeedsDrop::Yes => return NeedsDrop::Yes,
                    NeedsDrop::Generic => generic = true,
                    NeedsDrop::No => {}
                }
            }
            if generic { NeedsDrop::Generic } else { NeedsDrop::No }
        }
        _ => NeedsDrop::Yes,
    }
}

/// Checks whether a plain `PTys` type `ty` needs standard `Drop` (for non-linear sibling fields
/// inside a structurally elaborated composite).
fn classify_needs_drop_portable<P: crate::seam::FrontEnd>(
    program: &P,
    fn_index: usize,
    tys: tc::PTys<'_>,
    ty: tc::PTy,
    alloc: Alloc<'_>,
    depth: u32,
) -> blaze_body_drops::NeedsDrop {
    use blaze_body_drops::NeedsDrop;
    if depth > 32 {
        return NeedsDrop::Yes;
    }
    let Ok(node) = tys.node(ty) else {
        return NeedsDrop::Yes;
    };
    match node {
        tc::PNode::Bool
        | tc::PNode::Char
        | tc::PNode::Int(_)
        | tc::PNode::Uint(_)
        | tc::PNode::Float(_)
        | tc::PNode::Never
        | tc::PNode::Ref(..)
        | tc::PNode::Ptr(..)
        | tc::PNode::FnDef(..)
        | tc::PNode::FnPtr(..)
        | tc::PNode::Str => NeedsDrop::No,
        tc::PNode::Param(_) | tc::PNode::Alias { .. } | tc::PNode::Opaque(..) | tc::PNode::ConstParam(_) => {
            NeedsDrop::Generic
        }
        tc::PNode::Tuple(l) | tc::PNode::Record(_, l) => {
            let Ok(entries) = tys.list(l) else {
                return NeedsDrop::Yes;
            };
            let mut generic = false;
            for &sub in entries {
                match classify_needs_drop_portable(program, fn_index, tys, sub, alloc, depth + 1) {
                    NeedsDrop::Yes => return NeedsDrop::Yes,
                    NeedsDrop::Generic => generic = true,
                    NeedsDrop::No => {}
                }
            }
            if generic { NeedsDrop::Generic } else { NeedsDrop::No }
        }
        tc::PNode::Array(elem, _) | tc::PNode::Slice(elem) | tc::PNode::Pat(elem, _) => {
            classify_needs_drop_portable(program, fn_index, tys, elem, alloc, depth + 1)
        }
        tc::PNode::Adt(k, args) => {
            if program.lang_item(tc::LangItem::ManuallyDrop).ok().flatten() == Some(k)
                || program.lang_item(tc::LangItem::PhantomData).ok().flatten() == Some(k)
            {
                return NeedsDrop::No;
            }
            if program.lang_item(tc::LangItem::OwnedBox).ok().flatten() == Some(k) {
                return NeedsDrop::Yes;
            }
            if let Some((drop_trait, _)) = program.drop_trait()
                && program.adt_drop_impl(fn_index, drop_trait, k, alloc).ok().flatten().is_some()
            {
                return NeedsDrop::Yes;
            }
            let Some(info) = program.adt(k) else {
                return NeedsDrop::Yes;
            };
            if matches!(info.kind, tc::AdtKind::Union) {
                return NeedsDrop::No;
            }
            let mut generic = false;
            let arg_slice = tys.list(args).unwrap_or(&[]);
            for &a in arg_slice {
                if matches!(tys.node(a), Ok(tc::PNode::ConstValue { .. } | tc::PNode::ConstParam(_))) {
                    continue;
                }
                match classify_needs_drop_portable(program, fn_index, tys, a, alloc, depth + 1) {
                    NeedsDrop::Yes => return NeedsDrop::Yes,
                    NeedsDrop::Generic => generic = true,
                    NeedsDrop::No => {}
                }
            }
            for f in info.fields {
                if let Ok(tc::PNode::Param(_)) = info.types.node(f.ty) {
                    continue;
                }
                match classify_needs_drop_portable(program, fn_index, info.types, f.ty, alloc, depth + 1) {
                    NeedsDrop::Yes => return NeedsDrop::Yes,
                    NeedsDrop::Generic => generic = true,
                    NeedsDrop::No => {}
                }
            }
            if generic { NeedsDrop::Generic } else { NeedsDrop::No }
        }
        _ => NeedsDrop::Yes,
    }
}

/// Resolves the type of `place` in `body` (owned local or field projection; returns `None` for
/// places behind a `Deref`, since `DropWith` never elaborates behind references).
fn owned_place_ty(body: bd::Verified<'_>, place: bd::Place) -> Option<tc::PTy> {
    let mut cur = place;
    let mut field_ty: Option<tc::PTy> = None;
    loop {
        let row = body.place(cur);
        match (row.parent, row.proj) {
            (_, None) => return Some(field_ty.unwrap_or_else(|| body.local(row.local).ty)),
            (_, Some(bd::Proj::Deref)) => return None,
            (Some(parent), Some(bd::Proj::Field { ty, .. })) => {
                if field_ty.is_none() {
                    field_ty = Some(ty);
                }
                cur = parent;
            }
            (Some(parent), Some(_)) => {
                cur = parent;
            }
            (None, Some(_)) => return None,
        }
    }
}

fn local_placeholders_in_flow<'a, A: core::alloc::Allocator + Copy>(
    flow: &fl::Flow<A>,
    local: fl::Local,
) -> Guarded<'a, Vec<fl::Origin>>
using alloc: Alloc<'a>
{
    let mut out = guard(Vec::new(), alloc);
    let o_count = flow.origins as usize;
    if o_count == 0 {
        return out;
    }
    let mut seen = guard(Vec::from_elem(false, o_count), alloc);
    let mut stack = guard(Vec::new(), alloc);
    for &(l, o) in flow.local_origins.iter() {
        if l == local && o.index() < o_count && !seen.0[o.index()] {
            seen.0[o.index()] = true;
            stack.0.push(o);
        }
    }
    while let Some(cur) = stack.0.pop() {
        if flow.placeholder.get(cur.index()).copied().unwrap_or(false) {
            out.0.push(cur);
        }
        for &(_, a, b) in flow.subsets.iter() {
            if a == cur && b.index() < o_count && !seen.0[b.index()] {
                seen.0[b.index()] = true;
                stack.0.push(b);
            } else if b == cur && a.index() < o_count && !seen.0[a.index()] {
                seen.0[a.index()] = true;
                stack.0.push(a);
            }
        }
    }
    out
}

fn brand_compatible_in_flow<A: core::alloc::Allocator + Copy>(
    flow: &fl::Flow<A>,
    dropped: fl::Local,
    cand: fl::Local,
) -> bool using alloc: Alloc<'_> {
    let dp = local_placeholders_in_flow(flow, dropped);
    if dp.0.is_empty() {
        return true;
    }
    let cp = local_placeholders_in_flow(flow, cand);
    if cp.0.is_empty() {
        return true;
    }
    dp.0.iter().any(|o| cp.0.contains(o))
}

/// Computes per-`StmtKind::Drop` [`DropWithPlan`]s and the flat structural teardown arena for a
/// verified `blaze-body` body (including normal exits, `?`, early returns, overwrites, and panic
/// `BlockKind::Cleanup` blocks) using [`resolve_drop_with_context`].
///
/// Supports:
/// - G3: Multi-impl `DropWith<C>` disambiguation across all matching impl headers + 0-instruction
///   elision for `!needs_drop` payloads on `#[blaze::bump_alloc]` / `BumpAlloc` regions.
/// - G4: Compiler-synthesized structural field-by-field teardown in reverse declaration order for
///   arbitrary structs, enums, tuples, and fixed-size arrays (nested arbitrarily deep).
///
/// Returns `Ok(plans)` sorted by `Stmt` (empty when the body has no `DropWith` drops), or
/// `Err(ResolveError::Missing(q))` when a `DropWith` impl bucket has not yet been loaded (so
/// the caller can call `program.make_asked(fn_index)` and retry).
#[expect(clippy::too_many_arguments, reason = "front-end context, body, types, projected flow, explicit region owners, and allocator")]
pub fn compute_body_drop_with_plans<'a, P: crate::seam::FrontEnd, A: core::alloc::Allocator + Copy>(
    program: &P,
    fn_index: usize,
    body: bd::Verified<'_>,
    tys: tc::PTys<'_>,
    proj: &blaze_body_flow::Projected<A>,
    body_params: &[tc::PatId],
    local_region_owners: &[(tc::PatId, tc::PatId)],
    alloc: Alloc<'a>,
) -> Result<BodyDropWithPlans<'a>, tc::ResolveError> {
    with alloc = alloc {
        compute_plans(program, fn_index, body, tys, proj, body_params, local_region_owners)
    }
}

fn compute_plans<'a, P: crate::seam::FrontEnd, A: core::alloc::Allocator + Copy>(
    program: &P,
    fn_index: usize,
    body: bd::Verified<'_>,
    tys: tc::PTys<'_>,
    proj: &blaze_body_flow::Projected<A>,
    body_params: &[tc::PatId],
    local_region_owners: &[(tc::PatId, tc::PatId)],
) -> Result<BodyDropWithPlans<'a>, tc::ResolveError>
using alloc: Alloc<'a>
{
    let mut out = BodyDropWithPlans::empty_in(alloc);
    let Some((dw_tr, Some(dw_fn))) = program.drop_with_trait() else {
        return Ok(out);
    };

    // Fast path: check whether any `StmtKind::Drop` in `body` drops a type mentioning a linear ADT.
    let mut has_linear_drop = false;
    for s_idx in 0..body.stmts() {
        if let bd::StmtKind::Drop { place, .. } = body.stmt(bd::Stmt(s_idx)).kind
            && let Some(pty) = owned_place_ty(body, place)
            && ty_mentions_linear(program, body, tys, pty, 0)
        {
            has_linear_drop = true;
            break;
        }
    }
    if !has_linear_drop {
        return Ok(out);
    }

    // Build move-init + active-loan facts on the projected normal flow.
    let Ok(loan_facts) = fl::loans::facts(&proj.flow, *proj.flow.stmts.allocator()) else {
        return Ok(out);
    };

    let nb = body.blocks() as usize;
    let n_locals = body.locals() as usize;
    let words = n_locals.div_ceil(64);
    let rows = nb.checked_mul(words).expect("drop state size overflow");
    let row = |block: usize| block * words..(block + 1) * words;
    let mut live_in = Covariant::new(Vec::from_elem(0u64, rows), alloc);
    let mut cleanup_init_in = Covariant::new(Vec::from_elem(0u64, rows), alloc);
    let mut cleanup_maybe_init_in = Covariant::new(Vec::from_elem(0u64, rows), alloc);
    let mut reached = Covariant::new(Vec::from_elem(false, nb), alloc);
    let mut cleanup_init_reached = Covariant::new(Vec::from_elem(false, nb), alloc);

    if nb > 0 {
        let arg_end = (body.args() as usize).min(n_locals.saturating_sub(1));
        for l_idx in 1..=arg_end {
            live_in[l_idx / 64] |= 1u64 << (l_idx % 64);
        }
        for l_idx in 0..n_locals {
            if matches!(body.local(bd::Local(l_idx as u32)).kind, bd::LocalKind::Arg(_)) {
                live_in[l_idx / 64] |= 1u64 << (l_idx % 64);
            }
        }
        reached[0] = true;
    }

    // Forward dataflow for `live_in` (all blocks including `Cleanup`) and `cleanup_init_in`
    // (definitely-initialized locals on entry to each `Cleanup` block).
    let mut work = Covariant::new(Vec::with_capacity(nb), alloc);
    if nb > 0 {
        work.push(0);
    }
    let mut cur_live = Covariant::new(Vec::from_elem(0u64, words), alloc);
    let mut cur_init = Covariant::new(Vec::from_elem(0u64, words), alloc);
    let mut cur_maybe_init = Covariant::new(Vec::from_elem(0u64, words), alloc);

    let max_steps = nb.saturating_mul(n_locals.saturating_add(4)).saturating_add(32);
    let mut steps = 0usize;
    let propagate_live = |sb: usize,
                          src: &[u64],
                          reached: &mut [bool],
                          live_in: &mut [u64],
                          work: &mut Vec<usize>| {
        if sb >= reached.len() {
            return;
        }
        let dst = &mut live_in[row(sb)];
        if !reached[sb] {
            reached[sb] = true;
            dst.copy_from_slice(src);
            with alloc = alloc {
                work.push(sb);
            }
        } else {
            let mut changed = false;
            for w in 0..src.len() {
                let next = dst[w] & src[w];
                if next != dst[w] {
                    dst[w] = next;
                    changed = true;
                }
            }
            if changed {
                with alloc = alloc {
                    work.push(sb);
                }
            }
        }
    };
    let propagate_cleanup_init = |sb: usize,
                                  src_def: &[u64],
                                  src_maybe: &[u64],
                                  init_reached: &mut [bool],
                                  init_in: &mut [u64],
                                  maybe_in: &mut [u64],
                                  work: &mut Vec<usize>| {
        if sb >= init_reached.len() {
            return;
        }
        let def = &mut init_in[row(sb)];
        let maybe = &mut maybe_in[row(sb)];
        if !init_reached[sb] {
            init_reached[sb] = true;
            def.copy_from_slice(src_def);
            maybe.copy_from_slice(src_maybe);
            with alloc = alloc {
                work.push(sb);
            }
        } else {
            let mut changed = false;
            for w in 0..src_def.len() {
                let next_def = def[w] & src_def[w];
                if next_def != def[w] {
                    def[w] = next_def;
                    changed = true;
                }
                let next_maybe = maybe[w] | src_maybe[w];
                if next_maybe != maybe[w] {
                    maybe[w] = next_maybe;
                    changed = true;
                }
            }
            if changed {
                with alloc = alloc {
                    work.push(sb);
                }
            }
        }
    };

    while let Some(b) = work.pop() {
        steps += 1;
        if steps > max_steps {
            break;
        }
        let blk_row = body.block(bd::Block(b as u32));
        cur_live.copy_from_slice(&live_in[row(b)]);
        let is_cleanup = blk_row.kind == bd::BlockKind::Cleanup;
        if is_cleanup && cleanup_init_reached[b] {
            cur_init.copy_from_slice(&cleanup_init_in[row(b)]);
            cur_maybe_init.copy_from_slice(&cleanup_maybe_init_in[row(b)]);
        } else {
            cur_init.fill(0);
            cur_maybe_init.fill(0);
        }
        for s_idx in blk_row.stmts.start..blk_row.stmts.end {
            let stmt = bd::Stmt(s_idx);
            match body.stmt(stmt).kind {
                bd::StmtKind::StorageLive(l) => {
                    let li = l.index();
                    if li < n_locals {
                        cur_live[li / 64] |= 1u64 << (li % 64);
                    }
                }
                bd::StmtKind::StorageDead(l) => {
                    let li = l.index();
                    if li < n_locals {
                        cur_live[li / 64] &= !(1u64 << (li % 64));
                        cur_init[li / 64] &= !(1u64 << (li % 64));
                        cur_maybe_init[li / 64] &= !(1u64 << (li % 64));
                    }
                }
                bd::StmtKind::Goto(t) => {
                    propagate_live(t.index(), &cur_live, &mut reached, &mut live_in, &mut work);
                    if is_cleanup && cleanup_init_reached[b] {
                        propagate_cleanup_init(
                            t.index(),
                            &cur_init,
                            &cur_maybe_init,
                            &mut cleanup_init_reached,
                            &mut cleanup_init_in,
                            &mut cleanup_maybe_init_in,
                            &mut work,
                        );
                    }
                }
                bd::StmtKind::Switch { cases, otherwise, .. } => {
                    for (_, t) in body.cases(cases) {
                        propagate_live(t.index(), &cur_live, &mut reached, &mut live_in, &mut work);
                    }
                    propagate_live(otherwise.index(), &cur_live, &mut reached, &mut live_in, &mut work);
                }
                bd::StmtKind::Call { target, unwind, .. }
                | bd::StmtKind::InlineAsm { target, unwind, .. } => {
                    if let bd::Unwind::Cleanup(cb) = unwind {
                        propagate_live(cb.index(), &cur_live, &mut reached, &mut live_in, &mut work);
                        if !is_cleanup
                            && let Some(fl_s) = proj.flow_stmt(stmt)
                            && let Some(&fl_b) = proj.flow.stmt_block.get(fl_s.index())
                        {
                            cur_init.fill(0);
                            cur_maybe_init.fill(0);
                            for l_idx in 1..n_locals {
                                let fl_l = proj.flow_local(bd::Local(l_idx as u32));
                                if (fl_l.0 as u32) < proj.flow.locals {
                                    let fl_p = proj.flow.local_place(fl_l);
                                    let (init, uninit) = loan_facts.init.place_state_at(&proj.flow, fl_b, fl_s, fl_p);
                                    if init && !uninit {
                                        cur_init[l_idx / 64] |= 1u64 << (l_idx % 64);
                                    }
                                    if init {
                                        let l_ty = body.local(bd::Local(l_idx as u32)).ty;
                                        if place_has_live_linear_parts(
                                            program,
                                            body,
                                            tys,
                                            &proj.flow,
                                            &loan_facts.init,
                                            fl_s,
                                            fl_p,
                                            l_ty,
                                            0,
                                        ) {
                                            cur_maybe_init[l_idx / 64] |= 1u64 << (l_idx % 64);
                                        }
                                    }
                                }
                            }
                            propagate_cleanup_init(
                                cb.index(),
                                &cur_init,
                                &cur_maybe_init,
                                &mut cleanup_init_reached,
                                &mut cleanup_init_in,
                                &mut cleanup_maybe_init_in,
                                &mut work,
                            );
                        }
                    }
                    if let Some(t) = target {
                        propagate_live(t.index(), &cur_live, &mut reached, &mut live_in, &mut work);
                    }
                }
                bd::StmtKind::Assert { target, unwind, .. } => {
                    if let bd::Unwind::Cleanup(cb) = unwind {
                        propagate_live(cb.index(), &cur_live, &mut reached, &mut live_in, &mut work);
                        if !is_cleanup
                            && let Some(fl_s) = proj.flow_stmt(stmt)
                            && let Some(&fl_b) = proj.flow.stmt_block.get(fl_s.index())
                        {
                            cur_init.fill(0);
                            cur_maybe_init.fill(0);
                            for l_idx in 1..n_locals {
                                let fl_l = proj.flow_local(bd::Local(l_idx as u32));
                                if (fl_l.0 as u32) < proj.flow.locals {
                                    let fl_p = proj.flow.local_place(fl_l);
                                    let (init, uninit) = loan_facts.init.place_state_at(&proj.flow, fl_b, fl_s, fl_p);
                                    if init && !uninit {
                                        cur_init[l_idx / 64] |= 1u64 << (l_idx % 64);
                                    }
                                    if init {
                                        let l_ty = body.local(bd::Local(l_idx as u32)).ty;
                                        if place_has_live_linear_parts(
                                            program,
                                            body,
                                            tys,
                                            &proj.flow,
                                            &loan_facts.init,
                                            fl_s,
                                            fl_p,
                                            l_ty,
                                            0,
                                        ) {
                                            cur_maybe_init[l_idx / 64] |= 1u64 << (l_idx % 64);
                                        }
                                    }
                                }
                            }
                            propagate_cleanup_init(
                                cb.index(),
                                &cur_init,
                                &cur_maybe_init,
                                &mut cleanup_init_reached,
                                &mut cleanup_init_in,
                                &mut cleanup_maybe_init_in,
                                &mut work,
                            );
                        }
                    }
                    propagate_live(target.index(), &cur_live, &mut reached, &mut live_in, &mut work);
                }
                bd::StmtKind::Drop { place, target, unwind } => {
                    if let bd::Unwind::Cleanup(cb) = unwind {
                        let dropped_l = body.place(place).local.index();
                        let prev_live = cur_live[dropped_l / 64];
                        cur_live[dropped_l / 64] &= !(1u64 << (dropped_l % 64));
                        propagate_live(cb.index(), &cur_live, &mut reached, &mut live_in, &mut work);
                        cur_live[dropped_l / 64] = prev_live;
                        if !is_cleanup
                            && let Some(fl_s) = proj.flow_stmt(stmt)
                            && let Some(&fl_b) = proj.flow.stmt_block.get(fl_s.index())
                        {
                            cur_init.fill(0);
                            cur_maybe_init.fill(0);
                            for l_idx in 1..n_locals {
                                if l_idx == dropped_l {
                                    continue;
                                }
                                let fl_l = proj.flow_local(bd::Local(l_idx as u32));
                                if (fl_l.0 as u32) < proj.flow.locals {
                                    let fl_p = proj.flow.local_place(fl_l);
                                    let (init, uninit) = loan_facts.init.place_state_at(&proj.flow, fl_b, fl_s, fl_p);
                                    if init && !uninit {
                                        cur_init[l_idx / 64] |= 1u64 << (l_idx % 64);
                                    }
                                    if init {
                                        let l_ty = body.local(bd::Local(l_idx as u32)).ty;
                                        if place_has_live_linear_parts(
                                            program,
                                            body,
                                            tys,
                                            &proj.flow,
                                            &loan_facts.init,
                                            fl_s,
                                            fl_p,
                                            l_ty,
                                            0,
                                        ) {
                                            cur_maybe_init[l_idx / 64] |= 1u64 << (l_idx % 64);
                                        }
                                    }
                                }
                            }
                            propagate_cleanup_init(
                                cb.index(),
                                &cur_init,
                                &cur_maybe_init,
                                &mut cleanup_init_reached,
                                &mut cleanup_init_in,
                                &mut cleanup_maybe_init_in,
                                &mut work,
                            );
                        }
                    }
                    if is_cleanup {
                        let dropped_l = body.place(place).local.index();
                        if dropped_l < n_locals {
                            cur_live[dropped_l / 64] &= !(1u64 << (dropped_l % 64));
                            cur_init[dropped_l / 64] &= !(1u64 << (dropped_l % 64));
                            cur_maybe_init[dropped_l / 64] &= !(1u64 << (dropped_l % 64));
                        }
                        if cleanup_init_reached[b] {
                            propagate_cleanup_init(
                                target.index(),
                                &cur_init,
                                &cur_maybe_init,
                                &mut cleanup_init_reached,
                                &mut cleanup_init_in,
                                &mut cleanup_maybe_init_in,
                                &mut work,
                            );
                        }
                    }
                    propagate_live(target.index(), &cur_live, &mut reached, &mut live_in, &mut work);
                }
                bd::StmtKind::Suspend { resume, cancel } | bd::StmtKind::Do { resume, cancel, .. } => {
                    propagate_live(resume.index(), &cur_live, &mut reached, &mut live_in, &mut work);
                    propagate_live(cancel.index(), &cur_live, &mut reached, &mut live_in, &mut work);
                }
                _ => {}
            }
        }
    }

    // Cache `DropWith` impl patterns per shape (calling `program.drop_with_impls` on demand).
    let store_tys = program.drop_with_types();
    let mut cached_shapes = Covariant::new(Vec::<(tc::Shape, u32, u32)>::new(), alloc);
    let mut cached_pats = Covariant::new(Vec::<ImplPattern>::new(), alloc);

    // Pre-fetch shapes reachable from dropped linear places — walking BOTH generic type arguments
    // AND owned ADT fields (so composite structs/enums load their field ADTs' `DropWith` impls).
    let mut shapes_to_load = Covariant::new(Vec::<tc::Shape>::new(), alloc);
    let mut seen_adts = Covariant::new(Vec::<tc::ItemKey>::new(), alloc);
    let mut ty_queue = Covariant::new(Vec::<tc::PTy>::new(), alloc);
    for s_idx in 0..body.stmts() {
        if let bd::StmtKind::Drop { place, .. } = body.stmt(bd::Stmt(s_idx)).kind
            && let Some(pty) = owned_place_ty(body, place)
            && ty_mentions_linear(program, body, tys, pty, 0)
            && let Some(copied) = copy_ty_into_portable(Some(body), tys, pty, &[], &mut out.tys, alloc, 0)
        {
            ty_queue.push(copied);
        }
    }
    let mut qi = 0usize;
    while qi < ty_queue.len() && qi < 512 {
        let cur_ty = ty_queue[qi];
        qi += 1;
        let tv = out.tys.view();
        if let Some(sh) = shape_of(tv, cur_ty)
            && !shapes_to_load.contains(&sh)
        {
            shapes_to_load.push(sh);
        }
        if let Ok(node) = tv.node(cur_ty) {
            match node {
                tc::PNode::Adt(adt_k, args) => {
                    let mut arg_vec = Covariant::new(Vec::<tc::PTy>::new(), alloc);
                    if let Ok(list) = tv.list(args) {
                        arg_vec.extend_from_slice(list);
                    }
                    for &a in arg_vec.iter() {
                        if ptys_holds_linear(program, out.tys.view(), a, 0) {
                            ty_queue.push(a);
                        }
                    }
                    if !seen_adts.contains(&adt_k) {
                        seen_adts.push(adt_k);
                        if let Some(info) = program.adt(adt_k)
                            && !matches!(info.kind, tc::AdtKind::Union)
                        {
                            for f in info.fields {
                                if let Some(fty) = copy_ty_into_portable(
                                    None,
                                    info.types,
                                    f.ty,
                                    arg_vec.as_slice(),
                                    &mut out.tys,
                                    alloc,
                                    0,
                                ) && ptys_holds_linear(program, out.tys.view(), fty, 0)
                                {
                                    ty_queue.push(fty);
                                }
                            }
                        }
                    }
                }
                tc::PNode::Tuple(args) | tc::PNode::Record(_, args) => {
                    let mut arg_vec = Covariant::new(Vec::<tc::PTy>::new(), alloc);
                    if let Ok(list) = tv.list(args) {
                        arg_vec.extend_from_slice(list);
                    }
                    for &a in arg_vec.iter() {
                        if ptys_holds_linear(program, out.tys.view(), a, 0) {
                            ty_queue.push(a);
                        }
                    }
                }
                tc::PNode::Array(elem, _) | tc::PNode::Slice(elem) | tc::PNode::Pat(elem, _) => {
                    if ptys_holds_linear(program, out.tys.view(), elem, 0) {
                        ty_queue.push(elem);
                    }
                }
                _ => {}
            }
        }
    }
    for &sh in shapes_to_load.iter() {
        let pats = program.drop_with_impls(fn_index, dw_tr, sh, alloc)?;
        let start = cached_pats.len() as u32;
        cached_pats.extend_from_slice(pats.as_slice());
        cached_shapes.push((sh, start, pats.len() as u32));
    }
    cached_shapes.sort_unstable_by_key(|&(sh, _, _)| sh);

    let lookup = |shape: tc::Shape| -> &[ImplPattern] {
        match cached_shapes.binary_search_by_key(&shape, |&(sh, _, _)| sh) {
            Ok(idx) => {
                let (_, start, len) = cached_shapes[idx];
                let s = start as usize;
                cached_pats.as_slice().get(s..s + len as usize).unwrap_or(&[])
            }
            Err(_) => &[],
        }
    };

    // Copy every local's type & peeled base type into `out.tys` once so all pattern matching,
    // substitution, and structural teardown nodes live in one consistent `PTys` table.
    let mut local_tree_ty = Covariant::new(Vec::from_elem(None, n_locals), alloc);
    for l_idx in 1..n_locals {
        let l = bd::Local(l_idx as u32);
        if matches!(body.local(l).kind, bd::LocalKind::Arg(_) | bd::LocalKind::Binding(_)) {
            let l_ty = body.local(l).ty;
            if let Some(t_ty) = copy_ty_into_portable(Some(body), tys, l_ty, &[], &mut out.tys, alloc, 0) {
                let (base_ty, form) = peel_binding_ty(out.tys.view(), t_ty);
                local_tree_ty[l_idx] = Some((t_ty, base_ty, form));
            }
        }
    }

    // Map every local (bindings, params, and temporaries moved directly into them) to its
    // explicit region owner `PatId` from `Checked::local_region_owners` so `DropWith<C>`
    // disambiguates both normal drops and unwind cleanup drops of overwrite temporaries when
    // multiple regions of the same type coexist in scope.
    let mut local_owner = Covariant::new(Vec::from_elem(None, n_locals), alloc);
    for l_idx in 0..n_locals {
        let l = bd::Local(l_idx as u32);
        let pat = match body.local(l).kind {
            bd::LocalKind::Binding(pat) => Some(pat),
            bd::LocalKind::Arg(idx) => body_params.get(idx as usize).copied(),
            _ => None,
        };
        if let Some(pat) = pat
            && let Ok(i) = local_region_owners.binary_search_by_key(&pat, |&(vp, _)| vp)
        {
            local_owner[l_idx] = Some(local_region_owners[i].1);
        }
    }
    for _ in 0..4 {
        let mut changed = false;
        for s_idx in 0..body.stmts() {
            if let bd::StmtKind::Assign {
                dest,
                value: bd::Value::Use(bd::Operand::Move(src) | bd::Operand::Copy(src)),
            } = body.stmt(bd::Stmt(s_idx)).kind
            {
                let dst_l = body.place(dest).local.index();
                let src_l = body.place(src).local.index();
                if dst_l < n_locals
                    && src_l < n_locals
                    && local_owner[src_l].is_none()
                    && let Some(owner_pat) = local_owner[dst_l]
                {
                    local_owner[src_l] = Some(owner_pat);
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }

    // Resolve each `StmtKind::Drop` statement across all blocks (normal + cleanup).
    let mut candidates = Covariant::new(Vec::<CandidateBinding>::new(), alloc);
    let mut scratch_bindings = Covariant::new(Vec::<ScopeBinding>::new(), alloc);
    let mut needs_buf = Covariant::new(Vec::<MatchedNeed>::new(), alloc);

    for b in 0..nb {
        if !reached[b] {
            continue;
        }
        let blk_row = body.block(bd::Block(b as u32));
        let is_cleanup = blk_row.kind == bd::BlockKind::Cleanup;
        cur_live.copy_from_slice(&live_in[row(b)]);
        for s_idx in blk_row.stmts.start..blk_row.stmts.end {
            let stmt = bd::Stmt(s_idx);
            match body.stmt(stmt).kind {
                bd::StmtKind::StorageLive(l) => {
                    let li = l.index();
                    if li < n_locals {
                        cur_live[li / 64] |= 1u64 << (li % 64);
                    }
                }
                bd::StmtKind::StorageDead(l) => {
                    let li = l.index();
                    if li < n_locals {
                        cur_live[li / 64] &= !(1u64 << (li % 64));
                    }
                }
                bd::StmtKind::Drop { place, .. } => {
                    let Some(pty) = owned_place_ty(body, place) else {
                        continue;
                    };
                    if !ty_mentions_linear(program, body, tys, pty, 0) {
                        continue;
                    }
                    let dropped_local = body.place(place).local;
                    if is_cleanup && cleanup_init_reached[b] {
                        let dl = dropped_local.index();
                        if dl < n_locals && (cleanup_maybe_init_in[row(b)][dl / 64] & (1u64 << (dl % 64))) == 0 {
                            continue;
                        }
                    }
                    let fl_stmt_opt = proj.flow_stmt(stmt);
                    let fl_blk_opt = fl_stmt_opt.and_then(|fs| proj.flow.stmt_block.get(fs.index()).copied());
                    let fl_place_opt = proj.flow_place(place).or_else(|| {
                        let fl_l = proj.flow_local(dropped_local);
                        (fl_l.0 < proj.flow.locals).then(|| proj.flow.local_place(fl_l))
                    });
                    // On normal blocks: inspect the flow `DropKind` of the dropped place.
                    // - `Nothing`: definitely uninit -> skip emitting a `DropWithPlan` so the dead
                    //   drop is removed cleanly.
                    // - `Open`: partially moved composite/enum (e.g. `match try_with_capacity(..) {
                    //   Ok(v) => v, .. }`) -> MUST NOT invoke whole-value `DropWith::drop_with`
                    //   (which would double-free the already-moved-out field!); fall through to
                    //   step 2 (`build_structural_plan_node`) so only still-initialized fields drop.
                    let top_dk = if !is_cleanup
                        && let (Some(fl_s), Some(fl_p)) = (fl_stmt_opt, fl_place_opt)
                    {
                        Some(fl::moves::drop_kind(&proj.flow, &loan_facts.init, fl_s, fl_p))
                    } else {
                        None
                    };
                    if top_dk == Some(fl::DropKind::Nothing) {
                        continue;
                    }
                    let is_partial_open = top_dk == Some(fl::DropKind::Open);

                    let Some(pty_tree) = copy_ty_into_portable(Some(body), tys, pty, &[], &mut out.tys, alloc, 0) else {
                        continue;
                    };

                    let local_pat = |loc: bd::Local| -> Option<tc::PatId> {
                        match body.local(loc).kind {
                            bd::LocalKind::Binding(pat) => Some(pat),
                            bd::LocalKind::Arg(idx) => body_params.get(idx as usize).copied(),
                            _ => None,
                        }
                    };
                    let pinned_region_pat = local_owner.as_slice().get(dropped_local.index()).copied().flatten();

                    candidates.clear();
                    for l_idx in 1..n_locals {
                        let l = bd::Local(l_idx as u32);
                        if l == dropped_local {
                            continue;
                        }
                        if !matches!(body.local(l).kind, bd::LocalKind::Arg(_) | bd::LocalKind::Binding(_)) {
                            continue;
                        }
                        if let Some(req_pat) = pinned_region_pat
                            && local_pat(l) != Some(req_pat)
                        {
                            continue;
                        }
                        if cur_live[l_idx / 64] & (1u64 << (l_idx % 64)) == 0 {
                            continue;
                        }
                        // For parameters at scope exit, reverse declaration order drops later params first.
                        if matches!(body.local(dropped_local).kind, bd::LocalKind::Arg(_))
                            && matches!(body.local(l).kind, bd::LocalKind::Arg(_))
                            && l.0 > dropped_local.0
                        {
                            continue;
                        }
                        let Some((_, base_ty, form)) = local_tree_ty[l_idx] else {
                            continue;
                        };
                        if !brand_compatible_in_flow(
                            &proj.flow,
                            proj.flow_local(dropped_local),
                            proj.flow_local(l),
                        ) {
                            continue;
                        }
                        let initialized = if !is_cleanup
                            && let (Some(fl_s), Some(fl_b)) = (fl_stmt_opt, fl_blk_opt)
                        {
                            let fl_l = proj.flow_local(l);
                            if fl_l.0 < proj.flow.locals {
                                let fl_p = proj.flow.local_place(fl_l);
                                let (init, uninit) = loan_facts.init.place_state_at(&proj.flow, fl_b, fl_s, fl_p);
                                init && !uninit
                            } else {
                                false
                            }
                        } else if is_cleanup && cleanup_init_reached[b] {
                            cleanup_init_in[row(b)][l_idx / 64] & (1u64 << (l_idx % 64)) != 0
                        } else {
                            matches!(body.local(l).kind, bd::LocalKind::Arg(_))
                        };
                        let borrow = if !is_cleanup
                            && let Some(fl_s) = fl_stmt_opt
                        {
                            let fl_l = proj.flow_local(l);
                            if fl_l.0 < proj.flow.locals {
                                match fl::local_borrow_state(&proj.flow, &loan_facts, fl_s, fl_l, *proj.flow.stmts.allocator()) {
                                    fl::LocalBorrowState::Unborrowed => BorrowState::Unborrowed,
                                    fl::LocalBorrowState::SharedBorrowed => BorrowState::SharedBorrowed,
                                    fl::LocalBorrowState::MutablyBorrowed => BorrowState::MutablyBorrowed,
                                }
                            } else {
                                BorrowState::Unborrowed
                            }
                        } else {
                            BorrowState::Unborrowed
                        };
                        candidates.push(CandidateBinding {
                            local: l.0,
                            base_ty,
                            form,
                            initialized,
                            borrow,
                        });
                    }

                    // 1. Check direct `DropWith<C>` impls (G3: test ALL matching impls!).
                    //    Skipped when `is_partial_open` so partially-moved composites/enums (e.g.
                    //    `Result<Vec, E>` after `Ok(v)` moved out `v`) decompose structurally.
                    if !is_partial_open {
                        needs_buf.clear();
                        resolve_needs_in(&lookup, store_tys, out.tys.view(), pty_tree, &mut needs_buf);
                        if !needs_buf.is_empty() {
                            let plan = match select_need_in(
                                needs_buf.as_slice(),
                                candidates.as_slice(),
                                store_tys,
                                out.tys.view(),
                                &mut scratch_bindings,
                            ) {
                                MultiResolveOutcome::Resolved { need_idx, local } => {
                                    if let Some(matched) = needs_buf.as_slice().get(need_idx).copied() {
                                        let ctx_local = bd::Local(local);
                                        let ctx_l_ty = body.local(ctx_local).ty;
                                        let (base_ty, form) = peel_binding_ty(tys, ctx_l_ty);
                                        let ctx_base_tree = local_tree_ty
                                            .as_slice()
                                            .get(blaze_own::blaze_int::idx(local))
                                            .copied()
                                            .flatten()
                                            .map(|(_, bt, _)| bt);
                                        let is_bump = if let Some(bt) = ctx_base_tree
                                            && let Ok(tc::PNode::Adt(ctx_adt, _)) = out.tys.view().node(bt)
                                        {
                                            program.adt_is_bump_alloc(fn_index, ctx_adt, alloc)?
                                        } else {
                                            false
                                        };
                                        if is_bump
                                            && payload_needs_drop(program, fn_index, out.tys.view(), pty_tree, alloc, 0)
                                                == blaze_body_drops::NeedsDrop::No
                                        {
                                            DropWithPlan::Elide
                                        } else {
                                            let ctx_ty = match (matched.kind, form) {
                                                (NeedKind::Shared, BindingForm::SharedRef) => DropWithCtxTy::Direct(ctx_l_ty),
                                                (NeedKind::Shared, _) => DropWithCtxTy::SharedRef(base_ty),
                                                (NeedKind::Exclusive, BindingForm::MutRef) => DropWithCtxTy::Direct(ctx_l_ty),
                                                (NeedKind::Exclusive, _) => DropWithCtxTy::MutRef(base_ty),
                                                (NeedKind::ByValue, _) => DropWithCtxTy::Direct(base_ty),
                                            };
                                            match context_pass_for(form, matched.kind, None) {
                                                Some(pass) => DropWithPlan::Elaborate {
                                                    callee: DropWithCallee::Method { key: dw_fn, self_ty: pty, ctx_ty },
                                                    context_local: ctx_local,
                                                    pass,
                                                    unit_ty: None,
                                                },
                                                None => DropWithPlan::MissingContext { required_ty: pty },
                                            }
                                        }
                                    } else {
                                        DropWithPlan::MissingContext { required_ty: pty }
                                    }
                                }
                                MultiResolveOutcome::Ambiguous { first, second } => {
                                    DropWithPlan::AmbiguousContext {
                                        first: bd::Local(first),
                                        second: bd::Local(second),
                                    }
                                }
                                MultiResolveOutcome::Missing
                                | MultiResolveOutcome::BlockedByBorrow { .. }
                                | MultiResolveOutcome::Uninitialized { .. } => {
                                    DropWithPlan::MissingContext { required_ty: pty }
                                }
                            };
                            out.plans.push((stmt, plan));
                            continue;
                        }
                    }

                    // 2. G4: Structural composite auto-`DropWith<C>` for structs, enums, tuples, arrays.
                    let top_flow_info = if !is_cleanup {
                        fl_stmt_opt.zip(fl_place_opt)
                    } else {
                        None
                    };
                    match build_structural_plan_node(
                        program,
                        fn_index,
                        dw_fn,
                        &lookup,
                        store_tys,
                        pty_tree,
                        candidates.as_slice(),
                        local_tree_ty.as_slice(),
                        &mut scratch_bindings,
                        top_flow_info.map(|(fs, fp)| (&proj.flow, &loan_facts.init, fs, fp)),
                        &mut out,
                        0,
                    )? {
                        StructuralBuild::NotDropWith => {}
                        StructuralBuild::Elide => {
                            out.plans.push((stmt, DropWithPlan::Elide));
                        }
                        StructuralBuild::Node(root) => {
                            out.plans.push((stmt, DropWithPlan::Structural { root }));
                        }
                        StructuralBuild::Ambiguous { first, second } => {
                            out.plans.push((
                                stmt,
                                DropWithPlan::AmbiguousContext {
                                    first: bd::Local(first),
                                    second: bd::Local(second),
                                },
                            ));
                        }
                        StructuralBuild::Missing => {
                            out.plans.push((stmt, DropWithPlan::MissingContext { required_ty: pty }));
                        }
                    }
                }
                _ => {}
            }
        }
    }
    out.plans.sort_unstable_by_key(|&(s, _)| s.0);
    Ok(out)
}

enum StructuralBuild {
    NotDropWith,
    Elide,
    Node(u32),
    Missing,
    Ambiguous { first: u32, second: u32 },
}

fn child_flow_place<A: core::alloc::Allocator>(
    flow: &fl::Flow<A>,
    parent: fl::Place,
    want: fl::Proj,
) -> Option<fl::Place> {
    for idx in 0..flow.places.len() {
        let qp = fl::Place(idx as u32);
        let row = flow.place(qp);
        if row.parent == Some(parent) && row.proj == Some(want) {
            return Some(qp);
        }
    }
    None
}

/// Returns `false` when `fl_p` is partially moved (`DropKind::Open`) and every linear /
/// `DropWith`-bearing field of its composite type is already definitely uninitialized
/// (`DropKind::Nothing`) at `fl_s`, so an unwind cleanup drop of the composite needs no
/// `DropWith<C>` teardown. Conservatively returns `true` for any generic, enum, or non-empty case.
fn place_has_live_linear_parts<P: crate::seam::FrontEnd, A: core::alloc::Allocator>(
    program: &P,
    body: bd::Verified<'_>,
    tys: tc::PTys<'_>,
    flow: &fl::Flow<A>,
    inits: &fl::moves::Inits<A>,
    fl_s: fl::Stmt,
    fl_p: fl::Place,
    ty: tc::PTy,
    depth: u32,
) -> bool {
    match fl::moves::drop_kind(flow, inits, fl_s, fl_p) {
        fl::DropKind::Nothing => return false,
        fl::DropKind::Static | fl::DropKind::Flag => return true,
        fl::DropKind::Open => {}
    }
    if depth > MAX_STRUCTURAL_DEPTH {
        return true;
    }
    let Ok(node) = body.body().ty(&tys, ty) else {
        return true;
    };
    match node {
        tc::PNode::Tuple(list) | tc::PNode::Record(_, list) => {
            let Ok(elems) = body.body().ty_list(&tys, list) else {
                return true;
            };
            for (fi, fty) in elems.iter().enumerate() {
                if !ty_mentions_linear(program, body, tys, fty, 0) {
                    continue;
                }
                let Some(cfp) = child_flow_place(flow, fl_p, fl::Proj::Field(fi as u32)) else {
                    return true;
                };
                if place_has_live_linear_parts(program, body, tys, flow, inits, fl_s, cfp, fty, depth + 1) {
                    return true;
                }
            }
            false
        }
        tc::PNode::Adt(k, _) => {
            if program.adt_is_linear(k) {
                return true;
            }
            let Some(info) = program.adt(k) else {
                return true;
            };
            if !matches!(info.kind, tc::AdtKind::Struct) || info.variants.len() != 1 {
                return true;
            }
            let v = &info.variants[0];
            let f_start = v.fields.start as usize;
            let f_len = v.fields.len as usize;
            let Some(fields) = info.fields.get(f_start..f_start + f_len) else {
                return true;
            };
            for (fi, f) in fields.iter().enumerate() {
                let maybe_linear = matches!(info.types.node(f.ty), Ok(tc::PNode::Param(_)))
                    || ptys_holds_linear(program, info.types, f.ty, 0);
                if !maybe_linear {
                    continue;
                }
                let Some(cfp) = child_flow_place(flow, fl_p, fl::Proj::Field(fi as u32)) else {
                    return true;
                };
                if fl::moves::drop_kind(flow, inits, fl_s, cfp) != fl::DropKind::Nothing {
                    return true;
                }
            }
            false
        }
        _ => true,
    }
}

#[expect(clippy::too_many_arguments, reason = "recursive structural composite auto-DropWith planner")]
fn build_structural_plan_node<'a, 'p, P, F, A>(
    program: &P,
    fn_index: usize,
    dw_fn: tc::ItemKey,
    lookup: &F,
    store_tys: tc::PTys<'_>,
    ty: tc::PTy,
    candidates: &[CandidateBinding],
    local_tree_ty: &[Option<(tc::PTy, tc::PTy, BindingForm)>],
    scratch_bindings: &mut Vec<ScopeBinding>,
    flow_ctx: Option<(&fl::Flow<A>, &fl::moves::Inits<A>, fl::Stmt, fl::Place)>,
    out: &mut BodyDropWithPlans<'a>,
    depth: u32,
) -> Result<StructuralBuild, tc::ResolveError>
using alloc: Alloc<'a>
where
    P: crate::seam::FrontEnd,
    F: Fn(tc::Shape) -> &'p [ImplPattern],
    A: core::alloc::Allocator + Copy,
{
    if depth > MAX_STRUCTURAL_DEPTH {
        return Ok(StructuralBuild::NotDropWith);
    }

    let node_is_open = matches!(
        flow_ctx,
        Some((flow, inits, fs, fp)) if fl::moves::drop_kind(flow, inits, fs, fp) == fl::DropKind::Open
    );

    // 1. Direct `DropWith<C>` impl on `ty` (handles leaves and explicit composite impls when whole).
    //    Skip when `node_is_open` so partially-moved sub-composites decompose structurally.
    if !node_is_open {
        let mut needs = Covariant::new(Vec::<MatchedNeed>::new(), alloc);
        resolve_needs_in(lookup, store_tys, out.tys.view(), ty, &mut needs);
        if !needs.is_empty() {
            return match select_need_in(
                needs.as_slice(),
                candidates,
                store_tys,
                out.tys.view(),
                scratch_bindings,
            ) {
                MultiResolveOutcome::Resolved { need_idx, local } => {
                    let Some(matched) = needs.as_slice().get(need_idx).copied() else {
                        return Ok(StructuralBuild::Missing);
                    };
                    let Some((ctx_l_ty, ctx_base_ty, form)) = local_tree_ty.get(local as usize).copied().flatten() else {
                        return Ok(StructuralBuild::Missing);
                    };
                    let is_bump = if let Ok(tc::PNode::Adt(ctx_adt, _)) = out.tys.view().node(ctx_base_ty) {
                        program.adt_is_bump_alloc(fn_index, ctx_adt, alloc)?
                    } else {
                        false
                    };
                    if is_bump
                        && payload_needs_drop(program, fn_index, out.tys.view(), ty, alloc, 0)
                            == blaze_body_drops::NeedsDrop::No
                    {
                        return Ok(StructuralBuild::Elide);
                    }
                    let ctx_ty = match (matched.kind, form) {
                        (NeedKind::Shared, BindingForm::SharedRef) => DropWithCtxTy::Direct(ctx_l_ty),
                        (NeedKind::Shared, _) => DropWithCtxTy::SharedRef(ctx_base_ty),
                        (NeedKind::Exclusive, BindingForm::MutRef) => DropWithCtxTy::Direct(ctx_l_ty),
                        (NeedKind::Exclusive, _) => DropWithCtxTy::MutRef(ctx_base_ty),
                        (NeedKind::ByValue, _) => DropWithCtxTy::Direct(ctx_base_ty),
                    };
                    let Some(pass) = context_pass_for(form, matched.kind, None) else {
                        return Ok(StructuralBuild::Missing);
                    };
                    let node_id = out.nodes.len() as u32;
                    out.nodes.push(StructuralDropNode::DropWith {
                        callee: DropWithCallee::Method { key: dw_fn, self_ty: ty, ctx_ty },
                        context_local: bd::Local(local),
                        pass,
                        unit_ty: None,
                    });
                    Ok(StructuralBuild::Node(node_id))
                }
                MultiResolveOutcome::Ambiguous { first, second } => Ok(StructuralBuild::Ambiguous { first, second }),
                MultiResolveOutcome::Missing
                | MultiResolveOutcome::BlockedByBorrow { .. }
                | MultiResolveOutcome::Uninitialized { .. } => Ok(StructuralBuild::Missing),
            };
        }
    }

    // 2. Non-linear sub-field inside a composite: trivial (`Elide`) or standard `Drop` (`NormalDrop`).
    if !ptys_holds_linear(program, out.tys.view(), ty, 0) {
        return match classify_needs_drop_portable(program, fn_index, out.tys.view(), ty, alloc, 0) {
            blaze_body_drops::NeedsDrop::No => Ok(StructuralBuild::Elide),
            blaze_body_drops::NeedsDrop::Yes | blaze_body_drops::NeedsDrop::Generic => {
                let node_id = out.nodes.len() as u32;
                out.nodes.push(StructuralDropNode::NormalDrop);
                Ok(StructuralBuild::Node(node_id))
            }
        };
    }

    // 3. Structural composite holding linear fields: decompose in REVERSE declaration order!
    let Ok(node) = out.tys.view().node(ty) else {
        return Ok(StructuralBuild::NotDropWith);
    };
    match node {
        tc::PNode::Tuple(list) | tc::PNode::Record(_, list) => {
            let mut elem_tys = Covariant::new(Vec::<tc::PTy>::new(), alloc);
            if let Ok(sl) = out.tys.view().list(list) {
                elem_tys.extend_from_slice(sl);
            }
            let mut field_entries = Covariant::new(Vec::<StructuralField>::new(), alloc);
            for (fi, &fty) in elem_tys.iter().enumerate().rev() {
                let fidx = fi as u32;
                let (skip, maybe_flag, child_flow) = match flow_ctx {
                    Some((flow, inits, fs, fp)) => {
                        if let Some(cfp) = child_flow_place(flow, fp, fl::Proj::Field(fidx)) {
                            match fl::moves::drop_kind(flow, inits, fs, cfp) {
                                fl::DropKind::Nothing => (true, false, None),
                                fl::DropKind::Static => (false, false, None),
                                fl::DropKind::Flag => (false, true, None),
                                fl::DropKind::Open => (false, false, Some((flow, inits, fs, cfp))),
                            }
                        } else {
                            (false, false, None)
                        }
                    }
                    None => (false, false, None),
                };
                if skip {
                    continue;
                }
                match build_structural_plan_node(
                    program,
                    fn_index,
                    dw_fn,
                    lookup,
                    store_tys,
                    fty,
                    candidates,
                    local_tree_ty,
                    scratch_bindings,
                    child_flow,
                    out,
                    depth + 1,
                )? {
                    StructuralBuild::NotDropWith => return Ok(StructuralBuild::NotDropWith),
                    StructuralBuild::Missing => return Ok(StructuralBuild::Missing),
                    StructuralBuild::Ambiguous { first, second } => {
                        return Ok(StructuralBuild::Ambiguous { first, second });
                    }
                    StructuralBuild::Elide => {}
                    StructuralBuild::Node(child_id) => {
                        field_entries.push(StructuralField {
                            proj: StructuralProj::Field { index: fidx, ty: fty },
                            node: child_id,
                            maybe_flag,
                        });
                    }
                }
            }
            if field_entries.is_empty() {
                return Ok(StructuralBuild::Elide);
            }
            let start = out.fields.len() as u32;
            out.fields.extend_from_slice(field_entries.as_slice());
            let end = out.fields.len() as u32;
            let node_id = out.nodes.len() as u32;
            out.nodes.push(StructuralDropNode::Fields { start, end });
            Ok(StructuralBuild::Node(node_id))
        }
        tc::PNode::Array(elem_ty, len_ty) => {
            const ARRAY_UNROLL_CAP: u64 = 8;
            let Ok(tc::PNode::ConstValue { bits, .. }) = out.tys.view().node(len_ty) else {
                return Ok(StructuralBuild::NotDropWith);
            };
            let Ok(len) = u64::try_from(bits) else {
                return Ok(StructuralBuild::NotDropWith);
            };
            if len == 0 {
                return Ok(StructuralBuild::Elide);
            }
            let child_id = match build_structural_plan_node::<P, F, A>(
                program,
                fn_index,
                dw_fn,
                lookup,
                store_tys,
                elem_ty,
                candidates,
                local_tree_ty,
                scratch_bindings,
                None,
                out,
                depth + 1,
            )? {
                StructuralBuild::NotDropWith => return Ok(StructuralBuild::NotDropWith),
                StructuralBuild::Missing => return Ok(StructuralBuild::Missing),
                StructuralBuild::Ambiguous { first, second } => {
                    return Ok(StructuralBuild::Ambiguous { first, second });
                }
                StructuralBuild::Elide => return Ok(StructuralBuild::Elide),
                StructuralBuild::Node(id) => id,
            };
            if len <= ARRAY_UNROLL_CAP {
                let Ok(len_u32) = u32::try_from(len) else {
                    return Ok(StructuralBuild::NotDropWith);
                };
                let Ok(start) = u32::try_from(out.fields.len()) else {
                    return Ok(StructuralBuild::NotDropWith);
                };
                for offset in (0..len_u32).rev() {
                    out.fields.push(StructuralField {
                        proj: StructuralProj::ConstIndex { offset, min_length: len_u32 },
                        node: child_id,
                        maybe_flag: false,
                    });
                }
                let Ok(end) = u32::try_from(out.fields.len()) else {
                    return Ok(StructuralBuild::NotDropWith);
                };
                let Ok(node_id) = u32::try_from(out.nodes.len()) else {
                    return Ok(StructuralBuild::NotDropWith);
                };
                out.nodes.push(StructuralDropNode::Fields { start, end });
                Ok(StructuralBuild::Node(node_id))
            } else {
                // Counted LIFO teardown loop (`ArrayLoop`) for arrays of ANY length (> 8).
                let Ok(usize_ty) = out.tys.intern(tc::PNode::Uint(tc::UintTy::Usize)) else {
                    return Ok(StructuralBuild::NotDropWith);
                };
                let Ok(node_id) = u32::try_from(out.nodes.len()) else {
                    return Ok(StructuralBuild::NotDropWith);
                };
                out.nodes.push(StructuralDropNode::ArrayLoop {
                    len,
                    elem_node: child_id,
                    usize_ty,
                });
                Ok(StructuralBuild::Node(node_id))
            }
        }
        tc::PNode::Adt(adt_k, adt_args) => {
            let is_linear_adt = program.adt_is_linear(adt_k);
            let is_holds_adt = program.adt_is_holds(adt_k)
                || program.lang_item(tc::LangItem::OwnedBox).ok().flatten() == Some(adt_k);
            // An opaque `#[blaze::holds]` / `Box<T>` container with no direct `DropWith<C>` impl
            // cannot be decomposed through raw pointers.
            if is_holds_adt {
                return Ok(StructuralBuild::NotDropWith);
            }
            let mut subst_args = Covariant::new(Vec::<tc::PTy>::new(), alloc);
            if let Ok(sl) = out.tys.view().list(adt_args) {
                subst_args.extend_from_slice(sl);
            }
            // A directly `#[blaze::linear]` ADT with no `DropWith<C>` impl is genuinely linear
            // and MUST NOT be auto-decomposed, EXCEPT when a parametric `DropWith` plan applies
            // (partially moved `node_is_open` OR generic wrapper instantiated with linear
            // `DropWith`-bearing type argument(s) whose owned fields decompose cleanly).
            if is_linear_adt {
                let has_linear_arg = subst_args
                    .iter()
                    .any(|&a| ptys_holds_linear(program, out.tys.view(), a, 0));
                if !node_is_open && !has_linear_arg {
                    return Ok(StructuralBuild::NotDropWith);
                }
            }
            let Some(info) = program.adt(adt_k) else {
                return Ok(StructuralBuild::NotDropWith);
            };
            if matches!(info.kind, tc::AdtKind::Union) {
                return Ok(StructuralBuild::NotDropWith);
            }
            if matches!(info.kind, tc::AdtKind::Struct) || info.variants.len() <= 1 {
                let Some(variant) = info.variants.first() else {
                    return Ok(if is_linear_adt {
                        StructuralBuild::NotDropWith
                    } else {
                        StructuralBuild::Elide
                    });
                };
                let f_start = variant.fields.start as usize;
                let f_len = variant.fields.len as usize;
                let Some(fields) = info.fields.get(f_start..f_start + f_len) else {
                    return Ok(StructuralBuild::NotDropWith);
                };
                let mut field_entries = Covariant::new(Vec::<StructuralField>::new(), alloc);
                let mut saw_linear_field = false;
                for (fi, f) in fields.iter().enumerate().rev() {
                    let fidx = fi as u32;
                    let (skip, maybe_flag, child_flow) = match flow_ctx {
                        Some((flow, inits, fs, fp)) => {
                            if let Some(cfp) = child_flow_place(flow, fp, fl::Proj::Field(fidx)) {
                                match fl::moves::drop_kind(flow, inits, fs, cfp) {
                                    fl::DropKind::Nothing => (true, false, None),
                                    fl::DropKind::Static => (false, false, None),
                                    fl::DropKind::Flag => (false, true, None),
                                    fl::DropKind::Open => (false, false, Some((flow, inits, fs, cfp))),
                                }
                            } else {
                                (false, false, None)
                            }
                        }
                        None => (false, false, None),
                    };
                    if skip {
                        continue;
                    }
                    let Some(fty) = copy_ty_into_portable(
                        None,
                        info.types,
                        f.ty,
                        subst_args.as_slice(),
                        &mut out.tys,
                        alloc,
                        0,
                    ) else {
                        return Ok(StructuralBuild::NotDropWith);
                    };
                    if ptys_holds_linear(program, out.tys.view(), fty, 0) {
                        saw_linear_field = true;
                    }
                    match build_structural_plan_node(
                        program,
                        fn_index,
                        dw_fn,
                        lookup,
                        store_tys,
                        fty,
                        candidates,
                        local_tree_ty,
                        scratch_bindings,
                        child_flow,
                        out,
                        depth + 1,
                    )? {
                        StructuralBuild::NotDropWith => return Ok(StructuralBuild::NotDropWith),
                        StructuralBuild::Missing => return Ok(StructuralBuild::Missing),
                        StructuralBuild::Ambiguous { first, second } => {
                            return Ok(StructuralBuild::Ambiguous { first, second });
                        }
                        StructuralBuild::Elide => {}
                        StructuralBuild::Node(child_id) => {
                            field_entries.push(StructuralField {
                                proj: StructuralProj::Field { index: fidx, ty: fty },
                                node: child_id,
                                maybe_flag,
                            });
                        }
                    }
                }
                if field_entries.is_empty() {
                    return Ok(if is_linear_adt && !node_is_open {
                        StructuralBuild::NotDropWith
                    } else {
                        StructuralBuild::Elide
                    });
                }
                if is_linear_adt && !node_is_open && !saw_linear_field {
                    return Ok(StructuralBuild::NotDropWith);
                }
                let start = out.fields.len() as u32;
                out.fields.extend_from_slice(field_entries.as_slice());
                let end = out.fields.len() as u32;
                let node_id = out.nodes.len() as u32;
                out.nodes.push(StructuralDropNode::Fields { start, end });
                Ok(StructuralBuild::Node(node_id))
            } else {
                // Multi-variant enum: switch on `Value::Discriminant(place)` and drop each
                // variant's fields in reverse declaration order!
                let Ok(repr) = program.repr(adt_k) else {
                    return Ok(StructuralBuild::NotDropWith);
                };
                let (discr_node, width): (tc::PNode, u32) = match repr.int {
                    Some(blaze_build::layout::IntRepr::Signed(it)) => {
                        let w = match it {
                            tc::IntTy::I8 => 8,
                            tc::IntTy::I16 => 16,
                            tc::IntTy::I32 => 32,
                            tc::IntTy::I64 | tc::IntTy::Isize => 64,
                            tc::IntTy::I128 => 128,
                        };
                        (tc::PNode::Int(it), w)
                    }
                    Some(blaze_build::layout::IntRepr::Unsigned(ut)) => {
                        let w = match ut {
                            tc::UintTy::U8 => 8,
                            tc::UintTy::U16 => 16,
                            tc::UintTy::U32 => 32,
                            tc::UintTy::U64 | tc::UintTy::Usize => 64,
                            tc::UintTy::U128 => 128,
                        };
                        (tc::PNode::Uint(ut), w)
                    }
                    None => (tc::PNode::Int(tc::IntTy::Isize), 64),
                };
                let mask = if width == 128 { u128::MAX } else { (1u128 << width) - 1 };
                let Ok(discr_ty) = out.tys.intern(discr_node) else {
                    return Ok(StructuralBuild::NotDropWith);
                };
                let mut arm_entries = Covariant::new(Vec::<StructuralArm>::new(), alloc);
                for (vi, variant) in info.variants.iter().enumerate() {
                    let v_idx = vi as u32;
                    let vflow = flow_ctx.map(|(flow, inits, fs, fp)| {
                        let vfp = child_flow_place(flow, fp, fl::Proj::Downcast(v_idx));
                        let vkind = match vfp {
                            Some(q) => fl::moves::drop_kind(flow, inits, fs, q),
                            None => fl::DropKind::Static,
                        };
                        (flow, inits, fs, vfp, vkind)
                    });
                    if matches!(vflow, Some((_, _, _, _, fl::DropKind::Nothing))) {
                        continue;
                    }
                    let raw_d = program
                        .discriminant(adt_k, v_idx)
                        .ok()
                        .flatten()
                        .unwrap_or_else(|| i128::from(v_idx));
                    let discr = raw_d.cast_unsigned() & mask;
                    let f_start = variant.fields.start as usize;
                    let f_len = variant.fields.len as usize;
                    let Some(fields) = info.fields.get(f_start..f_start + f_len) else {
                        return Ok(StructuralBuild::NotDropWith);
                    };
                    let mut field_entries = Covariant::new(Vec::<StructuralField>::new(), alloc);
                    for (fi, f) in fields.iter().enumerate().rev() {
                        let fidx = fi as u32;
                        let (skip, maybe_flag, child_flow) = match vflow {
                            Some((flow, inits, fs, vfp, vkind)) => {
                                let cfp = vfp.and_then(|p| child_flow_place(flow, p, fl::Proj::Field(fidx)));
                                let ckind = match cfp {
                                    Some(q) => fl::moves::drop_kind(flow, inits, fs, q),
                                    None => match vkind {
                                        fl::DropKind::Nothing => fl::DropKind::Nothing,
                                        fl::DropKind::Flag => fl::DropKind::Flag,
                                        fl::DropKind::Static | fl::DropKind::Open => fl::DropKind::Static,
                                    },
                                };
                                match ckind {
                                    fl::DropKind::Nothing => (true, false, None),
                                    fl::DropKind::Static => (false, false, None),
                                    fl::DropKind::Flag => (false, true, None),
                                    fl::DropKind::Open => (false, false, cfp.map(|q| (flow, inits, fs, q))),
                                }
                            }
                            None => (false, false, None),
                        };
                        if skip {
                            continue;
                        }
                        let Some(fty) = copy_ty_into_portable(
                            None,
                            info.types,
                            f.ty,
                            subst_args.as_slice(),
                            &mut out.tys,
                            alloc,
                            0,
                        ) else {
                            return Ok(StructuralBuild::NotDropWith);
                        };
                        match build_structural_plan_node::<P, F, A>(
                            program,
                            fn_index,
                            dw_fn,
                            lookup,
                            store_tys,
                            fty,
                            candidates,
                            local_tree_ty,
                            scratch_bindings,
                            child_flow,
                            out,
                            depth + 1,
                        )? {
                            StructuralBuild::NotDropWith => return Ok(StructuralBuild::NotDropWith),
                            StructuralBuild::Missing => return Ok(StructuralBuild::Missing),
                            StructuralBuild::Ambiguous { first, second } => {
                                return Ok(StructuralBuild::Ambiguous { first, second });
                            }
                            StructuralBuild::Elide => {}
                            StructuralBuild::Node(child_id) => {
                                field_entries.push(StructuralField {
                                    proj: StructuralProj::Field { index: fidx, ty: fty },
                                    node: child_id,
                                    maybe_flag,
                                });
                            }
                        }
                    }
                    if !field_entries.is_empty() {
                        let start = out.fields.len() as u32;
                        out.fields.extend_from_slice(field_entries.as_slice());
                        let end = out.fields.len() as u32;
                        let v_node_id = out.nodes.len() as u32;
                        out.nodes.push(StructuralDropNode::Fields { start, end });
                        arm_entries.push(StructuralArm { variant: v_idx, discr, node: v_node_id });
                    }
                }
                if arm_entries.is_empty() {
                    return Ok(if is_linear_adt && !node_is_open {
                        StructuralBuild::NotDropWith
                    } else {
                        StructuralBuild::Elide
                    });
                }
                let start = out.arms.len() as u32;
                out.arms.extend_from_slice(arm_entries.as_slice());
                let end = out.arms.len() as u32;
                let node_id = out.nodes.len() as u32;
                out.nodes.push(StructuralDropNode::Enum { discr_ty, start, end });
                Ok(StructuralBuild::Node(node_id))
            }
        }
        _ => Ok(StructuralBuild::NotDropWith),
    }
}

fn find_bool_ty(body: bd::Verified<'_>, tys: tc::PTys<'_>) -> tc::PTy {
    for (idx, n) in tys.nodes().enumerate() {
        if *n == tc::PNode::Bool
            && let Ok(idx_u32) = u32::try_from(idx)
        {
            return tc::PTy(idx_u32);
        }
    }
    if let Some(base) = body.body().ty_base() {
        for off in 0..body.own_tys() {
            let t = tc::PTy(base.saturating_add(off));
            if matches!(body.own_ty(t), Ok(Some(tc::PNode::Bool))) {
                return t;
            }
        }
    }
    tc::PTy(u32::MAX)
}

fn classify_needs_drop_simple<P: crate::seam::FrontEnd>(
    program: &P,
    fn_index: usize,
    body: bd::Verified<'_>,
    tys: tc::PTys<'_>,
    ty: tc::PTy,
    alloc: Alloc<'_>,
    depth: u32,
) -> blaze_body_drops::NeedsDrop {
    use blaze_body_drops::NeedsDrop;
    if depth > 32 {
        return NeedsDrop::Yes;
    }
    let Ok(node) = body.body().ty(&tys, ty) else {
        return NeedsDrop::Yes;
    };
    match node {
        tc::PNode::Bool
        | tc::PNode::Char
        | tc::PNode::Int(_)
        | tc::PNode::Uint(_)
        | tc::PNode::Float(_)
        | tc::PNode::Never
        | tc::PNode::Ref(..)
        | tc::PNode::Ptr(..)
        | tc::PNode::FnDef(..)
        | tc::PNode::FnPtr(..)
        | tc::PNode::Str => NeedsDrop::No,
        tc::PNode::Param(_) | tc::PNode::Alias { .. } | tc::PNode::Opaque(..) | tc::PNode::ConstParam(_) => {
            NeedsDrop::Generic
        }
        tc::PNode::Tuple(l) => {
            let Ok(entries) = body.body().ty_list(&tys, l) else {
                return NeedsDrop::Yes;
            };
            let mut generic = false;
            for sub in entries.iter() {
                match classify_needs_drop_simple(program, fn_index, body, tys, sub, alloc, depth + 1) {
                    NeedsDrop::Yes => return NeedsDrop::Yes,
                    NeedsDrop::Generic => generic = true,
                    NeedsDrop::No => {}
                }
            }
            if generic { NeedsDrop::Generic } else { NeedsDrop::No }
        }
        tc::PNode::Array(elem, _) | tc::PNode::Slice(elem) => {
            classify_needs_drop_simple(program, fn_index, body, tys, elem, alloc, depth + 1)
        }
        tc::PNode::Adt(k, args) => {
            if program.lang_item(tc::LangItem::ManuallyDrop).ok().flatten() == Some(k) {
                return NeedsDrop::No;
            }
            if program.lang_item(tc::LangItem::OwnedBox).ok().flatten() == Some(k) {
                return NeedsDrop::Yes;
            }
            if let Some((drop_trait, _)) = program.drop_trait()
                && program.adt_drop_impl(fn_index, drop_trait, k, alloc).ok().flatten().is_some()
            {
                return NeedsDrop::Yes;
            }
            let Some(info) = program.adt(k) else {
                return NeedsDrop::Yes;
            };
            if matches!(info.kind, tc::AdtKind::Union) {
                return NeedsDrop::No;
            }
            if args.len > 0
                && let Ok(entries) = body.body().ty_list(&tys, args)
            {
                for a in entries.iter() {
                    if matches!(
                        classify_needs_drop_simple(program, fn_index, body, tys, a, alloc, depth + 1),
                        NeedsDrop::Generic | NeedsDrop::Yes
                    ) {
                        return NeedsDrop::Generic;
                    }
                }
            }
            for f in info.fields {
                if let Ok(fn_node) = info.types.node(f.ty)
                    && matches!(fn_node, tc::PNode::Param(_) | tc::PNode::Adt(..))
                {
                    return NeedsDrop::Yes;
                }
            }
            NeedsDrop::No
        }
        _ => NeedsDrop::Yes,
    }
}

fn project_body_ty(body: bd::Verified<'_>, tys: tc::PTys<'_>, ty: tc::PTy, proj: bd::Proj) -> Option<tc::PTy> {
    let node = body.body().ty(&tys, ty).ok()?;
    match (proj, node) {
        (bd::Proj::Deref, tc::PNode::Ref(_, inner) | tc::PNode::Ptr(_, inner)) => Some(inner),
        (bd::Proj::DerefBox, tc::PNode::Adt(_, args)) => body.body().ty_list(&tys, args).ok()?.iter().next(),
        (bd::Proj::Index(_) | bd::Proj::ConstIndex { .. }, tc::PNode::Array(elem, _) | tc::PNode::Slice(elem)) => {
            Some(elem)
        }
        (bd::Proj::Subslice { .. }, tc::PNode::Slice(_)) => Some(ty),
        (bd::Proj::Downcast(_), _) => Some(ty),
        _ => None,
    }
}

fn map_layout_error(error: blaze_build::layout::LayoutError) -> blaze_build::BuildError {
    match error.why {
        blaze_build::layout::Refusal::NoAdt(adt) => blaze_build::BuildError::NoAdt { adt },
        blaze_build::layout::Refusal::NoClosure { owner, ordinal } => {
            blaze_build::BuildError::ClosureOwnerUnchecked { owner, ordinal }
        }
        blaze_build::layout::Refusal::NoCoroutine { owner, ordinal } => {
            blaze_build::BuildError::CoroutineOwnerUnchecked { owner, ordinal }
        }
        blaze_build::layout::Refusal::Missing(m) => blaze_build::BuildError::MissingRecord { item: m.item },
        blaze_build::layout::Refusal::Ground(e) | blaze_build::layout::Refusal::FieldGround { error: e, .. } => e,
        blaze_build::layout::Refusal::UnsizeTailsPast { limit } => {
            blaze_build::BuildError::UnsizeTailsPast { ty: error.ty, limit }
        }
        blaze_build::layout::Refusal::Unsupported(what) => blaze_build::BuildError::UnsupportedSig { what },
        blaze_build::layout::Refusal::Malformed(what) => blaze_build::BuildError::Malformed { what },
        blaze_build::layout::Refusal::Recursive => {
            blaze_build::BuildError::Malformed { what: "an aggregate that contains itself by value" }
        }
        blaze_build::layout::Refusal::TooLarge => {
            blaze_build::BuildError::UnsupportedSig { what: "a type larger than `isize::MAX` bytes" }
        }
        blaze_build::layout::Refusal::NoSize(_) => {
            blaze_build::BuildError::Malformed { what: "an extern type held by value: it has no size" }
        }
    }
}

fn map_body_build_error(owner: tc::ItemKey, err: blaze_body_build::BuildError) -> blaze_build::BuildError {
    match err {
        blaze_body_build::BuildError::NoAbi { item } => blaze_build::BuildError::NoAbi { item },
        blaze_body_build::BuildError::Facts { error, .. } => error,
        blaze_body_build::BuildError::Layout { error, .. } => map_layout_error(error),
        blaze_body_build::BuildError::Vtable { error, .. } => blaze_build::BuildError::Vtable { at: None, error },
        blaze_body_build::BuildError::NoLangFn { name, .. } => {
            blaze_build::BuildError::NoLangFn { expr: None, name }
        }
        blaze_body_build::BuildError::NoConstValue { item, .. } => {
            blaze_build::BuildError::NoConstValue { expr: tc::ExprId(0), item }
        }
        blaze_body_build::BuildError::NoConstBlock { expr, .. } => {
            blaze_build::BuildError::NoConstBlockValue { expr, owner }
        }
        blaze_body_build::BuildError::NoPromotedValue { expr, .. } => {
            blaze_build::BuildError::NoPromotedValue { expr, owner }
        }
        blaze_body_build::BuildError::NoConstFnInstance { key, .. } => {
            blaze_build::BuildError::NoConstFnInstance { expr: tc::ExprId(0), key }
        }
        blaze_body_build::BuildError::NoConstVtable { key, .. } => {
            blaze_build::BuildError::NoConstVtable { expr: tc::ExprId(0), key }
        }
        blaze_body_build::BuildError::CAbi { why, .. } => blaze_build::BuildError::CAbi { item: None, why },
        blaze_body_build::BuildError::Lir(e) => blaze_build::BuildError::Lir(e),
        blaze_body_build::BuildError::Coroutine(e) => blaze_build::BuildError::Coroutine(e),
        blaze_body_build::BuildError::Become { why, .. } => {
            blaze_build::BuildError::Become { expr: tc::ExprId(0), why }
        }
        blaze_body_build::BuildError::NeedsDrop { error, .. } => match error {
            blaze_build::drop_facts::NeedsDropError::Ask(e) => e,
            _ => blaze_build::BuildError::Malformed { what: "needs_drop refused in DropWith body build" },
        },
        blaze_body_build::BuildError::Unsupported { what, .. } => blaze_build::BuildError::Malformed { what },
        blaze_body_build::BuildError::Malformed { what, .. } => blaze_build::BuildError::Malformed { what },
        blaze_body_build::BuildError::TrackCaller { name, .. } => blaze_build::BuildError::Malformed { what: name },
        blaze_body_build::BuildError::Intrinsic { error: blaze_build::intrinsics::IntrinsicError::Layout(error), .. } => {
            map_layout_error(error)
        }
        blaze_body_build::BuildError::Intrinsic { .. } => {
            blaze_build::BuildError::Malformed { what: "intrinsic refused in DropWith body build" }
        }
    }
}

/// If `view` / `done` (a normal fn body when `closure_ordinal` is `None`, or a closure body when
/// `Some(ordinal)`) has any automatic `DropWith<C>` elaboration plans, lowers and elaborates it
/// through `blaze-body-lower` -> `blaze-body-flow` -> `blaze-body-drops` -> `blaze-body-build`
/// and returns `Ok(Some(built))`.
///
/// Returns `Ok(None)` immediately if the body has no `DropWith<C>` drops (so the caller proceeds
/// on the standard `blaze-build` path). Propagates `Err(BuildError::Select(ResolveError::Missing))`
/// and `Err(BuildError::NoAbi { .. })` directly so the driver's demand-driven retry loops fulfill
/// `DropWith` impls and the `DropWith::drop_with` method head automatically.
#[expect(clippy::too_many_arguments, reason = "front-end context, body/closure identity, subst, adts, and allocators")]
pub fn build_drop_with_body_if_needed<'a, P: crate::seam::FrontEnd, A: core::alloc::Allocator + Copy>(
    program: &P,
    fn_index: usize,
    owner: tc::ItemKey,
    closure_ordinal: Option<u32>,
    view: &tc::BodyView<'_>,
    done: &tc::Checked<'_>,
    checked: &[Option<tc::Checked<'static>>],
    subst: &mut blaze_build::Subst<'_, '_>,
    adts: &dyn blaze_build::Adts,
    scratch: Alloc<'_>,
    out_alloc: A,
) -> Result<Option<blaze_build::Built<A>>, blaze_build::BuildError> {
    if !body_may_use_drop_with(program, done) {
        return Ok(None);
    }
    let facts = crate::front2::tables::task::FrontEndKeepFacts {
        program,
        fn_index,
        owner,
        done,
        checked,
        alloc: scratch,
    };
    let raw = match closure_ordinal {
        Some(ordinal) => {
            let Some(&ce) = done.closures.column::<0>().get(ordinal as usize) else {
                return Ok(None);
            };
            blaze_body_lower::lower_closure(view, done, &facts, ce, scratch)
        }
        None => blaze_body_lower::lower(view, done, &facts, scratch),
    }
    .map_err(|_| blaze_build::BuildError::Malformed { what: "blaze-body-lower refused DropWith body" })?;

    let verified = bd::verify(&raw)
        .map_err(|_| blaze_build::BuildError::Malformed { what: "blaze-body verify refused DropWith body" })?;
    let proj = blaze_body_flow::project(verified, scratch)
        .map_err(|_| blaze_build::BuildError::Malformed { what: "blaze-body-flow project refused DropWith body" })?;
    let tys = done.types.view();
    let dw_plans = compute_body_drop_with_plans(
        program,
        fn_index,
        verified,
        tys,
        &proj,
        view.params,
        done.local_region_owners.as_slice(),
        scratch,
    )
        .map_err(blaze_build::BuildError::Select)?;
    if dw_plans.is_empty() {
        return Ok(None);
    }

    let raw_drops = proj
        .drop_kinds(scratch)
        .map_err(|_| blaze_build::BuildError::Malformed { what: "drop_kinds refused DropWith body" })?;
    let mut drop_states = with alloc = scratch {
        let mut states = Covariant::new(Vec::with_capacity(raw_drops.len()), scratch);
        for &(stmt, kind) in raw_drops.iter() {
            let st = match kind {
                fl::DropKind::Static => blaze_body_drops::MoveInitState::Init,
                fl::DropKind::Nothing => blaze_body_drops::MoveInitState::Uninit,
                fl::DropKind::Flag | fl::DropKind::Open => blaze_body_drops::MoveInitState::Maybe,
            };
            states.push((stmt, st));
        }
        states
    };
    drop_states.sort_unstable_by_key(|&(s, _)| s.0);

    let bool_ty = find_bool_ty(verified, tys);
    let elab = blaze_body_drops::elaborate_with_inits_drop_with(
        verified,
        drop_states.as_slice(),
        bool_ty,
        tys,
        |ty| classify_needs_drop_simple(program, fn_index, verified, tys, ty, scratch, 0),
        |ty, proj_step| project_body_ty(verified, tys, ty, proj_step),
        |stmt| dw_plans.plan_for(stmt),
        dw_plans.tree(),
        scratch,
    )
    .map_err(|err| blaze_build::BuildError::Malformed {
        what: match err {
            blaze_body_drops::ElabError::Copy { .. } => "blaze-body-drops elaborate refused DropWith body: Copy",
            blaze_body_drops::ElabError::Build(_) => "blaze-body-drops elaborate refused DropWith body: Build",
            blaze_body_drops::ElabError::PlaceType { .. } => "blaze-body-drops elaborate refused DropWith body: PlaceType",
            blaze_body_drops::ElabError::BadPart { .. } => "blaze-body-drops elaborate refused DropWith body: BadPart",
            blaze_body_drops::ElabError::EntryReentered { .. } => "blaze-body-drops elaborate refused DropWith body: EntryReentered",
            blaze_body_drops::ElabError::Row(_) => "blaze-body-drops elaborate refused DropWith body: Row",
            blaze_body_drops::ElabError::DropWithMissingContext { .. } => "blaze-body-drops elaborate refused DropWith body: MissingContext",
            blaze_body_drops::ElabError::DropWithAmbiguousContext { .. } => "blaze-body-drops elaborate refused DropWith body: AmbiguousContext",
        },
    })?;

    let elab_verified = bd::verify(&elab)
        .map_err(|_| blaze_build::BuildError::Malformed { what: "elaborated DropWith body failed verify" })?;
    let built = match closure_ordinal {
        Some(_) => blaze_body_build::build_closure_body(elab_verified, tys, owner, subst, adts, out_alloc),
        None => blaze_body_build::build(elab_verified, tys, owner, subst, adts, out_alloc),
    }
    .map_err(|e| map_body_build_error(owner, e))?;
    Ok(Some(built))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn g3_multi_impl_resolve_all_needs_and_select_for_candidates() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();

        let mut store = tc::PortableTys::new_in(alloc);
        let dual_buf = store.intern(tc::PNode::Adt(tc::ItemKey(0xD001), tc::List::EMPTY)).unwrap();
        let heap_a = store.intern(tc::PNode::Adt(tc::ItemKey(0xA001), tc::List::EMPTY)).unwrap();
        let heap_b = store.intern(tc::PNode::Adt(tc::ItemKey(0xB001), tc::List::EMPTY)).unwrap();
        let ref_a = store.intern(tc::PNode::Ref(tc::Mutbl::Not, heap_a)).unwrap();
        let ref_b = store.intern(tc::PNode::Ref(tc::Mutbl::Not, heap_b)).unwrap();

        let pats = [
            ImplPattern {
                generics: 0,
                self_ty: dual_buf,
                ctx_ty: ref_a,
                delegates: [None; MAX_DELEGATES],
            },
            ImplPattern {
                generics: 0,
                self_ty: dual_buf,
                ctx_ty: ref_b,
                delegates: [None; MAX_DELEGATES],
            },
        ];
        let lookup = |shape: tc::Shape| -> &[ImplPattern] {
            if shape == tc::Shape::Adt(tc::ItemKey(0xD001)) {
                &pats
            } else {
                &[]
            }
        };

        let mut needs = AVec::new_in(alloc);
        resolve_all_needs(&lookup, store.view(), store.view(), dual_buf, &mut needs, alloc);
        assert_eq!(needs.len(), 2, "must collect ALL matching DropWith<C> impls, not stop at first");

        let cand_a = CandidateBinding {
            local: 1,
            base_ty: heap_a,
            form: BindingForm::SharedRef,
            initialized: true,
            borrow: BorrowState::Unborrowed,
        };
        let cand_b = CandidateBinding {
            local: 2,
            base_ty: heap_b,
            form: BindingForm::SharedRef,
            initialized: true,
            borrow: BorrowState::Unborrowed,
        };
        let mut scratch = AVec::new_in(alloc);

        assert_eq!(
            select_need_for_candidates(&needs, &[cand_a], store.view(), store.view(), &mut scratch),
            MultiResolveOutcome::Resolved { need_idx: 0, local: 1 }
        );
        assert_eq!(
            select_need_for_candidates(&needs, &[cand_b], store.view(), store.view(), &mut scratch),
            MultiResolveOutcome::Resolved { need_idx: 1, local: 2 }
        );
        assert_eq!(
            select_need_for_candidates(&needs, &[cand_a, cand_b], store.view(), store.view(), &mut scratch),
            MultiResolveOutcome::Ambiguous { first: 1, second: 2 }
        );
        assert_eq!(
            select_need_for_candidates(&needs, &[], store.view(), store.view(), &mut scratch),
            MultiResolveOutcome::Missing
        );
    }

    #[test]
    fn g4_extract_pattern_supports_four_delegates() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();

        let dw_tr = tc::ItemKey(0xD777);
        let mut store = tc::PortableTys::new_in(alloc);
        let p0 = store.intern(tc::PNode::Param(0)).unwrap();
        let p1 = store.intern(tc::PNode::Param(1)).unwrap();
        let p2 = store.intern(tc::PNode::Param(2)).unwrap();
        let p3 = store.intern(tc::PNode::Param(3)).unwrap();
        let pc = store.intern(tc::PNode::Param(4)).unwrap();
        let tup_list = store.intern_list(&[p0, p1, p2, p3]).unwrap();
        let self_ty = store.intern(tc::PNode::Tuple(tup_list)).unwrap();
        let with_self = store.intern_list(&[self_ty, pc]).unwrap();
        let trait_args = tc::ArgsAfterSelf::split(store.view(), with_self, self_ty).unwrap();
        let clauses = [
            tc::PClause::Trait { trait_: dw_tr, args: store.intern_list(&[p0, pc]).unwrap() },
            tc::PClause::Trait { trait_: dw_tr, args: store.intern_list(&[p1, pc]).unwrap() },
            tc::PClause::Trait { trait_: dw_tr, args: store.intern_list(&[p2, pc]).unwrap() },
            tc::PClause::Trait { trait_: dw_tr, args: store.intern_list(&[p3, pc]).unwrap() },
        ];
        let pat = extract_pattern(dw_tr, store.view(), 5, self_ty, trait_args, &clauses)
            .expect("extract_pattern succeeds");
        let extracted: usize = pat.delegates.iter().flatten().count();
        assert_eq!(extracted, 4, "must extract all 4 delegate clauses");
        assert_eq!(pat.delegates[0], Some(p0));
        assert_eq!(pat.delegates[1], Some(p1));
        assert_eq!(pat.delegates[2], Some(p2));
        assert_eq!(pat.delegates[3], Some(p3));
    }

    #[test]
    fn g4_parametric_concrete_ctx_delegates_resolve_vec_buf_and_nested_vec_vec_buf() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();

        let dw_tr = tc::ItemKey(0xD778);
        let vec_k = tc::ItemKey(0xE001);
        let buf_k = tc::ItemKey(0xE002);
        let txn_k = tc::ItemKey(0xE003);
        let ctx_k = tc::ItemKey(0xC001);

        let mut store = tc::PortableTys::new_in(alloc);
        let p0 = store.intern(tc::PNode::Param(0)).unwrap();
        let ctx_ty = store.intern(tc::PNode::Adt(ctx_k, tc::List::EMPTY)).unwrap();
        let ref_ctx = store.intern(tc::PNode::Ref(tc::Mutbl::Not, ctx_ty)).unwrap();
        let buf_ty = store.intern(tc::PNode::Adt(buf_k, tc::List::EMPTY)).unwrap();
        let txn_ty = store.intern(tc::PNode::Adt(txn_k, tc::List::EMPTY)).unwrap();
        let p0_list = store.intern_list(&[p0]).unwrap();
        let vec_p0 = store.intern(tc::PNode::Adt(vec_k, p0_list)).unwrap();
        let buf_list = store.intern_list(&[buf_ty]).unwrap();
        let vec_buf = store.intern(tc::PNode::Adt(vec_k, buf_list)).unwrap();
        let vec_buf_list = store.intern_list(&[vec_buf]).unwrap();
        let vec_vec_buf = store.intern(tc::PNode::Adt(vec_k, vec_buf_list)).unwrap();
        let txn_list = store.intern_list(&[txn_ty]).unwrap();
        let vec_txn = store.intern(tc::PNode::Adt(vec_k, txn_list)).unwrap();

        // impl<'a> DropWith<&'a Ctx> for Buf
        let buf_with_self = store.intern_list(&[buf_ty, ref_ctx]).unwrap();
        let buf_args = tc::ArgsAfterSelf::split(store.view(), buf_with_self, buf_ty).unwrap();
        let buf_pat = extract_pattern(dw_tr, store.view(), 0, buf_ty, buf_args, &[])
            .expect("Buf pattern");

        // impl<'a, T: DropWith<&'a Ctx>> DropWith<&'a Ctx> for Vec<T>
        let vec_with_self = store.intern_list(&[vec_p0, ref_ctx]).unwrap();
        let vec_args = tc::ArgsAfterSelf::split(store.view(), vec_with_self, vec_p0).unwrap();
        let vec_clause_args = store.intern_list(&[p0, ref_ctx]).unwrap();
        let vec_clauses = [tc::PClause::Trait { trait_: dw_tr, args: vec_clause_args }];
        let vec_pat = extract_pattern(dw_tr, store.view(), 1, vec_p0, vec_args, &vec_clauses)
            .expect("Vec<T> pattern");
        assert_eq!(vec_pat.delegates[0], Some(p0));

        let buf_pats = [buf_pat];
        let vec_pats = [vec_pat];
        let lookup = |shape: tc::Shape| -> &[ImplPattern] {
            if shape == tc::Shape::Adt(buf_k) {
                &buf_pats
            } else if shape == tc::Shape::Adt(vec_k) {
                &vec_pats
            } else {
                &[]
            }
        };

        let mut needs = guard(Vec::new(), alloc);
        with alloc = alloc {
            resolve_needs_in(&lookup, store.view(), store.view(), vec_buf, &mut needs.0);
            assert_eq!(needs.0.len(), 1, "Vec<Buf> must resolve DropWith<&Ctx>");

            needs.0.clear();
            resolve_needs_in(&lookup, store.view(), store.view(), vec_vec_buf, &mut needs.0);
            assert_eq!(needs.0.len(), 1, "nested Vec<Vec<Buf>> must resolve DropWith<&Ctx>");

            needs.0.clear();
            resolve_needs_in(&lookup, store.view(), store.view(), vec_txn, &mut needs.0);
            assert!(needs.0.is_empty(), "Vec<Txn> (no DropWith on Txn) must NOT match");
        }
    }
}
