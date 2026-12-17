//! Shared sans-IO `DropWith<C>` impl matcher and unique-binding resolution helper
//! (`docs/plan/design/drop-with.md`, section 1).
//!
//! One home (Rule 30) shared by:
//! - the linearity check (`front2/borrow_linear.rs` + `blaze_borrow::lower::linear`), and
//! - drop elaboration (`front2/tables/task.rs` `FlowDropFacts`, `run/make_one.rs`, `run.rs`).
//!
//! Zero stored allocators; every pattern struct is `Copy` and all transient buffers live in the
//! caller's explicit allocator.

#![blaze::sans_io]

use blaze_own::cap::Vec;
use blaze_own::Alloc;
use blaze_typeck as tc;
use blaze_typeck::drop_with::{
    BindingForm, BorrowState, ContextNeed, DropWithResolveError, ScopeBinding, TyId,
    resolve_drop_with_context,
};

use crate::guarded::guard;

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
        if let tc::PClause::Trait { trait_, args: cargs } = *clause {
            if trait_ == drop_with_tr {
                if let Ok(&[inner, context, ..]) = store_tys.list(cargs) {
                    if ptys_equal(store_tys, context, store_tys, ctx_ty, 0) {
                        if let Some(slot) = delegates.get_mut(count) {
                            *slot = Some(inner);
                            count += 1;
                        }
                    }
                }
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
        tc::PNode::Bool | tc::PNode::Char | tc::PNode::Int(..) | tc::PNode::Uint(..)
        | tc::PNode::Float(..) | tc::PNode::Str | tc::PNode::Never | tc::PNode::Record(..)
        | tc::PNode::Union(..) | tc::PNode::OutRef(..) | tc::PNode::Pat(..) | tc::PNode::FnDef(..)
        | tc::PNode::FnPtr(..) | tc::PNode::Closure { .. } | tc::PNode::Future(..) | tc::PNode::Coroutine { .. }
        | tc::PNode::Param(..) | tc::PNode::Alias { .. } | tc::PNode::Opaque(..) | tc::PNode::Infer
        | tc::PNode::Error | tc::PNode::ConstValue { .. } | tc::PNode::ConstParam(..) | tc::PNode::Dynamic(..)
        | tc::PNode::ExTrait(..) | tc::PNode::ExProj { .. } | tc::PNode::ExAuto(..) | tc::PNode::Foreign(..) => None,
    }
}

/// Peels at most one top-level reference from `ty` in `tys`, returning `(base_ty, BindingForm)`.
pub fn peel_binding_ty(tys: tc::PTys<'_>, ty: tc::PTy) -> (tc::PTy, BindingForm) {
    let Ok(tc::PNode::Ref(mutability, inner)) = tys.node(ty) else {
        return (ty, BindingForm::Owned);
    };
    match mutability {
        tc::Mutbl::Not => (inner, BindingForm::SharedRef),
        tc::Mutbl::Mut => (inner, BindingForm::MutRef),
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
        (tc::PNode::Bool | tc::PNode::Char | tc::PNode::Int(..) | tc::PNode::Uint(..)
        | tc::PNode::Float(..) | tc::PNode::Str | tc::PNode::Never | tc::PNode::Tuple(..)
        | tc::PNode::Record(..) | tc::PNode::Union(..) | tc::PNode::Ref(..) | tc::PNode::OutRef(..)
        | tc::PNode::Ptr(..) | tc::PNode::Array(..) | tc::PNode::Slice(..) | tc::PNode::Pat(..)
        | tc::PNode::Adt(..) | tc::PNode::FnDef(..) | tc::PNode::FnPtr(..) | tc::PNode::Closure { .. }
        | tc::PNode::Future(..) | tc::PNode::Coroutine { .. } | tc::PNode::Param(..) | tc::PNode::Alias { .. }
        | tc::PNode::Opaque(..) | tc::PNode::Infer | tc::PNode::Error | tc::PNode::ConstValue { .. }
        | tc::PNode::ConstParam(..) | tc::PNode::Dynamic(..) | tc::PNode::ExTrait(..) | tc::PNode::ExProj { .. }
        | tc::PNode::ExAuto(..) | tc::PNode::Foreign(..), _) => false,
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
            let Some(slot) = subst.get_mut(blaze_own::blaze_int::idx(i)) else {
                return false;
            };
            match *slot {
                Some(prev) => ptys_equal(val_tys, prev, val_tys, val, depth + 1),
                None => {
                    *slot = Some(val);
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
        tc::PNode::Record(..) | tc::PNode::Union(..) | tc::PNode::OutRef(..) | tc::PNode::Pat(..)
        | tc::PNode::FnDef(..) | tc::PNode::FnPtr(..) | tc::PNode::Closure { .. } | tc::PNode::Future(..)
        | tc::PNode::Coroutine { .. } | tc::PNode::Alias { .. } | tc::PNode::Opaque(..) | tc::PNode::Infer
        | tc::PNode::Error | tc::PNode::Dynamic(..) | tc::PNode::ExTrait(..) | tc::PNode::ExProj { .. }
        | tc::PNode::ExAuto(..) | tc::PNode::Foreign(..) => false,
    }
}

/// Collects ALL matching [`MatchedNeed`]s for `self_ty` (in `body_tys`) across all `DropWith<C>`
/// impls returned by `lookup_impls(shape)` (pattern `PTy` handles in `store_tys`).
///
/// Unlike single-match lookup, this tests every impl header whose `Self` pattern unifies with
/// `self_ty`, enabling a type like `Vec<T>` to implement both `DropWith<&BumpArena>` and
/// `DropWith<Alloc<'_>>` and disambiguate against the live context or pinned region.
pub fn resolve_all_needs<'p, F>(
    lookup_impls: &F,
    store_tys: tc::PTys<'_>,
    body_tys: tc::PTys<'_>,
    self_ty: tc::PTy,
    out: &mut Vec<MatchedNeed>,
) using alloc: Alloc<'_>
where
    F: Fn(tc::Shape) -> &'p [ImplPattern],
{
    resolve_all_needs_depth(lookup_impls, store_tys, body_tys, self_ty, out, 0);
}

fn push_unique(out: &mut Vec<MatchedNeed>, store_tys: tc::PTys<'_>, need: MatchedNeed) using alloc: Alloc<'_> {
    if out.iter().any(|prev| {
        prev.kind == need.kind
            && ptys_equal(store_tys, prev.base_pat, store_tys, need.base_pat, 0)
            && prev.subst == need.subst
    }) {
        return;
    }
    out.push(need);
}

fn resolve_all_needs_depth<'p, F>(
    lookup_impls: &F,
    store_tys: tc::PTys<'_>,
    body_tys: tc::PTys<'_>,
    self_ty: tc::PTy,
    out: &mut Vec<MatchedNeed>,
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
                let Some(inner_ty) = subst.get(blaze_own::blaze_int::idx(p_idx)).copied().flatten() else {
                    ok = false;
                    break;
                };
                let mut inner_needs = guard(Vec::new(), alloc);
                resolve_all_needs_depth(
                    lookup_impls,
                    store_tys,
                    body_tys,
                    inner_ty,
                    &mut inner_needs.0,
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
                    acc.0.retain_mut(|a| {
                        inner_needs.0.iter().any(|b| {
                            a.kind == b.kind
                                && ptys_equal(store_tys, a.base_pat, store_tys, b.base_pat, 0)
                        })
                    });
                    if acc.0.is_empty() {
                        ok = false;
                        break;
                    }
                }
            }
            if ok {
                for n in acc.0.iter().copied() {
                    push_unique(out, store_tys, n);
                }
            }
            continue;
        }
        let Ok(ctx_node) = store_tys.node(pat.ctx_ty) else {
            continue;
        };
        let (kind, base_pat) = if let tc::PNode::Ref(mutability, inner) = ctx_node {
            match mutability {
                tc::Mutbl::Not => (NeedKind::Shared, inner),
                tc::Mutbl::Mut => (NeedKind::Exclusive, inner),
            }
        } else {
            (NeedKind::ByValue, pat.ctx_ty)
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
                &mut inner_needs.0,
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
            push_unique(out, store_tys, MatchedNeed { kind, base_pat, subst });
        }
    }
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

/// Selects the unique `(need_idx, local)` pair across all `needs` matching `self_ty` against live
/// lexical `candidates` in scope (shared by both linearity checking and drop elaboration).
pub fn select_need_for_candidates(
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
        if let Some(b_loc) = blocked {
            if b_loc != local {
                return MultiResolveOutcome::Ambiguous { first: local, second: b_loc };
            }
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

/// Copy a checked type, substituting generic parameters from the destination table.
pub(crate) fn copy_ty_into_portable<'a>(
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
    let node = src_tys.node(ty).ok()?;
    let copy_list = |list: tc::List, dst: &mut tc::PortableTys<'a>| -> Option<tc::List> {
        let mut items = guard(Vec::new(), alloc);
        with alloc = alloc {
            for &t in src_tys.list(list).ok()? {
                items.0.push(copy_ty_into_portable(src_tys, t, subst_args, dst, alloc, depth + 1)?);
            }
        }
        dst.intern_list(items.0.as_slice()).ok()
    };
    let mapped = match node {
        tc::PNode::Param(i) | tc::PNode::ConstParam(i) => {
            if let Some(&rep) = subst_args.get(blaze_own::blaze_int::idx(i)) {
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
            tc::PNode::Ref(m, copy_ty_into_portable(src_tys, inner, subst_args, dst, alloc, depth + 1)?)
        }
        tc::PNode::OutRef(inner) => {
            tc::PNode::OutRef(copy_ty_into_portable(src_tys, inner, subst_args, dst, alloc, depth + 1)?)
        }
        tc::PNode::Ptr(m, inner) => {
            tc::PNode::Ptr(m, copy_ty_into_portable(src_tys, inner, subst_args, dst, alloc, depth + 1)?)
        }
        tc::PNode::Slice(inner) => {
            tc::PNode::Slice(copy_ty_into_portable(src_tys, inner, subst_args, dst, alloc, depth + 1)?)
        }
        tc::PNode::Array(elem, len) => {
            let elem = copy_ty_into_portable(src_tys, elem, subst_args, dst, alloc, depth + 1)?;
            let len = copy_ty_into_portable(src_tys, len, subst_args, dst, alloc, depth + 1)?;
            tc::PNode::Array(elem, len)
        }
        tc::PNode::ConstValue { ty: ct, bits } => {
            let ct = copy_ty_into_portable(src_tys, ct, subst_args, dst, alloc, depth + 1)?;
            tc::PNode::ConstValue { ty: ct, bits }
        }
        tc::PNode::Future(e, a, b) => {
            let a = copy_ty_into_portable(src_tys, a, subst_args, dst, alloc, depth + 1)?;
            let b = copy_ty_into_portable(src_tys, b, subst_args, dst, alloc, depth + 1)?;
            tc::PNode::Future(e, a, b)
        }
        tc::PNode::Pat(base, list) => {
            let base = copy_ty_into_portable(src_tys, base, subst_args, dst, alloc, depth + 1)?;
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
            let term = copy_ty_into_portable(src_tys, term, subst_args, dst, alloc, depth + 1)?;
            tc::PNode::ExProj { trait_, name, args, term }
        }
    };
    dst.intern(mapped).ok()
}

/// Resolve the contextual drop call emitted by Stage B using the ordinary
/// trait-instance solver and its ground type table.
pub(crate) fn resolve_instance<P: crate::seam::FrontEnd>(
    program: &P,
    row: usize,
    ty: tc::PTy,
    context: tc::PTy,
    ground: &mut tc::PortableTys<'_>,
) -> Result<blaze_build::Instance, blaze_build::BuildError> {
    use blaze_build::BuildError;

    let method = program.lang_trait_fn(tc::LangItem::DropWith, "drop_with")
        .ok_or(BuildError::NoLangFn { expr: None, name: "drop_with" })?;
    let args = ground.intern_list(&[ty, context]).map_err(|_| BuildError::Malformed {
        what: "the AIR DropWith instance arguments",
    })?;
    let (item, args) = program.resolve(row, method, args, ground).map_err(BuildError::Select)?;
    Ok(blaze_build::Instance { item, args })
}

#[cfg(test)]
mod tests {
    use super::{
        BindingForm, BorrowState, CandidateBinding, ImplPattern, MAX_DELEGATES, MultiResolveOutcome,
        Vec, extract_pattern, guard, resolve_all_needs, select_need_for_candidates, tc,
    };

    #[test]
    fn g3_multi_impl_resolve_all_needs_and_select_for_candidates() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();

        let mut store = tc::PortableTys::new_in(alloc);
        let dual_buf = crate::must_ok(store.intern(tc::PNode::Adt(tc::ItemKey(0xD001), tc::List::EMPTY)), "intern dual_buf");
        let heap_a = crate::must_ok(store.intern(tc::PNode::Adt(tc::ItemKey(0xA001), tc::List::EMPTY)), "intern heap_a");
        let heap_b = crate::must_ok(store.intern(tc::PNode::Adt(tc::ItemKey(0xB001), tc::List::EMPTY)), "intern heap_b");
        let ref_a = crate::must_ok(store.intern(tc::PNode::Ref(tc::Mutbl::Not, heap_a)), "intern ref_a");
        let ref_b = crate::must_ok(store.intern(tc::PNode::Ref(tc::Mutbl::Not, heap_b)), "intern ref_b");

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

        let mut needs = guard(Vec::new(), alloc);
        with alloc = alloc {
            resolve_all_needs(&lookup, store.view(), store.view(), dual_buf, &mut needs.0);
        }
        assert_eq!(needs.0.len(), 2, "must collect ALL matching DropWith<C> impls, not stop at first");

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
        let mut scratch = guard(Vec::new(), alloc);
        with alloc = alloc {
            assert_eq!(
                select_need_for_candidates(&needs.0, &[cand_a], store.view(), store.view(), &mut scratch.0),
                MultiResolveOutcome::Resolved { need_idx: 0, local: 1 }
            );
            assert_eq!(
                select_need_for_candidates(&needs.0, &[cand_b], store.view(), store.view(), &mut scratch.0),
                MultiResolveOutcome::Resolved { need_idx: 1, local: 2 }
            );
            assert_eq!(
                select_need_for_candidates(&needs.0, &[cand_a, cand_b], store.view(), store.view(), &mut scratch.0),
                MultiResolveOutcome::Ambiguous { first: 1, second: 2 }
            );
            assert_eq!(
                select_need_for_candidates(&needs.0, &[], store.view(), store.view(), &mut scratch.0),
                MultiResolveOutcome::Missing
            );
        }
    }

    #[test]
    fn g4_extract_pattern_supports_four_delegates() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();

        let dw_tr = tc::ItemKey(0xD777);
        let mut store = tc::PortableTys::new_in(alloc);
        let p0 = crate::must_ok(store.intern(tc::PNode::Param(0)), "intern p0");
        let p1 = crate::must_ok(store.intern(tc::PNode::Param(1)), "intern p1");
        let p2 = crate::must_ok(store.intern(tc::PNode::Param(2)), "intern p2");
        let p3 = crate::must_ok(store.intern(tc::PNode::Param(3)), "intern p3");
        let pc = crate::must_ok(store.intern(tc::PNode::Param(4)), "intern pc");
        let tup_list = crate::must_ok(store.intern_list(&[p0, p1, p2, p3]), "intern tup_list");
        let self_ty = crate::must_ok(store.intern(tc::PNode::Tuple(tup_list)), "intern self_ty");
        let with_self = crate::must_ok(store.intern_list(&[self_ty, pc]), "intern with_self");
        let trait_args = crate::must_ok(tc::ArgsAfterSelf::split(store.view(), with_self, self_ty), "split Self from trait arguments");
        let clauses = [
            tc::PClause::Trait { trait_: dw_tr, args: crate::must_ok(store.intern_list(&[p0, pc]), "intern delegate arguments") },
            tc::PClause::Trait { trait_: dw_tr, args: crate::must_ok(store.intern_list(&[p1, pc]), "intern delegate arguments") },
            tc::PClause::Trait { trait_: dw_tr, args: crate::must_ok(store.intern_list(&[p2, pc]), "intern delegate arguments") },
            tc::PClause::Trait { trait_: dw_tr, args: crate::must_ok(store.intern_list(&[p3, pc]), "intern delegate arguments") },
        ];
        let pat = crate::must_some(
            extract_pattern(dw_tr, store.view(), 5, self_ty, trait_args, &clauses),
            "extract_pattern succeeds",
        );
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
        let p0 = crate::must_ok(store.intern(tc::PNode::Param(0)), "intern p0");
        let ctx_ty = crate::must_ok(store.intern(tc::PNode::Adt(ctx_k, tc::List::EMPTY)), "intern ctx_ty");
        let ref_ctx = crate::must_ok(store.intern(tc::PNode::Ref(tc::Mutbl::Not, ctx_ty)), "intern ref_ctx");
        let buf_ty = crate::must_ok(store.intern(tc::PNode::Adt(buf_k, tc::List::EMPTY)), "intern buf_ty");
        let txn_ty = crate::must_ok(store.intern(tc::PNode::Adt(txn_k, tc::List::EMPTY)), "intern txn_ty");
        let p0_list = crate::must_ok(store.intern_list(&[p0]), "intern p0_list");
        let vec_p0 = crate::must_ok(store.intern(tc::PNode::Adt(vec_k, p0_list)), "intern vec_p0");
        let buf_list = crate::must_ok(store.intern_list(&[buf_ty]), "intern buf_list");
        let vec_buf = crate::must_ok(store.intern(tc::PNode::Adt(vec_k, buf_list)), "intern vec_buf");
        let vec_buf_list = crate::must_ok(store.intern_list(&[vec_buf]), "intern vec_buf_list");
        let vec_vec_buf = crate::must_ok(store.intern(tc::PNode::Adt(vec_k, vec_buf_list)), "intern vec_vec_buf");
        let txn_list = crate::must_ok(store.intern_list(&[txn_ty]), "intern txn_list");
        let vec_txn = crate::must_ok(store.intern(tc::PNode::Adt(vec_k, txn_list)), "intern vec_txn");

        // impl<'a> DropWith<&'a Ctx> for Buf
        let buf_with_self = crate::must_ok(store.intern_list(&[buf_ty, ref_ctx]), "intern buf_with_self");
        let buf_args = crate::must_ok(tc::ArgsAfterSelf::split(store.view(), buf_with_self, buf_ty), "split Self from trait arguments");
        let buf_pat = crate::must_some(
            extract_pattern(dw_tr, store.view(), 0, buf_ty, buf_args, &[]),
            "Buf pattern",
        );

        // impl<'a, T: DropWith<&'a Ctx>> DropWith<&'a Ctx> for Vec<T>
        let vec_with_self = crate::must_ok(store.intern_list(&[vec_p0, ref_ctx]), "intern vec_with_self");
        let vec_args = crate::must_ok(tc::ArgsAfterSelf::split(store.view(), vec_with_self, vec_p0), "split Self from trait arguments");
        let vec_clause_args = crate::must_ok(store.intern_list(&[p0, ref_ctx]), "intern vec_clause_args");
        let vec_clauses = [tc::PClause::Trait { trait_: dw_tr, args: vec_clause_args }];
        let vec_pat = crate::must_some(
            extract_pattern(dw_tr, store.view(), 1, vec_p0, vec_args, &vec_clauses),
            "Vec<T> pattern",
        );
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
            resolve_all_needs(&lookup, store.view(), store.view(), vec_buf, &mut needs.0);
            assert_eq!(needs.0.len(), 1, "Vec<Buf> must resolve DropWith<&Ctx>");

            needs.0.clear();
            resolve_all_needs(&lookup, store.view(), store.view(), vec_vec_buf, &mut needs.0);
            assert_eq!(needs.0.len(), 1, "nested Vec<Vec<Buf>> must resolve DropWith<&Ctx>");

            needs.0.clear();
            resolve_all_needs(&lookup, store.view(), store.view(), vec_txn, &mut needs.0);
            assert!(needs.0.is_empty(), "Vec<Txn> (no DropWith on Txn) must NOT match");
        }
    }

}
