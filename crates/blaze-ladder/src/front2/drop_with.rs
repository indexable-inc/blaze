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
use blaze_body_drops::{DropWithCallee, DropWithCtxTy, DropWithPlan};
use blaze_flow as fl;
use blaze_own::{AVec, Alloc};
use blaze_typeck as tc;
use blaze_typeck::drop_with::{
    BindingForm, BorrowState, ContextNeed, DropWithResolveError, ScopeBinding, TyId,
    resolve_drop_with_context,
};

/// Maximum number of generic parameters supported on a `DropWith` impl header.
pub const MAX_IMPL_PARAMS: usize = 16;

/// Maximum recursion depth for composite `DropWith` wrappers (`Option<T>`, `Result<T, E>`, `(T, U)`).
const MAX_DELEGATE_DEPTH: u32 = 8;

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

    /// Converts to `blaze_flow_lower::linear::DropWithNeedKind`.
    #[inline]
    pub const fn to_linear_kind(self) -> blaze_flow_lower::linear::DropWithNeedKind {
        match self {
            NeedKind::Shared => blaze_flow_lower::linear::DropWithNeedKind::Shared,
            NeedKind::Exclusive => blaze_flow_lower::linear::DropWithNeedKind::Exclusive,
            NeedKind::ByValue => blaze_flow_lower::linear::DropWithNeedKind::ByValue,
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
    /// Option<T>`), up to two inner delegated types (`T`, `U`) from `where Inner: DropWith<C>`
    /// clauses, in `store_tys`.
    pub delegates: [Option<tc::PTy>; 2],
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
    let mut delegates = [None; 2];
    if let Ok(tc::PNode::Param(c_idx)) = store_tys.node(ctx_ty) {
        let mut count = 0usize;
        for clause in clauses {
            if let tc::PClause::Trait { trait_, args: cargs } = *clause
                && trait_ == drop_with_tr
                && let Ok(list) = store_tys.list(cargs)
                && list.len() >= 2
                && matches!(store_tys.node(list[1]), Ok(tc::PNode::Param(p)) if p == c_idx)
            {
                if count < delegates.len() {
                    delegates[count] = Some(list[0]);
                    count += 1;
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

/// Resolves the [`MatchedNeed`] for `self_ty` (in `body_tys`) using `lookup_impls(shape)` which
/// yields all `DropWith` [`ImplPattern`]s for `shape` (all pattern `PTy` handles in `store_tys`).
pub fn resolve_need<'p, F>(
    lookup_impls: &F,
    store_tys: tc::PTys<'_>,
    body_tys: tc::PTys<'_>,
    self_ty: tc::PTy,
) -> Option<MatchedNeed>
where
    F: Fn(tc::Shape) -> &'p [ImplPattern],
{
    resolve_need_depth(lookup_impls, store_tys, body_tys, self_ty, 0)
}

fn resolve_need_depth<'p, F>(
    lookup_impls: &F,
    store_tys: tc::PTys<'_>,
    body_tys: tc::PTys<'_>,
    self_ty: tc::PTy,
    depth: u32,
) -> Option<MatchedNeed>
where
    F: Fn(tc::Shape) -> &'p [ImplPattern],
{
    if depth > MAX_DELEGATE_DEPTH {
        return None;
    }
    let shape = shape_of(body_tys, self_ty)?;
    for pat in lookup_impls(shape) {
        let mut subst = [None; MAX_IMPL_PARAMS];
        if !unify_pattern(store_tys, pat.self_ty, body_tys, self_ty, &mut subst, 0) {
            continue;
        }
        // If `ctx_ty` is a bare `Param(c)` delegated via `where Inner: DropWith<C>` (e.g.
        // `Option<T>`, `Result<T, E>`, `(T, U)`), resolve through the delegated inner type(s).
        if matches!(store_tys.node(pat.ctx_ty), Ok(tc::PNode::Param(_))) {
            let mut delegated: Option<MatchedNeed> = None;
            let mut ok = false;
            for del_pat in pat.delegates.into_iter().flatten() {
                let tc::PNode::Param(p_idx) = store_tys.node(del_pat).ok()? else {
                    ok = false;
                    break;
                };
                let Some(inner_ty) = subst.get(p_idx as usize).copied().flatten() else {
                    ok = false;
                    break;
                };
                let Some(inner_need) =
                    resolve_need_depth(lookup_impls, store_tys, body_tys, inner_ty, depth + 1)
                else {
                    ok = false;
                    break;
                };
                if let Some(prev) = delegated {
                    if prev.kind != inner_need.kind {
                        ok = false;
                        break;
                    }
                } else {
                    delegated = Some(inner_need);
                    ok = true;
                }
            }
            if ok {
                return delegated;
            }
            continue;
        }
        let (kind, base_pat) = match store_tys.node(pat.ctx_ty).ok()? {
            tc::PNode::Ref(tc::Mutbl::Not, inner) => (NeedKind::Shared, inner),
            tc::PNode::Ref(tc::Mutbl::Mut, inner) => (NeedKind::Exclusive, inner),
            _ => (NeedKind::ByValue, pat.ctx_ty),
        };
        return Some(MatchedNeed { kind, base_pat, subst });
    }
    None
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

/// O(N_types) fast check: `true` iff `program` declares `#[blaze::drop_with]` and `done.types`
/// mentions at least one `#[blaze::linear]` ADT.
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
            && program.adt_is_linear(k)
        {
            return true;
        }
    }
    false
}

/// Whether `ty` (in `body` / `tys`) is or contains a `#[blaze::linear]` ADT.
fn ty_mentions_linear<P: crate::seam::FrontEnd>(
    program: &P,
    body: bd::Verified<'_>,
    tys: tc::PTys<'_>,
    ty: tc::PTy,
    depth: u32,
) -> bool {
    if depth > 16 {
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
            if let Ok(list) = body.body().ty_list(&tys, args) {
                for a in list.iter() {
                    if ty_mentions_linear(program, body, tys, a, depth + 1) {
                        return true;
                    }
                }
            }
            false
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
    alloc: Alloc<'a>,
) -> AVec<'a, fl::Origin> {
    let mut out = AVec::new_in(alloc);
    let o_count = flow.origins as usize;
    if o_count == 0 {
        return out;
    }
    let mut seen = AVec::with_capacity_in(o_count, alloc);
    seen.resize(o_count, false);
    let mut stack = AVec::new_in(alloc);
    for &(l, o) in flow.local_origins.iter() {
        if l == local && o.index() < o_count && !seen[o.index()] {
            seen[o.index()] = true;
            stack.push(o);
        }
    }
    while let Some(cur) = stack.pop() {
        if flow.placeholder.get(cur.index()).copied().unwrap_or(false) {
            out.push(cur);
        }
        for &(_, a, b) in flow.subsets.iter() {
            if a == cur && b.index() < o_count && !seen[b.index()] {
                seen[b.index()] = true;
                stack.push(b);
            } else if b == cur && a.index() < o_count && !seen[a.index()] {
                seen[a.index()] = true;
                stack.push(a);
            }
        }
    }
    out
}

fn brand_compatible_in_flow<A: core::alloc::Allocator + Copy>(
    flow: &fl::Flow<A>,
    dropped: fl::Local,
    cand: fl::Local,
    alloc: Alloc<'_>,
) -> bool {
    let dp = local_placeholders_in_flow(flow, dropped, alloc);
    if dp.is_empty() {
        return true;
    }
    let cp = local_placeholders_in_flow(flow, cand, alloc);
    if cp.is_empty() {
        return true;
    }
    dp.iter().any(|o| cp.contains(o))
}

/// Computes per-`StmtKind::Drop` [`DropWithPlan`]s for a verified `blaze-body` body (including
/// normal exits, `?`, early returns, overwrites, and panic `BlockKind::Cleanup` blocks) using
/// [`resolve_drop_with_context`].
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
) -> Result<AVec<'a, (bd::Stmt, DropWithPlan)>, tc::ResolveError> {
    let mut out: AVec<'a, (bd::Stmt, DropWithPlan)> = AVec::new_in(alloc);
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
    let mut live_in: AVec<'a, AVec<'a, u64>> = AVec::with_capacity_in(nb, alloc);
    let mut cleanup_init_in: AVec<'a, AVec<'a, u64>> = AVec::with_capacity_in(nb, alloc);
    let mut cleanup_maybe_init_in: AVec<'a, AVec<'a, u64>> = AVec::with_capacity_in(nb, alloc);
    for _ in 0..nb {
        let mut r1 = AVec::with_capacity_in(words, alloc);
        r1.resize(words, 0u64);
        live_in.push(r1);
        let mut r2 = AVec::with_capacity_in(words, alloc);
        r2.resize(words, 0u64);
        cleanup_init_in.push(r2);
        let mut r3 = AVec::with_capacity_in(words, alloc);
        r3.resize(words, 0u64);
        cleanup_maybe_init_in.push(r3);
    }
    let mut reached = AVec::with_capacity_in(nb, alloc);
    reached.resize(nb, false);
    let mut cleanup_init_reached = AVec::with_capacity_in(nb, alloc);
    cleanup_init_reached.resize(nb, false);

    if nb > 0 {
        let arg_end = (body.args() as usize).min(n_locals.saturating_sub(1));
        for l_idx in 1..=arg_end {
            live_in[0][l_idx / 64] |= 1u64 << (l_idx % 64);
        }
        for l_idx in 0..n_locals {
            if matches!(body.local(bd::Local(l_idx as u32)).kind, bd::LocalKind::Arg(_)) {
                live_in[0][l_idx / 64] |= 1u64 << (l_idx % 64);
            }
        }
        reached[0] = true;
    }

    // Forward dataflow for `live_in` (all blocks including `Cleanup`) and `cleanup_init_in`
    // (definitely-initialized locals on entry to each `Cleanup` block).
    let mut work: AVec<'a, usize> = AVec::with_capacity_in(nb, alloc);
    if nb > 0 {
        work.push(0);
    }
    let mut cur_live = AVec::with_capacity_in(words, alloc);
    cur_live.resize(words, 0u64);
    let mut cur_init = AVec::with_capacity_in(words, alloc);
    cur_init.resize(words, 0u64);
    let mut cur_maybe_init = AVec::with_capacity_in(words, alloc);
    cur_maybe_init.resize(words, 0u64);

    let max_steps = nb.saturating_mul(n_locals.saturating_add(4)).saturating_add(32);
    let mut steps = 0usize;
    let propagate_live = |sb: usize,
                          src: &[u64],
                          reached: &mut [bool],
                          live_in: &mut [AVec<'a, u64>],
                          work: &mut AVec<'a, usize>| {
        if sb >= reached.len() {
            return;
        }
        if !reached[sb] {
            reached[sb] = true;
            live_in[sb].copy_from_slice(src);
            work.push(sb);
        } else {
            let mut changed = false;
            for w in 0..src.len() {
                let next = live_in[sb][w] & src[w];
                if next != live_in[sb][w] {
                    live_in[sb][w] = next;
                    changed = true;
                }
            }
            if changed {
                work.push(sb);
            }
        }
    };
    let propagate_cleanup_init = |sb: usize,
                                  src_def: &[u64],
                                  src_maybe: &[u64],
                                  init_reached: &mut [bool],
                                  init_in: &mut [AVec<'a, u64>],
                                  maybe_in: &mut [AVec<'a, u64>],
                                  work: &mut AVec<'a, usize>| {
        if sb >= init_reached.len() {
            return;
        }
        if !init_reached[sb] {
            init_reached[sb] = true;
            init_in[sb].copy_from_slice(src_def);
            maybe_in[sb].copy_from_slice(src_maybe);
            work.push(sb);
        } else {
            let mut changed = false;
            for w in 0..src_def.len() {
                let next_def = init_in[sb][w] & src_def[w];
                if next_def != init_in[sb][w] {
                    init_in[sb][w] = next_def;
                    changed = true;
                }
                let next_maybe = maybe_in[sb][w] | src_maybe[w];
                if next_maybe != maybe_in[sb][w] {
                    maybe_in[sb][w] = next_maybe;
                    changed = true;
                }
            }
            if changed {
                work.push(sb);
            }
        }
    };

    while let Some(b) = work.pop() {
        steps += 1;
        if steps > max_steps {
            break;
        }
        let blk_row = body.block(bd::Block(b as u32));
        cur_live.copy_from_slice(live_in[b].as_slice());
        let is_cleanup = blk_row.kind == bd::BlockKind::Cleanup;
        if is_cleanup && cleanup_init_reached[b] {
            cur_init.copy_from_slice(cleanup_init_in[b].as_slice());
            cur_maybe_init.copy_from_slice(cleanup_maybe_init_in[b].as_slice());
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
                                        cur_maybe_init[l_idx / 64] |= 1u64 << (l_idx % 64);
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
                                        cur_maybe_init[l_idx / 64] |= 1u64 << (l_idx % 64);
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
                        // After `place` finishes (or unwinds), `place` itself is no longer live/init in `cb`.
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
                                        cur_maybe_init[l_idx / 64] |= 1u64 << (l_idx % 64);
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
    let mut cached_shapes: AVec<'a, (tc::Shape, u32, u32)> = AVec::new_in(alloc);
    let mut cached_pats: AVec<'a, ImplPattern> = AVec::new_in(alloc);

    // Pre-fetch shapes reachable from dropped linear places (and any delegated inner types).
    let mut shapes_to_load: AVec<'a, tc::Shape> = AVec::new_in(alloc);
    let mut ty_queue: AVec<'a, tc::PTy> = AVec::new_in(alloc);
    for s_idx in 0..body.stmts() {
        if let bd::StmtKind::Drop { place, .. } = body.stmt(bd::Stmt(s_idx)).kind
            && let Some(pty) = owned_place_ty(body, place)
            && ty_mentions_linear(program, body, tys, pty, 0)
        {
            ty_queue.push(pty);
        }
    }
    let mut qi = 0usize;
    while qi < ty_queue.len() && qi < 256 {
        let cur_ty = ty_queue[qi];
        qi += 1;
        if let Some(sh) = shape_of(tys, cur_ty)
            && !shapes_to_load.contains(&sh)
        {
            shapes_to_load.push(sh);
        }
        if let Ok(node) = body.body().ty(&tys, cur_ty) {
            match node {
                tc::PNode::Adt(_, args) | tc::PNode::Tuple(args) => {
                    if let Ok(list) = body.body().ty_list(&tys, args) {
                        for a in list.iter() {
                            if ty_mentions_linear(program, body, tys, a, 0) {
                                ty_queue.push(a);
                            }
                        }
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
                cached_pats.get(s..s + len as usize).unwrap_or(&[])
            }
            Err(_) => &[],
        }
    };

    // Map every local (bindings, params, and temporaries moved directly into them) to its
    // explicit region owner `PatId` from `Checked::local_region_owners` so `DropWith<C>`
    // disambiguates both normal drops and unwind cleanup drops of overwrite temporaries when
    // multiple regions of the same type coexist in scope.
    let mut local_owner: AVec<'a, Option<tc::PatId>> = AVec::with_capacity_in(n_locals, alloc);
    local_owner.resize(n_locals, None);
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
    let mut bindings: AVec<'a, ScopeBinding> = AVec::new_in(alloc);
    for b in 0..nb {
        if !reached[b] {
            continue;
        }
        let blk_row = body.block(bd::Block(b as u32));
        let is_cleanup = blk_row.kind == bd::BlockKind::Cleanup;
        cur_live.copy_from_slice(live_in[b].as_slice());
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
                    let Some(matched) = resolve_need(&lookup, store_tys, tys, pty) else {
                        continue;
                    };
                    let dropped_local = body.place(place).local;
                    // On a cleanup block, if `dropped_local` is definitely uninitialized across
                    // every reaching unwind edge (e.g. `self` already destructured inside
                    // `DropWith::drop_with` or a `#[blaze::consumes]` fn before a later call),
                    // skip emitting a `DropWithPlan` so the dead cleanup drop is cleanly removed.
                    if is_cleanup && cleanup_init_reached[b] {
                        let dl = dropped_local.index();
                        if dl < n_locals && (cleanup_maybe_init_in[b][dl / 64] & (1u64 << (dl % 64))) == 0 {
                            continue;
                        }
                    }
                    let fl_stmt_opt = proj.flow_stmt(stmt);
                    let fl_blk_opt = fl_stmt_opt.and_then(|fs| proj.flow.stmt_block.get(fs.index()).copied());
                    // Similarly on normal blocks: if `dropped_local` is definitely uninitialized
                    // (e.g. already moved/consumed), skip emitting a `DropWithPlan`.
                    if !is_cleanup
                        && let (Some(fl_s), Some(fl_b)) = (fl_stmt_opt, fl_blk_opt)
                    {
                        let fl_l = proj.flow_local(dropped_local);
                        if fl_l.0 < proj.flow.locals {
                            let fl_p = proj.flow.local_place(fl_l);
                            let (init, _) = loan_facts.init.place_state_at(&proj.flow, fl_b, fl_s, fl_p);
                            if !init {
                                continue;
                            }
                        }
                    }

                    const MATCH_TY: TyId = TyId(1);
                    const OTHER_TY: TyId = TyId(0);
                    let need = matched.kind.to_context_need(MATCH_TY);

                    let local_pat = |loc: bd::Local| -> Option<tc::PatId> {
                        match body.local(loc).kind {
                            bd::LocalKind::Binding(pat) => Some(pat),
                            bd::LocalKind::Arg(idx) => body_params.get(idx as usize).copied(),
                            _ => None,
                        }
                    };
                    let pinned_region_pat = local_owner.get(dropped_local.index()).copied().flatten();

                    bindings.clear();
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
                        let l_ty = body.local(l).ty;
                        let (base_ty, form) = peel_binding_ty(tys, l_ty);
                        let matches_ty = binding_matches(&matched, store_tys, tys, base_ty)
                            && brand_compatible_in_flow(
                                &proj.flow,
                                proj.flow_local(dropped_local),
                                proj.flow_local(l),
                                alloc,
                            );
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
                            cleanup_init_in[b][l_idx / 64] & (1u64 << (l_idx % 64)) != 0
                        } else {
                            // Unreached cleanup fallback: if live in scope, conservatively treat as initialized
                            // only for `Arg` locals (parameters are always initialized on entry unless moved).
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
                        bindings.push(ScopeBinding {
                            local: l.0,
                            ty: if matches_ty { MATCH_TY } else { OTHER_TY },
                            form,
                            initialized,
                            borrow,
                            depth: 0,
                        });
                    }

                    let plan = match resolve_drop_with_context(&bindings, need) {
                        Ok(resolved) => {
                            let ctx_local = bd::Local(resolved.local);
                            let ctx_l_ty = body.local(ctx_local).ty;
                            let (base_ty, form) = peel_binding_ty(tys, ctx_l_ty);
                            let ctx_ty = match (matched.kind, form) {
                                (NeedKind::Shared, BindingForm::SharedRef) => DropWithCtxTy::Direct(ctx_l_ty),
                                (NeedKind::Shared, _) => DropWithCtxTy::SharedRef(base_ty),
                                (NeedKind::Exclusive, BindingForm::MutRef) => DropWithCtxTy::Direct(ctx_l_ty),
                                (NeedKind::Exclusive, _) => DropWithCtxTy::MutRef(base_ty),
                                (NeedKind::ByValue, _) => DropWithCtxTy::Direct(base_ty),
                            };
                            let Some(pass) = context_pass_for(form, matched.kind, None) else {
                                out.push((stmt, DropWithPlan::MissingContext { required_ty: pty }));
                                continue;
                            };
                            DropWithPlan::Elaborate {
                                callee: DropWithCallee::Method { key: dw_fn, self_ty: pty, ctx_ty },
                                context_local: ctx_local,
                                pass,
                                unit_ty: None,
                            }
                        }
                        Err(DropWithResolveError::Ambiguous { first, second, .. }) => {
                            DropWithPlan::AmbiguousContext {
                                first: bd::Local(first),
                                second: bd::Local(second),
                            }
                        }
                        Err(
                            DropWithResolveError::Missing { .. }
                            | DropWithResolveError::BlockedByBorrow { .. }
                            | DropWithResolveError::Uninitialized { .. },
                        ) => DropWithPlan::MissingContext { required_ty: pty },
                    };
                    out.push((stmt, plan));
                }
                _ => {}
            }
        }
    }
    out.sort_unstable_by_key(|&(s, _)| s.0);
    Ok(out)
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

fn map_body_build_error(owner: tc::ItemKey, err: blaze_body_build::BuildError) -> blaze_build::BuildError {
    match err {
        blaze_body_build::BuildError::NoAbi { item } => blaze_build::BuildError::NoAbi { item },
        blaze_body_build::BuildError::Facts { error, .. } => error,
        blaze_body_build::BuildError::Layout { error, .. } => match error.why {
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
        },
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
    let mut drop_states: AVec<'_, (bd::Stmt, blaze_body_drops::MoveInitState)> =
        AVec::with_capacity_in(raw_drops.len(), scratch);
    for &(stmt, kind) in raw_drops.iter() {
        let st = match kind {
            fl::DropKind::Static => blaze_body_drops::MoveInitState::Init,
            fl::DropKind::Nothing => blaze_body_drops::MoveInitState::Uninit,
            fl::DropKind::Flag | fl::DropKind::Open => blaze_body_drops::MoveInitState::Maybe,
        };
        drop_states.push((stmt, st));
    }
    drop_states.sort_unstable_by_key(|&(s, _)| s.0);

    let bool_ty = find_bool_ty(verified, tys);
    let elab = blaze_body_drops::elaborate_with_inits_drop_with(
        verified,
        drop_states.as_slice(),
        bool_ty,
        tys,
        |ty| classify_needs_drop_simple(program, fn_index, verified, tys, ty, scratch, 0),
        |ty, proj_step| project_body_ty(verified, tys, ty, proj_step),
        |stmt| {
            match dw_plans.binary_search_by_key(&stmt.0, |&(s, _)| s.0) {
                Ok(idx) => dw_plans[idx].1,
                Err(_) => DropWithPlan::Normal,
            }
        },
        scratch,
    )
    .map_err(|_| blaze_build::BuildError::Malformed { what: "blaze-body-drops elaborate refused DropWith body" })?;

    let elab_verified = bd::verify(&elab)
        .map_err(|_| blaze_build::BuildError::Malformed { what: "elaborated DropWith body failed verify" })?;
    let built = match closure_ordinal {
        Some(_) => blaze_body_build::build_closure_body(elab_verified, tys, owner, subst, adts, out_alloc),
        None => blaze_body_build::build(elab_verified, tys, owner, subst, adts, out_alloc),
    }
    .map_err(|e| map_body_build_error(owner, e))?;
    Ok(Some(built))
}
