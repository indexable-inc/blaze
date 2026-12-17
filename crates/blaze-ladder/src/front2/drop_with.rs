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
    /// Every `Inner` in a `where Inner: DropWith<C>` clause sharing the header's context.
    /// Extraction rejects a header whose obligations do not fit.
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
) -> Result<ImplPattern, tc::CheckError> {
    let malformed = |column: &'static str, list: tc::List| tc::CheckError::Malformed(tc::Malformed::List {
        column, start: list.start, len: list.len,
    });
    let args = trait_args.list();
    let &[ctx_ty] = store_tys.list(args)? else {
        return Err(malformed("DropWith context", args));
    };
    let mut delegates = [None; MAX_DELEGATES];
    let mut slots = delegates.iter_mut();
    for clause in clauses {
        let tc::PClause::Trait { trait_, args } = *clause else { continue };
        if trait_ != drop_with_tr {
            continue;
        }
        let &[inner, context] = store_tys.list(args)? else {
            return Err(malformed("DropWith delegate arguments", args));
        };
        if context == ctx_ty || ptys_equal(store_tys, context, store_tys, ctx_ty, 0) {
            let Some(slot) = slots.next() else {
                return Err(tc::CheckError::Malformed(tc::Malformed::List {
                    column: "DropWith delegates",
                    start: u32::try_from(MAX_DELEGATES).map_err(|_| tc::CheckError::Limit(tc::Limit::Table))?,
                    len: 1,
                }));
            };
            *slot = Some(inner);
        }
    }
    Ok(ImplPattern { generics, self_ty, ctx_ty, delegates })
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

/// Compare node identity and pair children in structural order. Both unification and
/// instantiated equality use the same headers (including record schemas, fn ABI and safety).
fn compare_nodes(
    left: &tc::PTys<'_>,
    a: tc::PNode,
    right: &tc::PTys<'_>,
    b: tc::PNode,
    mut child: impl FnMut(tc::PTy, tc::PTy) -> bool,
) -> bool {
    use tc::PNode as N;
    if tc::node_shape(a) != tc::node_shape(b) {
        return false;
    }
    let (la, lb) = match (a, b) {
        (N::Ref(_, x), N::Ref(_, y)) | (N::Ptr(_, x), N::Ptr(_, y))
        | (N::OutRef(x), N::OutRef(y)) | (N::Slice(x), N::Slice(y))
        | (N::ConstValue { ty: x, .. }, N::ConstValue { ty: y, .. }) => return child(x, y),
        (N::Array(x, n), N::Array(y, m)) => return child(x, y) && child(n, m),
        (N::Tuple(x), N::Tuple(y)) | (N::Adt(_, x), N::Adt(_, y))
        | (N::Record(_, x), N::Record(_, y)) | (N::Union(x), N::Union(y))
        | (N::FnPtr(x, _), N::FnPtr(y, _)) | (N::Opaque(_, x), N::Opaque(_, y)) => (x, y),
        (N::Bool | N::Char | N::Str | N::Never | N::Int(_) | N::Uint(_)
        | N::Float(_) | N::Param(_) | N::ConstParam(_), _) => return true,
        (N::Tuple(..) | N::Record(..) | N::Union(..) | N::Ref(..) | N::OutRef(..)
        | N::Ptr(..) | N::Array(..) | N::Slice(..) | N::Pat(..) | N::Adt(..)
        | N::FnDef(..) | N::FnPtr(..) | N::Closure { .. } | N::Future(..)
        | N::Coroutine { .. } | N::Alias { .. } | N::Opaque(..) | N::Infer | N::Error
        | N::ConstValue { .. } | N::Dynamic(..) | N::ExTrait(..) | N::ExProj { .. }
        | N::ExAuto(..) | N::Foreign(..), _) => return false,
    };
    let (Ok(xs), Ok(ys)) = (left.list(la), right.list(lb)) else { return false };
    xs.iter().zip(ys).all(|(&x, &y)| child(x, y))
}

/// A parameter of an impl belongs to that impl's own environment. After substitution
/// a parameter in the replacement belongs to the body and must never be substituted again.
#[derive(Clone, Copy)]
struct Env<'a> {
    tys: &'a tc::PTys<'a>,
    subst: Option<(&'a tc::PTys<'a>, &'a [Option<tc::PTy>; MAX_IMPL_PARAMS])>,
}

impl<'a> Env<'a> {
    fn read(self, ty: tc::PTy) -> Option<(Self, tc::PNode)> {
        let node = *self.tys.get(ty)?;
        if let Some((body, subst)) = self.subst {
            if let tc::PNode::Param(i) | tc::PNode::ConstParam(i) = node {
                if let Some(bound) = *subst.get(blaze_own::blaze_int::idx(i))? {
                    return Some((Self { tys: body, subst: None }, *body.get(bound)?));
                }
            }
        }
        Some((self, node))
    }

    fn equal(
        self, a: tc::PTy, other: Self, b: tc::PTy, depth: u32,
        renaming: &mut [Option<u32>; MAX_IMPL_PARAMS],
    ) -> bool {
        use tc::PNode::{ConstParam, Param};
        if depth > MAX_TY_DEPTH {
            return false;
        }
        let (Some((left, x)), Some((right, y))) = (self.read(a), other.read(b)) else {
            return false;
        };
        // Free impl parameters can have different ordinals. Keep their correspondence
        // one-to-one so Ctx<A, A> never compares equal to Ctx<B, C> or a body parameter.
        if left.subst.is_some() && matches!(x, Param(_) | ConstParam(_))
            || right.subst.is_some() && matches!(y, Param(_) | ConstParam(_))
        {
            if left.subst.is_none() || right.subst.is_none() {
                return false;
            }
            let ((Param(i), Param(j)) | (ConstParam(i), ConstParam(j))) = (x, y) else {
                return false;
            };
            let index = blaze_own::blaze_int::idx(i);
            let already_used = renaming.contains(&Some(j));
            let Some(slot) = renaming.get_mut(index) else { return false };
            if already_used || slot.is_some() {
                return *slot == Some(j);
            }
            *slot = Some(j);
            return true;
        }
        compare_nodes(left.tys, x, right.tys, y, |p, q| left.equal(p, right, q, depth + 1, renaming))
    }
}

impl MatchedNeed {
    // Keep this need if it is an instance of the other pattern. Captures are
    // store handles in this need's environment, never body substitutions.
    fn refine(
        &mut self, a: tc::PTy, other: &Self, b: tc::PTy,
        store: tc::PTys<'_>, body: tc::PTys<'_>,
        captures: &mut [Option<tc::PTy>; MAX_IMPL_PARAMS], depth: u32,
    ) -> bool {
        use tc::PNode::{ConstParam, Param};
        if depth > MAX_TY_DEPTH {
            return false;
        }
        let (Some(&x), Some(&y)) = (store.get(a), store.get(b)) else { return false };
        if let Param(i) | ConstParam(i) = y {
            let index = blaze_own::blaze_int::idx(i);
            let Some(bound) = other.subst.get(index) else { return false };
            if let Some(value) = *bound {
                return unify_pattern(store, a, body, value, &mut self.subst, depth);
            }
            let Some(slot) = captures.get_mut(index) else { return false };
            if let Some(prev) = *slot {
                // Repeated captures refer to the same impl, so renaming must be identity.
                let env = Env { tys: &store, subst: Some((&body, &self.subst)) };
                let mut ordinals = 0u32..;
                let mut identity = core::array::from_fn(|_| ordinals.next());
                return env.equal(prev, env, a, depth, &mut identity);
            }
            *slot = Some(a);
            return true;
        }
        if matches!(x, Param(_) | ConstParam(_)) {
            let left = Env { tys: &store, subst: Some((&body, &self.subst)) };
            let right = Env { tys: &store, subst: Some((&body, &other.subst)) };
            return left.equal(a, right, b, depth, &mut [None; MAX_IMPL_PARAMS]);
        }
        compare_nodes(&store, x, &store, y, |p, q| {
            self.refine(p, other, q, store, body, captures, depth + 1)
        })
    }

    pub(super) fn same_context(&self, other: &Self, store: tc::PTys<'_>, body: tc::PTys<'_>) -> bool {
        if self.kind != other.kind {
            return false;
        }
        let left = Env { tys: &store, subst: Some((&body, &self.subst)) };
        let right = Env { tys: &store, subst: Some((&body, &other.subst)) };
        left.equal(self.base_pat, right, other.base_pat, 0, &mut [None; MAX_IMPL_PARAMS])
    }

    // Intersection is stricter than choosing a compatible pair. Keep the more
    // specific bound so a later delegate or lexical binding must still satisfy it.
    fn intersect(self, other: Self, store: tc::PTys<'_>, body: tc::PTys<'_>) -> Option<Self> {
        if self.kind != other.kind {
            return None;
        }
        for (mut need, pattern) in [(self, other), (other, self)] {
            let mut captures = [None; MAX_IMPL_PARAMS];
            if need.refine(need.base_pat, &pattern, pattern.base_pat, store, body, &mut captures, 0) {
                return Some(need);
            }
        }
        None
    }
}

/// Structural equality between two portable type tables.
pub fn ptys_equal(
    tys_a: tc::PTys<'_>,
    a: tc::PTy,
    tys_b: tc::PTys<'_>,
    b: tc::PTy,
    depth: u32,
) -> bool {
    let left = Env { tys: &tys_a, subst: None };
    let right = Env { tys: &tys_b, subst: None };
    left.equal(a, right, b, depth, &mut [None; MAX_IMPL_PARAMS])
}

/// Bind impl parameters to body types, requiring each repeated occurrence to agree.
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
    let (Some(&pn), Some(&vn)) = (pat_tys.get(pat), val_tys.get(val)) else { return false };
    if let tc::PNode::Param(i) | tc::PNode::ConstParam(i) = pn {
        let Some(slot) = subst.get_mut(blaze_own::blaze_int::idx(i)) else { return false };
        if let Some(prev) = *slot {
            return ptys_equal(val_tys, prev, val_tys, val, depth + 1);
        }
        *slot = Some(val);
        return true;
    }
    compare_nodes(&pat_tys, pn, &val_tys, vn, |x, y| {
        unify_pattern(pat_tys, x, val_tys, y, subst, depth + 1)
    })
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
    body_tys: &mut tc::PortableTys<'_>,
    self_ty: tc::PTy,
    out: &mut Vec<MatchedNeed>,
) -> Result<(), tc::CheckError> using alloc: Alloc<'_>
where
    F: Fn(tc::Shape) -> &'p [ImplPattern],
{
    resolve_all_needs_depth(lookup_impls, store_tys, body_tys, self_ty, out, 0)
}

fn push_unique(
    out: &mut Vec<MatchedNeed>,
    store_tys: tc::PTys<'_>,
    body_tys: tc::PTys<'_>,
    need: MatchedNeed,
) using alloc: Alloc<'_> {
    if !out.iter().any(|prev| prev.same_context(&need, store_tys, body_tys)) {
        out.push(need);
    }
}

fn resolve_all_needs_depth<'p, F>(
    lookup_impls: &F,
    store_tys: tc::PTys<'_>,
    body_tys: &mut tc::PortableTys<'_>,
    self_ty: tc::PTy,
    out: &mut Vec<MatchedNeed>,
    depth: u32,
) -> Result<(), tc::CheckError> using alloc: Alloc<'_>
where
    F: Fn(tc::Shape) -> &'p [ImplPattern],
{
    if depth > MAX_DELEGATE_DEPTH {
        return Err(tc::CheckError::Limit(tc::Limit::Solver));
    }
    let Some(shape) = shape_of(body_tys.view(), self_ty) else {
        return Ok(());
    };
    'patterns: for pat in lookup_impls(shape) {
        let mut subst = [None; MAX_IMPL_PARAMS];
        if !unify_pattern(store_tys, pat.self_ty, body_tys.view(), self_ty, &mut subst, 0) {
            continue;
        }
        // A concrete header seeds the intersection. For an abstract C the first
        // delegate supplies the candidates, and every subsequent bound narrows them.
        let ctx_node = store_tys.node(pat.ctx_ty)?;
        let mut common = guard(Vec::<MatchedNeed>::new(), alloc);
        let mut base_subst = subst;
        let context = if let tc::PNode::Param(i) = ctx_node {
            let Some(slot) = base_subst.get_mut(blaze_own::blaze_int::idx(i)) else {
                continue;
            };
            // Self may already fix C to a reference. Peel only the binding
            // pattern, leaving the original C intact for compound delegates.
            (*slot).map(|bound| {
                let (base, form) = peel_binding_ty(body_tys.view(), bound);
                *slot = Some(base);
                (pat.ctx_ty, form)
            })
        } else {
            Some(peel_binding_ty(store_tys, pat.ctx_ty))
        };
        if let Some((base_pat, form)) = context {
            let kind = match form {
                BindingForm::SharedRef => NeedKind::Shared,
                BindingForm::MutRef => NeedKind::Exclusive,
                BindingForm::Owned => NeedKind::ByValue,
            };
            let need = MatchedNeed { kind, base_pat, subst: base_subst };
            if pat.delegates.iter().all(Option::is_none) {
                push_unique(out, store_tys, body_tys.view(), need);
                continue;
            }
            common.0.push(need);
        }
        for del_pat in pat.delegates.into_iter().flatten() {
            let inner_ty = if let tc::PNode::Param(i) = store_tys.node(del_pat)? {
                let Some(bound) = subst.get(blaze_own::blaze_int::idx(i)).copied().flatten() else {
                    continue 'patterns;
                };
                bound
            } else {
                // copy_from checks every referenced replacement against the body
                // table. A sparse substitution's vacant ordinal can never be a PTy.
                let args = subst.map(|arg| arg.unwrap_or(tc::PTy(u32::MAX)));
                body_tys.copy_from(store_tys, del_pat, Some(&args))?
            };
            let mut inner = guard(Vec::new(), alloc);
            resolve_all_needs_depth(lookup_impls, store_tys, body_tys, inner_ty, &mut inner.0, depth + 1)?;
            if common.0.is_empty() {
                common = inner;
            } else {
                let mut narrowed = guard(Vec::new(), alloc);
                for &a in common.0.iter() {
                    for &b in inner.0.iter() {
                        if let Some(need) = a.intersect(b, store_tys, body_tys.view()) {
                            push_unique(&mut narrowed.0, store_tys, body_tys.view(), need);
                        }
                    }
                }
                common = narrowed;
            }
            if common.0.is_empty() {
                continue 'patterns;
            }
        }
        for need in common.0.iter().copied() {
            push_unique(out, store_tys, body_tys.view(), need);
        }
    }
    Ok(())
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
            let mut body = crate::must_ok(tc::PortableTys::over(&store, alloc), "body types");
            crate::must_ok(resolve_all_needs(&lookup, store.view(), &mut body, dual_buf, &mut needs.0), "dual buffer");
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
        let pat = crate::must_ok(
            extract_pattern(dw_tr, store.view(), 5, self_ty, trait_args, &clauses),
            "extract_pattern succeeds",
        );
        let extracted: usize = pat.delegates.iter().flatten().count();
        assert_eq!(extracted, 4, "must extract all 4 delegate clauses");
        assert!(pat.delegates.starts_with(&[Some(p0), Some(p1), Some(p2), Some(p3)]));

        let [first, ..] = clauses;
        assert!(extract_pattern(dw_tr, store.view(), 5, self_ty, trait_args, &[first; MAX_DELEGATES]).is_ok());
        assert!(matches!(
            extract_pattern(dw_tr, store.view(), 5, self_ty, trait_args, &[first; MAX_DELEGATES + 1]),
            Err(tc::CheckError::Malformed(tc::Malformed::List { column: "DropWith delegates", .. }))
        ));
    }

    #[test]
    fn context_equality_substitutes_each_side_once_and_checks_structural_headers() {
        use tc::{FnPtrHeader, List, PNode, PTy, PTys, RecordSchema, Safety};
        let field = List { start: 0, len: 1 };
        let io = List { start: 1, len: 1 };
        let members = List { start: 2, len: 2 };
        let nodes = [
            PNode::Param(0),
            PNode::Record(RecordSchema(1), field),
            PNode::FnPtr(io, FnPtrHeader::RUST),
            PNode::Union(members),
            PNode::Record(RecordSchema(2), field),
            PNode::FnPtr(io, FnPtrHeader { safety: Safety::Unsafe, ..FnPtrHeader::RUST }),
            PNode::Param(1),
            PNode::Record(RecordSchema(1), List { start: 4, len: 1 }),
        ];
        let lists = [PTy(0), PTy(1), PTy(1), PTy(2), PTy(6)];
        let store = PTys::flat(&nodes, &lists);
        let body = PTys::flat(&[PNode::Bool, PNode::Char, PNode::Param(0)], &[]);
        let need = |base_pat, first, second| {
            let mut subst = [None; super::MAX_IMPL_PARAMS];
            let [a, b, ..] = &mut subst;
            *a = Some(first);
            *b = Some(second);
            super::MatchedNeed { kind: super::NeedKind::Shared, base_pat, subst }
        };
        let union = need(PTy(3), PTy(0), PTy(1));
        assert!(union.same_context(&need(PTy(3), PTy(0), PTy(0)), store, body));
        assert!(!union.same_context(&need(PTy(3), PTy(1), PTy(0)), store, body));
        let record = need(PTy(1), PTy(2), PTy(0));
        assert!(record.same_context(&need(PTy(7), PTy(1), PTy(2)), store, body));
        assert!(!record.same_context(&need(PTy(4), PTy(2), PTy(0)), store, body));
        assert!(!super::ptys_equal(store, PTy(2), store, PTy(5), 0));
    }

    #[test]
    fn pair_delegates_must_agree_on_the_instantiated_context() {
        use tc::{ItemKey, List, PNode, PTy, PTys, Shape};
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let leaf = ItemKey(17);
        let one = List { start: 0, len: 1 };
        let store_nodes = [
            PNode::Param(0), PNode::Param(1), PNode::Param(2),
            PNode::Adt(leaf, one), PNode::Adt(ItemKey(18), one),
            PNode::Tuple(List { start: 0, len: 2 }),
            PNode::Ref(tc::Mutbl::Not, PTy(1)),
        ];
        let store = PTys::flat(&store_nodes, &[PTy(0), PTy(1)]);
        let body_nodes = [
            PNode::Bool, PNode::Char,
            PNode::Adt(leaf, one), PNode::Adt(leaf, List { start: 1, len: 1 }),
            PNode::Tuple(List { start: 2, len: 2 }), PNode::Tuple(List { start: 3, len: 2 }),
        ];
        let body = PTys::flat(&body_nodes, &[PTy(0), PTy(1), PTy(2), PTy(2), PTy(3)]);
        let leaves = [ImplPattern {
            generics: 1, self_ty: PTy(3), ctx_ty: PTy(4), delegates: [None; MAX_DELEGATES],
        }];
        let mut delegates = [None; MAX_DELEGATES];
        let [a, b, ..] = &mut delegates;
        *a = Some(PTy(0));
        *b = Some(PTy(1));
        let pairs = [ImplPattern { generics: 3, self_ty: PTy(5), ctx_ty: PTy(2), delegates }];
        let lookup = |shape| -> &[ImplPattern] {
            if shape == Shape::Adt(leaf) { &leaves } else if shape == Shape::Tuple(2) { &pairs } else { &[] }
        };
        let mut needs = guard(Vec::new(), alloc);
        with alloc = alloc {
            let mut work = tc::PortableTys::new_in(alloc);
            let mixed = crate::must_ok(work.copy_from(body, PTy(5), None), "mixed pair");
            let same = crate::must_ok(work.copy_from(body, PTy(4), None), "same pair");
            crate::must_ok(resolve_all_needs(&lookup, store, &mut work, mixed, &mut needs.0), "mixed pair");
            assert!(needs.0.is_empty());
            crate::must_ok(resolve_all_needs(&lookup, store, &mut work, same, &mut needs.0), "same pair");
            assert_eq!(needs.0.len(), 1);

            // impl<T, C> DropWith<&C> for Leaf<T>. Each leaf has its own C.
            let generic = [ImplPattern {
                generics: 2, self_ty: PTy(3), ctx_ty: PTy(6), delegates: [None; MAX_DELEGATES],
            }];
            let generic_lookup = |shape| -> &[ImplPattern] {
                if shape == Shape::Adt(leaf) { &generic } else { lookup(shape) }
            };
            needs.0.clear();
            crate::must_ok(resolve_all_needs(&generic_lookup, store, &mut work, mixed, &mut needs.0), "generic pair");
            assert_eq!(needs.0.len(), 1);
            for need in needs.0.iter() {
                assert_eq!(need.kind, super::NeedKind::Shared);
                assert!(super::binding_matches(need, store, work.view(), same));
            }
        }
    }

    #[test]
    fn nested_free_context_survives_delegation_until_binding() -> Result<(), tc::CheckError> {
        use tc::{ItemKey, List, Mutbl, PNode, PTy, PTys, Shape};
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let (leaf, wrap, ctx) = (ItemKey(20), ItemKey(21), ItemKey(22));
        // impl<A> DropWith<&Ctx<A>> for Leaf
        // impl<T: DropWith<&Ctx<A>>, A> DropWith<&Ctx<A>> for Wrap<T>
        let first = List { start: 0, len: 1 };
        let nodes = [
            PNode::Param(0), PNode::Param(1),
            PNode::Adt(leaf, List::EMPTY), PNode::Adt(wrap, first),
            PNode::Adt(ctx, first), PNode::Adt(ctx, List { start: 1, len: 1 }),
            PNode::Ref(Mutbl::Not, PTy(4)), PNode::Ref(Mutbl::Not, PTy(5)),
        ];
        let store = PTys::flat(&nodes, &[PTy(0), PTy(1)]);
        let leaves = [ImplPattern {
            generics: 1, self_ty: PTy(2), ctx_ty: PTy(6), delegates: [None; MAX_DELEGATES],
        }];
        let mut delegates = [None; MAX_DELEGATES];
        let [inner, ..] = &mut delegates;
        *inner = Some(PTy(0));
        let wrappers = [ImplPattern { generics: 2, self_ty: PTy(3), ctx_ty: PTy(7), delegates }];
        let lookup = |shape| -> &[ImplPattern] {
            if shape == Shape::Adt(leaf) { &leaves } else if shape == Shape::Adt(wrap) { &wrappers } else { &[] }
        };
        let mut body = tc::PortableTys::new_in(alloc);
        let value = body.intern(PNode::Adt(leaf, List::EMPTY))?;
        let args = body.intern_list(&[value])?;
        let root = body.intern(PNode::Adt(wrap, args))?;
        let byte = body.intern(PNode::Uint(tc::UintTy::U8))?;
        let args = body.intern_list(&[byte])?;
        let base_ty = body.intern(PNode::Adt(ctx, args))?;
        let candidate = CandidateBinding {
            local: 1, base_ty, form: BindingForm::SharedRef,
            initialized: true, borrow: BorrowState::Unborrowed,
        };
        let mut needs = guard(Vec::new(), alloc);
        let mut scratch = guard(Vec::new(), alloc);
        with alloc = alloc {
            resolve_all_needs(&lookup, store, &mut body, root, &mut needs.0)?;
            assert_eq!(needs.0.len(), 1);
            assert_eq!(
                select_need_for_candidates(&needs.0, &[candidate], store, body.view(), &mut scratch.0),
                MultiResolveOutcome::Resolved { need_idx: 0, local: 1 }
            );
        }
        Ok(())
    }

    #[test]
    fn self_bound_context_intersects_compound_delegate() -> Result<(), tc::CheckError> {
        use tc::{ItemKey, List, Mutbl, PNode, PTy, PTys, Shape};
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let option = ItemKey(19);
        // impl<T, C> DropWith<C> for (T, C) where Option<T>: DropWith<C>
        // impl<T> DropWith<&T> for Option<T>
        let nodes = [
            PNode::Param(0), PNode::Param(1),
            PNode::Tuple(List { start: 0, len: 2 }),
            PNode::Adt(option, List { start: 0, len: 1 }),
            PNode::Ref(Mutbl::Not, PTy(0)),
        ];
        let store = PTys::flat(&nodes, &[PTy(0), PTy(1)]);
        let mut delegates = [None; MAX_DELEGATES];
        let [first, ..] = &mut delegates;
        *first = Some(PTy(3));
        let pair = [ImplPattern { generics: 2, self_ty: PTy(2), ctx_ty: PTy(1), delegates }];
        let inner = [ImplPattern {
            generics: 1, self_ty: PTy(3), ctx_ty: PTy(4), delegates: [None; MAX_DELEGATES],
        }];
        let lookup = |shape| -> &[ImplPattern] {
            if shape == Shape::Tuple(2) { &pair } else if shape == Shape::Adt(option) { &inner } else { &[] }
        };
        let mut work = tc::PortableTys::new_in(alloc);
        let t = work.intern(PNode::Bool)?;
        let other = work.intern(PNode::Char)?;
        let mut needs = guard(Vec::new(), alloc);
        for base in [other, t] {
            let ctx = work.intern(PNode::Ref(Mutbl::Not, base))?;
            let args = work.intern_list(&[t, ctx])?;
            let root = work.intern(PNode::Tuple(args))?;
            with alloc = alloc { resolve_all_needs(&lookup, store, &mut work, root, &mut needs.0) }?;
            assert_eq!(needs.0.len(), usize::from(base == t));
        }
        for need in needs.0.iter() {
            assert_eq!(need.kind, super::NeedKind::Shared);
            assert!(super::binding_matches(need, store, work.view(), t));
            assert!(!super::binding_matches(need, store, work.view(), other));
        }
        Ok(())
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
        let buf_pat = crate::must_ok(
            extract_pattern(dw_tr, store.view(), 0, buf_ty, buf_args, &[]),
            "Buf pattern",
        );

        // impl<'a, T: DropWith<&'a Ctx>> DropWith<&'a Ctx> for Vec<T>
        let vec_with_self = crate::must_ok(store.intern_list(&[vec_p0, ref_ctx]), "intern vec_with_self");
        let vec_args = crate::must_ok(tc::ArgsAfterSelf::split(store.view(), vec_with_self, vec_p0), "split Self from trait arguments");
        let vec_clause_args = crate::must_ok(store.intern_list(&[p0, ref_ctx]), "intern vec_clause_args");
        let vec_clauses = [tc::PClause::Trait { trait_: dw_tr, args: vec_clause_args }];
        let vec_pat = crate::must_ok(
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
            let mut body = crate::must_ok(tc::PortableTys::over(&store, alloc), "body types");
            crate::must_ok(resolve_all_needs(&lookup, store.view(), &mut body, vec_buf, &mut needs.0), "Vec<Buf>");
            assert_eq!(needs.0.len(), 1, "Vec<Buf> must resolve DropWith<&Ctx>");

            needs.0.clear();
            crate::must_ok(resolve_all_needs(&lookup, store.view(), &mut body, vec_vec_buf, &mut needs.0), "Vec<Vec<Buf>>");
            assert_eq!(needs.0.len(), 1, "nested Vec<Vec<Buf>> must resolve DropWith<&Ctx>");

            needs.0.clear();
            crate::must_ok(resolve_all_needs(&lookup, store.view(), &mut body, vec_txn, &mut needs.0), "Vec<Txn>");
            assert!(needs.0.is_empty(), "Vec<Txn> (no DropWith on Txn) must NOT match");
        }
    }

}
