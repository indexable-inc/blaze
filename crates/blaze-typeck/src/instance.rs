//! Instances at ground arguments, for monomorphization: which impl a trait goal selects
//! ([`select_impl`]) and which body a trait method's call runs ([`resolve_instance`]).
//!
//! Both answer through the same solver the checker uses (an [`InferCtx`]), not a second
//! matcher: each impl of the trait in the self type's bucket (and the blanket bucket) is
//! instantiated with fresh variables, its trait reference related to the goal's, and its
//! where-clauses proved; of the impls that survive, the one that specializes every other is
//! the answer (specialize.rs: the pinned library's `min_specialization`); none such is a typed
//! `Overlap` naming two. Every read goes through `Reads`, the one seam; a question
//! the world cannot answer is [`ResolveError::Missing`], never a guess.
//!
//! Every entry point here asks AFTER type checking, so its context is
//! [`InferCtx::post_analysis_in`] (`TypingMode::PostAnalysis`): an opaque type is its hidden
//! type (rustc resolves instances in its post-analysis typing mode). A body's own selection at
//! ground arguments (writeback's `select_owning`) brings its analysis context instead.

use blaze_own::blaze_int::idx;
use blaze_hash::{FixedState, Map, MapOpts, Set, SetOpts};
use blaze_own::Alloc;
use blaze_own::cap::Vec as Column;
use crate::error::table_alloc;
use crate::zir::Guarded;

use crate::error::{CheckError, Limit, Malformed, RegionColumnWhy, Stop};
use crate::ids::{ItemKey, List};
use crate::impl_tree::{impl_buckets, shape_of};
use crate::infer::{Exporter, InferCtx, InferCtxIn};
use crate::obligation_cache::Probe;
use crate::portable::{PNode, PTy, PTys, PortableTys};
use crate::regions::{Arity, BinderPath, MOST_REGION_STEPS, Region, region_arity};
use crate::ty::{Cause, Goal, Obligation, Ty, TyView, TypeCtx};
use crate::world::{ImplHeader, Question, Reads, Shape, World};

/// The deepest portable type imported or exported (rule 18).
const MAX_DEPTH: u32 = 256;
// A shared subtree can occur exponentially many times even below MAX_DEPTH.
const MAX_INSTANCE_STEPS: u32 = 1 << 20;
const INITIAL_CAPACITY_LIMIT: usize = 1024;

/// The body a call runs and its generic arguments, in the caller's ground table.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Resolved {
    pub item: ItemKey,
    pub args: List,
}

/// Why an instance did not resolve.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ResolveError {
    /// The world did not answer this question.
    Missing(Question),
    /// No impl of `trait_` holds for the ground self type.
    NoImpl { trait_: ItemKey, item: ItemKey },
    /// Two impls of `trait_` hold (coherence should have refused one).
    Overlap { trait_: ItemKey, first: ItemKey, second: ItemKey },
    /// An argument still holds an inference variable or a parameter after selection, or a
    /// where-clause of impl `item` is still ambiguous at the ground arguments (`try_impl`):
    /// undecided either way, never a guessed "no impl".
    NotGround { item: ItemKey },
    /// A malformed record, or a bound passed.
    Check(CheckError),
}

impl core::fmt::Display for ResolveError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            ResolveError::Missing(q) => write!(f, "resolving an instance: the world has no answer to {q:?}"),
            ResolveError::NoImpl { trait_, item } => {
                write!(f, "resolving {item:?}: no impl of trait {trait_:?} holds at these arguments")
            }
            ResolveError::Overlap { trait_, first, second } => {
                write!(f, "selecting an impl of {trait_:?}: both {first:?} and {second:?} hold (overlapping impls)")
            }
            ResolveError::NotGround { item } => {
                write!(f, "resolving {item:?}: undecided (an argument is not ground, or a where-clause of it is ambiguous at these arguments)")
            }
            ResolveError::Check(e) => write!(f, "resolving an instance: {e}"),
        }
    }
}

impl From<CheckError> for ResolveError {
    fn from(e: CheckError) -> ResolveError {
        ResolveError::Check(e)
    }
}

impl From<Stop> for ResolveError {
    fn from(s: Stop) -> ResolveError {
        match s {
            Stop::Need(q) => ResolveError::Missing(q),
            Stop::Error(e) => ResolveError::Check(e),
        }
    }
}

/// Where [`import`] finds a closure's facts (typeck.md, "A closure's identity").
pub(crate) trait ClosureSource {
    type Error: From<CheckError>;

    /// `Question::Closure(owner, ordinal)`'s answer imported at `args`: `TyView::ClosureOf`.
    fn closure_of(&mut self, cx: &mut InferCtxIn<'_, '_>, owner: ItemKey, ordinal: u32, args: crate::ty::TyList, depth: u32) -> Result<Ty, Self::Error>;

    /// A named coroutine is read from its defining body's checked facts.
    fn coroutine_of(&mut self, _: &mut InferCtxIn<'_, '_>, owner: ItemKey, ordinal: u32, _: crate::ty::TyList, _: u32) -> Result<Ty, Self::Error> {
        Err(CheckError::Malformed(Malformed::BodyTypeInRecord(Question::Coroutine(owner, ordinal))).into())
    }

    /// A body-local future can only be imported by the source for its defining body.
    fn future_of(
        &mut self,
        _cx: &mut InferCtxIn<'_, '_>,
        _types: PTys<'_>,
        e: crate::ids::ExprId,
        _output: PTy,
        _interior: PTy,
        _subst: &[Ty],
        _depth: u32,
    ) -> Result<Ty, Self::Error> {
        Err(CheckError::Malformed(Malformed::FutureOutsideOwner { block: e, reader: None }).into())
    }
}

/// No closure can occur (an impl header, a where-clause): one is refused as a body type.
pub(crate) struct NoClosures;

impl ClosureSource for NoClosures {
    type Error = CheckError;

    fn closure_of(&mut self, _: &mut InferCtxIn<'_, '_>, owner: ItemKey, ordinal: u32, _: crate::ty::TyList, _: u32) -> Result<Ty, CheckError> {
        Err(CheckError::Malformed(crate::error::Malformed::BodyTypeInRecord(Question::Closure(owner, ordinal))))
    }
}

/// Copy arguments before recursively importing a signature mutates the type context.
fn copy_substitution(
    cx: &InferCtxIn<'_, '_>,
    args: crate::ty::TyList,
    subst: &mut blaze_own::cap::Vec<Ty>,
) -> Result<(), CheckError> using alloc: Alloc<'_> {
    let n = cx.list_len(args);
    subst.try_reserve_exact(idx(n).min(INITIAL_CAPACITY_LIMIT)).map_err(crate::error::table_alloc)?;
    for i in 0..n {
        subst.try_push(cx.list_get(args, i)).map_err(|r| crate::error::table_alloc(r.why))?;
    }
    Ok(())
}

/// The world, through the read seam. A missing closure propagates as the read's `Stop::Need`.
pub(crate) struct Asked<'r, 'w, 'a, W: World> {
    pub reads: &'r mut Reads<'w, 'a, W>,
}

impl<W: World> ClosureSource for Asked<'_, '_, '_, W> {
    type Error = Stop;

    fn closure_of(&mut self, cx: &mut InferCtxIn<'_, '_>, owner: ItemKey, ordinal: u32, args: crate::ty::TyList, depth: u32) -> Result<Ty, Stop> {
        let Some((facts, env)) = self.reads.closure(owner, ordinal)? else {
            return Err(CheckError::Malformed(Malformed::BodyTypeInRecord(Question::Closure(owner, ordinal))).into());
        };
        let mut subst = crate::scratch_vec(cx.alloc());
        with alloc = cx.alloc() { copy_substitution(cx, args, &mut subst)?; }
        let sig = import(cx, self, facts.types, facts.sig, &subst, depth)?;
        let env = env.map(|p| import(cx, self, facts.types, p, &subst, depth)).transpose()?;
        Ok(cx.imported_closure(owner, ordinal, args, sig, facts.kind, env)?)
    }

    fn coroutine_of(&mut self, cx: &mut InferCtxIn<'_, '_>, owner: ItemKey, ordinal: u32, args: crate::ty::TyList, depth: u32) -> Result<Ty, Stop> {
        self.import_coroutine(cx, owner, ordinal, args, depth)
    }
}

/// The closures of the body whose check is being written back, by ordinal: closure `i`'s kind
/// is `kinds[i]` and its signature `sigs[i]`, a type of the table the selection imports from
/// (rules/writeback.rs builds `Checked::closures` so: row `i` is ordinal `i`). The world has
/// no record of a body still being checked, so its own closures are never asked of it: a
/// selection at a call of that body (`<Filter<Iter<u8>, {closure#0}> as Iterator>::..`, core's
/// `char_count_general_case`) takes them from here.
#[derive(Clone, Copy, Debug)]
pub struct OwnClosures<'s> {
    pub(crate) owner: ItemKey,
    pub(crate) body: crate::body::BodyView<'s>,
    pub(crate) params: u32,
    pub(crate) consts: &'s [(u32, PTy)],
    pub(crate) kinds: &'s [crate::ty::ClosureKind],
    pub(crate) sigs: &'s [PTy],
    pub(crate) upvars: &'s [Option<PTy>],
    pub(crate) expr_ty: &'s [PTy],
}

/// A closure of `own.owner` from `own` (its signature in `types`); any other from the world.
struct OwnFirst<'o, 'p, 'r, 'w, 'a, W: World> {
    own: Option<OwnClosures<'o>>,
    types: PTys<'p>,
    asked: Asked<'r, 'w, 'a, W>,
}

impl<W: World> ClosureSource for OwnFirst<'_, '_, '_, '_, '_, W> {
    type Error = Stop;

    fn closure_of(&mut self, cx: &mut InferCtxIn<'_, '_>, owner: ItemKey, ordinal: u32, args: crate::ty::TyList, depth: u32) -> Result<Ty, Stop> {
        let Some(own) = self.own.filter(|o| o.owner == owner) else {
            return self.asked.closure_of(cx, owner, ordinal, args, depth);
        };
        let i = idx(ordinal);
        let (Some(&kind), Some(&sig), Some(&env)) = (own.kinds.get(i), own.sigs.get(i), own.upvars.get(i)) else {
            return Err(CheckError::Malformed(Malformed::BodyTypeInRecord(Question::Closure(owner, ordinal))).into());
        };
        let mut subst = crate::scratch_vec(cx.alloc());
        with alloc = cx.alloc() { copy_substitution(cx, args, &mut subst)?; }
        // A signature may name another closure of the same body (`|| |y| y`): this source.
        let types = self.types;
        let sig = import(cx, self, types, sig, &subst, depth)?;
        let env = env.map(|p| import(cx, self, types, p, &subst, depth)).transpose()?;
        Ok(cx.imported_closure(owner, ordinal, args, sig, kind, env)?)
    }

    fn future_of(
        &mut self, cx: &mut InferCtxIn<'_, '_>, types: PTys<'_>, e: crate::ids::ExprId,
        output: PTy, interior: PTy, subst: &[Ty], depth: u32,
    ) -> Result<Ty, Stop> {
        let Some(own) = self.own else {
            return Err(CheckError::Malformed(Malformed::FutureOutsideOwner { block: e, reader: None }).into());
        };
        let args = cx.instance_owner_args(own.owner, own.params, own.consts, subst)?;
        cx.import_instance_future(self, &own.body, e, args, types, output, interior, subst, depth)
    }

    fn coroutine_of(&mut self, cx: &mut InferCtxIn<'_, '_>, owner: ItemKey, ordinal: u32, args: crate::ty::TyList, depth: u32) -> Result<Ty, Stop> {
        let Some(own) = self.own.filter(|o| o.owner == owner) else {
            return self.asked.coroutine_of(cx, owner, ordinal, args, depth);
        };
        let types = self.types;
        let ty = if ordinal < crate::coroutine_id::CLOSURE_BASE {
            let mut seen = 0u32;
            let mut found = None;
            for (idx, expr) in own.body.exprs.iter().enumerate() {
                if matches!(expr, crate::body::Expr::AsyncBlock { .. }) {
                    if seen == ordinal {
                        found = own.expr_ty.get(idx).copied();
                        break;
                    }
                    seen = seen.saturating_add(1);
                }
            }
            found
        } else {
            // A row past `u32`/`usize` or missing is absent here (the world is asked); a row
            // whose signature the table cannot read fails by name, never asks the world instead.
            let row = usize::try_from(ordinal - crate::coroutine_id::CLOSURE_BASE).ok();
            match row.and_then(|r| own.sigs.get(r).copied()) {
                Some(sig) => {
                    if let PNode::FnPtr(io, _) = types.node(sig)? {
                        types.list(io)?.last().copied()
                    } else {
                        None
                    }
                }
                None => None,
            }
        };
        let node = match ty {
            Some(t) => Some(types.node(t)?),
            None => None,
        };
        let Some(PNode::Future(_, output, interior)) = node else {
            return self.asked.coroutine_of(cx, owner, ordinal, args, depth);
        };
        let mut subst = crate::scratch_vec(cx.alloc());
        with alloc = cx.alloc() { copy_substitution(cx, args, &mut subst)?; }
        let output = import(cx, self, types, output, &subst, depth)?;
        let interior = import(cx, self, types, interior, &subst, depth)?;
        Ok(cx.imported_coroutine(owner, ordinal, args, output, interior)?)
    }
}

/// Imports portable type `t` of `types` into `cx`, `Param(i)` becoming `subst[i]`.
pub(crate) fn import<S: ClosureSource>(cx: &mut InferCtxIn<'_, '_>, src: &mut S, types: PTys<'_>, t: PTy, subst: &[Ty], depth: u32) -> Result<Ty, S::Error> {
    import_iter(cx, src, types, t, subst, depth, None)
}

/// The same impl lifetime can occur across the header and several clauses. A
/// first use under a clause binder must still belong to the header's universe.
pub(crate) struct FreshRegions<'a> {
    universe: blaze_ty::Universe,
    vars: Map<u32, blaze_ty::Region, FixedState, Alloc<'a>>,
}

impl<'a> FreshRegions<'a> {
    fn new(cx: &InferCtxIn<'a, '_>) -> Self {
        Self {
            universe: cx.terms.cx.vars.universe(),
            vars: Map::new(MapOpts { hasher: FixedState, alloc: cx.alloc(), capacity: None }),
        }
    }

    fn param(&mut self, cx: &mut InferCtxIn<'_, '_>, i: u32) -> blaze_ty::Region {
        if let Some(&r) = self.vars.get(&i) {
            return r;
        }
        let r = cx.terms.cx.next_region_var_in(self.universe);
        let _ = self.vars.insert(i, r);
        r
    }
}

/// A column is in pre-order. Consume each node's own slots before descending,
/// carrying the resulting reference lifetime on its reconstruction frame.
struct RegionWalk<'a, 'm> {
    path: &'a mut BinderPath<'m>,
    params: Option<&'a mut FreshRegions<'m>>,
    root: PTy,
    slots: &'a [Region],
    pos: usize,
    budget: u32,
    arity: &'a dyn Arity,
    binders: u32,
    universe: Option<blaze_ty::Universe>,
}

impl RegionWalk<'_, '_> {
    fn malformed(&self, why: RegionColumnWhy) -> CheckError {
        CheckError::Malformed(Malformed::RegionColumn { root: self.root, why })
    }

    fn visit(
        &mut self,
        cx: &mut InferCtxIn<'_, '_>,
        t: PTy,
        node: PNode,
        in_const: bool,
        depth: u32,
        values: &mut Column<Ty>,
    ) -> Result<blaze_ty::Region, CheckError> {
        if self.budget == 0 {
            return Err(CheckError::Limit(Limit::RegionWalk { node: self.root, steps: MOST_REGION_STEPS, depth: MAX_DEPTH }));
        }
        self.budget -= 1;
        if in_const {
            return Ok(blaze_ty::Region::ERASED);
        }
        let own = region_arity(t, node, self.arity).map_err(|n| self.malformed(RegionColumnWhy::NotKnown(n)))?;
        let overflow = || self.malformed(RegionColumnWhy::Overflow { node: t });
        let end = self.pos.checked_add(idx(own)).ok_or_else(overflow)?;
        let Some(slots) = self.slots.get(self.pos..end) else {
            return Err(self.malformed(RegionColumnWhy::Short {
                node: t, pos: u32::try_from(self.pos).unwrap_or(u32::MAX), len: u32::try_from(self.slots.len()).unwrap_or(u32::MAX),
            }));
        };
        self.pos = end;
        // A dynamic object's own bound is outside its existential binder.
        // Only the prefix of length depth is visible when resolving this slot.
        if matches!(node, PNode::FnPtr(..) | PNode::Dynamic(_)) {
            with alloc = cx.alloc() { self.path.enter(depth)?; }
        }
        if matches!(node, PNode::ExTrait(..) | PNode::ExProj { .. }) {
            // Same prefix and binder depth as FactCache::ty_regions_iter.
            for &slot in slots {
                let r = self.resolve(cx, slot, depth + 1)?;
                with alloc = cx.alloc() { values.try_push(Ty(r.node().bits())).map_err(|r| table_alloc(r.why))?; }
            }
            return Ok(blaze_ty::Region::ERASED);
        }
        if !matches!(node, PNode::Ref(..) | PNode::OutRef(_) | PNode::Dynamic(_)) {
            return Ok(blaze_ty::Region::ERASED);
        }
        let &[r] = slots else { return Err(self.malformed(RegionColumnWhy::Unbalanced)) };
        self.resolve(cx, r, depth)
    }

    fn resolve(&mut self, cx: &mut InferCtxIn<'_, '_>, r: Region, depth: u32) -> Result<blaze_ty::Region, CheckError> {
        Ok(match r {
            Region::Static => blaze_ty::Region::STATIC,
            Region::Late { binder: 0, var } if self.binders > 0 && var < self.binders => match self.universe {
                Some(u) => cx.terms.cx.tys.re_placeholder(u, var),
                None => cx.terms.cx.tys.re_bound(depth, var),
            },
            Region::Late { binder: 0, .. } if self.binders > 0 => return Err(self.malformed(RegionColumnWhy::Unbalanced)),
            Region::Late { binder, var } => {
                let distance = self.path.distance(depth, binder)
                    .ok_or_else(|| self.malformed(RegionColumnWhy::Unbalanced))?;
                cx.terms.cx.tys.re_bound(distance, var)
            }
            Region::Param(i) => match self.params.as_deref_mut() {
                Some(params) => params.param(cx, i),
                None => cx.terms.cx.tys.re_early_param(i),
            },
        })
    }
}

fn import_with_regions<'m>(
    cx: &mut InferCtxIn<'_, '_>,
    types: PTys<'_>,
    root: PTy,
    subst: &[Ty],
    slots: &[Region],
    arity: &dyn Arity,
    binders: u32,
    universe: Option<blaze_ty::Universe>,
    path: &mut BinderPath<'m>,
    params: Option<&mut FreshRegions<'m>>,
) -> Result<Ty, CheckError> {
    let mut walk = RegionWalk { path, params, root, slots, pos: 0, budget: MOST_REGION_STEPS, arity, binders, universe };
    let ty = import_iter(cx, &mut NoClosures, types, root, subst, 0, Some(&mut walk))?;
    if walk.pos != slots.len() {
        return Err(walk.malformed(RegionColumnWhy::Long {
            walked: u32::try_from(walk.pos).unwrap_or(u32::MAX), len: u32::try_from(slots.len()).unwrap_or(u32::MAX),
        }));
    }
    Ok(ty)
}

fn import_iter<S: ClosureSource>(
    cx: &mut InferCtxIn<'_, '_>,
    src: &mut S,
    types: PTys<'_>,
    t: PTy,
    subst: &[Ty],
    depth: u32,
    mut regions: Option<&mut RegionWalk<'_, '_>>,
) -> Result<Ty, S::Error> {
    enum Kind {
        Tuple,
        Record(crate::ids::RecordSchema, u64),
        Union,
        Ref(crate::ids::Mutbl, blaze_ty::Region),
        OutRef(blaze_ty::Region),
        Ptr(crate::ids::Mutbl),
        Array,
        Slice,
        Pat,
        Adt(ItemKey),
        FnDef(ItemKey),
        FnPtr(crate::ids::FnPtrHeader),
        Alias { trait_: ItemKey, name: crate::ids::Name },
        Opaque(ItemKey),
        ConstValue { bits: u128 },
        Dynamic(blaze_ty::Region),
        ExTrait(ItemKey),
        ExProj { trait_: ItemKey, name: crate::ids::Name },
        Closure { owner: ItemKey, ordinal: u32 },
        Coroutine { owner: ItemKey, ordinal: u32 },
    }
    struct Frame {
        kind: Kind,
        depth: u32,
        val_base: usize,
        list: Option<(List, usize)>,
        extra: Option<PTy>,
    }
    fn finish<S: ClosureSource>(cx: &mut InferCtxIn<'_, '_>, src: &mut S, kind: Kind, slice: &[Ty], depth: u32) -> Result<Ty, S::Error> {
        if let Kind::Record(s, d) = kind {
            let l = cx.mk_list(slice)?;
            return Ok(cx.mk_record_with_defaults(s, d, l)?);
        }
        let v = match kind {
            Kind::Tuple => TyView::Tuple(cx.mk_list(slice)?),
            Kind::Record(s, _) => TyView::Record(s, cx.mk_list(slice)?),
            Kind::Union => TyView::Union(cx.mk_list(slice)?),
            Kind::Ref(_, r) | Kind::OutRef(r) => {
                let Some(&p) = slice.first() else { return Err(CheckError::Malformed(Malformed::HoleInAnswer).into()) };
                let inner = cx.terms.cx.tys.node_at(p.0).and_then(|n| n.as_ty())
                    .ok_or(CheckError::Malformed(Malformed::Sort { node: p.0 }))?;
                let ty = if let Kind::Ref(m, _) = kind {
                    let mutbl = match m {
                        crate::ids::Mutbl::Not => blaze_ty::Mutability::Not,
                        crate::ids::Mutbl::Mut => blaze_ty::Mutability::Mut,
                    };
                    cx.terms.cx.tys.reference(r, inner, mutbl)
                } else {
                    cx.terms.cx.tys.out_ref(r, inner)
                };
                return Ok(Ty(ty.node().bits()));
            }
            Kind::Ptr(m) => {
                let Some(&p) = slice.first() else { return Err(CheckError::Malformed(Malformed::HoleInAnswer).into()) };
                TyView::Ptr(m, p)
            }
            Kind::Array => {
                let [e, n] = *slice else { return Err(CheckError::Malformed(Malformed::HoleInAnswer).into()) };
                TyView::Array(e, n)
            }
            Kind::Slice => {
                let Some(&e) = slice.first() else { return Err(CheckError::Malformed(Malformed::HoleInAnswer).into()) };
                TyView::Slice(e)
            }
            Kind::Pat => {
                let Some((&b, rest)) = slice.split_first() else { return Err(CheckError::Malformed(Malformed::HoleInAnswer).into()) };
                TyView::Pat(b, cx.mk_list(rest)?)
            }
            Kind::Adt(k) => TyView::Adt(k, cx.mk_list(slice)?),
            Kind::FnDef(k) => TyView::FnDef(k, cx.mk_list(slice)?),
            Kind::FnPtr(h) => TyView::FnPtr(cx.mk_list(slice)?, h),
            Kind::Alias { trait_, name } => TyView::Alias { trait_, name, args: cx.mk_list(slice)? },
            Kind::Opaque(k) => TyView::Opaque(k, cx.mk_list(slice)?),
            Kind::ConstValue { bits } => {
                let Some(&ty) = slice.first() else { return Err(CheckError::Malformed(Malformed::HoleInAnswer).into()) };
                TyView::ConstValue { ty, bits }
            }
            // A trait object's rows keep their order: substitution changes no sort key.
            Kind::Dynamic(r) => {
                let l = cx.mk_list(slice)?;
                let list = cx.terms.cx.tys.node_at(l.0).and_then(|n| n.as_list())
                    .ok_or(CheckError::Malformed(Malformed::Sort { node: l.0 }))?;
                return Ok(Ty(cx.terms.cx.tys.dynamic(list, r).node().bits()));
            }
            Kind::ExTrait(k) => TyView::ExTrait(k, cx.mk_list(slice)?),
            Kind::ExProj { trait_, name } => TyView::ExProj { trait_, name, args_term: cx.mk_list(slice)? },
            Kind::Closure { owner, ordinal } => {
                let args = cx.mk_list(slice)?;
                return src.closure_of(cx, owner, ordinal, args, depth);
            }
            Kind::Coroutine { owner, ordinal } => {
                let args = cx.mk_list(slice)?;
                return src.coroutine_of(cx, owner, ordinal, args, depth);
            }
        };
        cx.mk(v).map_err(Into::into)
    }

    let alloc = cx.alloc();
    let mut frames = crate::scratch_vec::<Frame>(alloc);
    let mut values = crate::scratch_vec::<Ty>(alloc);
    let push = |frames: &mut Column<Frame>, frame| {
        with alloc = alloc { frames.try_push(frame).map_err(|r| table_alloc(r.why)) }
    };
    let mut cur_t = t;
    let mut cur_d = depth;
    let mut binder_depth = 0;
    let mut const_depth: Option<u32> = None;
    let mut budget = MAX_INSTANCE_STEPS;
    loop {
        budget = budget.checked_sub(1).ok_or(CheckError::Limit(Limit::Steps))?;
        if cur_d > MAX_DEPTH {
            return Err(CheckError::Limit(Limit::InstanceImportDepth { node: cur_t, depth: cur_d, limit: MAX_DEPTH }).into());
        }
        let d = cur_d + 1;
        let node = types.node(cur_t)?;
        let val_base = values.len();
        let r = match regions.as_deref_mut() {
            Some(walk) => {
                // Like regions::kids, skip the entire const subtree of a
                // length, range endpoint, or scalar's type in the column.
                if !const_depth.is_some_and(|start| cur_d > start) {
                    const_depth = frames.last().and_then(|frame| {
                        let in_const = matches!(frame.kind, Kind::ConstValue { .. })
                            || (values.len() > frame.val_base && matches!(frame.kind, Kind::Array | Kind::Pat));
                        in_const.then_some(cur_d)
                    });
                }
                walk.visit(cx, cur_t, node, const_depth.is_some(), binder_depth, &mut values)?
            }
            None => blaze_ty::Region::ERASED,
        };
        let val = match node {
            PNode::Bool => cx.mk(TyView::Bool)?,
            PNode::Char => cx.mk(TyView::Char)?,
            PNode::Int(i) => cx.mk(TyView::Int(i))?,
            PNode::Uint(u) => cx.mk(TyView::Uint(u))?,
            PNode::Float(f) => cx.mk(TyView::Float(f))?,
            PNode::Str => cx.mk(TyView::Str)?,
            PNode::Never => cx.mk(TyView::Never)?,
            PNode::Error => cx.mk(TyView::Error)?,
            PNode::ExAuto(k) => cx.mk(TyView::ExAuto(k))?,
            PNode::Foreign(k) => cx.mk(TyView::Foreign(k))?,
            PNode::Param(i) => match subst.get(idx(i)) {
                Some(&s) if cx.terms.cx.tys.node_at(s.0).and_then(|n| n.as_ty()).is_some() => s,
                Some(&s) => return Err(CheckError::Malformed(Malformed::Sort { node: s.0 }).into()),
                None => cx.mk(TyView::Param(i))?,
            },
            PNode::ConstParam(i) => match subst.get(idx(i)) {
                Some(&s) if cx.terms.cx.tys.node_at(s.0).and_then(|n| n.as_const()).is_some() => s,
                Some(&s) => return Err(CheckError::Malformed(Malformed::Sort { node: s.0 }).into()),
                None => cx.mk(TyView::ConstParam(i))?,
            },
            PNode::Future(e, output, interior) => src.future_of(cx, types, e, output, interior, subst, d)?,
            PNode::Infer => return Err(CheckError::Malformed(Malformed::InstanceImportInfer { node: cur_t }).into()),
            PNode::Ref(m, p) => {
                push(&mut frames, Frame { kind: Kind::Ref(m, r), depth: d, val_base: values.len(), list: None, extra: None })?;
                cur_t = p;
                cur_d = d;
                continue;
            }
            PNode::OutRef(p) => {
                push(&mut frames, Frame { kind: Kind::OutRef(r), depth: d, val_base: values.len(), list: None, extra: None })?;
                cur_t = p;
                cur_d = d;
                continue;
            }
            PNode::Ptr(m, p) => {
                push(&mut frames, Frame { kind: Kind::Ptr(m), depth: d, val_base: values.len(), list: None, extra: None })?;
                cur_t = p;
                cur_d = d;
                continue;
            }
            PNode::Array(e, n) => {
                push(&mut frames, Frame { kind: Kind::Array, depth: d, val_base: values.len(), list: None, extra: Some(n) })?;
                cur_t = e;
                cur_d = d;
                continue;
            }
            PNode::Slice(e) => {
                push(&mut frames, Frame { kind: Kind::Slice, depth: d, val_base: values.len(), list: None, extra: None })?;
                cur_t = e;
                cur_d = d;
                continue;
            }
            PNode::Pat(b, l) => {
                push(&mut frames, Frame { kind: Kind::Pat, depth: d, val_base: values.len(), list: Some((l, 0)), extra: None })?;
                cur_t = b;
                cur_d = d;
                continue;
            }
            PNode::ConstValue { ty, bits } => {
                push(&mut frames, Frame { kind: Kind::ConstValue { bits }, depth: d, val_base: values.len(), list: None, extra: None })?;
                cur_t = ty;
                cur_d = d;
                continue;
            }
            PNode::ExProj { trait_, name, args, term } => {
                binder_depth += 1;
                let items = types.list(args)?;
                if let Some(&first) = items.first() {
                    push(&mut frames, Frame {
                        kind: Kind::ExProj { trait_, name },
                        depth: d,
                        val_base,
                        list: Some((args, 1)),
                        extra: Some(term),
                    })?;
                    cur_t = first;
                } else {
                    push(&mut frames, Frame {
                        kind: Kind::ExProj { trait_, name },
                        depth: d,
                        val_base,
                        list: None,
                        extra: None,
                    })?;
                    cur_t = term;
                }
                cur_d = d;
                continue;
            }
            PNode::Tuple(_) | PNode::Record(..) | PNode::Union(_) | PNode::Adt(..) | PNode::FnDef(..)
            | PNode::FnPtr(..) | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Dynamic(_)
            | PNode::ExTrait(..) | PNode::Closure { .. } | PNode::Coroutine { .. } => {
                let (kind, l) = match node {
                    PNode::Tuple(l) => (Kind::Tuple, l),
                    PNode::Record(s, l) => {
                        if let Some(names) = types.record_names(s) {
                            cx.facts.remember_schema(s, names);
                        }
                        (Kind::Record(s, types.record_defaults_tag(cur_t)), l)
                    }
                    PNode::Union(l) => (Kind::Union, l),
                    PNode::Adt(k, l) => (Kind::Adt(k), l),
                    PNode::FnDef(k, l) => (Kind::FnDef(k), l),
                    PNode::FnPtr(l, h) => (Kind::FnPtr(h), l),
                    PNode::Alias { trait_, name, args } => (Kind::Alias { trait_, name }, args),
                    PNode::Opaque(k, l) => (Kind::Opaque(k), l),
                    PNode::Dynamic(l) => (Kind::Dynamic(r), l),
                    PNode::ExTrait(k, l) => (Kind::ExTrait(k), l),
                    PNode::Closure { owner, ordinal, args } => (Kind::Closure { owner, ordinal }, args),
                    PNode::Coroutine { owner, ordinal, args } => (Kind::Coroutine { owner, ordinal }, args),
                    PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_) | PNode::Str
                    | PNode::Never | PNode::Error | PNode::ExAuto(_) | PNode::Foreign(_) | PNode::Param(_)
                    | PNode::ConstParam(_) | PNode::Future(..) | PNode::Infer | PNode::Ref(..) | PNode::OutRef(_)
                    | PNode::Ptr(..) | PNode::Array(..) | PNode::Slice(_) | PNode::Pat(..) | PNode::ConstValue { .. }
                    | PNode::ExProj { .. } => return Err(CheckError::Malformed(Malformed::Unreadable {
                        node: cur_t.0, what: crate::error::Unreadable::NotAList,
                    }).into()),
                };
                let items = types.list(l)?;
                if let Some(&first) = items.first() {
                    binder_depth += u32::from(matches!(kind, Kind::FnPtr(_) | Kind::ExTrait(_)));
                    push(&mut frames, Frame { kind, depth: d, val_base, list: Some((l, 1)), extra: None })?;
                    cur_t = first;
                    cur_d = d;
                    continue;
                }
                let slice = values.get(val_base..).ok_or(CheckError::Malformed(Malformed::RegionColumn {
                    root: cur_t, why: RegionColumnWhy::Unbalanced,
                }))?;
                let value = finish(cx, src, kind, slice, d)?;
                values.truncate(val_base);
                value
            }
        };
        let mut val = val;
        loop {
            let Some(top) = frames.last_mut() else {
                return Ok(val);
            };
            with alloc = alloc { values.try_push(val).map_err(|r| table_alloc(r.why))?; }
            if let Some((l, idx)) = top.list {
                let items = types.list(l)?;
                if let Some(&next_t) = items.get(idx) {
                    top.list = Some((l, idx + 1));
                    cur_t = next_t;
                    cur_d = top.depth;
                    break;
                }
                top.list = None;
            }
            if let Some(extra_t) = top.extra.take() {
                cur_t = extra_t;
                cur_d = top.depth;
                break;
            }
            let Some(frame) = frames.pop() else {
                return Ok(val);
            };
            binder_depth -= u32::from(matches!(frame.kind, Kind::FnPtr(_) | Kind::ExTrait(_) | Kind::ExProj { .. }));
            let slice = values.get(frame.val_base..).ok_or(CheckError::Malformed(Malformed::RegionColumn {
                root: t, why: RegionColumnWhy::Unbalanced,
            }))?;
            val = finish(cx, src, frame.kind, slice, frame.depth)?;
            values.truncate(frame.val_base);
        }
    }
}

pub(crate) fn import_list<S: ClosureSource>(
    cx: &mut InferCtxIn<'_, '_>,
    src: &mut S,
    types: PTys<'_>,
    l: List,
    subst: &[Ty],
    depth: u32,
) -> Result<crate::ty::TyList, S::Error> {
    import_arguments(cx, src, types, types.list(l)?, subst, depth)
}

fn import_arguments<S: ClosureSource>(
    cx: &mut InferCtxIn<'_, '_>,
    src: &mut S,
    types: PTys<'_>,
    items: &[PTy],
    subst: &[Ty],
    depth: u32,
) -> Result<crate::ty::TyList, S::Error> {
    let mut v = crate::scratch_vec(cx.alloc());
    with alloc = cx.alloc() {
        v.try_reserve_exact(items.len().min(INITIAL_CAPACITY_LIMIT)).map_err(crate::error::table_alloc)?;
        for &p in items {
            v.try_push(import(cx, src, types, p, subst, depth)?).map_err(|r| crate::error::table_alloc(r.why))?;
        }
    }
    cx.mk_list(&v).map_err(Into::into)
}

/// Which types [`export_as`] writes into its table.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Keep {
    /// Ground types only (an instance's arguments): a parameter, a variable or this body's
    /// closure or async block's future is no answer (`None`).
    Ground,
    /// Also the owner's parameters (`Param`, `ConstParam`) and this body's async blocks'
    /// futures (`Future`, its interior as the context holds it): a type said in the owner's
    /// own terms, as its record says it (stalled.rs, a why-chain's goals). A variable or this
    /// body's closure is still `None`.
    Owner,
}

/// Exports `t`, fully resolved, into the ground table; `None` when it is not ground. Over an
/// [`Exporter`] (`InferCtx::exporter`, or the solver's pull mid-step: infer `fill_const_holds`),
/// the parts of the context an export reads, so it can run while the solver holds the rest.
pub(crate) fn export(cx: &mut Exporter<'_, '_, '_>, t: Ty, ground: &mut PortableTys<'_>, depth: u32) -> Result<Option<PTy>, CheckError> {
    export_as(cx, t, ground, Keep::Ground, depth)
}

/// [`export`] keeping the types `keep` names.
pub(crate) fn export_as(cx: &mut Exporter<'_, '_, '_>, t: Ty, ground: &mut PortableTys<'_>, keep: Keep, depth: u32) -> Result<Option<PTy>, CheckError> {
    enum Kind {
        Future(crate::ids::ExprId),
        Tuple,
        Record(crate::ids::RecordSchema, u64),
        Union,
        Ref(crate::ids::Mutbl),
        OutRef,
        Ptr(crate::ids::Mutbl),
        Array,
        Slice,
        Pat,
        Adt(ItemKey),
        FnDef(ItemKey),
        FnPtr(crate::ids::FnPtrHeader),
        Alias { trait_: ItemKey, name: crate::ids::Name },
        Opaque(ItemKey),
        ConstValue { bits: u128 },
        Dynamic,
        ExTrait(ItemKey),
        ExProj { trait_: ItemKey, name: crate::ids::Name },
        Closure { owner: ItemKey, ordinal: u32 },
        Coroutine { owner: ItemKey, ordinal: u32 },
    }
    struct Frame {
        kind: Kind,
        depth: u32,
        val_base: usize,
        list: Option<(crate::ty::TyList, u32, u32)>,
        extra: Option<Ty>,
    }
    fn finish(
        cx: &Exporter<'_, '_, '_>,
        ground: &mut PortableTys<'_>,
        kind: Kind,
        slice: &[PTy],
    ) -> Result<Option<PTy>, CheckError> {
        let n = match kind {
            Kind::Future(e) => {
                let [o, i] = *slice else { return Ok(None) };
                PNode::Future(e, o, i)
            }
            Kind::Tuple => PNode::Tuple(ground.intern_list(slice)?),
            Kind::Record(s, d) => {
                if let Some(names) = cx.record_names(s) {
                    ground.register_record_schema(s, names)?;
                }
                let l = ground.intern_list(slice)?;
                return Ok(Some(ground.intern_record_with_defaults(s, l, d)?));
            }
            Kind::Union => PNode::Union(ground.intern_list(slice)?),
            Kind::Ref(m) => {
                let Some(&p) = slice.first() else { return Ok(None) };
                PNode::Ref(m, p)
            }
            Kind::OutRef => {
                let Some(&p) = slice.first() else { return Ok(None) };
                PNode::OutRef(p)
            }
            Kind::Ptr(m) => {
                let Some(&p) = slice.first() else { return Ok(None) };
                PNode::Ptr(m, p)
            }
            Kind::Array => {
                let [e, n] = *slice else { return Ok(None) };
                PNode::Array(e, n)
            }
            Kind::Slice => {
                let Some(&e) = slice.first() else { return Ok(None) };
                PNode::Slice(e)
            }
            Kind::Pat => {
                let Some((&b, rest)) = slice.split_first() else { return Ok(None) };
                PNode::Pat(b, ground.intern_list(rest)?)
            }
            Kind::Adt(k) => PNode::Adt(k, ground.intern_list(slice)?),
            Kind::FnDef(k) => PNode::FnDef(k, ground.intern_list(slice)?),
            Kind::FnPtr(h) => PNode::FnPtr(ground.intern_list(slice)?, h),
            Kind::Alias { trait_, name } => PNode::Alias { trait_, name, args: ground.intern_list(slice)? },
            Kind::Opaque(k) => PNode::Opaque(k, ground.intern_list(slice)?),
            Kind::ConstValue { bits } => {
                let Some(&ty) = slice.first() else { return Ok(None) };
                PNode::ConstValue { ty, bits }
            }
            // The view's rows are already in `PortableTys::dynamic`'s order.
            Kind::Dynamic => PNode::Dynamic(ground.intern_list(slice)?),
            Kind::ExTrait(k) => PNode::ExTrait(k, ground.intern_list(slice)?),
            Kind::ExProj { trait_, name } => {
                let Some((&term, args)) = slice.split_last() else { return Ok(None) };
                PNode::ExProj { trait_, name, args: ground.intern_list(args)?, term }
            }
            Kind::Closure { owner, ordinal } => PNode::Closure { owner, ordinal, args: ground.intern_list(slice)? },
            Kind::Coroutine { owner, ordinal } => PNode::Coroutine { owner, ordinal, args: ground.intern_list(slice)? },
        };
        Ok(Some(ground.intern(n)?))
    }

    let alloc = cx.alloc();
    let mut frames = crate::scratch_vec::<Frame>(alloc);
    let mut values = crate::scratch_vec::<PTy>(alloc);
    let push = |frames: &mut Column<Frame>, frame| {
        with alloc = alloc { frames.try_push(frame).map_err(|r| table_alloc(r.why)) }
    };
    let mut cur_t = t;
    let mut cur_d = depth;
    let mut budget = MAX_INSTANCE_STEPS;
    loop {
        budget = budget.checked_sub(1).ok_or(CheckError::Limit(Limit::Steps))?;
        if cur_d > MAX_DEPTH {
            return Err(CheckError::Limit(Limit::InstanceExportDepth { node: cur_t, depth: cur_d, limit: MAX_DEPTH }));
        }
        let resolved = cx.resolve(cur_t)?;
        // A closure or async block the solver made revealing an opaque is filed first.
        cx.adopt(resolved)?;
        let d = cur_d + 1;
        let val = match cx.view(resolved) {
            TyView::Param(i) if keep == Keep::Owner => ground.intern(PNode::Param(i))?,
            TyView::ConstParam(i) if keep == Keep::Owner => ground.intern(PNode::ConstParam(i))?,
            TyView::Future(e, o, i) if keep == Keep::Owner => {
                push(&mut frames, Frame { kind: Kind::Future(e), depth: d, val_base: values.len(), list: None, extra: Some(i) })?;
                cur_t = o;
                cur_d = d;
                continue;
            }
            TyView::Bool => ground.intern(PNode::Bool)?,
            TyView::Char => ground.intern(PNode::Char)?,
            TyView::Int(i) => ground.intern(PNode::Int(i))?,
            TyView::Uint(u) => ground.intern(PNode::Uint(u))?,
            TyView::Float(f) => ground.intern(PNode::Float(f))?,
            TyView::Str => ground.intern(PNode::Str)?,
            TyView::Never => ground.intern(PNode::Never)?,
            TyView::Error => ground.intern(PNode::Error)?,
            TyView::ExAuto(k) => ground.intern(PNode::ExAuto(k))?,
            TyView::Foreign(k) => ground.intern(PNode::Foreign(k))?,
            TyView::Ref(m, p) => {
                push(&mut frames, Frame { kind: Kind::Ref(m), depth: d, val_base: values.len(), list: None, extra: None })?;
                cur_t = p;
                cur_d = d;
                continue;
            }
            TyView::OutRef(p) => {
                push(&mut frames, Frame { kind: Kind::OutRef, depth: d, val_base: values.len(), list: None, extra: None })?;
                cur_t = p;
                cur_d = d;
                continue;
            }
            TyView::Ptr(m, p) => {
                push(&mut frames, Frame { kind: Kind::Ptr(m), depth: d, val_base: values.len(), list: None, extra: None })?;
                cur_t = p;
                cur_d = d;
                continue;
            }
            TyView::Array(e, n) => {
                push(&mut frames, Frame { kind: Kind::Array, depth: d, val_base: values.len(), list: None, extra: Some(n) })?;
                cur_t = e;
                cur_d = d;
                continue;
            }
            TyView::Slice(e) => {
                push(&mut frames, Frame { kind: Kind::Slice, depth: d, val_base: values.len(), list: None, extra: None })?;
                cur_t = e;
                cur_d = d;
                continue;
            }
            TyView::Pat(b, l) => {
                let n = cx.list_len(l);
                push(&mut frames, Frame { kind: Kind::Pat, depth: d, val_base: values.len(), list: Some((l, 0, n)), extra: None })?;
                cur_t = b;
                cur_d = d;
                continue;
            }
            TyView::ConstValue { ty, bits } => {
                push(&mut frames, Frame { kind: Kind::ConstValue { bits }, depth: d, val_base: values.len(), list: None, extra: None })?;
                cur_t = ty;
                cur_d = d;
                continue;
            }
            TyView::Closure(..)
            | TyView::Future(..)
            | TyView::Param(_)
            | TyView::Infer(_)
            | TyView::ConstParam(_)
            | TyView::ConstInfer(_) => return Ok(None),
            view => {
                let (kind, l) = match view {
                    TyView::Tuple(l) => (Kind::Tuple, l),
                    TyView::Record(s, l) => (Kind::Record(s, cx.record_defaults_tag(resolved)), l),
                    TyView::Union(l) => (Kind::Union, l),
                    TyView::Adt(k, l) => (Kind::Adt(k), l),
                    TyView::FnDef(k, l) => (Kind::FnDef(k), l),
                    TyView::FnPtr(l, h) => (Kind::FnPtr(h), l),
                    TyView::Alias { trait_, name, args } => (Kind::Alias { trait_, name }, args),
                    TyView::Opaque(k, l) => (Kind::Opaque(k), l),
                    TyView::Dynamic(l) => (Kind::Dynamic, l),
                    TyView::ExTrait(k, l) => (Kind::ExTrait(k), l),
                    TyView::ExProj { trait_, name, args_term } => (Kind::ExProj { trait_, name }, args_term),
                    TyView::ClosureOf { owner, ordinal, args, .. } => (Kind::Closure { owner, ordinal }, args),
                    TyView::CoroutineOf { owner, ordinal, args, .. } => (Kind::Coroutine { owner, ordinal }, args),
                    TyView::Bool | TyView::Char | TyView::Int(_) | TyView::Uint(_) | TyView::Float(_) | TyView::Str
                    | TyView::Never | TyView::Error | TyView::ExAuto(_) | TyView::Foreign(_) | TyView::Param(_)
                    | TyView::ConstParam(_) | TyView::Future(..) | TyView::Infer(_) | TyView::Ref(..) | TyView::OutRef(_)
                    | TyView::Ptr(..) | TyView::Array(..) | TyView::Slice(_) | TyView::Pat(..) | TyView::ConstValue { .. }
                    | TyView::Closure(..) | TyView::ConstInfer(_) => return Ok(None),
                };
                let n = cx.list_len(l);
                if n > 0 {
                    let first = cx.list_get(l, 0);
                    push(&mut frames, Frame { kind, depth: d, val_base: values.len(), list: Some((l, 1, n)), extra: None })?;
                    cur_t = first;
                    cur_d = d;
                    continue;
                }
                match finish(cx, ground, kind, &[])? {
                    Some(p) => p,
                    None => return Ok(None),
                }
            }
        };
        let mut val = val;
        loop {
            let Some(top) = frames.last_mut() else {
                return Ok(Some(val));
            };
            with alloc = alloc { values.try_push(val).map_err(|r| table_alloc(r.why))?; }
            if let Some((l, idx, n)) = top.list {
                if idx < n {
                    top.list = Some((l, idx + 1, n));
                    cur_t = cx.list_get(l, idx);
                    cur_d = top.depth;
                    break;
                }
                top.list = None;
            }
            if let Some(extra_t) = top.extra.take() {
                cur_t = extra_t;
                cur_d = top.depth;
                break;
            }
            let Some(frame) = frames.pop() else {
                return Ok(Some(val));
            };
            let Some(slice) = values.get(frame.val_base..) else { return Ok(None) };
            val = match finish(cx, ground, frame.kind, slice)? {
                Some(p) => p,
                None => return Ok(None),
            };
            values.truncate(frame.val_base);
        }
    }
}

fn export_list(
    cx: &mut Exporter<'_, '_, '_>,
    l: crate::ty::TyList,
    ground: &mut PortableTys<'_>,
    depth: u32,
) -> Result<Option<List>, CheckError> {
    export_list_as(cx, l, ground, Keep::Ground, depth)
}

/// [`export_list`] keeping the types `keep` names ([`export_as`]).
pub(crate) fn export_list_as(
    cx: &mut Exporter<'_, '_, '_>,
    l: crate::ty::TyList,
    ground: &mut PortableTys<'_>,
    keep: Keep,
    depth: u32,
) -> Result<Option<List>, CheckError> {
    let n = cx.list_len(l);
    let mut v = crate::scratch_vec(cx.alloc());
    with alloc = cx.alloc() {
        v.try_reserve_exact(idx(n).min(INITIAL_CAPACITY_LIMIT)).map_err(crate::error::table_alloc)?;
        for i in 0..n {
            let t = cx.list_get(l, i);
            let Some(p) = export_as(cx, t, ground, keep, depth)? else { return Ok(None) };
            v.try_push(p).map_err(|r| crate::error::table_alloc(r.why))?;
        }
    }
    Ok(Some(ground.intern_list(&v)?))
}

/// First occurrences in selection order. Await probes the exact bucket before asking
/// for the blanket bucket, so its second pass also excludes the earlier slice.
pub(crate) fn unique_impls<'a>(
    items: &'a [ItemKey],
    earlier: &'a [ItemKey],
    alloc: Alloc<'a>,
) -> impl Iterator<Item = ItemKey> + 'a {
    let len = earlier.len().saturating_add(items.len());
    let mut seen = (!items.is_empty() && len > crate::machine::NAME_HASH_THRESHOLD).then(|| {
        let mut set = Set::new(SetOpts { hasher: FixedState, alloc, capacity: Some(len.min(INITIAL_CAPACITY_LIMIT)) });
        for &imp in earlier {
            set.insert(imp);
        }
        set
    });
    items.iter().enumerate().filter_map(move |(i, &imp)| {
        let first = match &mut seen {
            Some(set) => set.insert(imp),
            None => !earlier.contains(&imp) && items.get(..i).is_some_and(|prior| !prior.contains(&imp)),
        };
        first.then_some(imp)
    })
}

/// Read both sides of specialization with the same region column walk.
/// A missing substitution leaves the candidate's parameters rigid.
pub(crate) fn header_args<'a>(
    cx: &mut InferCtxIn<'a, '_>,
    h: &ImplHeader<'_>,
    subst: &[Ty],
    mut params: Option<&mut FreshRegions<'a>>,
) -> Result<Guarded<'a, Column<Ty>>, CheckError> {
    let rest = h.types.list(h.trait_args.list())?;
    let mut args = Guarded::new(Column::<Ty>::new(), cx.alloc());
    with alloc = cx.alloc() {
        args.value_mut().try_reserve_exact(rest.len().min(INITIAL_CAPACITY_LIMIT) + 1).map_err(table_alloc)?;
    }
    let mut path = BinderPath::new(0, cx.alloc());
    let columns = crate::regions::HeaderRegions::read(h)?;
    for (i, p) in core::iter::once(h.self_ty).chain(rest.iter().copied()).enumerate() {
        let i = crate::table_index(i)?;
        let ty = match &columns {
            Some(cols) if cols.repeats_self(i, p)? => *args.first().ok_or(
                CheckError::Malformed(Malformed::RegionColumn { root: h.self_ty, why: RegionColumnWhy::Unbalanced }),
            )?,
            Some(cols) => import_with_regions(
                cx, h.types, p, subst, cols.slots(i)?, cols.arity, 0, None, &mut path, params.as_deref_mut(),
            )?,
            None => import(cx, &mut NoClosures, h.types, p, subst, 0)?,
        };
        with alloc = cx.alloc() { args.value_mut().try_push(ty).map_err(|r| table_alloc(r.why))?; }
    }
    Ok(args)
}

/// Instantiates impl header `h` with fresh variables and relates its self type and trait
/// arguments to the goal's `args` (self first); the fresh arguments when all unify. On `None`
/// the unifications made are left for the caller's snapshot to roll back.
pub(crate) fn unify_header<'a>(
    cx: &mut InferCtxIn<'a, '_>,
    h: &ImplHeader<'_>,
    args: crate::ty::TyList,
) -> Result<Option<(Guarded<'a, Column<Ty>>, FreshRegions<'a>)>, CheckError> {
    let rest = h.types.list(h.trait_args.list())?;
    if cx.list_len(args).checked_sub(1) != Some(crate::table_index(rest.len())?) {
        return Ok(None);
    }
    let alloc = cx.alloc();
    // A const parameter's argument is a const (the Reference, "Generic parameters"): each
    // generic gets a variable of the kind its header uses it as (walk AJ P1).
    let kinds = crate::impl_kinds::impl_var_kinds(h, alloc)?;
    let mut fresh = Guarded::new(Column::<Ty>::new(), alloc);
    with alloc = alloc {
        fresh.value_mut().try_reserve_exact(kinds.len().min(INITIAL_CAPACITY_LIMIT)).map_err(table_alloc)?;
        for &k in kinds.iter() {
            fresh.value_mut().try_push(cx.fresh(k)?).map_err(|r| table_alloc(r.why))?;
        }
    }
    let mut params = FreshRegions::new(cx);
    let header = header_args(cx, h, &fresh, Some(&mut params))?;
    for (i, &t) in header.iter().enumerate() {
        let i = crate::table_index(i)?;
        if !cx.unify(t, cx.list_get(args, i))? {
            return Ok(None);
        }
    }
    Ok(Some((fresh, params)))
}

/// Assumptions are universally quantified for later instantiation. To prove a
/// clause, substitute the impl arguments and skolemize its own lifetimes.
pub(crate) enum ClauseRole<'s, 'a> {
    Assume,
    Prove(&'s [Ty], &'s mut FreshRegions<'a>),
}

/// Keep one universe for all references to the same clause binder, including
/// those in a projection term.
pub(crate) fn register_impl_clauses<'a>(
    cx: &mut InferCtxIn<'a, '_>,
    imp: ItemKey,
    wc: &crate::world::Predicates<'_>,
    role: ClauseRole<'_, 'a>,
) -> Result<(), ResolveError> {
    let empty: &[Ty] = &[];
    let (subst, mut params): (&[Ty], Option<&mut FreshRegions<'a>>) = match role {
        ClauseRole::Assume => (empty, None::<&mut FreshRegions<'a>>),
        ClauseRole::Prove(args, params) => (args, Some(params)),
    };
    let mut reg_idx = 0usize;
    let missing = || CheckError::Malformed(Malformed::NoRecord(Question::Predicates(imp)));
    for (nth, &clause) in wc.clauses.iter().enumerate() {
        let mut column = None;
        if let Some(hr) = wc.regions {
            let nth = crate::table_index(nth)?;
            if reg_idx < hr.clause_count() {
                let (index, binders, col) = hr.clause(reg_idx).ok_or_else(missing)?;
                if index < nth {
                    return Err(CheckError::Malformed(Malformed::RegionColumn {
                        root: col.ty(), why: RegionColumnWhy::Unbalanced,
                    }).into());
                }
                if index == nth {
                    column = Some((hr.arity(), binders, col));
                    reg_idx += 1;
                }
            }
        }
        let goal = if let Some((arity, binders, col)) = column {
            let unbalanced = || CheckError::Malformed(Malformed::RegionColumn { root: col.ty(), why: RegionColumnWhy::Unbalanced });
            let Some((trait_, args, projection)) = crate::regions::clause_shape(wc.types, clause, col, arity)? else {
                continue;
            };
            let universe = match params.as_ref() {
                None => None,
                Some(_) => (binders > 0).then(|| cx.terms.cx.vars.create_next_universe()),
            };
            // Binder zero is the clause. Number nested binders across all arguments and the projection term.
            let mut path = BinderPath::new(1, cx.alloc());
            let mut child = |cx: &mut InferCtxIn<'_, '_>, k: u32, p: PTy| {
                let slots = col.child(k).ok_or_else(unbalanced)?;
                import_with_regions(cx, wc.types, p, subst, slots, arity, binders, universe, &mut path, params.as_deref_mut())
            };
            let items = wc.types.list(args)?;
            let mut tys = crate::scratch_vec(cx.alloc());
            with alloc = cx.alloc() {
                tys.try_reserve_exact(items.len().min(INITIAL_CAPACITY_LIMIT)).map_err(crate::error::table_alloc)?;
                for (k, &p) in items.iter().enumerate() {
                    let ty = child(cx, crate::table_index(k)?, p)?;
                    tys.try_push(ty).map_err(|r| crate::error::table_alloc(r.why))?;
                }
            }
            let imported = cx.mk_list(&tys)?;
            match projection {
                None => Goal::Trait { trait_, args: imported },
                Some((name, term)) => Goal::Projection {
                    trait_, name, args: imported, term: child(cx, args.len, term)?,
                },
            }
        } else {
            let Some(goal) = crate::specialize::clause_goal(cx, wc.types, clause, subst)? else { continue };
            goal
        };
        match params.as_ref() {
            None => cx.assume_bound(goal, column.map_or(0, |(_, binders, _)| binders)),
            Some(_) => cx.register(Obligation { goal, cause: Cause::Body })?,
        }
    }
    if let Some(hr) = wc.regions {
        if reg_idx < hr.clause_count() {
            let (_, _, col) = hr.clause(reg_idx).ok_or_else(missing)?;
            return Err(CheckError::Malformed(Malformed::RegionColumn {
                root: col.ty(), why: RegionColumnWhy::Unbalanced,
            }).into());
        }
    }
    Ok(())
}

/// Whether impl `imp` holds for the goal `args` (in `cx`); its arguments, in `cx`, if so.
fn try_impl<W: World>(
    cx: &mut InferCtxIn<'_, '_>,
    reads: &mut Reads<'_, '_, W>,
    imp: ItemKey,
    trait_: ItemKey,
    args: crate::ty::TyList,
    proof: &mut Option<Probe>,
) -> Result<Option<crate::ty::TyList>, ResolveError> {
    let Some(h) = reads.impl_header(imp)? else { return Err(ResolveError::Missing(Question::ImplHeader(imp))) };
    if h.trait_ != Some(trait_) || h.polarity != crate::world::ImplPolarity::Positive {
        return Ok(None);
    }
    let s = cx.snapshot();
    let result = (|| {
        let Some((fresh, mut params)) = unify_header(cx, &h, args)? else { return Ok(None) };
        let wc = reads.predicates(imp)?;
        if wc.regions.is_some() || !wc.clauses.is_empty() || proof.as_ref().is_some_and(|p| !p.matches(&h)) {
            *proof = None;
        }
        register_impl_clauses(cx, imp, &wc, ClauseRole::Prove(&fresh, &mut params))?;
        if !crate::specialize::impl_clauses_hold(cx, reads, imp)? {
            return Ok(None);
        }
        Ok(Some(cx.mk_list(&fresh)?))
    })();
    if matches!(result, Ok(Some(_))) {
        cx.commit(s);
    } else {
        cx.rollback_to(s);
    }
    result
}

/// The impl of `trait_` that holds at the ground `args` (self first, in `ground`), and the
/// impl's arguments, interned into `ground`; `None` when no impl holds.
pub fn select_impl<W: World>(
    world: &W,
    trait_: ItemKey,
    args: &[PTy],
    ground: &mut PortableTys<'_>,
    alloc: Alloc<'_>,
) -> Result<Option<(ItemKey, List)>, ResolveError> {
    let mut reads = Reads::new_in(world, alloc);
    // Probe before allocating the one-shot inference context. Without a
    // shared table this context cannot get a second request.
    let proof = if let (Some(cache), Some(_)) = (reads.obligation_cache(), reads.impl_scope_fingerprint()) {
        let proof = Probe::selection(&reads, trait_, ground.view(), args);
        if let Some(p) = &proof {
            if let Some(hit) = p.shared_hit(cache, &mut reads)? {
                return Ok(hit.result());
            }
        }
        proof
    } else {
        None
    };
    let mut cx = InferCtx::post_analysis_in(alloc);
    let out = select_in(&mut cx, &mut reads, None, trait_, args, ground, proof);
    unholed(&reads, out)
}

/// `out`, the answer of a one-shot question asked through `reads` (this module's entry points),
/// unless the run met a hole. A hole's stand-in (no impls in a bucket, no header) decided
/// nothing: `IsWhitespace: MultiCharEq` read through an unmade bucket of `MultiCharEq` at
/// `IsWhitespace` was "no impl", so a projection over it was a mismatch. So the answer is
/// [`ResolveError::Missing`] naming the first hole, as a body's run with a hole makes no result
/// (lib.rs `check`, world.rs `Hole`); the module's rule, never a guess.
fn unholed<W: World, T>(reads: &Reads<'_, '_, W>, out: Result<T, ResolveError>) -> Result<T, ResolveError> {
    match reads.first_hole() {
        Some(q) => Err(ResolveError::Missing(q)),
        None => out,
    }
}

/// [`select_in`] at a call of a body whose check is being written back: a closure of that body
/// among the arguments takes its facts from `own` (its signature a type of `ground`).
pub(crate) fn select_owning<W: World>(
    cx: &mut InferCtxIn<'_, '_>,
    reads: &mut Reads<'_, '_, W>,
    own: Option<OwnClosures<'_>>,
    trait_: ItemKey,
    args: &[PTy],
    ground: &mut PortableTys<'_>,
) -> Result<Option<(ItemKey, List)>, ResolveError> {
    let proof = if cx.isolated_selection() {
        Probe::selection(reads, trait_, ground.view(), args)
    } else {
        None
    };
    if let Some(p) = &proof {
        if let Some(hit) = p.lookup(cx, reads)? {
            return Ok(hit.result());
        }
    }
    select_in(cx, reads, own, trait_, args, ground, proof)
}

fn select_in<W: World>(
    cx: &mut InferCtxIn<'_, '_>,
    reads: &mut Reads<'_, '_, W>,
    own: Option<OwnClosures<'_>>,
    trait_: ItemKey,
    args: &[PTy],
    ground: &mut PortableTys<'_>,
    proof: Option<Probe>,
) -> Result<Option<(ItemKey, List)>, ResolveError> {
    let Some(h) = holding_owning(cx, reads, own, trait_, args, ground, false, proof)? else { return Ok(None) };
    let (imp, impl_args) = h.selected(trait_)?;
    match export_list(&mut cx.exporter(), impl_args, ground, 0)? {
        Some(l) => Ok(Some((imp, l))),
        None => Err(ResolveError::NotGround { item: imp }),
    }
}

/// [`select_owning`] preserving the caller's own type and const parameters (`Keep::Owner`):
/// for projections whose self type is a concrete constructor carrying the body's parameters
/// (e.g. `<Windows<'a, T> as Iterator>::Item`), assuming `owner`'s where-clauses.
pub(crate) fn select_owning_owner<W: World>(
    cx: &mut InferCtxIn<'_, '_>,
    reads: &mut Reads<'_, '_, W>,
    owner: ItemKey,
    own: Option<OwnClosures<'_>>,
    trait_: ItemKey,
    args: &[PTy],
    ground: &mut PortableTys<'_>,
) -> Result<Option<(ItemKey, List)>, ResolveError> {
    // Export into the caller's portable table before discarding the assumptions.
    // A missing predicate or a failed export must roll the context back too.
    let s = cx.snapshot();
    let result = (|| {
        let preds = reads.predicates(owner)?;
        register_impl_clauses(cx, owner, &preds, ClauseRole::Assume)?;
        let Some(h) = holding_owning(cx, reads, own, trait_, args, ground, true, None)? else { return Ok(None) };
        let (imp, impl_args) = h.selected(trait_)?;
        match export_list_as(&mut cx.exporter(), impl_args, ground, Keep::Owner, 0)? {
            Some(l) => Ok(Some((imp, l))),
            None => Err(ResolveError::NotGround { item: imp }),
        }
    })();
    cx.rollback_to(s);
    result
}

/// Every impl of a trait that holds at a ground goal, in selection order, each with its
/// arguments in the context that tried it, and the one selected: the one that specializes
/// every other (specialize.rs `most_specific`). The others are the selected impl's
/// specialization ancestors (each applies wherever it does, being more general), which an
/// item the selected impl does not define is inherited from ([`resolve_in`]).
struct Holding<'x> {
    impls: Guarded<'x, Column<ItemKey>>,
    args: Guarded<'x, Column<crate::ty::TyList>>,
    chosen: usize,
}

impl Holding<'_> {
    fn selected(&self, trait_: ItemKey) -> Result<(ItemKey, crate::ty::TyList), ResolveError> {
        let imp = self.impls.get(self.chosen).copied().ok_or(ResolveError::NotGround { item: trait_ })?;
        let args = self.args.get(self.chosen).copied().ok_or(ResolveError::NotGround { item: imp })?;
        Ok((imp, args))
    }
}

/// [`Holding`] at `args` (self first, in `ground`); `None` when no impl holds. When
/// `allow_param` is true, parameters and unresolved aliases search only blanket impls.
fn holding_owning<'x, W: World>(
    cx: &mut InferCtxIn<'x, '_>,
    reads: &mut Reads<'_, '_, W>,
    own: Option<OwnClosures<'_>>,
    trait_: ItemKey,
    args: &[PTy],
    ground: &PortableTys<'_>,
    allow_param: bool,
    mut proof: Option<Probe>,
) -> Result<Option<Holding<'x>>, ResolveError> {
    if args.is_empty() {
        return Err(ResolveError::NotGround { item: trait_ });
    }
    let types = ground.view();
    let mut src = OwnFirst { own, types, asked: Asked { reads: &mut *reads } };
    let goal_args = import_arguments(cx, &mut src, types, args, &[], 0)?;
    let self_ty = cx.list_get(goal_args, 0);
    let self_ty = cx.shallow_resolve(self_ty);
    let view = cx.view(self_ty);
    let shape = match shape_of(view, cx) {
        Some(s) => s,
        None if allow_param && matches!(view, TyView::Param(_) | TyView::Alias { .. }) => Shape::Param,
        None => return Err(ResolveError::NotGround { item: trait_ }),
    };
    // Every holding impl, in selection order, with its arguments in `cx` (walk AJ P9: the
    // pinned alloc's `min_specialization` pairs, `impl<T: Display + ?Sized> ToString for T`
    // beside `impl ToString for str`, both hold at `str`).
    let mut holding = Guarded::new(Column::<ItemKey>::new(), cx.alloc());
    let mut holding_args = Guarded::new(Column::<crate::ty::TyList>::new(), cx.alloc());
    let mut candidates = crate::scratch_vec::<ItemKey>(cx.alloc());
    let mut empty = true;
    for b in impl_buckets(shape) {
        let bucket = reads.impls_of(trait_, b)?;
        // A selection proof covers at most one exact candidate and no
        // blankets. Count before filtering, including negative impls.
        empty &= bucket.is_empty();
        if bucket.len() > usize::from(b != Shape::Param) {
            proof = None;
        }
        cx.prefilter_impls(trait_, b, bucket, goal_args, reads, &mut candidates)?;
    }
    for imp in unique_impls(&candidates, &[], cx.alloc()) {
        if let Some(impl_args) = try_impl(cx, reads, imp, trait_, goal_args, &mut proof)? {
            with alloc = cx.alloc() {
                holding.value_mut().try_push(imp).map_err(|r| table_alloc(r.why))?;
                holding_args.value_mut().try_push(impl_args).map_err(|r| table_alloc(r.why))?;
            }
        }
    }
    if holding.is_empty() {
        if let (true, Some(proof)) = (empty, proof) {
            proof.publish(cx, reads, shape, None);
        }
        return Ok(None);
    }
    let chosen = crate::specialize::most_specific(cx, reads, trait_, &holding)?;
    let result = Holding { impls: holding, args: holding_args, chosen };
    if let Some(proof) = proof {
        proof.publish(cx, reads, shape, Some(result.selected(trait_)?.0));
    }
    Ok(Some(result))
}

/// The projection `<args[0] as trait_<args[1..]>>::name` at the ground `args` (self first, in
/// `ground`, no parameter inside), normalized by the solver's own projection step (blaze-solve
/// alias.rs `step_impl`: the selected impl's item, or the trait's default), the answer exported
/// into `ground`. `Ok(None)`: the solver did not normalize it (no impl holds, or the answer
/// still holds a variable). The code builder's question at an instance (blaze-build
/// `LayoutFacts::normalize`): the same selection a body's check makes, in one home.
pub fn normalize_projection<W: World>(
    world: &W,
    trait_: ItemKey,
    name: crate::ids::Name,
    args: &[PTy],
    ground: &mut PortableTys<'_>,
    alloc: Alloc<'_>,
) -> Result<Option<PTy>, ResolveError> {
    let mut reads = Reads::new_in(world, alloc);
    let out = normalize_in(&mut reads, trait_, name, args, ground, alloc);
    unholed(&reads, out)
}

fn normalize_in<W: World>(
    reads: &mut Reads<'_, '_, W>,
    trait_: ItemKey,
    name: crate::ids::Name,
    args: &[PTy],
    ground: &mut PortableTys<'_>,
    alloc: Alloc<'_>,
) -> Result<Option<PTy>, ResolveError> {
    if args.is_empty() {
        return Err(ResolveError::NotGround { item: trait_ });
    }
    let mut cx = InferCtx::post_analysis_in(alloc);
    let goal_args = import_arguments(&mut cx, &mut Asked { reads }, ground.view(), args, &[], 0)?;
    let term = cx.fresh(crate::ty::VarKind::Ty)?;
    cx.register(Obligation { goal: Goal::Projection { trait_, args: goal_args, name, term }, cause: Cause::Body })?;
    cx.select_all(reads)?;
    if cx.next_error().is_some() {
        return Ok(None);
    }
    let t = cx.resolve(term)?;
    Ok(export(&mut cx.exporter(), t, ground, 0)?)
}

/// Whether the trait goal `args[0]: trait_<args[1..]>` holds at the ground `args` (self first,
/// in `ground`): the solver's own answer, the one a body's check gets, so the impls the
/// LANGUAGE gives count as the written ones do (the Reference, "Special types and traits":
/// `Copy` and `Clone` of a tuple, a closure, a fn item or a fn pointer; the auto traits;
/// `Sized`), where [`select_impl`] finds only written impls. The code builder's question at an
/// instance (blaze-ladder `FrontEnd::holds`: a `Copy` tuple's builtin `clone` copies its bytes).
/// A goal still ambiguous at ground arguments is no answer: `NotGround`, never a guessed `false`.
pub fn holds<W: World>(world: &W, trait_: ItemKey, args: &[PTy], ground: &PortableTys<'_>, alloc: Alloc<'_>) -> Result<bool, ResolveError> {
    let mut reads = Reads::new_in(world, alloc);
    let out = if let Some(cache) = world.obligation_cache() {
        cache.holds(&mut reads, trait_, ground.view(), args, alloc, |r| holds_in(r, trait_, args, ground, alloc))
    } else {
        holds_in(&mut reads, trait_, args, ground, alloc)
    };
    unholed(&reads, out)
}

fn holds_in<W: World>(reads: &mut Reads<'_, '_, W>, trait_: ItemKey, args: &[PTy], ground: &PortableTys<'_>, alloc: Alloc<'_>) -> Result<bool, ResolveError> {
    if args.is_empty() {
        return Err(ResolveError::NotGround { item: trait_ });
    }
    let mut cx = InferCtx::post_analysis_in(alloc);
    let goal_args = import_arguments(&mut cx, &mut Asked { reads }, ground.view(), args, &[], 0)?;
    cx.register(Obligation { goal: Goal::Trait { trait_, args: goal_args }, cause: Cause::Body })?;
    cx.select_all(reads)?;
    match cx.next_error() {
        None => Ok(true),
        Some(e) if e.kind == crate::ty::FulfillErrorKind::Ambiguous => Err(ResolveError::NotGround { item: trait_ }),
        Some(_) => Ok(false),
    }
}

/// The body a call of `item` at the ground `args` runs: for a trait's method, the selected
/// impl's method with the impl's arguments then the method's own, or the trait's provided
/// method (its arguments unchanged) when the impl does not define it; any other item, itself.
pub fn resolve_instance<W: World>(
    world: &W,
    item: ItemKey,
    args: List,
    ground: &mut PortableTys<'_>,
    alloc: Alloc<'_>,
) -> Result<Resolved, ResolveError> {
    let mut reads = Reads::new_in(world, alloc);
    let out = resolve_in(&mut reads, item, args, ground, alloc);
    unholed(&reads, out)
}

fn resolve_in<W: World>(
    reads: &mut Reads<'_, '_, W>,
    item: ItemKey,
    args: List,
    ground: &mut PortableTys<'_>,
    alloc: Alloc<'_>,
) -> Result<Resolved, ResolveError> {
    let Some(parent) = reads.assoc_parent(item)? else { return Ok(Resolved { item, args }) };
    let Some(t) = reads.trait_def(parent.container)? else { return Ok(Resolved { item, args }) };
    let trait_ = parent.container;
    let n = idx(t.generics);
    if n == 0 {
        return Err(ResolveError::NotGround { item });
    }
    let trait_args = ground.view().list(args)?.get(..n).ok_or(ResolveError::NotGround { item })?;
    let mut cx = InferCtx::post_analysis_in(alloc);
    let Some(h) = holding_owning(&mut cx, reads, None, trait_, trait_args, ground, false, None)? else {
        return Err(ResolveError::NoImpl { trait_, item });
    };
    // The item's definition: the selected impl's, else the nearest specialization ancestor's
    // that defines it, else the trait's default (rustc_ty_utils instance.rs
    // `resolve_associated_item`: `trait_def.ancestors(tcx, impl_def_id)?.leaf_def(tcx,
    // trait_item_id)`, the walk "starting with that impl itself", then `translate_args` to the
    // defining impl; RFC 1210: an impl that does not define an item inherits it). The pinned
    // core's zip.rs: `impl ZipImpl for Zip<A, B> where A: TrustedRandomAccess, ..` defines no
    // `fold`; it inherits the final `fold` of the `TrustedRandomAccessNoCoerce` impl it
    // specializes (t1800: `Zip<Map<Iter<u8>, ..>, IterMut<u8>>::fold` ran the trait's bodiless
    // `ZipImpl::fold`). Every holding impl but the selected one is its ancestor, and ancestors
    // are a chain, so the nearest that defines the item is the most specific of those; its
    // arguments are its own match at the goal (the translation, ground).
    let mut defining = crate::scratch_vec(alloc);
    let mut keys = crate::scratch_vec(alloc);
    for (i, &imp) in h.impls.iter().enumerate() {
        if let Some(a) = reads.assoc_item(imp, parent.name)? {
            if i == h.chosen {
                defining.clear();
                keys.clear();
            }
            with alloc = alloc {
                defining.try_push((i, a.item)).map_err(|r| crate::error::table_alloc(r.why))?;
                keys.try_push(imp).map_err(|r| crate::error::table_alloc(r.why))?;
            }
            if i == h.chosen {
                break;
            }
        }
    }
    let at = match keys.len() {
        0 => return Ok(Resolved { item, args }),
        1 => 0,
        _ => crate::specialize::most_specific(&mut cx, reads, trait_, &keys)?,
    };
    let &key = keys.get(at).ok_or(ResolveError::NotGround { item })?;
    let &(i, member) = defining.get(at).ok_or(ResolveError::NotGround { item: key })?;
    let &matched = h.args.get(i).ok_or(ResolveError::NotGround { item: key })?;
    let Some(impl_args) = export_list(&mut cx.exporter(), matched, ground, 0)? else {
        return Err(ResolveError::NotGround { item: key });
    };
    // Export can move the table's storage. Read the suffix again from the new view.
    let method_args = ground.view().list(args)?.get(n..).ok_or(ResolveError::NotGround { item })?;
    if method_args.is_empty() {
        return Ok(Resolved { item: member, args: impl_args });
    }
    let mut v = crate::scratch_vec(alloc);
    with alloc = alloc {
        v.try_extend_from_slice(ground.view().list(impl_args)?).map_err(crate::error::table_alloc)?;
        v.try_extend_from_slice(method_args).map_err(crate::error::table_alloc)?;
    }
    Ok(Resolved { item: member, args: ground.intern_list(&v)? })
}

#[cfg(test)]
mod tests {
    use super::{
        Arity, Asked, BinderPath, CheckError, FreshRegions, InferCtx, ItemKey, Limit, List,
        MAX_DEPTH, Malformed, NoClosures, PNode, PortableTys, Reads, Region, RegionColumnWhy,
        ResolveError, TyView, TypeCtx, export, import, import_with_regions, normalize_projection,
        resolve_instance,
    };
    use crate::regions::Count;

    struct Unknown;
    impl Arity for Unknown {
        fn adt_lifetimes(&self, _: ItemKey) -> Count { Count::NotKnown }
        fn trait_lifetimes(&self, _: ItemKey) -> Count { Count::NotKnown }
        fn opaque_captures(&self, _: ItemKey) -> Count { Count::NotKnown }
        fn alias_lifetimes(&self, _: ItemKey, _: crate::ids::Name) -> Count { Count::NotKnown }
    }

    #[test]
    fn region_import_refuses_short_long_and_unknown_columns() -> Result<(), ResolveError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut table = PortableTys::new_in(alloc);
        let scalar = table.intern(PNode::Bool)?;
        let out = table.intern(PNode::OutRef(scalar))?;
        let adt = table.intern(PNode::Adt(ItemKey(7), List::EMPTY))?;
        let mut cx = InferCtx::post_analysis_in(alloc);
        let mut read = |ty, slots: &[Region]| {
            import_with_regions(&mut cx, table.view(), ty, &[], slots, &Unknown, 0, None, &mut BinderPath::new(1, alloc), None)
        };
        assert!(matches!(read(out, &[]), Err(CheckError::Malformed(
            Malformed::RegionColumn { why: RegionColumnWhy::Short { .. }, .. }
        ))));
        assert!(matches!(read(scalar, &[Region::Static]), Err(CheckError::Malformed(
            Malformed::RegionColumn { why: RegionColumnWhy::Long { .. }, .. }
        ))));
        assert!(matches!(read(adt, &[]), Err(CheckError::Malformed(
            Malformed::RegionColumn { why: RegionColumnWhy::NotKnown(_), .. }
        ))));
        let valid = read(out, &[Region::Static])?;
        let Some(ty) = cx.terms.cx.tys.node_at(valid.0).and_then(|n| n.as_ty()) else { panic!("out reference") };
        assert_eq!(cx.terms.cx.tys.ty_kind(ty), blaze_ty::TyKind::OutRef(blaze_ty::Region::STATIC, blaze_ty::Ty::BOOL));
        Ok(())
    }

    #[test]
    fn impl_regions_share_the_header_universe_across_clauses() -> Result<(), CheckError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut table = PortableTys::new_in(alloc);
        let object = table.intern(PNode::Dynamic(List::EMPTY))?;
        let mut cx = InferCtx::post_analysis_in(alloc);
        let mut params = FreshRegions::new(&cx);
        let header = import_with_regions(
            &mut cx, table.view(), object, &[], &[Region::Param(0)], &Unknown, 0, None,
            &mut BinderPath::new(0, alloc), Some(&mut params),
        )?;
        let universe = cx.terms.cx.vars.create_next_universe();
        let mut clause = |r| {
            import_with_regions(
                &mut cx, table.view(), object, &[], &[r], &Unknown, 1, Some(universe),
                &mut BinderPath::new(1, alloc), Some(&mut params),
            )
        };
        assert_eq!(header, clause(Region::Param(0))?);
        let other = clause(Region::Param(1))?;
        let rigid = clause(Region::Late { binder: 0, var: 0 })?;
        assert_ne!(other, header);
        assert!(!cx.unify(header, rigid)?);
        assert!(!cx.unify(other, rigid)?);
        Ok(())
    }

    #[test]
    fn existential_lifetimes_survive_instance_import_and_view_rebuilds() -> Result<(), CheckError> {
        use crate::ids::Name;

        struct Object;
        impl Arity for Object {
            fn adt_lifetimes(&self, _: ItemKey) -> Count { Count::NotKnown }
            fn trait_lifetimes(&self, _: ItemKey) -> Count { Count::Known(1) }
            fn opaque_captures(&self, _: ItemKey) -> Count { Count::NotKnown }
            fn alias_lifetimes(&self, _: ItemKey, _: Name) -> Count { Count::Known(2) }
        }

        let alloc = blaze_own::testing::heap().alloc();
        let mut t = PortableTys::new_in(alloc);
        let scalar = t.intern(PNode::Bool)?;
        let trait_ = ItemKey(7);
        let principal = t.intern(PNode::ExTrait(trait_, List::EMPTY))?;
        let projection = t.intern(PNode::ExProj { trait_, name: Name(1), args: List::EMPTY, term: scalar })?;
        let preds = t.intern_list(&[principal, projection])?;
        let object = t.intern(PNode::Dynamic(preds))?;
        let mut cx = InferCtx::post_analysis_in(alloc);
        let mut read = |r, gat| import_with_regions(
            &mut cx, t.view(), object, &[], &[Region::Static, r, r, gat], &Object, 0, None,
            &mut BinderPath::new(0, alloc), None,
        );
        let local = Region::Late { binder: 0, var: 0 };
        let a = read(local, Region::Param(0))?;
        let b = read(Region::Static, Region::Param(0))?;
        let c = read(local, Region::Param(1))?;
        assert!(!cx.unify(a, b)?);
        assert!(!cx.unify(a, c)?);
        let TyView::Dynamic(rows) = cx.view(a) else { panic!("missing object") };
        let first = cx.list_get(rows, 0);
        let second = cx.list_get(rows, 1);
        let TyView::ExTrait(_, args) = cx.view(first) else { panic!("missing principal") };
        assert_eq!(cx.list_len(args), 0);
        let TyView::ExProj { name, args_term, .. } = cx.view(second) else { panic!("missing projection") };
        assert_eq!(cx.list_len(args_term), 1);
        assert_eq!(cx.view(cx.list_get(args_term, 0)), TyView::Bool);
        for row in [first, second] {
            let view = cx.view(row);
            assert_eq!(cx.mk(view)?, row);
        }
        let ch = cx.mk(TyView::Char)?;
        let args_term = cx.mk_list(&[ch])?;
        let rebuilt = cx.rebuild_view(second, TyView::ExProj { trait_, name, args_term })?;
        assert!(cx.same_region_header(second, rebuilt));
        let TyView::Dynamic(other) = cx.view(c) else { panic!("missing object") };
        assert!(!cx.same_region_header(cx.list_get(other, 1), rebuilt));
        let TyView::ExProj { args_term, .. } = cx.view(rebuilt) else { panic!("missing projection") };
        assert_eq!(cx.list_get(args_term, 0), ch);
        assert_eq!(cx.take_malformed(), None);
        Ok(())
    }

    #[test]
    fn nested_fn_and_object_columns_keep_binder_scope() -> Result<(), ResolveError> {
        use crate::ids::FnPtrHeader;
        use blaze_ty::{RegionKind, TyKind};

        let alloc = blaze_own::testing::heap().alloc();
        let mut table = PortableTys::new_in(alloc);
        let object = table.intern(PNode::Dynamic(List::EMPTY))?;
        let inner_io = table.intern_list(&[object, object, object])?;
        let inner = table.intern(PNode::FnPtr(inner_io, FnPtrHeader::RUST))?;
        let outer_io = table.intern_list(&[inner])?;
        let outer = table.intern(PNode::FnPtr(outer_io, FnPtrHeader::RUST))?;
        let mut cx = InferCtx::post_analysis_in(alloc);
        let mut path = BinderPath::new(1, alloc);
        let slots = [Region::Late { binder: 1, var: 0 }, Region::Late { binder: 2, var: 0 }, Region::Param(7)];
        let result = import_with_regions(&mut cx, table.view(), outer, &[], &slots, &Unknown, 0, None, &mut path, None)?;
        let arena = &cx.terms.cx.tys;
        let ptr = |t| {
            let TyKind::FnPtr(io, h) = arena.ty_kind(t) else { panic!("expected fn pointer") };
            assert_eq!(h.bound_vars(), 1);
            io
        };
        let outer = ptr(crate::tests::present(arena.node_at(result.0).and_then(|n| n.as_ty())));
        let get = |l, i| crate::tests::present(arena.list_get(l, i).and_then(blaze_ty::Arg::ty));
        let inner = ptr(get(outer, 0));
        let bound = |i| {
            let TyKind::Dynamic(_, r) = arena.ty_kind(get(inner, i)) else { panic!("expected object") };
            arena.region_kind(r)
        };
        assert_eq!(bound(0), RegionKind::Bound(1, 0));
        assert_eq!(bound(1), RegionKind::Bound(0, 0));
        assert_eq!(bound(2), RegionKind::EarlyParam(7));
        // The next argument cannot capture a binder from the preceding argument.
        assert!(matches!(
            import_with_regions(&mut cx, table.view(), object, &[], &slots[..1], &Unknown, 0, None, &mut path, None),
            Err(CheckError::Malformed(Malformed::RegionColumn { why: RegionColumnWhy::Unbalanced, .. }))
        ));
        Ok(())
    }

    /// The block in `fn make<const N: u8>() { let _ = async {}; }` has unit output
    /// and empty state at every N, but its type belongs to the instantiation of `make`.
    #[test]
    fn coroutine_instances_keep_const_arguments_absent_from_their_fields() -> Result<(), ResolveError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut world = crate::fixture::Fx::new();
        let unit = world.unit();
        let byte = world.u8();
        let owner = world.func("make", 1, &[], unit, Default::default());
        world.const_param(owner, 0, byte);
        world.coroutines.push((owner, 0, unit, unit));
        let roots = [1, 2].map(|bits| {
            let value = world.ty(PNode::ConstValue { ty: byte, bits });
            let args = world.list(&[value]);
            world.ty(PNode::Coroutine { owner, ordinal: 0, args })
        });
        world.finish();
        let mut reads = Reads::new_in(&world, alloc);
        let mut source = Asked { reads: &mut reads };
        let mut cx = InferCtx::post_analysis_in(alloc);
        let [first, second] = roots.map(|root| import(&mut cx, &mut source, world.t.view(), root, &[], 0));
        let instances = [first?, second?];
        assert!(!cx.unify(instances[0], instances[1])?, "make::<1> and make::<2> have distinct futures");

        let mut ground = world.t.fork_in(alloc)?;
        for (instance, root) in instances.into_iter().zip(roots) {
            assert_eq!(export(&mut cx.exporter(), instance, &mut ground, 0), Ok(Some(root)), "write back this instance's own const argument");
        }
        Ok(())
    }

    /// `let x: (_,) = (true,);`: at an instance, the element must already be `bool`.
    /// Plant the original hole in its place; neither reading that hole nor crossing the
    /// import depth boundary may masquerade as failure to export the enclosing tuple.
    #[test]
    fn instance_import_distinguishes_an_unresolved_child_from_depth() -> Result<(), CheckError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut table = PortableTys::new_in(alloc);
        let boolean = table.intern(PNode::Bool)?;
        let elements = table.intern_list(&[boolean])?;
        let tuple = table.intern(PNode::Tuple(elements))?;
        let hole = table.intern(PNode::Infer)?;
        let elements = table.intern_list(&[hole])?;
        let unfilled = table.intern(PNode::Tuple(elements))?;
        let mut cx = InferCtx::post_analysis_in(alloc);

        let value = import(&mut cx, &mut NoClosures, table.view(), tuple, &[], MAX_DEPTH - 1)?;
        assert_eq!(export(&mut cx.exporter(), value, &mut table, 0), Ok(Some(tuple)));
        assert_eq!(
            import(&mut cx, &mut NoClosures, table.view(), unfilled, &[], 0),
            Err(CheckError::Malformed(Malformed::InstanceImportInfer { node: hole })),
        );
        assert_eq!(
            import(&mut cx, &mut NoClosures, table.view(), tuple, &[], MAX_DEPTH),
            Err(CheckError::Limit(Limit::InstanceImportDepth { node: boolean, depth: MAX_DEPTH + 1, limit: MAX_DEPTH })),
        );
        let TyView::Tuple(children) = cx.view(value) else { panic!("a tuple was imported") };
        let child = cx.list_get(children, 0);
        assert_eq!(
            export(&mut cx.exporter(), value, &mut table, MAX_DEPTH),
            Err(CheckError::Limit(Limit::InstanceExportDepth { node: child, depth: MAX_DEPTH + 1, limit: MAX_DEPTH })),
        );
        Ok(())
    }

    #[test]
    fn ground_export_carries_record_names_into_a_fresh_table() -> Result<(), CheckError> {
        use crate::ids::{Name, RecordSchema};

        let alloc = blaze_own::testing::heap().alloc();
        let mut source = PortableTys::new_in(alloc);
        let names = [Name::of("field")];
        let schema = RecordSchema::of_sorted_names(&names);
        assert_eq!(source.register_record_schema(schema, &names), Ok(()));
        let boolean = source.intern(PNode::Bool)?;
        let fields = source.intern_list(&[boolean])?;
        let record = source.intern_record_with_defaults(schema, fields, 7)?;
        let mut cx = InferCtx::post_analysis_in(alloc);
        let value = import(&mut cx, &mut NoClosures, source.view(), record, &[], 0)?;
        let mut ground = PortableTys::new_in(alloc);
        let Some(exported) = export(&mut cx.exporter(), value, &mut ground, 0)? else { panic!("ground record") };
        assert_eq!(ground.view().record_names(schema), Some(&names[..]));
        assert_eq!(ground.view().record_defaults_tag(exported), 7);
        Ok(())
    }

    #[test]
    fn normalize_projection_and_resolve_instance_preserve_record_defaults_tag() -> Result<(), ResolveError> {
        use crate::ids::{Name, RecordSchema};

        const TAG_A: u64 = 0xAAAA_1111_2222_3333;
        const TAG_B: u64 = 0xBBBB_4444_5555_6666;

        let alloc = blaze_own::testing::heap().alloc();
        let mut world = crate::fixture::Fx::new();
        let u8_t = world.u8();
        let usize_t = world.usize();
        let unit = world.unit();
        let schema = RecordSchema::of_sorted_names(&[Name::of("buf")]);
        assert_eq!(world.t.register_record_schema(schema, &[Name::of("buf")]), Ok(()));

        // `trait Assoc { type Out; }`
        let assoc_tr = world.tr("Assoc", 1, Default::default(), &["Out"]);
        let carrier_a = world.strukt("CarrierA", 1, &[]);
        world.const_param(carrier_a, 0, usize_t);
        let carrier_b = world.strukt("CarrierB", 1, &[]);
        world.const_param(carrier_b, 0, usize_t);
        let carrier_plain = world.strukt("CarrierPlain", 1, &[]);
        world.const_param(carrier_plain, 0, usize_t);

        let n_param = world.ty(PNode::ConstParam(0));
        let arr_n = world.ty(PNode::Array(u8_t, n_param));
        let rec_fields_n = world.list(&[arr_n]);
        let rec_n_a = world.t.intern_record_with_defaults(schema, rec_fields_n, TAG_A)?;
        let rec_n_b = world.t.intern_record_with_defaults(schema, rec_fields_n, TAG_B)?;
        let rec_n_plain = world.t.intern_record_with_defaults(schema, rec_fields_n, 0)?;

        let self_a = crate::fixture::Fx::adt(&mut world, carrier_a, &[n_param]);
        let imp_a = world.imp("impl_assoc_a", 1, self_a, Some((assoc_tr, &[])), &[("Out", rec_n_a)], Default::default());
        world.const_param(imp_a, 0, usize_t);

        let self_b = crate::fixture::Fx::adt(&mut world, carrier_b, &[n_param]);
        let imp_b = world.imp("impl_assoc_b", 1, self_b, Some((assoc_tr, &[])), &[("Out", rec_n_b)], Default::default());
        world.const_param(imp_b, 0, usize_t);

        let self_plain = crate::fixture::Fx::adt(&mut world, carrier_plain, &[n_param]);
        let imp_plain = world.imp("impl_assoc_plain", 1, self_plain, Some((assoc_tr, &[])), &[("Out", rec_n_plain)], Default::default());
        world.const_param(imp_plain, 0, usize_t);

        // `trait Take { fn take(self); }` with `impl<T> Take for Wrap<T>`.
        let take_tr = world.tr("Take", 1, Default::default(), &[]);
        let trait_take = world.trait_fn(take_tr, "take", true, &[], unit);
        let wrap = world.strukt("Wrap", 1, &[]);
        let t_param = world.param(0);
        let wrap_t = crate::fixture::Fx::adt(&mut world, wrap, &[t_param]);
        let imp_wrap = world.imp("impl_take_wrap", 1, wrap_t, Some((take_tr, &[])), &[], Default::default());
        let impl_take = world.impl_fn(imp_wrap, "take", true, &[], unit);

        world.finish();

        let mut ground = world.t.fork_in(alloc)?;
        let c4 = ground.intern(PNode::ConstValue { ty: usize_t, bits: 4 })?;
        let c4_list = ground.intern_list(&[c4])?;
        let arg_a = ground.intern(PNode::Adt(carrier_a, c4_list))?;
        let arg_b = ground.intern(PNode::Adt(carrier_b, c4_list))?;
        let arg_plain = ground.intern(PNode::Adt(carrier_plain, c4_list))?;

        // 1) `normalize_projection` preserves distinct tags and keeps plain records untagged (0).
        let Some(out_a) = normalize_projection(&world, assoc_tr, Name::of("Out"), &[arg_a], &mut ground, alloc)?
        else { panic!("ground Out A") };
        let Some(out_b) = normalize_projection(&world, assoc_tr, Name::of("Out"), &[arg_b], &mut ground, alloc)?
        else { panic!("ground Out B") };
        let Some(out_plain) = normalize_projection(&world, assoc_tr, Name::of("Out"), &[arg_plain], &mut ground, alloc)?
        else { panic!("ground Out plain") };

        assert_eq!(ground.view().record_defaults_tag(out_a), TAG_A, "normalize_projection must preserve TAG_A");
        assert_eq!(ground.view().record_defaults_tag(out_b), TAG_B, "normalize_projection must preserve TAG_B");
        assert_eq!(ground.view().record_defaults_tag(out_plain), 0, "plain record without defaults must remain untagged (0)");
        assert_ne!(out_a, out_b, "distinct defaults tags must export to distinct PTy nodes");
        assert_ne!(out_a, out_plain, "tagged and plain records must export to distinct PTy nodes");

        // 2) `resolve_instance` preserves defaults_tag when exporting impl arguments.
        for (rec_ty, expected_tag, label) in [(out_a, TAG_A, "TAG_A"), (out_b, TAG_B, "TAG_B"), (out_plain, 0, "plain")] {
            let wrap_args = ground.intern_list(&[rec_ty])?;
            let wrap_rec = ground.intern(PNode::Adt(wrap, wrap_args))?;
            let call_args = ground.intern_list(&[wrap_rec])?;
            let resolved = resolve_instance(&world, trait_take, call_args, &mut ground, alloc)?;
            assert_eq!(resolved.item, impl_take, "{label}: resolved impl method");
            let impl_arg = ground.view().list(resolved.args)?[0];
            assert_eq!(ground.view().record_defaults_tag(impl_arg), expected_tag, "resolve_instance must preserve {label}");
        }
        Ok(())
    }
}
