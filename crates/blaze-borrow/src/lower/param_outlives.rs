//! A caller's own type parameter under a callee's `T: 'a` (static-param-gap-1).
//!
//! THE CAUSE (found by reading; lib.rs `Lower::call_done` and generic_call.rs as of
//! br3-br4-calls-1): a type parameter `U` of the body has no origin position (`npos` of
//! `PNode::Param` is 0). So `need(u)` with `fn need<T: 'static>(t: T)` inside
//! `fn caller<U>(u: U)` has no generic origins, `call_done`'s first block takes
//! `call_by_signature`, which never reads [`crate::lower::CallBounds`], and the call is accepted
//! where the Reference ("Trait and lifetime bounds") requires `U: 'static` and rustc says
//! E0310. In `call_by_generic_signature` the same argument was refused (`CallOutlivesUnread`),
//! never related.
//!
//! THE RULE: a type parameter `U` of the body outlives exactly what the body may assume of it:
//! its declared `U: 'r` (the body's own [`crate::lower::CallBounds::outlives`], since D148 read from
//! its head's region facts, `RegionFacts::outlives` with the subject from its clause, so the
//! region is in the one numbering its signature column uses) and the bounds its
//! signature's types imply (`&'x U` in an input or the output is well formed only when
//! `U: 'x`: the Reference, "Implied bounds"); `'static` outlives it. That is a placeholder
//! origin `ρ_U`, made when first needed, with those relations `known`: the same table the
//! body's lifetime parameters are checked by. A callee's `T: 'a` over an argument holding `U`
//! is then `subset(ρ_U, 'a)`, and the flow's own check (`UnprovenOutlives`, blaze-flow
//! loans.rs) finds a `ρ_U: 'r` the known table does not hold, at the call, directly
//! (`'static`) or through what `'a` flows into (a caller lifetime it is returned in).
//!
//! WHAT IS READ:
//! - declared `U: 'r` and concrete structural `T: 'r` clauses on the body owner,
//! - explicit & transitive supertrait outlives from declared trait bounds (`U: Any` -> `U: 'static`,
//!   `U: Sub<'a>` -> `U: 'a`, compound `Box<U>: Any` -> `U: 'static`, and trait parameter bounds
//!   `U: Tr<'a, V>` where `trait Tr<'x, X: 'x>` -> `V: 'a`),
//! - RFC 1214 implied bounds from signature inputs/output: references (`&'x U`), ADTs (declared
//!   outlives, supertrait outlives, and transitive struct fields, plus owner `ExProj` alias
//!   equalities), `fn` pointers (`&'a fn(U) -> V`, `fn(&'a U)`, skipping `for<'x>` binders),
//!   and `dyn` trait object predicates (`dyn Tr<'a, U, Assoc = &'a V>`, never spuriously
//!   propagating an outer `&'a dyn ...` into predicate parameters).
//!
//! WHAT REMAINS CONSERVATIVELY UNSURE ([`ParamOrigin::certain`] false; blaze-ladder borrows.rs
//! maps an unproven outlives on it to `Form::ParamOutlivesUnread`): a trait bound whose trait's
//! supertraits might imply additional outlives not yet filed, a container whose region facts
//! were not read (`unread_below`), a body whose bounds were not filed, or an unnormalized alias /
//! opaque / closure / coroutine whose hidden implied bounds are not read. Any bound that IS read
//! is strictly additive and sound: invalid outlives still fail `UnprovenOutlives`.

use blaze_flow::flow::Origin;
use blaze_flow::ScratchVec;
use blaze_own::{BTreeMap, BTreeSet};
use blaze_typeck::region_facts::{ClauseView, Outlives, RegionFacts, UnreadWhy};
use blaze_typeck::regions::{NotKnown, Region, Unknown, region_arity};
use blaze_typeck::{ExprId, ItemKey, List, Name, PNode, PTy, PTys};
use core::alloc::Allocator;
use core::hash::{Hash, Hasher};

use crate::lower::{CallBounds, Facts, Form, Lower, MOST_POSITIONS, OutlivesType, Plant, Refusal, SigLife, TyD};
use crate::relate::StructuralHash;

pub use blaze_typeck::borrow_air::ParamOrigin;

/// Body types index the laid signature. Once an equality is followed both
/// the type and its region column come from the owner's clause instead.
#[derive(Clone, Copy)]
enum ArgumentSlots<'a> {
    Body(u32),
    Clause(&'a [Region]),
}

impl ArgumentSlots<'_> {
    fn skip(self, count: u32) -> Option<Self> {
        match self {
            Self::Body(at) => at.checked_add(count).map(Self::Body),
            Self::Clause(rs) => {
                let Ok(n) = usize::try_from(count) else { return None };
                rs.get(n..).map(Self::Clause)
            }
        }
    }
}

/// Read bounds in discovery order per parameter. Precomputed facts retain their
/// multiplicity, while additional walks only contribute previously unseen pairs.
pub(super) struct ParamBounds<A: Allocator> {
    by_param: BTreeMap<u32, ScratchVec<Origin, A>, A>,
    seen: BTreeSet<(u32, Origin), A>,
    declared: Option<BTreeMap<u32, ScratchVec<Region, A>, A>>,
    projections: core::cell::OnceCell<BTreeMap<(ItemKey, Name, u32), ProjectionGroup<A>, A>>,
}

/// Rigid inputs use the complete region key. A clause that binds an input
/// lifetime must still be unified against the actual slots in grain.rs.
pub(super) struct ProjectionGroup<A: Allocator> {
    // Each erased argument class is identified by its first clause row.
    shapes: BTreeMap<u64, ScratchVec<(List, usize), A>, A>,
    rows: BTreeMap<(usize, Option<u64>), ScratchVec<usize, A>, A>,
    // Before comparing argument types, implied bounds validate each plain
    // column and, at the first valid one, the body's slot range. Keep that
    // refusal order even for columns the structural index rules out.
    plain_before_error: bool,
    error: Option<Form>,
}

fn region_key(regions: impl Iterator<Item = Option<Region>>) -> u64 {
    let mut h = StructuralHash::new();
    for r in regions {
        r.hash(&mut h);
    }
    h.finish()
}

impl<A: Allocator + Copy> ProjectionGroup<A> {
    fn class(&self, hash: u64, heads: PTys<'_>, tys: PTys<'_>, args: &[PTy]) -> Option<usize> {
        for &(list, first) in self.shapes.get(&hash)?.iter() {
            // Only readable lists enter the index.
            let Ok(other) = heads.list(list) else { return None };
            if other.len() == args.len() && args.iter().zip(other).all(|(&a, &b)| erased_pty_eq(tys, a, heads, b)) {
                return Some(first);
            }
        }
        None
    }

    fn add(&mut self, tys: PTys<'_>, args: List, cv: ClauseView<'_>, row: usize, alloc: A) {
        let inputs = cv.col.child(args.len)
            .and_then(|rhs| cv.col.as_slice().len().checked_sub(rhs.len()))
            .and_then(|n| cv.col.as_slice().get(..n));
        let types = tys.list(args);
        if cv.binders == 0 && self.error.is_none() {
            if types.is_err() {
                self.error = Some(Form::SigColumnType);
            } else if cv.col.children().checked_sub(1) != Some(args.len) || inputs.is_none() {
                self.error = Some(Form::SigUnaligned);
            } else {
                self.plain_before_error = true;
            }
        }
        let (Ok(types), Some(inputs)) = (types, inputs) else { return };
        let Some(hash) = erased_args_key(tys, types) else { return };
        let shape = match self.class(hash, tys, tys, types) {
            Some(first) => first,
            None => {
                self.shapes.entry(hash).or_insert_with(|| ScratchVec::new_in(alloc)).push((args, row));
                row
            }
        };
        let regions = if inputs.iter().any(|r| matches!(r, Region::Late { binder: 0, var } if *var < cv.binders)) {
            None
        } else {
            Some(region_key(inputs.iter().copied().map(Some)))
        };
        self.rows.entry((shape, regions)).or_insert_with(|| ScratchVec::new_in(alloc)).push(row);
    }

    fn bucket(&self, shape: usize, regions: Option<u64>) -> &[usize] {
        self.rows.get(&(shape, regions)).map_or(&[], |rows| rows.as_slice())
    }

    pub(super) fn matching(&self, tys: PTys<'_>, args: &[PTy], mine: &[Option<Region>]) -> ProjectionRows<'_> {
        let class = erased_args_key(tys, args).and_then(|hash| self.class(hash, tys, tys, args));
        let Some(shape) = class else { return ProjectionRows { exact: &[], bound: &[] } };
        ProjectionRows {
            exact: self.bucket(shape, Some(region_key(mine.iter().copied()))),
            bound: self.bucket(shape, None),
        }
    }
}

/// Merge the two disjoint buckets in the original declaration order.
pub(super) struct ProjectionRows<'a> {
    exact: &'a [usize],
    bound: &'a [usize],
}

impl Iterator for ProjectionRows<'_> {
    type Item = usize;

    fn next(&mut self) -> Option<usize> {
        let rows = match (self.exact.first(), self.bound.first()) {
            (Some(a), Some(b)) if b < a => &mut self.bound,
            (Some(_), Some(_) | None) => &mut self.exact,
            (None, Some(_)) => &mut self.bound,
            (None, None) => return None,
        };
        let current = *rows;
        let (&row, rest) = current.split_first()?;
        *rows = rest;
        Some(row)
    }
}

impl<A: Allocator + Copy> ParamBounds<A> {
    pub(super) fn new_in(alloc: A) -> Self {
        Self {
            by_param: BTreeMap::new_in(alloc),
            seen: BTreeSet::new_in(alloc),
            declared: None,
            projections: core::cell::OnceCell::new(),
        }
    }

    /// Index this owner's clauses once. The structural and region checks at
    /// each use still distinguish different instances of the same projection.
    pub(super) fn projection_group(&self, views: &[ClauseView<'_>], tys: PTys<'_>, key: (ItemKey, Name, u32)) -> Option<&ProjectionGroup<A>> {
        let rows = self.projections.get_or_init(|| {
            let alloc = *self.by_param.allocator();
            let mut index = BTreeMap::new_in(alloc);
            for (i, cv) in views.iter().enumerate() {
                if let Ok(PNode::ExProj { trait_, name, args, .. }) = tys.node(cv.col.ty()) {
                    let group = index.entry((trait_, name, args.len)).or_insert_with(|| ProjectionGroup {
                        shapes: BTreeMap::new_in(alloc),
                        rows: BTreeMap::new_in(alloc),
                        plain_before_error: false,
                        error: None,
                    });
                    group.add(tys, args, *cv, i, alloc);
                }
            }
            index
        });
        rows.get(&key)
    }

    fn record(&mut self, param: u32, outer: Origin, precomputed: bool) {
        if self.seen.insert((param, outer)) || precomputed {
            let alloc = *self.by_param.allocator();
            self.by_param.entry(param).or_insert_with(|| ScratchVec::new_in(alloc)).push(outer);
        }
    }

    pub(super) fn insert(&mut self, param: u32, outer: Origin) {
        self.record(param, outer, false);
    }
}

impl<'b, 'c, F: Facts, A: Allocator + Copy, R: crate::lower::one_call::CallRule> Lower<'b, 'c, F, A, R> {
    /// The body's type parameters `t` holds (pushed to `params`; unsorted, may repeat), and
    /// whether it holds another type whose lifetimes the lowering does not count as positions:
    /// an alias, an opaque type, a closure, a coroutine, a trait object, an inference variable,
    /// an error, or a fn pointer whose parameters or result hold a reference.
    ///
    /// For a bound on the value itself, open captures only with an exact witness.
    pub(crate) fn outlives_components(&self, t: PTy, e: ExprId, params: &mut ScratchVec<u32, A>) -> Result<bool, Refusal> {
        let mut stack = crate::lower::TyStack::new(t, self.alloc);
        let mut steps = 0u32;
        while let Some(t) = stack.pop() {
            steps += 1;
            if steps > MOST_POSITIONS {
                return self.refuse(Form::Bound, e);
            }
            match self.node(t, e)? {
                PNode::Param(u) => params.push(u),
                PNode::Closure { owner, ordinal, .. } if owner == self.body.owner => {
                    let Ok(row) = usize::try_from(ordinal) else { return self.refuse(Form::Bound, e) };
                    let Some(upvars) = self.ck.closures.column::<3>().get(row) else {
                        return self.refuse(Form::Malformed, e);
                    };
                    let Some(tuple) = *upvars else { return Ok(true) };
                    stack.push(tuple);
                }
                PNode::Future(block, _, _) => {
                    if !matches!(self.expr(block)?, blaze_typeck::Expr::AsyncBlock { .. })
                        || !matches!(self.ck.coroutine_witness(block), Some(blaze_typeck::CoroutineWitness::NeedsSavedLocals | blaze_typeck::CoroutineWitness::Complete))
                    {
                        return Ok(true);
                    }
                    // The borrow of a by-reference capture is already a position of the
                    // value in npos. Its referent can additionally contain a caller parameter.
                    if <blaze_typeck::ActiveEnv as blaze_typeck::EnvRule>::PLACES {
                        for field in crate::lower::grain::capture_fields(self.ck, block) {
                            let Some(ty) = field.place_ty(self.ck) else { return self.refuse(Form::Malformed, e) };
                            stack.push(ty);
                        }
                    } else {
                        for field in crate::lower::grain::whole_fields(self.ck, block) {
                            let Some(ty) = field.place_ty(self.ck) else { return self.refuse(Form::Malformed, e) };
                            stack.push(ty);
                        }
                    }
                }
                // A bound on the value itself (`g::<impl Sized>(h(&s))`, `T: 'static`): an
                // opaque type's captured lifetimes ARE its positions (`npos` counts them, the
                // hidden output's regions laid into them, RFC 1214 / the Reference, "impl
                // Trait", "Capturing"), which the bound relates as it does a reference's; its
                // type arguments are walked for the caller's parameters and for what has none.
                PNode::Opaque(_, l) | PNode::FnPtr(l, _) => stack.extend_from_slice(self.list(l, e)?),
                PNode::Alias { .. }
                | PNode::Dynamic(_)
                | PNode::Closure { .. }
                | PNode::Coroutine { .. }
                | PNode::Infer
                | PNode::Error => return Ok(true),
                PNode::FnDef(_, l) => {
                    for &x in self.list(l, e)? {
                        if self.npos(x, e)? > 0 {
                            return Ok(true);
                        }
                        stack.push(x);
                    }
                }
                PNode::Ref(_, i) | PNode::OutRef(i) | PNode::Ptr(_, i) | PNode::Slice(i) | PNode::Pat(i, _) | PNode::Array(i, _) => stack.push(i),
                PNode::Tuple(l) | PNode::Record(_, l) | PNode::Union(l) | PNode::Adt(_, l) => stack.extend_from_slice(self.list(l, e)?),
                PNode::Bool
                | PNode::Char
                | PNode::Int(_)
                | PNode::Uint(_)
                | PNode::Float(_)
                | PNode::Str
                | PNode::Never
                | PNode::ConstValue { .. }
                | PNode::ConstParam(_)
                | PNode::ExTrait(_, _)
                | PNode::ExProj { .. }
                | PNode::ExAuto(_)
                | PNode::Foreign(_) => {}
            }
        }
        Ok(false)
    }

    /// The bounds the body's signature type `t` (an input's or the output's, its positions
    /// from `self.origs[start]`, as `signature` laid them) implies on the body's type
    /// parameters: `U` under a reference at position `at` outlives that reference's
    /// placeholder. Called by `signature` once per input and for the output, before any
    /// `ρ_U` is made. Mirrors `ref_ranges`' walk and position count.
    pub(crate) fn sig_param_bounds(&mut self, t: TyD, start: u32, e: ExprId) -> Result<(), Refusal> {
        // (type, its first position, the position of the nearest enclosing reference or
        // `u32::MAX`, under an ADT with lifetimes)
        let mut stack: crate::lower::SmallStack<(PTy, u32, u32, bool), 16, A> = crate::lower::SmallStack::new_in(self.alloc);
        if t.wrap.is_some() {
            stack.push((t.ty, 1, 0, false));
        } else {
            stack.push((t.ty, 0, u32::MAX, false));
        }
        let mut steps = 0u32;
        while let Some((t, at, under, in_adt)) = stack.pop() {
            steps += 1;
            if steps > MOST_POSITIONS {
                return self.refuse(Form::Bound, e);
            }
            match self.node(t, e)? {
                PNode::Param(u) => {
                    if in_adt && !self.implied_given {
                        self.param_unsure.insert(u);
                    }
                    // RFC 1214: `&'a Adt<'w, 's, D, F>` unconditionally implies `D: 'a` even
                    // when `Facts::implied_bounds()` returned `None` (e.g. because `Adt` or
                    // another signature type contains an unnormalized `PNode::Alias`). Keeping
                    // `param_unsure` preserves refusal on unproven bounds from the ADT itself.
                    if under != u32::MAX {
                        let Some(ix) = start.checked_add(under) else { return self.refuse(Form::Bound, e) };
                        let Ok(ix) = usize::try_from(ix) else { return self.refuse(Form::Bound, e) };
                        let Some(&outer) = self.origs.get(ix) else { return self.refuse(Form::SigUnaligned, e) };
                        if self.inner_bound_origs.binary_search(&outer).is_err() {
                            self.param_implied.insert(u, outer);
                        }
                    }
                }
                PNode::Ref(_, i) | PNode::OutRef(i) => {
                    // Never let a higher-ranked binder (`for<'x> fn(&'x U)` or
                    // `dyn for<'x> Fn(&'x U)`) overwrite an outer free reference or imply `U: 'x`.
                    let Some(ix) = start.checked_add(at) else { return self.refuse(Form::Bound, e) };
                    let Ok(ix) = usize::try_from(ix) else { return self.refuse(Form::Bound, e) };
                    let Some(o) = self.origs.get(ix) else { return self.refuse(Form::SigUnaligned, e) };
                    let next_under = if self.inner_bound_origs.binary_search(o).is_err() { at } else { under };
                    let Some(child) = at.checked_add(1) else { return self.refuse(Form::Bound, e) };
                    stack.push((i, child, next_under, in_adt));
                }
                PNode::Ptr(_, i) | PNode::Slice(i) | PNode::Pat(i, _) | PNode::Array(i, _) => stack.push((i, at, under, in_adt)),
                PNode::Tuple(l) | PNode::Record(_, l) | PNode::Union(l) | PNode::FnPtr(l, _) => {
                    // RFC 1214: `fn(A) -> B` outlives components are `A` and `B` (`&'a fn(U) -> V`
                    // implies `U: 'a` and `V: 'a`, and `&'a for<'x> fn(&'x U)` implies `U: 'a` while
                    // skipping `'x` via `inner_bound_origs`).
                    let mut off = at;
                    for &x in self.list(l, e)? {
                        stack.push((x, off, under, in_adt));
                        let Some(next) = off.checked_add(self.npos(x, e)?) else { return self.refuse(Form::Bound, e) };
                        off = next;
                    }
                }
                PNode::Adt(k, l) => {
                    let adt = self.adt_facts(k, e)?;
                    let lifetimes = adt.lifetimes;
                    // Run ADT implied-bound extraction even when `implied_given` is true: the
                    // precomputed `Facts::implied_bounds()` walks the unnormalized head signature
                    // without resolving owner `ExProj` equalities (e.g. `MutexGuard<'g, C::RawMutex, T>`
                    // under `C: RawCondvarTimed<RawMutex = R>`), whereas `adt_implied_param_bounds`
                    // resolves aliases through `regions.clauses(owner)`.
                    let Some(first) = start.checked_add(at) else { return self.refuse(Form::Bound, e) };
                    let Some(mut off) = at.checked_add(lifetimes) else { return self.refuse(Form::Bound, e) };
                    self.adt_implied_param_bounds(k, l, first, lifetimes, adt.is_enum, e)?;
                    for &x in self.list(l, e)? {
                        stack.push((x, off, under, in_adt || lifetimes > 0));
                        let Some(next) = off.checked_add(self.npos(x, e)?) else { return self.refuse(Form::Bound, e) };
                        off = next;
                    }
                }
                // RFC 1214 for `dyn Trait<'a, U, Assoc = &'b V> + 'o`:
                // - `(dyn ... + 'o): 'r` implies ONLY `'o: 'r`, NEVER `U: 'r` (reset `under = u32::MAX`).
                // - Inside the predicates themselves, non-late `&'b V` implies `V: 'b`, ADTs imply
                //   their bounds, and `ExTrait(tr, args)` implies `tr`'s declared non-`Self` parameter
                //   outlives (`trait Tr<'a, T: 'a>` -> `T: 'a`).
                PNode::Dynamic(l) if <R::Grain as crate::lower::grain::Grain>::SLOTS => {
                    let Some(mut off) = at.checked_add(1) else { return self.refuse(Form::Bound, e) };
                    let mut dyn_complete = true;
                    for &pred in self.list(l, e)? {
                        let pn = self.npos(pred, e)?;
                        match self.node(pred, e)? {
                            PNode::ExAuto(_) => {}
                            PNode::ExTrait(tr, args) => {
                                if let Some(tl) = self.facts.trait_lifetimes(tr) {
                                    let Some(first) = start.checked_add(off) else { return self.refuse(Form::Bound, e) };
                                    let Some(mut a_off) = off.checked_add(tl) else { return self.refuse(Form::Bound, e) };
                                    self.trait_implied_param_bounds(tr, args, first, tl, e)?;
                                    for &x in self.list(args, e)? {
                                        stack.push((x, a_off, u32::MAX, in_adt));
                                        let Some(next) = a_off.checked_add(self.npos(x, e)?) else { return self.refuse(Form::Bound, e) };
                                        a_off = next;
                                    }
                                } else {
                                    dyn_complete = false;
                                }
                            }
                            PNode::ExProj { trait_: tr, name, args, term } => {
                                if let Some(al) = self.facts.alias_lifetimes(tr, name) {
                                    let Some(mut a_off) = off.checked_add(al) else { return self.refuse(Form::Bound, e) };
                                    for &x in self.list(args, e)? {
                                        stack.push((x, a_off, u32::MAX, in_adt));
                                        let Some(next) = a_off.checked_add(self.npos(x, e)?) else { return self.refuse(Form::Bound, e) };
                                        a_off = next;
                                    }
                                    stack.push((term, a_off, u32::MAX, in_adt));
                                } else {
                                    dyn_complete = false;
                                }
                            }
                            PNode::Bool
                            | PNode::Char
                            | PNode::Int(_)
                            | PNode::Uint(_)
                            | PNode::Float(_)
                            | PNode::Str
                            | PNode::Never
                            | PNode::Ref(_, _)
                            | PNode::OutRef(_)
                            | PNode::Ptr(_, _)
                            | PNode::Slice(_)
                            | PNode::Array(_, _)
                            | PNode::Pat(_, _)
                            | PNode::Tuple(_)
                            | PNode::Record(_, _)
                            | PNode::Union(_)
                            | PNode::Adt(_, _)
                            | PNode::Opaque(_, _)
                            | PNode::FnDef(_, _)
                            | PNode::FnPtr(_, _)
                            | PNode::Closure { .. }
                            | PNode::Coroutine { .. }
                            | PNode::Future(_, _, _)
                            | PNode::Alias { .. }
                            | PNode::Dynamic(_)
                            | PNode::Param(_)
                            | PNode::ConstParam(_)
                            | PNode::ConstValue { .. }
                            | PNode::Foreign(_)
                            | PNode::Infer
                            | PNode::Error => {
                                dyn_complete = false;
                            }
                        }
                        let Some(next) = off.checked_add(pn) else { return self.refuse(Form::Bound, e) };
                        off = next;
                    }
                    if !dyn_complete && !self.implied_given {
                        self.param_all_unsure = true;
                    }
                }
                PNode::Dynamic(_) if self.implied_given => {}
                PNode::Alias { .. } => {
                    if under != u32::MAX {
                        let Some(ix) = start.checked_add(under) else { return self.refuse(Form::Bound, e) };
                        let Ok(ix) = usize::try_from(ix) else { return self.refuse(Form::Bound, e) };
                        let Some(&outer) = self.origs.get(ix) else { return self.refuse(Form::SigUnaligned, e) };
                        if self.inner_bound_origs.binary_search(&outer).is_err() {
                            let Some(first) = start.checked_add(at) else { return self.refuse(Form::Bound, e) };
                            self.push_param_outlives_of_arg(t, first, outer, e)?;
                        }
                    }
                    // What an unnormalized alias implies beyond owner `ExProj` equalities is not
                    // read: unresolved failures remain refusals.
                    self.param_all_unsure = true;
                }
                PNode::Opaque(_, _)
                | PNode::Dynamic(_)
                | PNode::Closure { .. }
                | PNode::Future(..)
                | PNode::Coroutine { .. } => {
                    // What these imply on a parameter inside them is not read: every
                    // parameter's failures become refusals.
                    self.param_all_unsure = true;
                }
                PNode::Bool
                | PNode::Char
                | PNode::Int(_)
                | PNode::Uint(_)
                | PNode::Float(_)
                | PNode::Str
                | PNode::Never
                | PNode::FnDef(_, _)
                | PNode::Infer
                | PNode::Error
                | PNode::ConstValue { .. }
                | PNode::ConstParam(_)
                | PNode::ExTrait(_, _)
                | PNode::ExProj { .. }
                | PNode::ExAuto(_)
                | PNode::Foreign(_) => {}
            }
        }
        Ok(())
    }

    /// `ρ_u`: the placeholder for what the body's type parameter `u` outlives (the module's
    /// rule), made once per body with its known relations.
    pub(crate) fn param_origin(&mut self, u: u32) -> Origin {
        if let Some(&o) = self.param_index.get(&u) {
            return o;
        }
        let o = self.b.origin(true);
        let facts: &'b F = self.facts;
        let own: Option<CallBounds<'b>> = facts.call_bounds(self.body.owner);
        let mut certain = !self.param_all_unsure && !self.param_unsure.contains(&u);
        let known = self.plant != Plant::NoKnown;
        match own {
            Some(b) => {
                if u < b.unread_below || b.trait_bounded.binary_search(&u).is_ok() {
                    certain = false;
                }
                if known {
                    // Each parameter creates its placeholder once. Consume its rows in
                    // declaration order without rescanning every other parameter's rows.
                    let alloc = self.alloc;
                    let declared = self.param_implied.declared.get_or_insert_with(|| {
                        let mut index = BTreeMap::new_in(alloc);
                        for &(subject, r) in b.outlives {
                            if let OutlivesType::Param(p) = subject {
                                index.entry(p).or_insert_with(|| ScratchVec::new_in(alloc)).push(r);
                            }
                        }
                        index
                    });
                    if let Some(rows) = declared.remove(&u) {
                        for &r in rows.iter() {
                            let x = self.universal(r);
                            self.b.known(o, x);
                        }
                    }
                }
            }
            None => certain = false,
        }
        if known {
            if let Some(bounds) = self.param_implied.by_param.get(&u) {
                for &outer in bounds.iter() {
                    self.b.known(o, outer);
                }
            }
            let st = self.universal(Region::Static);
            self.b.known(st, o);
        }
        self.param_index.insert(u, o);
        self.param_origs.push(ParamOrigin { origin: o, param: u, certain });
        o
    }

    /// Loads the signature's and impl header's RFC 1214 implied bounds from
    /// [`Facts::implied_bounds`], clearing `param_all_unsure` so per-parameter outlives checks
    /// stay certain unless [`Lower::sig_param_bounds`] encounters an unreadable position.
    pub(crate) fn load_implied_bounds(&mut self) {
        self.param_all_unsure = false;
        self.implied_given = false;
        let facts: &'b F = self.facts;
        if let Some((params, regions)) = facts.implied_bounds() {
            for &(long, short) in regions {
                let (ol, os) = (self.universal(long), self.universal(short));
                if self.plant != Plant::NoKnown {
                    self.b.known(ol, os);
                }
            }
            for &(p, r) in params {
                let o = self.universal(r);
                self.param_implied.record(p, o, true);
            }
            self.implied_given = true;
        }
    }

    fn record_components(&mut self, target: Region, regs: &[Region], params: &[u32]) {
        let ot = self.universal(target);
        if self.plant != Plant::NoKnown {
            for &r in regs {
                let origin = self.universal(r);
                self.b.known(origin, ot);
            }
        }
        for &u in params {
            self.param_implied.insert(u, ot);
        }
    }

    /// Loads the body owner's declared outlives clauses:
    /// - `'a: 'b` (`ParamsView::outlives`) into `known('a, 'b)`, and
    /// - `T: 'r` (`Outlives::Type` on concrete structural types such as `Self: 'k` where
    ///   `Self = Run<'a>`, `&'a U: 'k`, `(&'a A, &'b B): 'k`) decomposed into their RFC 1214
    ///   outlives components (`'a: 'k` into `known` and `U: 'k` into `param_implied`), never
    ///   descending into projections (`PNode::Alias`), opaques (`PNode::Opaque`), or
    ///   binder-bound regions (`Region::Late`).
    ///
    /// Propagates a typed [`Refusal`] whenever an `Outlives::Type` clause cannot be decomposed
    /// (missing clause column, unreadable arity, slot mismatch, or `MOST_POSITIONS` bound) so
    /// no declared bound is silently dropped (rule 3).
    pub(crate) fn load_declared_bounds(&mut self, sig: SigLife<'_>, e: ExprId) -> Result<(), Refusal> {
        for &(a, b) in sig.bounds() {
            let (oa, ob) = (self.universal(a), self.universal(b));
            if self.plant != Plant::NoKnown {
                self.b.known(oa, ob);
            }
        }
        let facts: &'b F = self.facts;
        let regions = facts.regions();
        let owner = self.body.owner;
        let outs = match regions.outlives(owner) {
            Ok(outs) => outs,
            Err(unread) if unread.why == UnreadWhy::NoHead => return Ok(()),
            Err(unread) => return self.refuse(Form::RegionsUnread { item: unread.item, why: unread.why }, e),
        };
        let has_type_outlives = outs.iter().any(|o| matches!(o, Outlives::Type { region, .. } if matches!(region, Region::Param(_) | Region::Static)));
        let views = match regions.clauses(owner) {
            Ok(views) => views,
            Err(unread) if !has_type_outlives && unread.why == UnreadWhy::NoHead => return Ok(()),
            Err(unread) => return self.refuse(Form::RegionsUnread { item: unread.item, why: unread.why }, e),
        };
        let tys = facts.region_tys().unwrap_or(self.tys);
        let arity = crate::lower::one_call::FactsArity { facts };
        let mut stack = ScratchVec::new_in(self.alloc);
        let mut regs = ScratchVec::new_in(self.alloc);
        let mut params = ScratchVec::new_in(self.alloc);
        if has_type_outlives {
            let index = clause_index(views, self.alloc);
            for o in outs.iter() {
                let Outlives::Type { clause, region: target } = *o else { continue };
                if !matches!(target, Region::Param(_) | Region::Static) {
                    continue;
                }
                let Some(cv) = index.get(&clause) else {
                    return self.refuse(Form::SigUnaligned, e);
                };
                if let Err(form) = decompose_type_outlives(tys, &arity, cv.col.ty(), cv.col.as_slice(), target, &mut stack, &mut regs, &mut params) {
                    return self.refuse(form, e);
                }
                if regs.is_empty() && params.is_empty() {
                    continue;
                }
                self.record_components(target, &regs, &params);
            }
        }
        // Supertrait & trait-parameter outlives from the body owner's declared trait bounds:
        // - `where D: QueryData` / `U: Any` (`Self: 'static` / transitive `Self: 'a`),
        // - compound `Self` (`where Box<U>: Any` or `where (U, &'a V): Any` -> `U: 'static`,
        //   `V: 'static`, `'a: 'static`),
        // - non-`Self` trait parameter outlives (`where U: Tr<'a, V>` where `trait Tr<'x, X: 'x>`
        //   -> `V: 'a`).
        // Additive only: unread or non-outlives supertraits leave `param_origin`'s `certain` intact.
        let mut super_regs: ScratchVec<Region, A> = ScratchVec::new_in(self.alloc);
        let mut non_self_outs: ScratchVec<(u32, Region), A> = ScratchVec::new_in(self.alloc);
        for cv in views.iter() {
            let Ok(PNode::ExTrait(tr, args_list)) = tys.node(cv.col.ty()) else { continue };
            let Ok(args) = tys.list(args_list) else { continue };
            let Some(&first) = args.first() else { continue };
            let own_lts = cv.col.own();
            super_regs.clear();
            collect_supertrait_self_outlives(regions, tys, tr, own_lts, &mut super_regs, self.alloc);
            non_self_outs.clear();
            collect_trait_non_self_param_outlives(regions, tys, tr, |r| map_free_region(r, own_lts), &mut non_self_outs, self.alloc);
            if super_regs.is_empty() && non_self_outs.is_empty() {
                continue;
            }
            // Fast path when `Self` is a bare `Param(u)` and there are no non-`Self` bounds.
            if let Ok(PNode::Param(u)) = tys.node(first) {
                for &r in super_regs.iter() {
                    let ot = self.universal(r);
                    self.param_implied.insert(u, ot);
                }
            } else if !super_regs.is_empty() {
                let Some(first_slice) = cv.col.child(0) else { return self.refuse(Form::SigUnaligned, e) };
                for &r in super_regs.iter() {
                    if decompose_type_outlives(tys, &arity, first, first_slice, r, &mut stack, &mut regs, &mut params).is_ok() {
                        self.record_components(r, &regs, &params);
                    }
                }
            }
            if !non_self_outs.is_empty() {
                if usize::try_from(cv.col.children()) != Ok(args.len()) {
                    return self.refuse(Form::SigUnaligned, e);
                }
                for &(p, r) in non_self_outs.iter() {
                    let Ok(i) = usize::try_from(p) else { return self.refuse(Form::Bound, e) };
                    let Some(&ty) = args.get(i) else { return self.refuse(Form::SigUnaligned, e) };
                    let Some(slice) = cv.col.child(p) else { return self.refuse(Form::SigUnaligned, e) };
                    if decompose_type_outlives(tys, &arity, ty, slice, r, &mut stack, &mut regs, &mut params).is_ok() {
                        self.record_components(r, &regs, &params);
                    }
                }
            }
        }
        Ok(())
    }

    /// Implied bounds from a `dyn` existential trait predicate `ExTrait(tr, args)` in the body's
    /// signature (`args` excludes erased `Self`, so trait `Param(1 + i)` maps to `args[i]`):
    /// declared `X: 'r` bounds on `tr`'s non-`Self` type parameters (e.g. `trait Tr<'a, T: 'a>`
    /// -> `dyn Tr<'a, U>` implies `U: 'a`), skipping any `inner_bound_origs` binder lifetime.
    fn trait_implied_param_bounds(
        &mut self,
        tr: ItemKey,
        args_list: List,
        lt_start: u32,
        lifetimes: u32,
        e: ExprId,
    ) -> Result<(), Refusal> {
        let args = self.list(args_list, e)?;
        if args.is_empty() {
            return Ok(());
        }
        let facts: &'b F = self.facts;
        let regions = facts.regions();
        let tys = facts.region_tys().unwrap_or(self.tys);
        let mut extracted = ScratchVec::new_in(self.alloc);
        let identity = |r: Region| match r {
            Region::Static => Some(r),
            Region::Param(i) if i < lifetimes => Some(r),
            Region::Param(_) | Region::Late { .. } => None,
        };
        collect_trait_non_self_param_outlives(regions, tys, tr, identity, &mut extracted, self.alloc);
        self.apply_implied_bounds(args, &extracted, 1, lifetimes, lt_start, e)
    }

    /// Fallback RFC 1214 implied bounds on type parameters inside an ADT `k` appearing in the
    /// body's signature when `Facts::implied_bounds()` returned `None` (e.g. because `k` or
    /// another type in the signature holds a `PNode::Alias`). Reads:
    /// 1. Declared `Outlives::Type` clauses on `k` (`struct Query<'w, 's, D: 's>`),
    /// 2. Supertrait outlives of declared `ExTrait` bounds on `k` (`struct Query<D: QueryData>`),
    /// 3. Concrete non-alias struct fields of `k` holding `&'r ...Param(p)...` (e.g.
    ///    `state: &'s QueryState<D, F>` implies `D: 's` and `F: 's`, while stopping at
    ///    `PNode::Alias`, `PNode::Opaque`, `PNode::Dynamic`, `PNode::FnPtr`, and `PNode::FnDef`).
    pub(crate) fn adt_implied_param_bounds(
        &mut self,
        adt: ItemKey,
        args_list: List,
        lt_start: u32,
        lifetimes: u32,
        is_enum: bool,
        e: ExprId,
    ) -> Result<(), Refusal> {
        let args = self.list(args_list, e)?;
        if args.is_empty() {
            return Ok(());
        }
        let facts: &'b F = self.facts;
        let mut extracted: ScratchVec<(u32, Region), A> = ScratchVec::new_in(self.alloc);
        extract_adt_param_outlives(facts, self.tys, adt, is_enum, &mut extracted, self.alloc);

        self.apply_implied_bounds(args, &extracted, 0, lifetimes, lt_start, e)
    }

    fn apply_implied_bounds(
        &mut self,
        args: &[PTy],
        extracted: &[(u32, Region)],
        first_param: u32,
        lifetimes: u32,
        lt_start: u32,
        e: ExprId,
    ) -> Result<(), Refusal> {
        if extracted.is_empty() {
            return Ok(());
        }
        let Some(mut next) = lt_start.checked_add(lifetimes) else { return self.refuse(Form::Bound, e) };
        let mut starts = ScratchVec::with_capacity_in(args.len(), self.alloc);
        for &arg in args {
            starts.push(next);
            let Some(end) = next.checked_add(self.npos(arg, e)?) else { return self.refuse(Form::Bound, e) };
            next = end;
        }
        for &(p, r) in extracted {
            let Some(offset) = p.checked_sub(first_param) else { continue };
            let Ok(i) = usize::try_from(offset) else { return self.refuse(Form::Bound, e) };
            let Some(&arg) = args.get(i) else { continue };
            let Some(&start) = starts.get(i) else { return self.refuse(Form::SigUnaligned, e) };
            let outer = match r {
                Region::Static => self.universal(Region::Static),
                Region::Param(li) if li < lifetimes => {
                    let Some(index) = lt_start.checked_add(li) else { return self.refuse(Form::Bound, e) };
                    let Ok(index) = usize::try_from(index) else { return self.refuse(Form::Bound, e) };
                    let Some(&o) = self.origs.get(index) else { return self.refuse(Form::SigUnaligned, e) };
                    if self.inner_bound_origs.binary_search(&o).is_ok() {
                        continue;
                    }
                    o
                }
                Region::Param(_) | Region::Late { .. } => continue,
            };
            self.push_param_outlives_of_arg(arg, start, outer, e)?;
        }
        Ok(())
    }

    /// Walks a body type argument `arg` structurally and records `(u, outer)` in
    /// `self.param_implied` for every caller type parameter `PNode::Param(u)`.
    /// Stops at opaques, closures, futures, dynamic trait objects, and fn pointers; resolves
    /// `PNode::Alias` through the owner's declared `ExProj` equalities (`C: Tr<Assoc = R>`)
    /// so RFC 1214 implied bounds on associated types propagate to the equated parameter.
    fn push_param_outlives_of_arg(&mut self, arg: PTy, start: u32, outer: Origin, e: ExprId) -> Result<(), Refusal> {
        let facts: &'b F = self.facts;
        let regions = facts.regions();
        let head_tys = facts.region_tys().unwrap_or(self.tys);
        let owner_views = match regions.clauses(self.body.owner) {
            Ok(v) => Some(v),
            Err(blaze_typeck::region_facts::RegionsUnread { .. }) => None,
        };
        let arity = crate::lower::one_call::FactsArity { facts };
        let mut stack: crate::lower::SmallStack<(PTy, ArgumentSlots<'_>), 16, A> = crate::lower::SmallStack::new_in(self.alloc);
        stack.push((arg, ArgumentSlots::Body(start)));
        // An equality may feed itself. Expand each distinct RHS once for this outer origin.
        let mut followed = BTreeSet::new_in(self.alloc);
        let mut steps = 0u32;
        while let Some((t, slots)) = stack.pop() {
            steps += 1;
            if steps > MOST_POSITIONS {
                return self.refuse(Form::Bound, e);
            }
            let cur_tys = match slots {
                ArgumentSlots::Body(_) => self.tys,
                ArgumentSlots::Clause(_) => head_tys,
            };
            let Ok(node) = cur_tys.node(t) else {
                return self.refuse(Form::Malformed, e);
            };
            match node {
                PNode::Param(u) => {
                    self.param_implied.insert(u, outer);
                }
                PNode::Ptr(_, i) | PNode::Slice(i) | PNode::Pat(i, _) | PNode::Array(i, _) => stack.push((i, slots)),
                PNode::Ref(_, i) | PNode::OutRef(i) => {
                    let Some(child) = slots.skip(1) else { return self.refuse(Form::SigUnaligned, e) };
                    stack.push((i, child));
                }
                PNode::Tuple(l) | PNode::Record(_, l) | PNode::Union(l) | PNode::Adt(_, l) => {
                    let Ok(own) = region_arity(t, node, &arity) else { return self.refuse(Form::UnknownAdt, e) };
                    let Some(mut children) = slots.skip(own) else { return self.refuse(Form::SigUnaligned, e) };
                    let Ok(xs) = cur_tys.list(l) else { return self.refuse(Form::Malformed, e) };
                    for &x in xs {
                        match children {
                            ArgumentSlots::Body(at) => {
                                stack.push((x, children));
                                let Some(next) = at.checked_add(self.npos(x, e)?) else { return self.refuse(Form::Bound, e) };
                                children = ArgumentSlots::Body(next);
                            }
                            ArgumentSlots::Clause(rs) => {
                                let Ok(n) = blaze_typeck::regions::slots(head_tys, x, &arity, self.alloc) else {
                                    return self.refuse(Form::SigColumnType, e);
                                };
                                let Ok(n) = usize::try_from(n) else { return self.refuse(Form::Bound, e) };
                                if n > rs.len() {
                                    return self.refuse(Form::SigUnaligned, e);
                                }
                                let (child, rest) = rs.split_at(n);
                                stack.push((x, ArgumentSlots::Clause(child)));
                                children = ArgumentSlots::Clause(rest);
                            }
                        }
                    }
                    if matches!(children, ArgumentSlots::Clause(rest) if !rest.is_empty()) {
                        return self.refuse(Form::SigUnaligned, e);
                    }
                }
                PNode::Alias { trait_, name, args } => {
                    let Some(views) = owner_views else { continue };
                    let Ok(a_args) = cur_tys.list(args) else { return self.refuse(Form::Malformed, e) };
                    let Some(group) = self.param_implied.projection_group(views, head_tys, (trait_, name, args.len)) else { continue };
                    if !group.plain_before_error {
                        if let Some(form) = group.error {
                            return self.refuse(form, e);
                        }
                        continue;
                    }
                    let (regions, origins) = match slots {
                        // The positions grain collapses the whole alias to one
                        // origin, so only an empty input key can be proved.
                        ArgumentSlots::Body(_) if !<R::Grain as crate::lower::grain::Grain>::SLOTS => (region_key(core::iter::empty()), None),
                        ArgumentSlots::Body(at) => {
                            let Some(end) = at.checked_add(self.npos(t, e)?) else { return self.refuse(Form::Bound, e) };
                            let (Ok(at), Ok(end)) = (usize::try_from(at), usize::try_from(end)) else { return self.refuse(Form::Bound, e) };
                            let Some(actual) = self.origs.get(at..end) else { return self.refuse(Form::SigUnaligned, e) };
                            // universal() appends freshly allocated origins in increasing order.
                            let hash = region_key(actual.iter().map(|o| match self.uni.binary_search_by_key(o, |pair| pair.1) {
                                Ok(i) => Some(self.uni[i].0),
                                Err(_) => None,
                            }));
                            (hash, Some(actual))
                        }
                        ArgumentSlots::Clause(rs) => (region_key(rs.iter().copied().map(Some)), None),
                    };
                    if let Some(form) = group.error {
                        return self.refuse(form, e);
                    }
                    let Some(hash) = erased_args_key(cur_tys, a_args) else { continue };
                    let Some(shape) = group.class(hash, head_tys, cur_tys, a_args) else { continue };
                    for &row in group.bucket(shape, Some(regions)) {
                        let Some(cv) = views.get(row) else { return self.refuse(Form::SigUnaligned, e) };
                        if cv.binders != 0 {
                            continue;
                        }
                        let Ok(PNode::ExProj { trait_: et, name: en, args: eargs, term }) = head_tys.node(cv.col.ty()) else {
                            continue;
                        };
                        if et != trait_ || en != name {
                            continue;
                        }
                        // The projection key is its own trait/GAT lifetimes plus
                        // every argument's slots. The final child belongs to the
                        // equality's RHS and becomes the next work item's column.
                        if cv.col.children().checked_sub(1) != Some(eargs.len) {
                            return self.refuse(Form::SigUnaligned, e);
                        }
                        let Some(rhs) = cv.col.child(eargs.len) else { return self.refuse(Form::SigUnaligned, e) };
                        let Some(end) = cv.col.as_slice().len().checked_sub(rhs.len()) else { return self.refuse(Form::SigUnaligned, e) };
                        let key = &cv.col.as_slice()[..end];
                        let same_regions = match (slots, origins) {
                            (ArgumentSlots::Body(_), None) => key.is_empty(),
                            (ArgumentSlots::Body(_), Some(actual)) => {
                                actual.len() == key.len() && actual.iter().zip(key).all(|(o, r)| self.uni_index.get(r) == Some(o))
                            }
                            (ArgumentSlots::Clause(rs), None | Some(_)) => rs == key,
                        };
                        if same_regions && !key.iter().any(|r| matches!(r, Region::Late { .. })) {
                            if followed.insert((term, rhs)) {
                                stack.push((term, ArgumentSlots::Clause(rhs)));
                            }
                        }
                    }
                }
                PNode::Bool
                | PNode::Char
                | PNode::Int(_)
                | PNode::Uint(_)
                | PNode::Float(_)
                | PNode::Str
                | PNode::Never
                | PNode::FnDef(_, _)
                | PNode::FnPtr(_, _)
                | PNode::Closure { .. }
                | PNode::Future(_, _, _)
                | PNode::Coroutine { .. }
                | PNode::Opaque(_, _)
                | PNode::Infer
                | PNode::Error
                | PNode::ConstValue { .. }
                | PNode::ConstParam(_)
                | PNode::Dynamic(_)
                | PNode::ExTrait(_, _)
                | PNode::ExProj { .. }
                | PNode::ExAuto(_)
                | PNode::Foreign(_) => {}
            }
        }
        Ok(())
    }
}

/// Index sparse clause numbers, retaining the first column for each number.
fn clause_index<'a, A: Allocator>(views: &[ClauseView<'a>], alloc: A) -> BTreeMap<u32, ClauseView<'a>, A> {
    let mut index = BTreeMap::new_in(alloc);
    for &cv in views {
        index.entry(cv.nth).or_insert(cv);
    }
    index
}

/// Supplemental bounds are additive. Read the explicit rows first and then
/// the inline right-hand regions, even when the former are unavailable.
fn supplemental_bounds<'a, A: Allocator>(
    regions: &dyn RegionFacts,
    owner: ItemKey,
    views: &[ClauseView<'a>],
    alloc: A,
    mut visit: impl FnMut(ClauseView<'a>, Region),
) {
    if let Ok(outs) = regions.outlives(owner) {
        if outs.is_empty() {
            return;
        }
        let index = clause_index(views, alloc);
        for &o in outs {
            if let Outlives::Type { clause, region } = o {
                if let Some(&cv) = index.get(&clause) {
                    visit(cv, region);
                }
            }
        }
    }
    for &cv in views {
        if let Some(target) = cv.outlives {
            visit(cv, target);
        }
    }
}

fn map_free_region(r: Region, own: &[Region]) -> Option<Region> {
    match r {
        Region::Static => Some(Region::Static),
        Region::Param(i) => own.get(usize::try_from(i).ok()?).copied().filter(|m| matches!(m, Region::Static | Region::Param(_))),
        Region::Late { .. } => None,
    }
}

/// Extracts `(param_index, outlived_region)` pairs implied on type parameters of `adt` by:
/// 1. Declared `Outlives::Type` clauses (and `ClauseView::outlives`) on `adt`,
/// 2. Supertrait outlives of declared `ExTrait` bounds on `adt`,
/// 3. Concrete non-alias struct fields of `adt` enclosing `PNode::Param(p)` under `&'r` or
///    nested structs whose own extracted bounds imply `P: 'r` (bounded iterative worklist +
///    fixed-point propagation; zero recursion).
pub(crate) fn extract_adt_param_outlives<F: Facts, A: Allocator + Copy>(
    facts: &F,
    fallback_tys: blaze_typeck::PTys<'_>,
    adt: ItemKey,
    is_enum: bool,
    extracted: &mut ScratchVec<(u32, Region), A>,
    alloc: A,
) {
    const MAX_ADT_DEPTH: u8 = 4;
    const MAX_VISITED_ADTS: usize = 16;
    const MAX_ADT_FIELDS: u32 = 64;

    struct NestedEdge<'s> {
        parent_idx: usize,
        child_idx: usize,
        args: List,
        own_slots: &'s [Region],
    }

    let regions = facts.regions();
    let tys = facts.region_tys().unwrap_or(fallback_tys);
    let arity = crate::lower::one_call::FactsArity { facts };

    let mut nodes = ScratchVec::new_in(alloc);
    let mut nested_indices = BTreeMap::new_in(alloc);
    let mut per_node: ScratchVec<ScratchVec<(u32, Region), A>, A> = ScratchVec::new_in(alloc);
    let mut edges: ScratchVec<NestedEdge<'_>, A> = ScratchVec::new_in(alloc);

    nodes.push((adt, is_enum, 0u8));
    per_node.push(ScratchVec::new_in(alloc));

    let mut stack: ScratchVec<(PTy, bool), A> = ScratchVec::new_in(alloc);
    let mut regs: ScratchVec<Region, A> = ScratchVec::new_in(alloc);
    let mut params: ScratchVec<u32, A> = ScratchVec::new_in(alloc);
    let mut super_regs: ScratchVec<Region, A> = ScratchVec::new_in(alloc);
    let mut fstack: ScratchVec<(PTy, Option<Region>), A> = ScratchVec::new_in(alloc);
    let mut fparams: ScratchVec<(u32, Region), A> = ScratchVec::new_in(alloc);
    let mut fnested: ScratchVec<(ItemKey, bool, List, &[Region]), A> = ScratchVec::new_in(alloc);

    let mut seen = BTreeSet::new_in(alloc);
    let mut idx = 0usize;
    while idx < nodes.len() {
        let Some(&(cur_adt, cur_is_enum, depth)) = nodes.get(idx) else { break };
        let mut cur_out: ScratchVec<(u32, Region), A> = ScratchVec::new_in(alloc);

        if let Ok(views) = regions.clauses(cur_adt) {
            supplemental_bounds(regions, cur_adt, views, alloc, |cv, target| {
                if matches!(target, Region::Param(_) | Region::Static)
                    && decompose_type_outlives(tys, &arity, cv.col.ty(), cv.col.as_slice(), target, &mut stack, &mut regs, &mut params).is_ok()
                {
                    for &p in params.iter() {
                        if seen.insert((idx, p, target)) {
                            cur_out.push((p, target));
                        }
                    }
                }
            });
            for cv in views {
                let Ok(PNode::ExTrait(tr, list)) = tys.node(cv.col.ty()) else { continue };
                let Ok(args) = tys.list(list) else { continue };
                let Some(&first) = args.first() else { continue };
                let Ok(PNode::Param(p)) = tys.node(first) else { continue };
                super_regs.clear();
                collect_supertrait_self_outlives(regions, tys, tr, cv.col.own(), &mut super_regs, alloc);
                for &r in super_regs.iter() {
                    if seen.insert((idx, p, r)) {
                        cur_out.push((p, r));
                    }
                }
            }
        }

        let fields = if cur_is_enum { None } else { facts.field_count(cur_adt, 0) };
        if let Some(nfields) = fields.filter(|&n| n <= MAX_ADT_FIELDS) {
            let record_nested = depth + 1 < MAX_ADT_DEPTH;
            for fi in 0..nfields {
                let Ok(col) = regions.field(cur_adt, 0, fi) else { continue };
                fparams.clear();
                fnested.clear();
                if walk_column(tys, &arity, col.ty(), col.as_slice(), None, &mut fstack, |node, own, under| {
                    if let (PNode::Param(p), Some(r)) = (node, under) {
                        fparams.push((p, r));
                    }
                    if let (true, PNode::Adt(k, args)) = (record_nested, node) {
                        if tys.list(args).map_or(false, |xs| !xs.is_empty()) {
                            if let Some(af) = facts.adt(k) {
                                fnested.push((k, af.is_enum, args, own));
                            }
                        }
                    }
                    // Do not carry an enclosing reference across a projection or binder.
                    if matches!(node, PNode::Ref(..) | PNode::OutRef(_)) {
                        own.first().copied().filter(|r| matches!(r, Region::Param(_) | Region::Static)).or(under)
                    } else if matches!(node, PNode::FnDef(..) | PNode::FnPtr(..) | PNode::Opaque(..)
                        | PNode::Alias { .. } | PNode::Dynamic(_) | PNode::ExTrait(..) | PNode::ExProj { .. })
                    {
                        None
                    } else {
                        under
                    }
                }).is_ok()
                {
                    for &pair in fparams.iter() {
                        if seen.insert((idx, pair.0, pair.1)) {
                            cur_out.push(pair);
                        }
                    }
                    for &(inner_adt, inner_is_enum, args, own_slots) in fnested.iter() {
                        let child_idx = if inner_adt == adt {
                            0
                        } else if let Some(&pos) = nested_indices.get(&inner_adt) {
                            pos
                        } else if nodes.len() < MAX_VISITED_ADTS {
                            let pos = nodes.len();
                            let _ = nested_indices.insert(inner_adt, pos);
                            nodes.push((inner_adt, inner_is_enum, depth + 1));
                            per_node.push(ScratchVec::new_in(alloc));
                            pos
                        } else {
                            continue;
                        };
                        edges.push(NestedEdge { parent_idx: idx, child_idx, args, own_slots });
                    }
                }
            }
        }

        if let Some(slot) = per_node.get_mut(idx) {
            *slot = cur_out;
        }
        idx += 1;
    }

    // Bounded bottom-up fixed-point propagation over discovered nested struct edges.
    let mut additions: ScratchVec<(u32, Region), A> = ScratchVec::new_in(alloc);
    for _ in 0..MAX_ADT_DEPTH {
        let mut changed = false;
        for edge in edges.iter() {
            let Ok(xs) = tys.list(edge.args) else { continue };
            additions.clear();
            if let Some(child_out) = per_node.get(edge.child_idx) {
                for &(ip, ir) in child_out.iter() {
                    let Some(&arg) = usize::try_from(ip).ok().and_then(|i| xs.get(i)) else { continue };
                    if let Some(mr) = map_free_region(ir, edge.own_slots) {
                        push_structural_params(tys, arg, mr, &mut additions);
                    }
                }
            }
            if let Some(parent_out) = per_node.get_mut(edge.parent_idx) {
                for &pair in additions.iter() {
                    if seen.insert((edge.parent_idx, pair.0, pair.1)) {
                        parent_out.push(pair);
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }

    if let Some(root_out) = per_node.first() {
        if extracted.is_empty() {
            extracted.extend_from_slice(root_out);
            return;
        }
        let mut existing = BTreeSet::new_in(alloc);
        for &pair in extracted.iter() {
            existing.insert(pair);
        }
        for &pair in root_out.iter() {
            if existing.insert(pair) {
                extracted.push(pair);
            }
        }
    }
}

const MAX_EQ_STACK: usize = 64;

/// Hashing and comparison read the same bounded stream of node payloads.
/// node_shape clears table-local handles but keeps list lengths and const bits.
struct ErasedNodes {
    stack: [(PTy, u32); MAX_EQ_STACK],
    len: usize,
    remaining: u32,
}

impl ErasedNodes {
    fn new(root: PTy) -> Self {
        Self { stack: [(root, 0); MAX_EQ_STACK], len: 1, remaining: MOST_POSITIONS }
    }

    // Push ExProj's term before its arguments to preserve the stack limit.
    fn children(node: PNode) -> (Option<PTy>, Option<PTy>, Option<List>) {
        match node {
            PNode::Ref(_, t) | PNode::Ptr(_, t) | PNode::OutRef(t) | PNode::Slice(t)
            | PNode::ConstValue { ty: t, .. } => (Some(t), None, None),
            PNode::Array(x, y) | PNode::Future(_, x, y) => (Some(x), Some(y), None),
            PNode::Pat(t, l) | PNode::ExProj { term: t, args: l, .. } => (Some(t), None, Some(l)),
            PNode::Tuple(l) | PNode::Record(_, l) | PNode::Union(l) | PNode::Dynamic(l)
            | PNode::Adt(_, l) | PNode::Opaque(_, l) | PNode::FnDef(_, l) | PNode::ExTrait(_, l)
            | PNode::FnPtr(l, _) | PNode::Alias { args: l, .. } | PNode::Closure { args: l, .. }
            | PNode::Coroutine { args: l, .. } => (None, None, Some(l)),
            PNode::Bool | PNode::Char | PNode::Str | PNode::Never | PNode::Int(_) | PNode::Uint(_)
            | PNode::Float(_) | PNode::Param(_) | PNode::ConstParam(_) | PNode::Foreign(_)
            | PNode::ExAuto(_) | PNode::Infer | PNode::Error => (None, None, None),
        }
    }

    /// Called only with pending nodes. None means the comparison cannot succeed.
    fn step(&mut self, tys: PTys<'_>) -> Option<PNode> {
        const MAX_EQ_DEPTH: u32 = 16;
        self.remaining = self.remaining.checked_sub(1)?;
        self.len = self.len.checked_sub(1)?;
        let &(ty, depth) = self.stack.get(self.len)?;
        if depth > MAX_EQ_DEPTH {
            return None;
        }
        let Ok(node) = tys.node(ty) else { return None };
        if matches!(node, PNode::Infer | PNode::Error) {
            return None;
        }
        let (a, b, list) = Self::children(node);
        for child in [a, b].into_iter().flatten() {
            *self.stack.get_mut(self.len)? = (child, depth + 1);
            self.len += 1;
        }
        if let Some(list) = list {
            let Ok(xs) = tys.list(list) else { return None };
            if xs.len() > MAX_EQ_STACK - self.len {
                return None;
            }
            for &x in xs {
                self.stack[self.len] = (x, depth + 1);
                self.len += 1;
            }
        }
        Some(blaze_typeck::node_shape(node))
    }
}

fn erased_args_key(tys: PTys<'_>, args: &[PTy]) -> Option<u64> {
    let mut h = StructuralHash::new();
    for &arg in args {
        let mut nodes = ErasedNodes::new(arg);
        while nodes.len != 0 {
            nodes.step(tys)?.hash(&mut h);
        }
    }
    Some(h.finish())
}

/// Exact cross-table comparison, including const children, even on a hash collision.
pub(super) fn erased_pty_eq(tys_a: PTys<'_>, a: PTy, tys_b: PTys<'_>, b: PTy) -> bool {
    let mut left = ErasedNodes::new(a);
    let mut right = ErasedNodes::new(b);
    while left.len != 0 {
        let (Some(x), Some(y)) = (left.step(tys_a), right.step(tys_b)) else { return false };
        if x != y {
            return false;
        }
    }
    right.len == 0
}

const MAX_TRAIT_LTS: usize = 16;
const MAX_SUPERTRAITS: usize = 64;

/// Walks `trait_` and its transitive supertraits (`Self: SuperTr<...>`) in `regions`, collecting
/// every free region (`Region::Static` or `Region::Param(_)`) that `Self` (`PNode::Param(0)`) is
/// declared to outlive, instantiated into the caller's region numbering via `own_lts`.
pub(crate) fn collect_supertrait_self_outlives<A: Allocator + Copy>(
    regions: &dyn blaze_typeck::region_facts::RegionFacts,
    tys: blaze_typeck::PTys<'_>,
    trait_: ItemKey,
    own_lts: &[Region],
    out: &mut ScratchVec<Region, A>,
    alloc: A,
) {
    type LtMap = [Option<Region>; MAX_TRAIT_LTS];
    let map_region = |r: Region, map: &LtMap, len: usize| -> Option<Region> {
        match r {
            Region::Static => Some(Region::Static),
            Region::Param(i) => {
                usize::try_from(i)
                    .ok()
                    .filter(|&idx| idx < len)
                    .and_then(|idx| map.get(idx).copied().flatten())
            }
            Region::Late { .. } => None,
        }
    };
    let mut init_map: LtMap = [None; MAX_TRAIT_LTS];
    let init_len = own_lts.len().min(MAX_TRAIT_LTS);
    for (slot, &r) in init_map.iter_mut().zip(own_lts.iter()) {
        *slot = match r {
            Region::Static | Region::Param(_) => Some(r),
            Region::Late { .. } => None,
        };
    }

    let mut queue: ScratchVec<(ItemKey, LtMap, usize), A> = ScratchVec::new_in(alloc);
    let mut visited = BTreeSet::new_in(alloc);
    let mut seen = BTreeSet::new_in(alloc);
    for &r in out.iter() {
        seen.insert(r);
    }
    queue.push((trait_, init_map, init_len));
    visited.insert((trait_, init_map, init_len));

    let mut head = 0usize;
    while head < queue.len() {
        let (cur_tr, cur_map, cur_len) = queue[head];
        head += 1;
        let Ok(cur_views) = regions.clauses(cur_tr) else { continue };
        supplemental_bounds(regions, cur_tr, cur_views, alloc, |cv, target| {
            if matches!(tys.node(cv.col.ty()), Ok(PNode::Param(0))) {
                if let Some(mapped) = map_region(target, &cur_map, cur_len).filter(|&r| seen.insert(r)) {
                    out.push(mapped);
                }
            }
        });
        for scv in cur_views.iter() {
            if visited.len() >= MAX_SUPERTRAITS {
                break;
            }
            let Ok(PNode::ExTrait(super_tr, super_args_list)) = tys.node(scv.col.ty()) else { continue };
            if super_tr == cur_tr {
                continue;
            }
            let Ok(super_args) = tys.list(super_args_list) else { continue };
            let Some(&s0) = super_args.first() else { continue };
            if !matches!(tys.node(s0), Ok(PNode::Param(0))) {
                continue;
            }
            let super_own = scv.col.own();
            let next_len = super_own.len().min(MAX_TRAIT_LTS);
            let mut next_map: LtMap = [None; MAX_TRAIT_LTS];
            for (slot, &r) in next_map.iter_mut().zip(super_own.iter()) {
                *slot = map_region(r, &cur_map, cur_len);
            }
            let entry = (super_tr, next_map, next_len);
            if visited.insert(entry) {
                queue.push(entry);
            }
        }
    }
}

/// Collects declared `(param_index, mapped_region)` outlives bounds on non-`Self` (`Param(p)`
/// with `p >= 1`) type parameters of `trait_` (e.g. `trait Tr<'x, X: 'x>` -> `(1, own_lts[0])`),
/// reading both `regions.outlives(trait_)` and `ClauseView::outlives`.
fn collect_trait_non_self_param_outlives<A: Allocator + Copy>(
    regions: &dyn RegionFacts,
    tys: PTys<'_>,
    trait_: ItemKey,
    map: impl Fn(Region) -> Option<Region>,
    out: &mut ScratchVec<(u32, Region), A>,
    alloc: A,
) {
    let Ok(views) = regions.clauses(trait_) else { return };
    let mut seen = BTreeSet::new_in(alloc);
    supplemental_bounds(regions, trait_, views, alloc, |cv, target| {
        let Ok(PNode::Param(p)) = tys.node(cv.col.ty()) else { return };
        let Some(mapped) = map(target) else { return };
        if p >= 1 && seen.insert((p, mapped)) {
            out.push((p, mapped));
        }
    });
}

/// Collects every `PNode::Param(p)` occurring structurally inside `root` (stopping at `Alias`,
/// `Opaque`, `Dynamic`, `FnPtr`, and `FnDef`) into `out` paired with `region`.
fn push_structural_params<A: Allocator>(
    tys: PTys<'_>,
    root: PTy,
    region: Region,
    out: &mut ScratchVec<(u32, Region), A>,
) {
    let mut stack = [PTy(0); 32];
    stack[0] = root;
    let mut sp = 1usize;
    let mut steps = 0u32;
    while let Some(top) = sp.checked_sub(1) {
        sp = top;
        steps = steps.saturating_add(1);
        if steps > 128 {
            return;
        }
        let Some(&t) = stack.get(top) else { return };
        let Ok(node) = tys.node(t) else { continue };
        match node {
            PNode::Param(p) => out.push((p, region)),
            PNode::Ref(_, c) | PNode::OutRef(c) | PNode::Ptr(_, c) | PNode::Slice(c) | PNode::Array(c, _) | PNode::Pat(c, _) => {
                if let Some(slot) = stack.get_mut(sp) {
                    *slot = c;
                    sp += 1;
                }
            }
            PNode::Tuple(l) | PNode::Record(_, l) | PNode::Union(l) | PNode::Adt(_, l) => {
                if let Ok(xs) = tys.list(l) {
                    for &c in xs {
                        if let Some(slot) = stack.get_mut(sp) {
                            *slot = c;
                            sp += 1;
                        }
                    }
                }
            }
            PNode::Alias { .. }
            | PNode::Opaque(_, _)
            | PNode::Dynamic(_)
            | PNode::FnPtr(_, _)
            | PNode::FnDef(_, _)
            | PNode::Closure { .. }
            | PNode::Coroutine { .. }
            | PNode::Future(_, _, _)
            | PNode::ExTrait(_, _)
            | PNode::ExProj { .. }
            | PNode::ExAuto(_)
            | PNode::Bool
            | PNode::Char
            | PNode::Int(_)
            | PNode::Uint(_)
            | PNode::Float(_)
            | PNode::Str
            | PNode::Never
            | PNode::ConstValue { .. }
            | PNode::ConstParam(_)
            | PNode::Foreign(_)
            | PNode::Infer
            | PNode::Error => {}
        }
    }
}

/// Decomposes a declared `subject: target` (`PClause::TypeOutlives`) into its RFC 1214 outlives
/// components: free regions (`Region::Param(_)`, excluding `target`) into `regs` and type
/// parameters (`PNode::Param(u)`) into `params`.
///
/// Walks `root` in the exact pre-order of `RegionCol` (`slots`) so column alignment is verified
/// (`cursor == slots.len()`) before the caller commits any component. Stops emitting inside
/// `PNode::Alias` (projections), `PNode::Opaque`, and `PNode::Dynamic` predicate children
/// (`(dyn Tr<'a> + 'o): 'k` implies only `'o: 'k`, never `'a: 'k`) while still advancing `cursor`
/// over their subtrees, and ignores `Region::Late` bound regions inside `for<..>` binders.
#[expect(clippy::too_many_arguments, reason = "pre-order region column walk with reusable scratch buffers")]
fn decompose_type_outlives<F: blaze_typeck::regions::Arity, A: Allocator>(
    tys: PTys<'_>,
    arity: &F,
    root: PTy,
    slots: &[Region],
    target: Region,
    stack: &mut ScratchVec<(PTy, bool), A>,
    regs: &mut ScratchVec<Region, A>,
    params: &mut ScratchVec<u32, A>,
) -> Result<(), Form> {
    regs.clear();
    params.clear();
    walk_column(tys, arity, root, slots, true, stack, |node, own_slots, emit| {
        let emit_own = emit && !matches!(node, PNode::Alias { .. } | PNode::Opaque(..) | PNode::FnDef(..));
        if emit_own {
            for &r in own_slots {
                if matches!(r, Region::Param(_)) && r != target {
                    regs.push(r);
                }
            }
            if let PNode::Param(u) = node {
                params.push(u);
            }
        }
        emit_own && !matches!(node, PNode::Dynamic(_))
    })
}

/// Visit every node in slot order, passing the visitor's result to each child.
/// The caller commits its scratch output only after the whole column aligns.
pub(super) fn walk_column<'s, F: blaze_typeck::regions::Arity, A: Allocator, S: Copy>(
    tys: PTys<'_>,
    arity: &F,
    root: PTy,
    slots: &'s [Region],
    initial: S,
    stack: &mut ScratchVec<(PTy, S), A>,
    mut visit: impl FnMut(PNode, &'s [Region], S) -> S,
) -> Result<(), Form> {
    stack.clear();
    stack.push((root, initial));
    let mut cursor = 0usize;
    let mut steps = 0u32;
    while let Some((t, state)) = stack.pop() {
        steps = steps.saturating_add(1);
        if steps > MOST_POSITIONS {
            return Err(Form::Bound);
        }
        let Ok(node) = tys.node(t) else { return Err(Form::SigColumnType) };
        let own_u32 = match region_arity(t, node, arity) {
            Ok(own) => own,
            Err(NotKnown { what: Unknown::AdtLifetimes(_), .. }) => return Err(Form::UnknownAdt),
            Err(NotKnown { what: Unknown::OpaqueCaptures(_) | Unknown::AliasLifetimes { .. } | Unknown::TraitLifetimes(_), .. }) => {
                return Err(Form::TypeNode);
            }
        };
        let Ok(own) = usize::try_from(own_u32) else { return Err(Form::Bound) };
        let Some(end) = cursor.checked_add(own) else { return Err(Form::Bound) };
        let Some(own_slots) = slots.get(cursor..end) else { return Err(Form::SigUnaligned) };
        let child = visit(node, own_slots, state);
        cursor = end;
        match node {
            PNode::Tuple(l)
            | PNode::Record(_, l)
            | PNode::Union(l)
            | PNode::Adt(_, l)
            | PNode::FnDef(_, l)
            | PNode::FnPtr(l, _)
            | PNode::Opaque(_, l)
            | PNode::Alias { args: l, .. }
            | PNode::Dynamic(l)
            | PNode::ExTrait(_, l) => {
                let Ok(xs) = tys.list(l) else { return Err(Form::SigColumnType) };
                for &c in xs.iter().rev() {
                    stack.push((c, child));
                }
            }
            PNode::Ref(_, c) | PNode::OutRef(c) | PNode::Ptr(_, c) | PNode::Slice(c) | PNode::Array(c, _) | PNode::Pat(c, _) => {
                stack.push((c, child));
            }
            PNode::ExProj { args, term, .. } => {
                stack.push((term, child));
                let Ok(xs) = tys.list(args) else { return Err(Form::SigColumnType) };
                for &c in xs.iter().rev() {
                    stack.push((c, child));
                }
            }
            PNode::Infer | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. } => return Err(Form::TypeNode),
            PNode::Bool
            | PNode::Char
            | PNode::Int(_)
            | PNode::Uint(_)
            | PNode::Float(_)
            | PNode::Str
            | PNode::Never
            | PNode::Param(_)
            | PNode::Error
            | PNode::ConstValue { .. }
            | PNode::ConstParam(_)
            | PNode::ExAuto(_)
            | PNode::Foreign(_) => {}
        }
    }
    if cursor != slots.len() {
        return Err(Form::SigUnaligned);
    }
    Ok(())
}
