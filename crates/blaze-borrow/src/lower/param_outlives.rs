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

use blaze_air::borrow::Origin;
use blaze_own::Vec;
use blaze_typeck::region_facts::{Outlives, UnreadWhy};
use blaze_typeck::regions::{NotKnown, Region, Unknown, region_arity};
use blaze_typeck::{ExprId, ItemKey, List, PNode, PTy};
use core::alloc::Allocator;

use crate::lower::{CallBounds, Facts, Form, Lower, MOST_POSITIONS, OutlivesType, Plant, Refusal, SigLife, TyD};

pub use blaze_typeck::borrow_air::ParamOrigin;

impl<'b, 'c, F: Facts, A: Allocator + Copy, R: crate::lower::one_call::CallRule> Lower<'b, 'c, F, A, R> {
    /// The body's type parameters `t` holds (pushed to `params`; unsorted, may repeat), and
    /// whether it holds another type whose lifetimes the lowering does not count as positions:
    /// an alias, an opaque type, a closure, a coroutine, a trait object, an inference variable,
    /// an error, or a fn pointer whose parameters or result hold a reference.
    pub(crate) fn unplaced(&self, t: PTy, e: ExprId, params: &mut Vec<u32, A>) -> Result<bool, Refusal> {
        self.outlives_components(t, e, params, false)
    }

    /// For a bound on the value itself, a closure or async block stores its captures.
    /// A projection of that same value can depend on other types (e.g. its output).
    /// Only open the captures for the former, and only with an exact capture witness.
    pub(crate) fn outlives_components(&self, t: PTy, e: ExprId, params: &mut Vec<u32, A>, captures: bool) -> Result<bool, Refusal> {
        let mut stack = crate::lower::TyStack::new(t, self.alloc);
        let mut steps = 0u32;
        while let Some(t) = stack.pop() {
            steps += 1;
            if steps > MOST_POSITIONS {
                return self.refuse(Form::Bound, e);
            }
            match self.node(t, e)? {
                PNode::Param(u) => params.push(u),
                PNode::Closure { owner, ordinal, .. } if captures && owner == self.body.owner => {
                    let Some(upvars) = self.ck.closures.column::<3>().get(ordinal as usize) else {
                        return self.refuse(Form::Malformed, e);
                    };
                    let Some(tuple) = *upvars else { return Ok(true) };
                    stack.push(tuple);
                }
                PNode::Future(block, _, _) if captures => {
                    if !matches!(self.expr(block)?, blaze_typeck::Expr::AsyncBlock { .. })
                        || !matches!(self.ck.coroutine_witness(block), Some(blaze_typeck::CoroutineWitness::NeedsSavedLocals | blaze_typeck::CoroutineWitness::Complete))
                    {
                        return Ok(true);
                    }
                    // The borrow of a by-reference capture is already a position of the
                    // value in npos. Its referent can additionally contain a caller parameter.
                    let rows = self.ck.captures.column::<0>();
                    let start = rows.partition_point(|&at| at < block);
                    for i in start..rows.len() {
                        if rows[i] != block { break; }
                        let pat = self.ck.captures.column::<1>()[i];
                        let Some(&ty) = self.ck.local_ty.get(pat.ix()) else { return self.refuse(Form::Malformed, e) };
                        stack.push(ty);
                    }
                }
                // A bound on the value itself (`g::<impl Sized>(h(&s))`, `T: 'static`): an
                // opaque type's captured lifetimes ARE its positions (`npos` counts them, the
                // hidden output's regions laid into them, RFC 1214 / the Reference, "impl
                // Trait", "Capturing"), which the bound relates as it does a reference's; its
                // type arguments are walked for the caller's parameters and for what has none.
                // For a projection of the value (`captures` false) it stays unplaced.
                PNode::Opaque(_, l) if captures => stack.extend_from_slice(self.list(l, e)?),
                PNode::Alias { .. }
                | PNode::Opaque(_, _)
                | PNode::Dynamic(_)
                | PNode::Closure { .. }
                | PNode::Future(..)
                | PNode::Coroutine { .. }
                | PNode::Infer
                | PNode::Error => return Ok(true),
                PNode::FnPtr(l, _) if captures => stack.extend_from_slice(self.list(l, e)?),
                PNode::FnPtr(l, _) | PNode::FnDef(_, l) => {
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
        let mut stack: Vec<(PTy, u32, u32, bool), A> = Vec::with_capacity_in(16, self.alloc);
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
                        self.param_unsure.push(u);
                    }
                    // RFC 1214: `&'a Adt<'w, 's, D, F>` unconditionally implies `D: 'a` even
                    // when `Facts::implied_bounds()` returned `None` (e.g. because `Adt` or
                    // another signature type contains an unnormalized `PNode::Alias`). Keeping
                    // `param_unsure` preserves refusal on unproven bounds from the ADT itself.
                    if under != u32::MAX
                        && let Some(&outer) = usize::try_from(start.saturating_add(under)).ok().and_then(|ix| self.origs.get(ix))
                        && self.inner_bound_origs.scan_for(&outer).is_none()
                        && !self.param_implied.contains(&(u, outer))
                    {
                        self.param_implied.push((u, outer));
                    }
                }
                PNode::Ref(_, i) | PNode::OutRef(i) => {
                    // Never let a higher-ranked binder (`for<'x> fn(&'x U)` or
                    // `dyn for<'x> Fn(&'x U)`) overwrite an outer free reference or imply `U: 'x`.
                    let next_under = match usize::try_from(start.saturating_add(at)).ok().and_then(|ix| self.origs.get(ix)) {
                        Some(o) if self.inner_bound_origs.scan_for(o).is_none() => at,
                        _ => under,
                    };
                    stack.push((i, at + 1, next_under, in_adt));
                }
                PNode::Ptr(_, i) | PNode::Slice(i) | PNode::Pat(i, _) | PNode::Array(i, _) => stack.push((i, at, under, in_adt)),
                PNode::Tuple(l) | PNode::Record(_, l) | PNode::Union(l) | PNode::FnPtr(l, _) => {
                    // RFC 1214: `fn(A) -> B` outlives components are `A` and `B` (`&'a fn(U) -> V`
                    // implies `U: 'a` and `V: 'a`, and `&'a for<'x> fn(&'x U)` implies `U: 'a` while
                    // skipping `'x` via `inner_bound_origs`).
                    let mut off = at;
                    for &x in self.list(l, e)? {
                        stack.push((x, off, under, in_adt));
                        off += self.npos(x, e)?;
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
                    self.adt_implied_param_bounds(k, l, start + at, lifetimes, adt.is_enum, e)?;
                    let mut off = at + lifetimes;
                    for &x in self.list(l, e)? {
                        stack.push((x, off, under, in_adt || lifetimes > 0));
                        off += self.npos(x, e)?;
                    }
                }
                // RFC 1214 for `dyn Trait<'a, U, Assoc = &'b V> + 'o`:
                // - `(dyn ... + 'o): 'r` implies ONLY `'o: 'r`, NEVER `U: 'r` (reset `under = u32::MAX`).
                // - Inside the predicates themselves, non-late `&'b V` implies `V: 'b`, ADTs imply
                //   their bounds, and `ExTrait(tr, args)` implies `tr`'s declared non-`Self` parameter
                //   outlives (`trait Tr<'a, T: 'a>` -> `T: 'a`).
                PNode::Dynamic(l) if <R::Grain as crate::lower::grain::Grain>::SLOTS => {
                    let mut off = at + 1;
                    let mut dyn_complete = true;
                    for &pred in self.list(l, e)? {
                        let pn = self.npos(pred, e)?;
                        match self.node(pred, e)? {
                            PNode::ExAuto(_) => {}
                            PNode::ExTrait(tr, args) => {
                                if let Some(tl) = self.facts.trait_lifetimes(tr) {
                                    self.trait_implied_param_bounds(tr, args, start + off, tl, e)?;
                                    let mut a_off = off + tl;
                                    for &x in self.list(args, e)? {
                                        stack.push((x, a_off, u32::MAX, in_adt));
                                        a_off += self.npos(x, e)?;
                                    }
                                } else {
                                    dyn_complete = false;
                                }
                            }
                            PNode::ExProj { trait_: tr, name, args, term } => {
                                if let Some(al) = self.facts.alias_lifetimes(tr, name) {
                                    let mut a_off = off + al;
                                    for &x in self.list(args, e)? {
                                        stack.push((x, a_off, u32::MAX, in_adt));
                                        a_off += self.npos(x, e)?;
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
                        off += pn;
                    }
                    if !dyn_complete && !self.implied_given {
                        self.param_all_unsure = true;
                    }
                }
                PNode::Dynamic(_) if self.implied_given => {}
                PNode::Alias { .. } => {
                    if under != u32::MAX {
                        let outer_idx = match (usize::try_from(start), usize::try_from(under)) {
                            (Ok(s), Ok(u)) => s.checked_add(u),
                            _ => None,
                        };
                        if let Some(&outer) = outer_idx.and_then(|ix| self.origs.get(ix))
                            && self.inner_bound_origs.scan_for(&outer).is_none()
                        {
                            self.push_param_outlives_of_arg(t, outer, e)?;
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
        if let Some(p) = self.param_origs.iter().find(|p| p.param == u) {
            return p.origin;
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
                for &(subject, r) in b.outlives {
                    if subject == OutlivesType::Param(u) && known {
                        let x = self.universal(r);
                        self.b.known(o, x);
                    }
                }
            }
            None => certain = false,
        }
        if known {
            for j in 0..self.param_implied.len() {
                let (p, outer) = self.param_implied[j];
                if p == u {
                    self.b.known(o, outer);
                }
            }
            let st = self.universal(Region::Static);
            self.b.known(st, o);
        }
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
                self.param_implied.push((p, o));
            }
            self.implied_given = true;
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
        if has_type_outlives {
            let mut stack: Vec<(PTy, bool), A> = Vec::with_capacity_in(16, self.alloc);
            let mut regs: Vec<Region, A> = Vec::with_capacity_in(8, self.alloc);
            let mut params: Vec<u32, A> = Vec::with_capacity_in(8, self.alloc);
            for o in outs.iter() {
                let Outlives::Type { clause, region: target } = *o else { continue };
                if !matches!(target, Region::Param(_) | Region::Static) {
                    continue;
                }
                let Some(cv) = views.iter().find(|c| c.nth == clause) else {
                    return self.refuse(Form::SigUnaligned, e);
                };
                regs.clear();
                params.clear();
                if let Err(form) = decompose_type_outlives(tys, &arity, cv.col.ty(), cv.col.as_slice(), target, &mut stack, &mut regs, &mut params) {
                    return self.refuse(form, e);
                }
                if regs.is_empty() && params.is_empty() {
                    continue;
                }
                let ot = self.universal(target);
                if self.plant != Plant::NoKnown {
                    for &r in regs.iter() {
                        let or = self.universal(r);
                        self.b.known(or, ot);
                    }
                }
                for &u in params.iter() {
                    if !self.param_implied.contains(&(u, ot)) {
                        self.param_implied.push((u, ot));
                    }
                }
            }
        }
        // Supertrait & trait-parameter outlives from the body owner's declared trait bounds:
        // - `where D: QueryData` / `U: Any` (`Self: 'static` / transitive `Self: 'a`),
        // - compound `Self` (`where Box<U>: Any` or `where (U, &'a V): Any` -> `U: 'static`,
        //   `V: 'static`, `'a: 'static`),
        // - non-`Self` trait parameter outlives (`where U: Tr<'a, V>` where `trait Tr<'x, X: 'x>`
        //   -> `V: 'a`).
        // Additive only: unread or non-outlives supertraits leave `param_origin`'s `certain` intact.
        let mut super_regs: Vec<Region, A> = Vec::with_capacity_in(8, self.alloc);
        let mut non_self_outs: Vec<(u32, Region), A> = Vec::with_capacity_in(8, self.alloc);
        let mut dstack: Vec<(PTy, bool), A> = Vec::with_capacity_in(16, self.alloc);
        let mut dregs: Vec<Region, A> = Vec::with_capacity_in(8, self.alloc);
        let mut dparams: Vec<u32, A> = Vec::with_capacity_in(8, self.alloc);
        for cv in views.iter() {
            let Ok(PNode::ExTrait(tr, args_list)) = tys.node(cv.col.ty()) else { continue };
            let Ok(args) = tys.list(args_list) else { continue };
            let Some(&first) = args.first() else { continue };
            let own_lts = cv.col.own();
            let col_slots = cv.col.as_slice();
            super_regs.clear();
            collect_supertrait_self_outlives(regions, tys, tr, own_lts, &mut super_regs, self.alloc);
            non_self_outs.clear();
            collect_trait_non_self_param_outlives(regions, tys, tr, own_lts, &mut non_self_outs, self.alloc);
            if super_regs.is_empty() && non_self_outs.is_empty() {
                continue;
            }
            // Fast path when `Self` is a bare `Param(u)` and there are no non-`Self` bounds.
            if let Ok(PNode::Param(u)) = tys.node(first) {
                for &r in super_regs.iter() {
                    let ot = self.universal(r);
                    if !self.param_implied.contains(&(u, ot)) {
                        self.param_implied.push((u, ot));
                    }
                }
            } else if !super_regs.is_empty()
                && let Ok(first_slots_u32) = blaze_typeck::regions::slots(tys, first, &arity, self.alloc)
                && let Ok(first_slots) = usize::try_from(first_slots_u32)
                && let Some(first_end) = own_lts.len().checked_add(first_slots)
                && let Some(first_slice) = col_slots.get(own_lts.len()..first_end)
            {
                for &r in super_regs.iter() {
                    dregs.clear();
                    dparams.clear();
                    if decompose_type_outlives(tys, &arity, first, first_slice, r, &mut dstack, &mut dregs, &mut dparams).is_ok() {
                        let ot = self.universal(r);
                        if self.plant != Plant::NoKnown {
                            for &lr in dregs.iter() {
                                let or = self.universal(lr);
                                self.b.known(or, ot);
                            }
                        }
                        for &u in dparams.iter() {
                            if !self.param_implied.contains(&(u, ot)) {
                                self.param_implied.push((u, ot));
                            }
                        }
                    }
                }
            }
            if !non_self_outs.is_empty() {
                let mut arg_off = own_lts.len();
                let mut arg_spans: Vec<(usize, usize), A> = Vec::with_capacity_in(args.len(), self.alloc);
                let mut spans_ok = true;
                for &a in args.iter() {
                    let Ok(ac_u32) = blaze_typeck::regions::slots(tys, a, &arity, self.alloc) else {
                        spans_ok = false;
                        break;
                    };
                    let Ok(ac) = usize::try_from(ac_u32) else {
                        spans_ok = false;
                        break;
                    };
                    let Some(next) = arg_off.checked_add(ac) else {
                        spans_ok = false;
                        break;
                    };
                    if next > col_slots.len() {
                        spans_ok = false;
                        break;
                    }
                    arg_spans.push((arg_off, next));
                    arg_off = next;
                }
                if spans_ok {
                    for &(p, r) in non_self_outs.iter() {
                        let Ok(pi) = usize::try_from(p) else { continue };
                        let (Some(&arg_ty), Some(&(alo, ahi))) = (args.get(pi), arg_spans.get(pi)) else { continue };
                        let Some(arg_slice) = col_slots.get(alo..ahi) else { continue };
                        dregs.clear();
                        dparams.clear();
                        if decompose_type_outlives(tys, &arity, arg_ty, arg_slice, r, &mut dstack, &mut dregs, &mut dparams).is_ok() {
                            let ot = self.universal(r);
                            if self.plant != Plant::NoKnown {
                                for &lr in dregs.iter() {
                                    let or = self.universal(lr);
                                    self.b.known(or, ot);
                                }
                            }
                            for &u in dparams.iter() {
                                if !self.param_implied.contains(&(u, ot)) {
                                    self.param_implied.push((u, ot));
                                }
                            }
                        }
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
        let mut id_lts: Vec<Region, A> = Vec::with_capacity_in(usize::try_from(lifetimes).unwrap_or(0), self.alloc);
        for i in 0..lifetimes {
            id_lts.push(Region::Param(i));
        }
        let mut extracted: Vec<(u32, Region), A> = Vec::new_in(self.alloc);
        collect_trait_non_self_param_outlives(regions, tys, tr, &id_lts, &mut extracted, self.alloc);
        for &(p, r) in extracted.iter() {
            let Some(arg_idx) = p.checked_sub(1).and_then(|i| usize::try_from(i).ok()) else { continue };
            let Some(&arg) = args.get(arg_idx) else { continue };
            let outer = match r {
                Region::Static => self.universal(Region::Static),
                Region::Param(li) if li < lifetimes => {
                    let Some(&o) = usize::try_from(lt_start.saturating_add(li)).ok().and_then(|i| self.origs.get(i)) else {
                        continue;
                    };
                    if self.inner_bound_origs.scan_for(&o).is_some() {
                        continue;
                    }
                    o
                }
                Region::Param(_) | Region::Late { .. } => continue,
            };
            self.push_param_outlives_of_arg(arg, outer, e)?;
        }
        Ok(())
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
        let mut extracted: Vec<(u32, Region), A> = Vec::new_in(self.alloc);
        extract_adt_param_outlives(facts, self.tys, adt, is_enum, &mut extracted, self.alloc);

        for &(p, r) in extracted.iter() {
            let Some(&arg) = usize::try_from(p).ok().and_then(|i| args.get(i)) else { continue };
            let outer = match r {
                Region::Static => self.universal(Region::Static),
                Region::Param(li) if li < lifetimes => {
                    let Some(&o) = usize::try_from(lt_start + li).ok().and_then(|i| self.origs.get(i)) else { continue };
                    if self.inner_bound_origs.scan_for(&o).is_some() {
                        continue;
                    }
                    o
                }
                _ => continue,
            };
            self.push_param_outlives_of_arg(arg, outer, e)?;
        }
        Ok(())
    }

    /// Walks a body type argument `arg` structurally and records `(u, outer)` in
    /// `self.param_implied` for every caller type parameter `PNode::Param(u)`.
    /// Stops at opaques, closures, futures, dynamic trait objects, and fn pointers; resolves
    /// `PNode::Alias` through the owner's declared `ExProj` equalities (`C: Tr<Assoc = R>`)
    /// so RFC 1214 implied bounds on associated types propagate to the equated parameter.
    fn push_param_outlives_of_arg(&mut self, arg: PTy, outer: Origin, e: ExprId) -> Result<(), Refusal> {
        let facts: &'b F = self.facts;
        let regions = facts.regions();
        let head_tys = facts.region_tys().unwrap_or(self.tys);
        let owner_views = match regions.clauses(self.body.owner) {
            Ok(v) => Some(v),
            Err(blaze_typeck::region_facts::RegionsUnread { .. }) => None,
        };
        // `(ty, in_head_tys, alias_hops)`
        let mut stack: Vec<(PTy, bool, u8), A> = Vec::new_in(self.alloc);
        stack.push((arg, false, 0));
        let mut steps = 0u32;
        while let Some((t, in_head, hops)) = stack.pop() {
            steps += 1;
            if steps > MOST_POSITIONS {
                return self.refuse(Form::Bound, e);
            }
            let cur_tys = if in_head { head_tys } else { self.tys };
            let Ok(node) = cur_tys.node(t) else {
                if in_head {
                    continue;
                }
                return self.refuse(Form::Malformed, e);
            };
            match node {
                PNode::Param(u) => {
                    if !self.param_implied.contains(&(u, outer)) {
                        self.param_implied.push((u, outer));
                    }
                }
                PNode::Ref(_, i) | PNode::OutRef(i) | PNode::Ptr(_, i) | PNode::Slice(i) | PNode::Pat(i, _) | PNode::Array(i, _) => {
                    stack.push((i, in_head, hops));
                }
                PNode::Tuple(l) | PNode::Record(_, l) | PNode::Union(l) | PNode::Adt(_, l) => {
                    let Ok(xs) = cur_tys.list(l) else {
                        if in_head {
                            continue;
                        }
                        return self.refuse(Form::Malformed, e);
                    };
                    for &x in xs {
                        stack.push((x, in_head, hops));
                    }
                }
                PNode::Alias { trait_, name, args } if hops < 4 => {
                    let Some(views) = owner_views else { continue };
                    let Ok(a_args) = cur_tys.list(args) else { continue };
                    for cv in views.iter() {
                        if cv.binders != 0 {
                            continue;
                        }
                        let Ok(PNode::ExProj { trait_: et, name: en, args: eargs, term }) = head_tys.node(cv.col.ty()) else {
                            continue;
                        };
                        if et != trait_ || en != name {
                            continue;
                        }
                        let Ok(e_args) = head_tys.list(eargs) else { continue };
                        if a_args.len() != e_args.len() {
                            continue;
                        }
                        if a_args.iter().zip(e_args.iter()).all(|(&a, &b)| erased_pty_eq(cur_tys, a, head_tys, b)) {
                            stack.push((term, true, hops + 1));
                        }
                    }
                }
                PNode::Alias { .. }
                | PNode::Bool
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
    extracted: &mut Vec<(u32, Region), A>,
    alloc: A,
) {
    const MAX_ADT_DEPTH: u8 = 4;
    const MAX_VISITED_ADTS: usize = 16;
    const MAX_ADT_FIELDS: u32 = 64;

    struct NestedEdge<A: Allocator> {
        parent_idx: usize,
        child_idx: usize,
        args: List,
        own_slots: Vec<Region, A>,
    }

    let regions = facts.regions();
    let tys = facts.region_tys().unwrap_or(fallback_tys);
    let arity = crate::lower::one_call::FactsArity { facts };

    let mut nodes: Vec<(ItemKey, bool, u8), A> = Vec::with_capacity_in(MAX_VISITED_ADTS, alloc);
    let mut per_node: Vec<Vec<(u32, Region), A>, A> = Vec::with_capacity_in(MAX_VISITED_ADTS, alloc);
    let mut edges: Vec<NestedEdge<A>, A> = Vec::new_in(alloc);

    nodes.push((adt, is_enum, 0));
    per_node.push(Vec::new_in(alloc));

    let mut stack: Vec<(PTy, bool), A> = Vec::with_capacity_in(16, alloc);
    let mut regs: Vec<Region, A> = Vec::with_capacity_in(8, alloc);
    let mut params: Vec<u32, A> = Vec::with_capacity_in(8, alloc);
    let mut super_regs: Vec<Region, A> = Vec::with_capacity_in(8, alloc);
    let mut fstack: Vec<(PTy, Option<Region>), A> = Vec::with_capacity_in(16, alloc);
    let mut fparams: Vec<(u32, Region), A> = Vec::with_capacity_in(8, alloc);
    let mut fnested: Vec<(ItemKey, bool, List, Vec<Region, A>), A> = Vec::new_in(alloc);

    let mut idx = 0usize;
    while idx < nodes.len() {
        let Some(&(cur_adt, cur_is_enum, depth)) = nodes.get(idx) else { break };
        let mut cur_out: Vec<(u32, Region), A> = Vec::new_in(alloc);

        match regions.clauses(cur_adt) {
            Ok(views) => {
                match regions.outlives(cur_adt) {
                    Ok(outs) => {
                        for o in outs.iter() {
                            let Outlives::Type { clause, region: target } = *o else { continue };
                            if !matches!(target, Region::Param(_) | Region::Static) {
                                continue;
                            }
                            let Some(cv) = views.iter().find(|c| c.nth == clause) else { continue };
                            regs.clear();
                            params.clear();
                            let Ok(()) = decompose_type_outlives(tys, &arity, cv.col.ty(), cv.col.as_slice(), target, &mut stack, &mut regs, &mut params) else {
                                continue;
                            };
                            for &p in params.iter() {
                                if !cur_out.contains(&(p, target)) {
                                    cur_out.push((p, target));
                                }
                            }
                        }
                    }
                    Err(blaze_typeck::region_facts::RegionsUnread { .. }) => {}
                }
                for cv in views.iter() {
                    let Some(target) = cv.outlives.filter(|r| matches!(r, Region::Param(_) | Region::Static)) else {
                        continue;
                    };
                    regs.clear();
                    params.clear();
                    let Ok(()) = decompose_type_outlives(tys, &arity, cv.col.ty(), cv.col.as_slice(), target, &mut stack, &mut regs, &mut params) else {
                        continue;
                    };
                    for &p in params.iter() {
                        if !cur_out.contains(&(p, target)) {
                            cur_out.push((p, target));
                        }
                    }
                }
                for cv in views.iter() {
                    let Ok(PNode::ExTrait(tr, tr_args_list)) = tys.node(cv.col.ty()) else { continue };
                    let Ok(tr_args) = tys.list(tr_args_list) else { continue };
                    let Some(&first) = tr_args.first() else { continue };
                    let Ok(PNode::Param(p)) = tys.node(first) else { continue };
                    super_regs.clear();
                    collect_supertrait_self_outlives(regions, tys, tr, cv.col.own(), &mut super_regs, alloc);
                    for &r in super_regs.iter() {
                        if !cur_out.contains(&(p, r)) {
                            cur_out.push((p, r));
                        }
                    }
                }
            }
            Err(blaze_typeck::region_facts::RegionsUnread { .. }) => {}
        }

        if !cur_is_enum
            && let Some(nfields) = facts.field_count(cur_adt, 0)
            && nfields <= MAX_ADT_FIELDS
        {
            let record_nested = depth + 1 < MAX_ADT_DEPTH;
            for fi in 0..nfields {
                let Ok(col) = regions.field(cur_adt, 0, fi) else { continue };
                fparams.clear();
                fnested.clear();
                if decompose_field_implied_params(
                    facts,
                    tys,
                    &arity,
                    col.ty(),
                    col.as_slice(),
                    record_nested,
                    &mut fstack,
                    &mut fparams,
                    &mut fnested,
                    alloc,
                )
                .is_ok()
                {
                    for &pair in fparams.iter() {
                        if !cur_out.contains(&pair) {
                            cur_out.push(pair);
                        }
                    }
                    for (inner_adt, inner_is_enum, args, own_slots) in fnested.drain(..) {
                        let child_idx = if let Some(pos) = nodes.iter().position(|&(k, _, _)| k == inner_adt) {
                            pos
                        } else if nodes.len() < MAX_VISITED_ADTS {
                            let pos = nodes.len();
                            nodes.push((inner_adt, inner_is_enum, depth + 1));
                            per_node.push(Vec::new_in(alloc));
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
    let mut additions: Vec<(u32, Region), A> = Vec::new_in(alloc);
    for _ in 0..MAX_ADT_DEPTH {
        let mut changed = false;
        for edge in edges.iter() {
            let Ok(xs) = tys.list(edge.args) else { continue };
            additions.clear();
            if let Some(child_out) = per_node.get(edge.child_idx) {
                for &(ip, ir) in child_out.iter() {
                    let Some(&arg) = usize::try_from(ip).ok().and_then(|i| xs.get(i)) else { continue };
                    let mapped = match ir {
                        Region::Static => Some(Region::Static),
                        Region::Param(li) => usize::try_from(li)
                            .ok()
                            .and_then(|i| edge.own_slots.get(i).copied())
                            .filter(|r| matches!(r, Region::Param(_) | Region::Static)),
                        Region::Late { .. } => None,
                    };
                    if let Some(mr) = mapped {
                        push_structural_params(tys, arg, mr, &mut additions);
                    }
                }
            }
            if let Some(parent_out) = per_node.get_mut(edge.parent_idx) {
                for &pair in additions.iter() {
                    if !parent_out.contains(&pair) {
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
        for &pair in root_out.iter() {
            if !extracted.contains(&pair) {
                extracted.push(pair);
            }
        }
    }
}

/// Structural region-erased equality between `a` (in `tys_a`) and `b` (in `tys_b`), bounded by
/// an explicit fixed stack so malformed cycles never recurse or grow unboundedly.
fn erased_pty_eq(tys_a: blaze_typeck::PTys<'_>, a: PTy, tys_b: blaze_typeck::PTys<'_>, b: PTy) -> bool {
    const MAX_EQ_DEPTH: u32 = 16;
    const MAX_EQ_STACK: usize = 64;
    fn push_pair(stack: &mut [(PTy, PTy, u32); MAX_EQ_STACK], len: &mut usize, pa: PTy, pb: PTy, d: u32) -> bool {
        let Some(slot) = stack.get_mut(*len) else {
            return false;
        };
        *slot = (pa, pb, d);
        *len += 1;
        true
    }
    fn push_list(
        stack: &mut [(PTy, PTy, u32); MAX_EQ_STACK],
        len: &mut usize,
        tys_a: blaze_typeck::PTys<'_>,
        tys_b: blaze_typeck::PTys<'_>,
        la: List,
        lb: List,
        next_depth: u32,
    ) -> bool {
        let (Ok(xa), Ok(xb)) = (tys_a.list(la), tys_b.list(lb)) else {
            return false;
        };
        if xa.len() != xb.len() || *len + xa.len() > MAX_EQ_STACK {
            return false;
        }
        for (&ea, &eb) in xa.iter().zip(xb.iter()) {
            let Some(slot) = stack.get_mut(*len) else {
                return false;
            };
            *slot = (ea, eb, next_depth);
            *len += 1;
        }
        true
    }
    let mut stack = [(a, b, 0u32); MAX_EQ_STACK];
    let mut len = 1usize;
    while len > 0 {
        len -= 1;
        let Some(&(ca, cb, depth)) = stack.get(len) else {
            return false;
        };
        if depth > MAX_EQ_DEPTH {
            return false;
        }
        let (Ok(na), Ok(nb)) = (tys_a.node(ca), tys_b.node(cb)) else {
            return false;
        };
        let next_depth = depth + 1;
        let ok = match na {
            PNode::Bool => matches!(nb, PNode::Bool),
            PNode::Char => matches!(nb, PNode::Char),
            PNode::Str => matches!(nb, PNode::Str),
            PNode::Never => matches!(nb, PNode::Never),
            PNode::Int(x) => matches!(nb, PNode::Int(y) if x == y),
            PNode::Uint(x) => matches!(nb, PNode::Uint(y) if x == y),
            PNode::Float(x) => matches!(nb, PNode::Float(y) if x == y),
            PNode::Param(x) => matches!(nb, PNode::Param(y) if x == y),
            PNode::ConstParam(x) => matches!(nb, PNode::ConstParam(y) if x == y),
            PNode::Foreign(x) => matches!(nb, PNode::Foreign(y) if x == y),
            PNode::ExAuto(x) => matches!(nb, PNode::ExAuto(y) if x == y),
            PNode::Ref(ma, ia) => match nb {
                PNode::Ref(mb, ib) if ma == mb => push_pair(&mut stack, &mut len, ia, ib, next_depth),
                _ => false,
            },
            PNode::Ptr(ma, ia) => match nb {
                PNode::Ptr(mb, ib) if ma == mb => push_pair(&mut stack, &mut len, ia, ib, next_depth),
                _ => false,
            },
            PNode::OutRef(ia) => match nb {
                PNode::OutRef(ib) => push_pair(&mut stack, &mut len, ia, ib, next_depth),
                _ => false,
            },
            PNode::Slice(ia) => match nb {
                PNode::Slice(ib) => push_pair(&mut stack, &mut len, ia, ib, next_depth),
                _ => false,
            },
            PNode::Array(ia, la) => match nb {
                PNode::Array(ib, lb) => {
                    push_pair(&mut stack, &mut len, ia, ib, next_depth)
                        && push_pair(&mut stack, &mut len, la, lb, next_depth)
                }
                _ => false,
            },
            PNode::Pat(ia, ra) => match nb {
                PNode::Pat(ib, rb) => {
                    push_pair(&mut stack, &mut len, ia, ib, next_depth)
                        && push_list(&mut stack, &mut len, tys_a, tys_b, ra, rb, next_depth)
                }
                _ => false,
            },
            PNode::Tuple(la) => match nb {
                PNode::Tuple(lb) => push_list(&mut stack, &mut len, tys_a, tys_b, la, lb, next_depth),
                _ => false,
            },
            PNode::Record(sa, la) => match nb {
                PNode::Record(sb, lb) if sa == sb => {
                    push_list(&mut stack, &mut len, tys_a, tys_b, la, lb, next_depth)
                }
                _ => false,
            },
            PNode::Union(la) => match nb {
                PNode::Union(lb) => push_list(&mut stack, &mut len, tys_a, tys_b, la, lb, next_depth),
                _ => false,
            },
            PNode::Dynamic(la) => match nb {
                PNode::Dynamic(lb) => push_list(&mut stack, &mut len, tys_a, tys_b, la, lb, next_depth),
                _ => false,
            },
            PNode::Adt(ka, la) => match nb {
                PNode::Adt(kb, lb) if ka == kb => {
                    push_list(&mut stack, &mut len, tys_a, tys_b, la, lb, next_depth)
                }
                _ => false,
            },
            PNode::Opaque(ka, la) => match nb {
                PNode::Opaque(kb, lb) if ka == kb => {
                    push_list(&mut stack, &mut len, tys_a, tys_b, la, lb, next_depth)
                }
                _ => false,
            },
            PNode::FnDef(ka, la) => match nb {
                PNode::FnDef(kb, lb) if ka == kb => {
                    push_list(&mut stack, &mut len, tys_a, tys_b, la, lb, next_depth)
                }
                _ => false,
            },
            PNode::ExTrait(ka, la) => match nb {
                PNode::ExTrait(kb, lb) if ka == kb => {
                    push_list(&mut stack, &mut len, tys_a, tys_b, la, lb, next_depth)
                }
                _ => false,
            },
            PNode::FnPtr(la, ha) => match nb {
                PNode::FnPtr(lb, hb) if ha == hb => {
                    push_list(&mut stack, &mut len, tys_a, tys_b, la, lb, next_depth)
                }
                _ => false,
            },
            PNode::Alias { trait_: ta, name: na_n, args: la } => match nb {
                PNode::Alias { trait_: tb, name: nb_n, args: lb } if ta == tb && na_n == nb_n => {
                    push_list(&mut stack, &mut len, tys_a, tys_b, la, lb, next_depth)
                }
                _ => false,
            },
            PNode::ExProj { trait_: ta, name: na_n, args: la, term: term_a } => match nb {
                PNode::ExProj { trait_: tb, name: nb_n, args: lb, term: term_b }
                    if ta == tb && na_n == nb_n =>
                {
                    push_pair(&mut stack, &mut len, term_a, term_b, next_depth)
                        && push_list(&mut stack, &mut len, tys_a, tys_b, la, lb, next_depth)
                }
                _ => false,
            },
            PNode::Closure { owner: oa, ordinal: da, args: la } => match nb {
                PNode::Closure { owner: ob, ordinal: db, args: lb } if oa == ob && da == db => {
                    push_list(&mut stack, &mut len, tys_a, tys_b, la, lb, next_depth)
                }
                _ => false,
            },
            PNode::Coroutine { owner: oa, ordinal: da, args: la } => match nb {
                PNode::Coroutine { owner: ob, ordinal: db, args: lb } if oa == ob && da == db => {
                    push_list(&mut stack, &mut len, tys_a, tys_b, la, lb, next_depth)
                }
                _ => false,
            },
            PNode::Future(ea, out_a, int_a) => match nb {
                PNode::Future(eb, out_b, int_b) if ea == eb => {
                    push_pair(&mut stack, &mut len, out_a, out_b, next_depth)
                        && push_pair(&mut stack, &mut len, int_a, int_b, next_depth)
                }
                _ => false,
            },
            PNode::ConstValue { ty: ta, bits: ba } => match nb {
                PNode::ConstValue { ty: tb, bits: bb } if ba == bb => {
                    push_pair(&mut stack, &mut len, ta, tb, next_depth)
                }
                _ => false,
            },
            PNode::Infer | PNode::Error => false,
        };
        if !ok {
            return false;
        }
    }
    true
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
    out: &mut Vec<Region, A>,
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
    for (slot, &r) in init_map[..init_len].iter_mut().zip(own_lts[..init_len].iter()) {
        *slot = match r {
            Region::Static | Region::Param(_) => Some(r),
            Region::Late { .. } => None,
        };
    }

    let mut queue: Vec<(ItemKey, LtMap, usize), A> = Vec::with_capacity_in(8, alloc);
    let mut visited: Vec<(ItemKey, LtMap, usize), A> = Vec::with_capacity_in(8, alloc);
    queue.push((trait_, init_map, init_len));
    visited.push((trait_, init_map, init_len));

    let mut head = 0usize;
    while head < queue.len() {
        let (cur_tr, cur_map, cur_len) = queue[head];
        head += 1;
        let Ok(cur_views) = regions.clauses(cur_tr) else { continue };
        if let Ok(cur_outs) = regions.outlives(cur_tr) {
            for o in cur_outs.iter() {
                let Outlives::Type { clause, region: target } = *o else { continue };
                let Some(tcv) = cur_views.iter().find(|c| c.nth == clause) else { continue };
                if !matches!(tys.node(tcv.col.ty()), Ok(PNode::Param(0))) {
                    continue;
                }
                if let Some(mapped) = map_region(target, &cur_map, cur_len)
                    && !out.contains(&mapped)
                {
                    out.push(mapped);
                }
            }
        }
        for tcv in cur_views.iter() {
            if let Some(target) = tcv.outlives
                && matches!(tys.node(tcv.col.ty()), Ok(PNode::Param(0)))
                && let Some(mapped) = map_region(target, &cur_map, cur_len)
                && !out.contains(&mapped)
            {
                out.push(mapped);
            }
        }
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
            for (slot, &r) in next_map[..next_len].iter_mut().zip(super_own[..next_len].iter()) {
                *slot = map_region(r, &cur_map, cur_len);
            }
            let entry = (super_tr, next_map, next_len);
            if !visited.contains(&entry) {
                visited.push(entry);
                queue.push(entry);
            }
        }
    }
}

/// Collects declared `(param_index, mapped_region)` outlives bounds on non-`Self` (`Param(p)`
/// with `p >= 1`) type parameters of `trait_` (e.g. `trait Tr<'x, X: 'x>` -> `(1, own_lts[0])`),
/// reading both `regions.outlives(trait_)` and `ClauseView::outlives`.
fn collect_trait_non_self_param_outlives<A: Allocator + Copy>(
    regions: &dyn blaze_typeck::region_facts::RegionFacts,
    tys: blaze_typeck::PTys<'_>,
    trait_: ItemKey,
    own_lts: &[Region],
    out: &mut Vec<(u32, Region), A>,
    _alloc: A,
) {
    let Ok(views) = regions.clauses(trait_) else { return };
    let map_reg = |r: Region| -> Option<Region> {
        match r {
            Region::Static => Some(Region::Static),
            Region::Param(i) => usize::try_from(i)
                .ok()
                .and_then(|ix| own_lts.get(ix).copied())
                .filter(|m| matches!(m, Region::Static | Region::Param(_))),
            Region::Late { .. } => None,
        }
    };
    if let Ok(outs) = regions.outlives(trait_) {
        for o in outs.iter() {
            let Outlives::Type { clause, region: target } = *o else { continue };
            let Some(cv) = views.iter().find(|c| c.nth == clause) else { continue };
            if let Ok(PNode::Param(p)) = tys.node(cv.col.ty())
                && p >= 1
                && let Some(mapped) = map_reg(target)
                && !out.contains(&(p, mapped))
            {
                out.push((p, mapped));
            }
        }
    }
    for cv in views.iter() {
        if let Some(target) = cv.outlives
            && let Ok(PNode::Param(p)) = tys.node(cv.col.ty())
            && p >= 1
            && let Some(mapped) = map_reg(target)
            && !out.contains(&(p, mapped))
        {
            out.push((p, mapped));
        }
    }
}

/// Collects every `PNode::Param(p)` occurring structurally inside `root` (stopping at `Alias`,
/// `Opaque`, `Dynamic`, `FnPtr`, and `FnDef`) into `out` paired with `region`.
fn push_structural_params<A: Allocator>(
    tys: blaze_typeck::PTys<'_>,
    root: PTy,
    region: Region,
    out: &mut Vec<(u32, Region), A>,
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
            PNode::Param(p) => {
                if !out.contains(&(p, region)) {
                    out.push((p, region));
                }
            }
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

/// Walks an ADT field's declared type `root` in pre-order matching `RegionCol` (`slots`),
/// collecting `(param_index, enclosing_ref_region)` for every `PNode::Param(p)` structurally
/// under a `PNode::Ref`/`PNode::OutRef` or implied by a nested `PNode::Adt` field (never crossing
/// `Alias`, `Opaque`, `Dynamic`, `FnPtr`, or `FnDef`). Verifies `cursor == slots.len()` before
/// returning `Ok(())`.
#[expect(clippy::too_many_arguments, reason = "pre-order region column walk collecting direct and nested ADT implied bounds")]
fn decompose_field_implied_params<F: Facts, Ar: blaze_typeck::regions::Arity, A: Allocator + Copy>(
    facts: &F,
    tys: blaze_typeck::PTys<'_>,
    arity: &Ar,
    root: PTy,
    slots: &[Region],
    record_nested: bool,
    stack: &mut Vec<(PTy, Option<Region>), A>,
    out: &mut Vec<(u32, Region), A>,
    nested_out: &mut Vec<(ItemKey, bool, List, Vec<Region, A>), A>,
    alloc: A,
) -> Result<(), Form> {
    stack.clear();
    stack.push((root, None));
    let mut cursor = 0usize;
    let mut steps = 0u32;
    while let Some((t, under)) = stack.pop() {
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
        cursor = end;
        match node {
            PNode::Param(p) => {
                if let Some(r) = under
                    && !out.contains(&(p, r))
                {
                    out.push((p, r));
                }
            }
            PNode::Ref(_, c) | PNode::OutRef(c) => {
                let next_under = own_slots
                    .first()
                    .copied()
                    .filter(|r| matches!(r, Region::Param(_) | Region::Static))
                    .or(under);
                stack.push((c, next_under));
            }
            PNode::Ptr(_, c) | PNode::Slice(c) | PNode::Array(c, _) | PNode::Pat(c, _) => {
                stack.push((c, under));
            }
            PNode::Adt(inner_adt, l) => {
                let Ok(xs) = tys.list(l) else { return Err(Form::SigColumnType) };
                if record_nested
                    && !xs.is_empty()
                    && let Some(af) = facts.adt(inner_adt)
                {
                    let mut saved_slots: Vec<Region, A> = Vec::with_capacity_in(own_slots.len(), alloc);
                    for &r in own_slots {
                        saved_slots.push(r);
                    }
                    nested_out.push((inner_adt, af.is_enum, l, saved_slots));
                }
                for &c in xs.iter().rev() {
                    stack.push((c, under));
                }
            }
            PNode::Tuple(l) | PNode::Record(_, l) | PNode::Union(l) => {
                let Ok(xs) = tys.list(l) else { return Err(Form::SigColumnType) };
                for &c in xs.iter().rev() {
                    stack.push((c, under));
                }
            }
            // Never propagate an enclosing reference outlives across projections, opaques,
            // dynamic trait objects, or fn pointers/defs; still advance `cursor` over their
            // subtrees so alignment is checked end-to-end.
            PNode::FnDef(_, l) | PNode::FnPtr(l, _) | PNode::Opaque(_, l) | PNode::Alias { args: l, .. } | PNode::Dynamic(l) | PNode::ExTrait(_, l) => {
                let Ok(xs) = tys.list(l) else { return Err(Form::SigColumnType) };
                for &c in xs.iter().rev() {
                    stack.push((c, None));
                }
            }
            PNode::ExProj { args, term, .. } => {
                stack.push((term, None));
                let Ok(xs) = tys.list(args) else { return Err(Form::SigColumnType) };
                for &c in xs.iter().rev() {
                    stack.push((c, None));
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
    tys: blaze_typeck::PTys<'_>,
    arity: &F,
    root: PTy,
    slots: &[Region],
    target: Region,
    stack: &mut Vec<(PTy, bool), A>,
    regs: &mut Vec<Region, A>,
    params: &mut Vec<u32, A>,
) -> Result<(), Form> {
    stack.clear();
    stack.push((root, true));
    let mut cursor = 0usize;
    let mut steps = 0u32;
    while let Some((t, emit)) = stack.pop() {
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
        let emit_own = emit && !matches!(node, PNode::Alias { .. } | PNode::Opaque(..) | PNode::FnDef(..));
        let child_emit = emit_own && !matches!(node, PNode::Dynamic(_));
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
                    stack.push((c, child_emit));
                }
            }
            PNode::Ref(_, c) | PNode::OutRef(c) | PNode::Ptr(_, c) | PNode::Slice(c) | PNode::Array(c, _) | PNode::Pat(c, _) => {
                stack.push((c, child_emit));
            }
            PNode::ExProj { args, term, .. } => {
                stack.push((term, child_emit));
                let Ok(xs) = tys.list(args) else { return Err(Form::SigColumnType) };
                for &c in xs.iter().rev() {
                    stack.push((c, child_emit));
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
