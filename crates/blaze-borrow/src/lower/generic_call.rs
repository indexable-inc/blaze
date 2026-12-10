//! A call of a KNOWN head whose generic arguments carry origins, related through the head's
//! signature instantiated with those arguments; and the one-way flow of a `format_args!`
//! aggregate (piece BR4, census 3's rows 1, 2 and 4: the false findings in derived `eq`, `cmp`,
//! `partial_cmp` and in `write!`).
//!
//! THE CLASS (diagnosed by reading, lib.rs `unify_call` and `call_done`): a call whose operands
//! carry origins and which is not related position by position went through ONE hub origin.
//! The first position of a reference operand only flows INTO the hub, but the hub flows back
//! out into every other position of every operand: so the loan `&__self_0` holds (its top
//! position) reaches the inner positions of `__self_0`'s own type and of the other operand,
//! and through the pattern binding's relation to `self`'s ADT those are the body's
//! placeholders. One finding pair per call: "UnprovenOutlives" (a placeholder holds a local
//! loan) and "Invalidated" (that loan is live, through the placeholder, at the binding's
//! `StorageDead`). Derived `eq` writes `$crate::cmp::PartialEq::eq(&__self_0, &__arg1_0)`:
//! a known head (`fn eq(&self, other: &Rhs) -> bool`, no lifetime written) whose generic
//! argument `Self = &F` carries an origin, so `call_done` skipped `call_by_signature` and took
//! the hub. The hub also made `__self_0`'s own two positions (`&'2 &'5 str` for a field
//! `&'a str`) equal both ways, which puts `self`'s loans into `'a` (`'s: 'a`, unproven).
//! The supposed cause in flow.md ("inexact places under a peeled reference pattern") is not
//! it: the operands are the exact temps of `&__self_0` and `&__arg1_0`, and the one-way rule
//! does apply to them; it is not enough.
//!
//! THE RULE (the Reference, "Generic parameters" and "Subtyping and Variance"; "Lifetime
//! elision": "Each elided lifetime in the parameters becomes a distinct lifetime parameter"):
//! at one call, every occurrence of a generic parameter `T` in the head's parameter and return
//! types stands for the SAME type argument, so the argument's positions are one set of origins
//! per call, shared by every occurrence and related position by position with each operand's
//! positions there; every region the head's text writes (elided, `'static`) is the
//! signature's own, instantiated as [`Lower::call_by_signature`] does. A late-bound elided
//! region relates to nothing but what the signature says (its implied bounds), so the loan of
//! `&__self_0` reaches no other position. Nothing is unified.
//!
//! `format_args!`: its value is `Arguments<'a>`, which holds each argument as `&'a T` erased
//! (core/src/fmt/rt.rs `Argument<'a>`, built from `&'a T`): each borrow's top position flows
//! into `'a` and each inner position of `T` too (`&'a T` is well formed only when `T: 'a`, the
//! Reference, "Lifetime bounds"), ONE WAY: nothing in `Arguments` can be written back into an
//! argument (every argument is behind a shared reference), so nothing flows out of it.
//!
//! THE SAME RULE for a head that WRITES lifetimes (piece BR3, census 3: 189 bstd bodies were
//! refused `CallWritesLifetimes`): `pick<'a, T>(x: &'a T, y: &u8) -> &'a T` called with
//! `T = &'t u8` has two positions at the call where the head's lifetime part has one, so
//! `call_by_signature` cannot line it up; instantiated as above, it does. Every lifetime
//! parameter of the callee, its container's (early bound) as its own (late bound), is a fresh
//! region per call: a direct call infers all of them at the call site, which is what the
//! early/late split leaves the same for a call (it differs for a fn item turned into a
//! pointer, which is not this path). What holds among the regions of one call:
//! - each operand's positions flow into its parameter's and the output's into the
//!   destination's, the first position of a reference one way and every other both ways (as
//!   `call_by_signature`);
//! - the declared `'a: 'b` ([`SigLife::bounds`]);
//! - the implied bounds of each operand's and the destination's type AS INSTANTIATED (`&'a T`
//!   is well formed only when `T: 'a`: the Reference, "Lifetime bounds", "Implied bounds"),
//!   computed on the caller's types by `ref_ranges`;
//! - the declared `T: 'a` ([`crate::lower::CallBounds::outlives`]): every position of `T`'s argument
//!   outlives the call's `'a` (the Reference, "Trait and lifetime bounds"). Read from the
//!   head's text by the same reader as the lifetime part (sig/outlives.rs), so the `Named`
//!   numbers agree.
//!
//! Refused by name, never guessed (`Form::CallOutlivesUnread`): a declared `T: 'a` over an
//! argument whose lifetimes the lowering neither holds as positions nor relates by a
//! placeholder (param_outlives.rs `unplaced`: an alias, an opaque type, a closure, a trait
//! object, a fn pointer with references; a type parameter of the caller is related by its
//! placeholder), and an argument that carries a lifetime under a bound the reader
//! did not resolve ([`crate::lower::CallBounds::unread_below`]: the container's header declares a
//! type-outlives bound, or the fn's names one that is not a bare parameter). A type parameter
//! index past the call's argument list is a malformed record, refused by name
//! (`Form::CalleeParamPastArgs`).
//!
//! PROJECTIONS (piece BW-A: tempo's false findings at every `for` loop and `it.next()`). The
//! class: `Iterator::next(&mut self) -> Option<Self::Item>` holds a hidden position, so it had
//! no shape and went through `unify_call`'s one hub: the `&'r mut iter` loan flowed into the
//! hub, which is `Iter<'a, u8>`'s `'a` and the item's region, so the mutable borrow lived as
//! long as the iterator: E0499 on the loop's back edge, E0505/E0597 where the collection is
//! dropped or returned. The rule: the Reference, "Implementations", "Generic implementations"
//! (E0207): an impl's lifetime used in an associated type must be constrained, appearing in
//! the self type or the implemented trait; so every lifetime of the type
//! `<A0 as Tr<A1..>>::Name` normalizes to is `'static` or one held by `A0..An`, when `Tr`
//! declares no lifetime parameter (whose argument no type argument carries) and `Name` has no
//! generics of its own (a generic associated type's lifetime arguments are erased from the
//! projection's arguments: portable types hold no regions). Such a CLOSED projection in the
//! OUTPUT, over arguments built of the head's type parameters ([`crate::lower::Mark::Hidden`]), stands at a
//! call for the destination's positions beyond the output's others, each related to every
//! position of those parameters' arguments: they flow into it, and it into them unless it is
//! the destination's top reference. That is a superset of the exact relation (equality with
//! the one true position, or `'static`), so no error is missed; it never relates the `&mut`
//! receiver's region, which is no argument's. An argument whose lifetimes are not all
//! positions (a trait object, whose `Item = &'a u8` is no position of it; a closure's
//! captures) or that holds a type parameter of the body is not taken.
//!
//! What this does not take, relating nothing (`Ok(false)`; the caller refuses or keeps its
//! older path): a projection or opaque type in an input (an input projection's demand depends
//! on its impl's text: impl_call.rs; the one taken is below), and any operand
//! whose positions do not line up one for one with the instantiated parameter.
//! For an input containing one closed projection over lifetime-free arguments, E0207
//! fixes every free region of the normalized type to `'static` when a global impl supplied
//! it. The other arguments of the call can still carry independent lifetimes.
//!
//! A caller's own type parameter `U` in an argument under a declared `T: 'a` is related by its
//! placeholder `ρ_U` (param_outlives.rs: `subset(ρ_U, 'a)`), and lib.rs `call_done` sends a
//! call that owes such a bound here even when no argument carries an origin (`owes`).
//!
//! OPEN PROJECTIONS (piece B7: serde's `Self::Error`, `V::Value`, thiserror's `Self::Target`,
//! census `CallUnrelated Shape` with `OpenProjection`). `<A0 as Tr<'r1.., A1..>>::Name` where
//! `Tr` declares lifetime parameters: by E0207 every lifetime of the type an impl gives it is
//! `'static`, one of the impl's that appears in the self type (a position of `A0..An`'s
//! arguments) or one that appears in the implemented trait (one of `'r1..`). So the projection's
//! INPUTS are the joined arguments' positions (as a closed one's) and the trait reference's
//! lifetime arguments. Since D148 those are the projection node's own slots of the head's
//! region column (`region_arity` of an alias: the trait's lifetime arguments, then a generic
//! associated type's own), laid by the head lowering as the text writes them (`V::Value` under
//! `V: Visitor<'de>` is `<V as Visitor<'de>>::Value`, its slot `'de`; a lending iterator's
//! `Self::Item<'a>` its GAT slot `'a`), and so are the regions written inside its arguments
//! (`<&'a T as Tr>::X`: `'a`). Each is a region of the callee's signature, instantiated at the
//! call as any other: a trait lifetime by the tie (trait_ties.rs) the caller's, a method
//! lifetime fresh. One [`crate::lower::Mark::Proj`] takes every projection; the old reading of the trait's
//! text (`AssocRead`) and of the tie row (`Mark::Open`) is gone, and only an alias whose count
//! the facts do not know is refused ([`crate::lower::ShapeRefusal::CountUnknown`]).
//!
//! OPAQUE TYPES (D148: `impl Trait` in the output). An opaque type's hidden type holds only
//! the lifetimes it captures and the type arguments it is instantiated with (the Reference,
//! "Impl trait", "Capturing"): its inputs are its own slots of the column (the captured
//! lifetimes, as the callee's regions) and the regions and parameters written in its
//! arguments. In the caller it is one position (lib.rs `npos`), the meet of its inputs as an
//! unnormalized projection's: each input flows into it one way. So the value is clean while
//! it is used within what it captures, and a borrow that escapes with it is E0597 when the
//! borrowed local dies. An opaque type in an input is not taken ([`crate::lower::Misfit::InputProjection`]).
//! What flows in is what its value keeps LIVE, decided by its item bounds (rustc_borrowck
//! liveness, rust-lang/rust#116733; lib.rs `opaque_live`): `+ 'static`, nothing; every bound
//! one `'r`, only `'r` (read against the column only for the head's own opaque); else every
//! capture. `c.tag(&y)` with `fn tag(&self, y: &u32) -> impl Sized + '_` keeps only `c` borrowed.
//!
//! At a call the destination's type is the output as the TYPE CHECK normalized it (rule 77:
//! its answer, never solved again). Each projection of the output is found in it by walking
//! the head's output and the destination's type in step ([`crate::lower::Skel`]), so an output with several
//! (`Result<Self::SerializeStruct, Self::Error>`) is split exactly. Where the checker
//! normalized it (an impl answers: `V::Value = Point`), its positions are each related both
//! ways with every input (a superset of the one true input or `'static`, as for a closed
//! projection: rustc's NLL type check equates the normalized type's regions with the impl's,
//! which are the inputs'). Where it is still a projection in the caller (`D::Error`, over the
//! caller's own `D`), it is the caller's OPAQUE type: its one position `ρ` (lib.rs `npos`
//! counts one for an alias) stands for the meet of its inputs, so each input flows into `ρ`
//! ONE way (`input: ρ`: every lifetime it holds outlives the meet), and each caller type
//! parameter `U` its arguments hold flows in by its placeholder `ρ_U` (`U: ρ`). NLL's
//! constraints for `<D as Tr<'r>>::E` (dest) `== <D as Tr<'de>>::E` (callee, instantiated) are
//! `'r == 'de`; a requirement on the destination `ρ: 'x` then reaches every input by
//! transitivity (`'de: 'x`, `ρ_D: 'x`), which is what rustc proves for `<D as Tr<'de>>::E: 'x`
//! (RFC 1214, projection components). What this refuses that rustc accepts: an outlives proven
//! by a where clause on the projection itself (`where V::Value: 'static`), which is not read.
//! The caller's own signature states the same of its own opaque positions (`input: ρ`,
//! [`Lower::own_alias_known`]): each is a placeholder its inputs outlive.
//!
//! A PART WITH NO POSITION (census `CallUnrelated Unaligned(Positions { want: 0, have: 0,
//! exact: false })`, 36 in bstd and 35 in core: `self.0.wrapping_shl(n)`, `self.why.says()`):
//! an operand whose instantiated parameter and own type have no position carries no region, so
//! NLL derives no constraint from it; it is related to nothing, whatever place it is read from
//! (a field of an ADT is an inexact place, holding the whole ADT's origins).

use blaze_air::borrow::{BorrowAirBuilder, Origin, Place};
use blaze_own::Vec;
use blaze_typeck::regions::Region;
use blaze_typeck::{ExprId, ItemKey, PNode, PTy};
use core::alloc::Allocator;

use crate::lower::{At, BodyOut, Facts, Form, Lower, MOST_POSITIONS, Plant, Refusal, Val};

/// One mapped position of an impl's associated type (`type Assoc = U;`) relative to the impl's
/// `Self` type's positions (`SelfPos(k)` or `Static`).
#[derive(Clone, Copy, Debug)]
pub(crate) enum ImplAssocSlot {
    SelfPos(u32),
    Static,
}

impl<'b, 'c, F: Facts, A: Allocator + Copy, R: crate::lower::one_call::CallRule> Lower<'b, 'c, F, A, R> {
    /// Maps each position of `<Self as Trait>::assoc_name` to an exact position of `self_arg_ty`
    /// (or `'static`) by reading `imp`'s filed `impl_header` and `impl_assoc` columns.
    /// Also resolves forwarding `Deref::Target` projections (such as `impl<P: Deref> Deref for
    /// Pin<P> { type Target = P::Target; }` over `&'a mut T`, `&'a T`, or another `Deref` ADT)
    /// up to bounded depth.
    /// Returns `Ok(None)` when either column is unread or cannot be aligned position-for-position.
    pub(crate) fn map_impl_assoc_slots(
        &self,
        imp: ItemKey,
        assoc_name: blaze_typeck::Name,
        self_arg_ty: PTy,
        self_pos_count: u32,
        expected_out: u32,
        e: ExprId,
    ) -> Result<Option<Vec<ImplAssocSlot, A>>, Refusal> {
        const MAX_ASSOC_DEPTH: usize = 8;
        enum OutStep<'r> {
            Ty(PTy, &'r [Region]),
            Slot(ImplAssocSlot),
        }
        struct AssocFrame<'r, A: Allocator + Copy> {
            param_span: Vec<(u32, u32, u32, PTy), A>,
            reg_pos: Vec<(u32, u32), A>,
            ostack: Vec<OutStep<'r>, A>,
            pos_base: u32,
            pos_len: u32,
        }
        let facts: &'b F = self.facts;
        let regions = facts.regions();
        let arity = crate::lower::one_call::FactsArity { facts };
        let heads = crate::Columns::new(facts.region_tys().unwrap_or(self.tys), &arity, &arity);

        let build_frame = |frame_imp: ItemKey,
                           frame_assoc: blaze_typeck::Name,
                           frame_arg_ty: PTy,
                           pos_base: u32,
                           pos_len: u32|
         -> Result<Option<AssocFrame<'b, A>>, Refusal> {
            let Ok((self_col, _)) = regions.impl_header(frame_imp) else {
                return Ok(None);
            };
            let Ok(assoc_col) = regions.impl_assoc(frame_imp, frame_assoc) else {
                return Ok(None);
            };
            // Step 1: align `self_col.ty()` (in `heads`) with `frame_arg_ty` (in `self.tys`) to bind
            // each impl type param `Param(ip)` to `(pos_start, pos_len, actual_ty)` and each impl
            // lifetime param `Region::Param(ir)` to `pos_idx` in `0..pos_len`.
            let mut param_span: Vec<(u32, u32, u32, PTy), A> = Vec::new_in(self.alloc);
            let mut reg_pos: Vec<(u32, u32), A> = Vec::new_in(self.alloc);
            let mut work: Vec<(PTy, &[Region], PTy, u32), A> = Vec::new_in(self.alloc);
            work.push((self_col.ty(), self_col.as_slice(), frame_arg_ty, 0));
            let mut steps = 0u32;
            while let Some((decl, dslots, act, pos_off)) = work.pop() {
                steps += 1;
                if steps > MOST_POSITIONS {
                    return Ok(None);
                }
                let Ok(dnode) = crate::RegionTypes::node(&heads, decl) else {
                    return Ok(None);
                };
                match (dnode, self.node(act, e)?) {
                    (PNode::Param(ip), _) => {
                        let len = self.npos(act, e)?;
                        if let Some(&(_, ps, pl, pa)) = param_span.iter().find(|&&(q, _, _, _)| q == ip) {
                            if ps != pos_off || pl != len || pa != act {
                                return Ok(None);
                            }
                        } else {
                            param_span.push((ip, pos_off, len, act));
                        }
                    }
                    (PNode::Ref(_, di), PNode::Ref(_, ai)) => {
                        let Some(&r0) = dslots.first() else { return Ok(None) };
                        if let Region::Param(ir) = r0
                            && !reg_pos.iter().any(|&(q, _)| q == ir)
                        {
                            reg_pos.push((ir, pos_off));
                        }
                        work.push((di, &dslots[1..], ai, pos_off + 1));
                    }
                    (PNode::Ptr(_, di), PNode::Ptr(_, ai))
                    | (PNode::Slice(di), PNode::Slice(ai))
                    | (PNode::Array(di, _), PNode::Array(ai, _))
                    | (PNode::Pat(di, _), PNode::Pat(ai, _)) => {
                        work.push((di, dslots, ai, pos_off));
                    }
                    (PNode::Tuple(_), PNode::Tuple(al)) => {
                        let Ok(dkids) = crate::RegionTypes::kids(&heads, decl) else { return Ok(None) };
                        let alist = self.list(al, e)?;
                        if dkids.len() as usize != alist.len() {
                            return Ok(None);
                        }
                        let mut doff = 0usize;
                        let mut poff = pos_off;
                        for (i, &ak) in alist.iter().enumerate() {
                            let Some(dk) = dkids.get(i as u32) else { return Ok(None) };
                            let Ok(dc) = crate::RegionTypes::count(&heads, dk) else { return Ok(None) };
                            let dn = dc.get() as usize;
                            let Some(ds) = dslots.get(doff..doff + dn) else { return Ok(None) };
                            doff += dn;
                            let pn = self.npos(ak, e)?;
                            work.push((dk, ds, ak, poff));
                            poff += pn;
                        }
                        if doff != dslots.len() {
                            return Ok(None);
                        }
                    }
                    (PNode::Adt(dk, _), PNode::Adt(ak, al)) if dk == ak => {
                        let lts = self.adt_facts(ak, e)?.lifetimes as usize;
                        let Some(own_dslots) = dslots.get(..lts) else {
                            return Ok(None);
                        };
                        for (i, &r) in own_dslots.iter().enumerate() {
                            if let Region::Param(ir) = r
                                && !reg_pos.iter().any(|&(q, _)| q == ir)
                            {
                                reg_pos.push((ir, pos_off + i as u32));
                            }
                        }
                        let Ok(dkids) = crate::RegionTypes::kids(&heads, decl) else { return Ok(None) };
                        let alist = self.list(al, e)?;
                        if dkids.len() as usize != alist.len() {
                            return Ok(None);
                        }
                        let mut doff = lts;
                        let mut poff = pos_off + lts as u32;
                        for (i, &ak_ty) in alist.iter().enumerate() {
                            let Some(dk_ty) = dkids.get(i as u32) else { return Ok(None) };
                            let Ok(dc) = crate::RegionTypes::count(&heads, dk_ty) else { return Ok(None) };
                            let dn = dc.get() as usize;
                            let Some(ds) = dslots.get(doff..doff + dn) else { return Ok(None) };
                            doff += dn;
                            let pn = self.npos(ak_ty, e)?;
                            work.push((dk_ty, ds, ak_ty, poff));
                            poff += pn;
                        }
                        if doff != dslots.len() {
                            return Ok(None);
                        }
                    }
                    (PNode::Bool, PNode::Bool)
                    | (PNode::Char, PNode::Char)
                    | (PNode::Int(_), PNode::Int(_))
                    | (PNode::Uint(_), PNode::Uint(_))
                    | (PNode::Float(_), PNode::Float(_))
                    | (PNode::Str, PNode::Str)
                    | (PNode::Never, PNode::Never)
                    | (PNode::ConstValue { .. } | PNode::ConstParam(_), _) => {}
                    _ => return Ok(None),
                }
            }
            let mut ostack: Vec<OutStep<'b>, A> = Vec::new_in(self.alloc);
            ostack.push(OutStep::Ty(assoc_col.ty(), assoc_col.as_slice()));
            Ok(Some(AssocFrame { param_span, reg_pos, ostack, pos_base, pos_len }))
        };

        let Some(root_frame) = build_frame(imp, assoc_name, self_arg_ty, 0, self_pos_count)? else {
            return Ok(None);
        };
        // Step 2: walk each frame's `assoc_col.ty()` iteratively in pre-order to map each output position.
        let Ok(cap) = usize::try_from(expected_out) else {
            return Ok(None);
        };
        let mut out: Vec<ImplAssocSlot, A> = Vec::with_capacity_in(cap, self.alloc);
        let mut frames: Vec<AssocFrame<'b, A>, A> = Vec::new_in(self.alloc);
        frames.push(root_frame);
        let mut osteps = 0u32;
        while let Some(frame) = frames.last_mut() {
            let Some(step) = frame.ostack.pop() else {
                frames.pop();
                continue;
            };
            osteps += 1;
            if osteps > MOST_POSITIONS || u32::try_from(out.len()).is_err_and(|_| true) || u32::try_from(out.len()).is_ok_and(|n| n > expected_out) {
                return Ok(None);
            }
            let (decl, dslots) = match step {
                OutStep::Slot(s) => {
                    out.push(s);
                    continue;
                }
                OutStep::Ty(d, ds) => (d, ds),
            };
            let Ok(dnode) = crate::RegionTypes::node(&heads, decl) else {
                return Ok(None);
            };
            let pos_base = frame.pos_base;
            let pos_len = frame.pos_len;
            let map_reg = |r: Region| -> Option<ImplAssocSlot> {
                match r {
                    Region::Static => Some(ImplAssocSlot::Static),
                    Region::Param(ir) => frame.reg_pos.iter().find(|&&(q, _)| q == ir).and_then(|&(_, pos)| {
                        if pos < pos_len {
                            pos_base.checked_add(pos).map(ImplAssocSlot::SelfPos)
                        } else {
                            None
                        }
                    }),
                    Region::Late { .. } => None,
                }
            };
            match dnode {
                PNode::Param(ip) => {
                    let Some(&(_, start, len, _)) = frame.param_span.iter().find(|&&(q, _, _, _)| q == ip) else {
                        return Ok(None);
                    };
                    if start.checked_add(len).is_none_or(|end| end > pos_len) {
                        return Ok(None);
                    }
                    let Some(abs_start) = pos_base.checked_add(start) else { return Ok(None) };
                    for j in 0..len {
                        out.push(ImplAssocSlot::SelfPos(abs_start + j));
                    }
                }
                PNode::Alias { trait_: inner_tr, name: inner_name, .. } if inner_name == blaze_typeck::Name::of("Target") && dslots.is_empty() => {
                    let Ok(dkids) = crate::RegionTypes::kids(&heads, decl) else { return Ok(None) };
                    if dkids.len() != 1 {
                        return Ok(None);
                    }
                    let Some(d0) = dkids.get(0) else { return Ok(None) };
                    let Ok(PNode::Param(ip)) = crate::RegionTypes::node(&heads, d0) else { return Ok(None) };
                    let Some(&(_, start, len, act_ty)) = frame.param_span.iter().find(|&&(q, _, _, _)| q == ip) else {
                        return Ok(None);
                    };
                    if start.checked_add(len).is_none_or(|end| end > pos_len) {
                        return Ok(None);
                    }
                    let Some(abs_start) = pos_base.checked_add(start) else { return Ok(None) };
                    match self.node(act_ty, e)? {
                        // Builtin `impl<T: ?Sized> Deref for &T / &mut T { type Target = T; }`:
                        // slot `start` is the reference's own lifetime; `start + 1 .. start + len`
                        // are `T`'s exact positions in pre-order.
                        PNode::Ref(_, inner_ty) => {
                            let Some(target_len) = len.checked_sub(1) else { return Ok(None) };
                            if self.npos(inner_ty, e)? != target_len {
                                return Ok(None);
                            }
                            for j in 0..target_len {
                                out.push(ImplAssocSlot::SelfPos(abs_start + 1 + j));
                            }
                        }
                        // Forwarding `Deref::Target` through another ADT (e.g. `Pin<Box<T, A>>` or
                        // `Pin<Pin<&mut T>>`): verify the inner impl implements `inner_tr` when its
                        // trait header is filed, then push a bounded child frame offset at `abs_start`.
                        PNode::Adt(inner_adt, _) => {
                            if frames.len() > MAX_ASSOC_DEPTH {
                                return Ok(None);
                            }
                            let Some(inner_imp) = facts.deref_impl(inner_adt) else { return Ok(None) };
                            match regions.impl_header(inner_imp) {
                                Ok((_, Some(inner_tc))) => {
                                    let Ok(PNode::ExTrait(impl_tr, _)) = crate::RegionTypes::node(&heads, inner_tc.ty()) else {
                                        return Ok(None);
                                    };
                                    if impl_tr != inner_tr {
                                        return Ok(None);
                                    }
                                }
                                Ok((_, None)) | Err(blaze_typeck::region_facts::RegionsUnread { .. }) => {}
                            }
                            let Some(child_frame) = build_frame(inner_imp, inner_name, act_ty, abs_start, len)? else {
                                return Ok(None);
                            };
                            frames.push(child_frame);
                        }
                        _ => return Ok(None),
                    }
                }
                PNode::Ref(_, di) => {
                    let Some(&r0) = dslots.first() else { return Ok(None) };
                    let Some(s0) = map_reg(r0) else { return Ok(None) };
                    frame.ostack.push(OutStep::Ty(di, &dslots[1..]));
                    frame.ostack.push(OutStep::Slot(s0));
                }
                PNode::Ptr(_, di) | PNode::Slice(di) | PNode::Array(di, _) | PNode::Pat(di, _) => {
                    frame.ostack.push(OutStep::Ty(di, dslots));
                }
                PNode::Tuple(_) => {
                    let Ok(dkids) = crate::RegionTypes::kids(&heads, decl) else { return Ok(None) };
                    let mut spans: Vec<(PTy, usize, usize), A> = Vec::new_in(self.alloc);
                    let mut off = 0usize;
                    for i in 0..dkids.len() {
                        let Some(dk) = dkids.get(i) else { return Ok(None) };
                        let Ok(dc) = crate::RegionTypes::count(&heads, dk) else { return Ok(None) };
                        let dn = dc.get() as usize;
                        if off + dn > dslots.len() {
                            return Ok(None);
                        }
                        spans.push((dk, off, off + dn));
                        off += dn;
                    }
                    if off != dslots.len() {
                        return Ok(None);
                    }
                    for &(dk, lo, hi) in spans.iter().rev() {
                        let Some(sub) = dslots.get(lo..hi) else { return Ok(None) };
                        frame.ostack.push(OutStep::Ty(dk, sub));
                    }
                }
                PNode::Adt(dk, _) => {
                    let Some(af) = facts.adt(dk) else { return Ok(None) };
                    let lts = af.lifetimes as usize;
                    let Some(own_dslots) = dslots.get(..lts) else {
                        return Ok(None);
                    };
                    let Ok(dkids) = crate::RegionTypes::kids(&heads, decl) else { return Ok(None) };
                    let mut spans: Vec<(PTy, usize, usize), A> = Vec::new_in(self.alloc);
                    let mut off = lts;
                    for i in 0..dkids.len() {
                        let Some(dk_ty) = dkids.get(i) else { return Ok(None) };
                        let Ok(dc) = crate::RegionTypes::count(&heads, dk_ty) else { return Ok(None) };
                        let dn = dc.get() as usize;
                        if off + dn > dslots.len() {
                            return Ok(None);
                        }
                        spans.push((dk_ty, off, off + dn));
                        off += dn;
                    }
                    if off != dslots.len() {
                        return Ok(None);
                    }
                    for &(dk_ty, lo, hi) in spans.iter().rev() {
                        let Some(sub) = dslots.get(lo..hi) else { return Ok(None) };
                        frame.ostack.push(OutStep::Ty(dk_ty, sub));
                    }
                    for &r in own_dslots.iter().rev() {
                        let Some(sr) = map_reg(r) else { return Ok(None) };
                        frame.ostack.push(OutStep::Slot(sr));
                    }
                }
                PNode::Bool
                | PNode::Char
                | PNode::Int(_)
                | PNode::Uint(_)
                | PNode::Float(_)
                | PNode::Str
                | PNode::Never
                | PNode::ConstValue { .. }
                | PNode::ConstParam(_) => {}
                _ => return Ok(None),
            }
        }
        let Ok(out_len) = u32::try_from(out.len()) else {
            return Ok(None);
        };
        if out_len != expected_out {
            return Ok(None);
        }
        Ok(Some(out))
    }

    /// Maps each output lifetime position of an overloaded `Index` / `IndexMut` expression `e`
    /// (`base_ty[idx_ty]`, when `idx_ty` has no lifetime positions) to its exact source position
    /// in `base_ty` (`0..base_pos_count`) or `'static`, using the impls selected at `e`
    /// (`Checked::selected_at(e)`). Handles both direct associated types (`type Output = T`) and
    /// one-level forwarding projections (`impl<T, I: SliceIndex<[T]>, A> Index<I> for Vec<T, A>
    /// { type Output = I::Output; }`), avoiding a coarse `Unified::DerefTarget` that would tie an
    /// unrelated allocator lifetime in `Vec<T, Alloc<'a>>` to the indexed element.
    pub(crate) fn map_index_output_slots(
        &self,
        e: ExprId,
        base_ty: PTy,
        idx_ty: PTy,
        idx_has_slots: bool,
        base_pos_count: u32,
        expected_out: u32,
    ) -> Result<Option<Vec<ImplAssocSlot, A>>, Refusal> {
        let out_name = blaze_typeck::Name::of("Output");
        let facts: &'b F = self.facts;
        let regions = facts.regions();
        let arity = crate::lower::one_call::FactsArity { facts };
        let heads = crate::Columns::new(facts.region_tys().unwrap_or(self.tys), &arity, &arity);
        let selected = self.ck.selected_at(e);
        for row in selected.iter() {
            if row.name != Some(out_name) {
                continue;
            }
            let blaze_typeck::Selected::Impl { imp, .. } = row.selected else { continue };
            let Ok((self_col, trait_col)) = regions.impl_header(imp) else { continue };
            let Ok(assoc_col) = regions.impl_assoc(imp, out_name) else { continue };
            let mut param_span: Vec<(u32, u32, u32), A> = Vec::new_in(self.alloc);
            let mut reg_pos: Vec<(u32, u32), A> = Vec::new_in(self.alloc);
            if !self.align_impl_ty(&heads, self_col.ty(), self_col.as_slice(), base_ty, &mut param_span, &mut reg_pos, e)? {
                continue;
            }
            // Bind any trait type argument (e.g. `I` in `impl<T, I, A> Index<I> for Vec<T, A>`)
            // against `idx_ty` ONLY when `idx_ty` carries 0 lifetime positions (so `param_span`
            // offsets remain exclusively indices into `base`'s origins; when `idx_ty` carries
            // slots like `HashMap::index(&self, key: &Q) -> &V`, `Output = V` resolves solely from
            // `Self`'s bindings, and any `Output` referencing `idx`'s regions safely returns `None`).
            if !idx_has_slots
                && let Some(tc) = trait_col
                && let Ok(crate::Kids::List(hkids)) = crate::RegionTypes::kids(&heads, tc.ty())
                && hkids.len() >= 2
            {
                let h_idx_slots = tc.child(1).or_else(|| {
                    (crate::RegionTypes::count(&heads, hkids[1]).ok().map(|c| c.get()) == Some(0)).then_some(&[][..])
                });
                if let Some(h_idx_slots) = h_idx_slots {
                    let mut dummy_regs: Vec<(u32, u32), A> = Vec::new_in(self.alloc);
                    let _ = self.align_impl_ty(&heads, hkids[1], h_idx_slots, idx_ty, &mut param_span, &mut dummy_regs, e)?;
                }
            }
            // Direct `type Output = ...` (no forwarding projection).
            if let Some(slots) = self.eval_assoc_slots(&heads, assoc_col.ty(), assoc_col.as_slice(), &param_span, &reg_pos, base_pos_count, expected_out) {
                return Ok(Some(slots));
            }
            // One-level forwarding projection (`type Output = <I as SliceIndex<[T]>>::Output`).
            if let Ok(PNode::Alias { trait_: inner_tr, name: inner_name, .. }) = crate::RegionTypes::node(&heads, assoc_col.ty())
                && let Ok(crate::Kids::List(alias_kids)) = crate::RegionTypes::kids(&heads, assoc_col.ty())
            {
                for inner_row in selected.iter() {
                    if inner_row.trait_ != inner_tr || inner_row.name != Some(inner_name) {
                        continue;
                    }
                    let blaze_typeck::Selected::Impl { imp: inner_imp, .. } = inner_row.selected else { continue };
                    let Ok((inner_self, inner_trait)) = regions.impl_header(inner_imp) else { continue };
                    let Ok(inner_assoc) = regions.impl_assoc(inner_imp, inner_name) else { continue };
                    let mut inner_param_span: Vec<(u32, u32, u32), A> = Vec::new_in(self.alloc);
                    let inner_reg_pos: Vec<(u32, u32), A> = Vec::new_in(self.alloc);
                    let mut ok = true;
                    if let Some(&arg0) = alias_kids.first() {
                        ok = self.bind_head_ty(&heads, inner_self.ty(), arg0, &param_span, &mut inner_param_span);
                    }
                    if ok
                        && let Some(itc) = inner_trait
                        && let Ok(crate::Kids::List(ihkids)) = crate::RegionTypes::kids(&heads, itc.ty())
                    {
                        for k in 1..alias_kids.len().min(ihkids.len()) {
                            let (Some(&ih), Some(&ak)) = (ihkids.get(k), alias_kids.get(k)) else {
                                ok = false;
                                break;
                            };
                            if !self.bind_head_ty(&heads, ih, ak, &param_span, &mut inner_param_span) {
                                ok = false;
                                break;
                            }
                        }
                    }
                    if ok
                        && let Some(slots) = self.eval_assoc_slots(
                            &heads,
                            inner_assoc.ty(),
                            inner_assoc.as_slice(),
                            &inner_param_span,
                            &inner_reg_pos,
                            base_pos_count,
                            expected_out,
                        )
                    {
                        return Ok(Some(slots));
                    }
                }
            }
        }
        Ok(None)
    }

    /// Relates region positions shared between `Self` (`base_ty`, origins at
    /// `bi.start + 1..bi.start + bi.len`) and the index argument (`idx_ty`, origins at
    /// `ii.start..ii.start + ii.len`) according to the selected `Index` / `IndexMut` impl header
    /// (for example `impl<'a, 'id, T> Index<BrandedIdx<'id>> for BrandedCol<'a, 'id, T>`, which
    /// requires `'id` on the column and `'id` on the index to unify invariantly even when
    /// `Output = T` carries no lifetime slots).
    pub(crate) fn relate_index_impl_regions(
        &mut self,
        e: ExprId,
        base_ty: PTy,
        idx_ty: PTy,
        base_start: u32,
        base_len: u32,
        idx_start: u32,
        idx_len: u32,
        mutbl: bool,
    ) -> Result<(), Refusal> {
        if !R::RELATES || base_len <= 1 || idx_len == 0 {
            return Ok(());
        }
        let base_pos_count = base_len - 1;
        let out_name = blaze_typeck::Name::of("Output");
        let facts: &'b F = self.facts;
        let regions = facts.regions();
        let arity = crate::lower::one_call::FactsArity { facts };
        let heads = crate::Columns::new(facts.region_tys().unwrap_or(self.tys), &arity, &arity);
        let selected = self.ck.selected_at(e);

        let mut self_params: Vec<(u32, u32, u32), A> = Vec::with_capacity_in(4, self.alloc);
        let mut self_regs: Vec<(Region, u32), A> = Vec::with_capacity_in(8, self.alloc);
        let mut idx_params: Vec<(u32, u32, u32), A> = Vec::with_capacity_in(4, self.alloc);
        let mut idx_regs: Vec<(Region, u32), A> = Vec::with_capacity_in(8, self.alloc);
        let mut matched = false;

        for row in selected.iter() {
            if row.name != Some(out_name) {
                continue;
            }
            let blaze_typeck::Selected::Impl { imp, .. } = row.selected else { continue };
            let Ok((self_col, Some(tc))) = regions.impl_header(imp) else { continue };
            let Ok(crate::Kids::List(hkids)) = crate::RegionTypes::kids(&heads, tc.ty()) else { continue };
            if hkids.len() < 2 {
                continue;
            }
            let Some(h_idx_slots) = tc.child(1) else { continue };
            self_params.clear();
            self_regs.clear();
            idx_params.clear();
            idx_regs.clear();
            if !self.collect_impl_ty_bindings(&heads, self_col.ty(), self_col.as_slice(), base_ty, &mut self_params, &mut self_regs, e)? {
                continue;
            }
            if !self.collect_impl_ty_bindings(&heads, hkids[1], h_idx_slots, idx_ty, &mut idx_params, &mut idx_regs, e)? {
                continue;
            }
            matched = true;
            break;
        }
        if !matched {
            return Ok(());
        }

        let mut base_vars: Vec<crate::lower::Variance, A> = Vec::new_in(self.alloc);
        self.variances_for(crate::lower::TyD::of(base_ty), base_pos_count, &mut base_vars, e)?;
        let mut idx_vars: Vec<crate::lower::Variance, A> = Vec::new_in(self.alloc);
        self.variances_for(crate::lower::TyD::of(idx_ty), idx_len, &mut idx_vars, e)?;

        let relate_slot = |b: &mut BorrowAirBuilder<A>, actual: Origin, formal: Origin, v: crate::lower::Variance| match v {
            crate::lower::Variance::Co => b.subset(actual, formal),
            crate::lower::Variance::Contra => b.subset(formal, actual),
            crate::lower::Variance::In => {
                b.subset(actual, formal);
                b.subset(formal, actual);
            }
        };

        let Ok(base_start_usize) = usize::try_from(base_start) else {
            return Ok(());
        };
        let Some(base_origin_start) = base_start_usize.checked_add(1) else {
            return Ok(());
        };
        let Ok(idx_origin_start) = usize::try_from(idx_start) else {
            return Ok(());
        };

        // 1. Relate explicit `Region::Static` occurrences.
        let mut static_orig: Option<blaze_air::borrow::Origin> = None;
        for &(r, pos) in self_regs.iter() {
            if r == Region::Static
                && let Ok(p) = usize::try_from(pos)
                && let Some(idx_at) = base_origin_start.checked_add(p)
                && let Some(&actual) = self.origs.get(idx_at)
                && let Some(&bv) = base_vars.get(p)
            {
                let st = *static_orig.get_or_insert_with(|| self.universal(Region::Static));
                let v = if mutbl { crate::lower::Variance::In } else { bv };
                relate_slot(&mut self.b, actual, st, v);
            }
        }
        for &(r, pos) in idx_regs.iter() {
            if r == Region::Static
                && let Ok(p) = usize::try_from(pos)
                && let Some(idx_at) = idx_origin_start.checked_add(p)
                && let Some(&actual) = self.origs.get(idx_at)
                && let Some(&iv) = idx_vars.get(p)
            {
                let st = *static_orig.get_or_insert_with(|| self.universal(Region::Static));
                relate_slot(&mut self.b, actual, st, iv);
            }
        }

        // 2. Relate every impl lifetime parameter `Region::Param(ir)` appearing in `Self` and/or
        //    `Idx` (whenever it appears >= 2 times across the two).
        let mut seen_params: Vec<u32, A> =
            Vec::with_capacity_in((self_regs.len() + idx_regs.len()).min(16), self.alloc);
        for &(r, _) in self_regs.iter().chain(idx_regs.iter()) {
            let Region::Param(ir) = r else { continue };
            if seen_params.contains(&ir) {
                continue;
            }
            seen_params.push(ir);
            let total = self_regs.iter().filter(|&&(q, _)| q == r).count()
                + idx_regs.iter().filter(|&&(q, _)| q == r).count();
            if total < 2 {
                continue;
            }
            let formal = self.b.origin(false);
            for &(q, pos) in self_regs.iter() {
                if q == r
                    && let Ok(p) = usize::try_from(pos)
                    && let Some(idx_at) = base_origin_start.checked_add(p)
                    && let Some(&actual) = self.origs.get(idx_at)
                    && let Some(&bv) = base_vars.get(p)
                {
                    let v = if mutbl { crate::lower::Variance::In } else { bv };
                    relate_slot(&mut self.b, actual, formal, v);
                }
            }
            for &(q, pos) in idx_regs.iter() {
                if q == r
                    && let Ok(p) = usize::try_from(pos)
                    && let Some(idx_at) = idx_origin_start.checked_add(p)
                    && let Some(&actual) = self.origs.get(idx_at)
                    && let Some(&iv) = idx_vars.get(p)
                {
                    relate_slot(&mut self.b, actual, formal, iv);
                }
            }
        }

        // 3. Relate type parameters `PNode::Param(ip)` shared between `Self` and `Idx`.
        for &(bp, b_off, b_len) in self_params.iter() {
            if b_len == 0 {
                continue;
            }
            for &(ip, i_off, i_len) in idx_params.iter() {
                if bp != ip || b_len != i_len {
                    continue;
                }
                for k in 0..b_len {
                    let Some(b_pos_u32) = b_off.checked_add(k) else { continue };
                    let Some(i_pos_u32) = i_off.checked_add(k) else { continue };
                    let Ok(b_pos) = usize::try_from(b_pos_u32) else { continue };
                    let Ok(i_pos) = usize::try_from(i_pos_u32) else { continue };
                    let (Some(b_at), Some(i_at)) = (base_origin_start.checked_add(b_pos), idx_origin_start.checked_add(i_pos)) else {
                        continue;
                    };
                    if let (Some(&b_actual), Some(&i_actual), Some(&bv), Some(&iv)) = (
                        self.origs.get(b_at),
                        self.origs.get(i_at),
                        base_vars.get(b_pos),
                        idx_vars.get(i_pos),
                    ) {
                        let formal = self.b.origin(false);
                        let v = if mutbl { crate::lower::Variance::In } else { bv };
                        relate_slot(&mut self.b, b_actual, formal, v);
                        relate_slot(&mut self.b, i_actual, formal, iv);
                    }
                }
            }
        }

        Ok(())
    }

    fn collect_impl_ty_bindings(
        &self,
        heads: &crate::Columns<'_>,
        decl_root: PTy,
        decl_slots: &[Region],
        act_root: PTy,
        param_spans: &mut Vec<(u32, u32, u32), A>,
        reg_occs: &mut Vec<(Region, u32), A>,
        e: ExprId,
    ) -> Result<bool, Refusal> {
        let mut work: Vec<(PTy, &[Region], PTy, u32), A> = Vec::with_capacity_in(16, self.alloc);
        work.push((decl_root, decl_slots, act_root, 0));
        let mut steps = 0u32;
        while let Some((decl, dslots, act, pos_off)) = work.pop() {
            steps += 1;
            if steps > MOST_POSITIONS {
                return Ok(false);
            }
            let Ok(dnode) = crate::RegionTypes::node(heads, decl) else {
                return Ok(false);
            };
            match (dnode, self.node(act, e)?) {
                (PNode::Param(ip), _) => {
                    let len = self.npos(act, e)?;
                    param_spans.push((ip, pos_off, len));
                }
                (PNode::Ref(_, di), PNode::Ref(_, ai))
                | (PNode::OutRef(di), PNode::OutRef(ai)) => {
                    let Some(&r0) = dslots.first() else { return Ok(false) };
                    if matches!(r0, Region::Param(_) | Region::Static) {
                        reg_occs.push((r0, pos_off));
                    }
                    work.push((di, &dslots[1..], ai, pos_off + 1));
                }
                (PNode::Ptr(_, di), PNode::Ptr(_, ai))
                | (PNode::Slice(di), PNode::Slice(ai))
                | (PNode::Array(di, _), PNode::Array(ai, _))
                | (PNode::Pat(di, _), PNode::Pat(ai, _)) => {
                    work.push((di, dslots, ai, pos_off));
                }
                (PNode::Tuple(_), PNode::Tuple(al))
                | (PNode::Union(_), PNode::Union(al)) => {
                    let Ok(dkids) = crate::RegionTypes::kids(heads, decl) else { return Ok(false) };
                    let alist = self.list(al, e)?;
                    let Ok(dkids_len) = usize::try_from(dkids.len()) else { return Ok(false) };
                    if dkids_len != alist.len() {
                        return Ok(false);
                    }
                    let mut doff = 0usize;
                    let mut poff = pos_off;
                    for (i, &ak) in alist.iter().enumerate() {
                        let Ok(i_u32) = u32::try_from(i) else { return Ok(false) };
                        let Some(dk) = dkids.get(i_u32) else { return Ok(false) };
                        let Ok(dc) = crate::RegionTypes::count(heads, dk) else { return Ok(false) };
                        let Ok(dn) = usize::try_from(dc.get()) else { return Ok(false) };
                        let Some(ds) = dslots.get(doff..doff + dn) else { return Ok(false) };
                        doff += dn;
                        let pn = self.npos(ak, e)?;
                        work.push((dk, ds, ak, poff));
                        poff += pn;
                    }
                    if doff != dslots.len() {
                        return Ok(false);
                    }
                }
                (PNode::Record(ds, _), PNode::Record(as_, al)) if ds == as_ => {
                    let Ok(dkids) = crate::RegionTypes::kids(heads, decl) else { return Ok(false) };
                    let alist = self.list(al, e)?;
                    let Ok(dkids_len) = usize::try_from(dkids.len()) else { return Ok(false) };
                    if dkids_len != alist.len() {
                        return Ok(false);
                    }
                    let mut doff = 0usize;
                    let mut poff = pos_off;
                    for (i, &ak) in alist.iter().enumerate() {
                        let Ok(i_u32) = u32::try_from(i) else { return Ok(false) };
                        let Some(dk) = dkids.get(i_u32) else { return Ok(false) };
                        let Ok(dc) = crate::RegionTypes::count(heads, dk) else { return Ok(false) };
                        let Ok(dn) = usize::try_from(dc.get()) else { return Ok(false) };
                        let Some(ds) = dslots.get(doff..doff + dn) else { return Ok(false) };
                        doff += dn;
                        let pn = self.npos(ak, e)?;
                        work.push((dk, ds, ak, poff));
                        poff += pn;
                    }
                    if doff != dslots.len() {
                        return Ok(false);
                    }
                }
                (PNode::Adt(dk, _), PNode::Adt(ak, al)) if dk == ak => {
                    let lts_u32 = self.adt_facts(ak, e)?.lifetimes;
                    let Ok(lts) = usize::try_from(lts_u32) else { return Ok(false) };
                    let Some(own_slots) = dslots.get(..lts) else { return Ok(false) };
                    for (i, &r) in own_slots.iter().enumerate() {
                        let Ok(i_u32) = u32::try_from(i) else { return Ok(false) };
                        if matches!(r, Region::Param(_) | Region::Static) {
                            reg_occs.push((r, pos_off + i_u32));
                        }
                    }
                    let Ok(dkids) = crate::RegionTypes::kids(heads, decl) else { return Ok(false) };
                    let alist = self.list(al, e)?;
                    let Ok(dkids_len) = usize::try_from(dkids.len()) else { return Ok(false) };
                    if dkids_len != alist.len() {
                        return Ok(false);
                    }
                    let mut doff = lts;
                    let mut poff = pos_off + lts_u32;
                    for (i, &ak_ty) in alist.iter().enumerate() {
                        let Ok(i_u32) = u32::try_from(i) else { return Ok(false) };
                        let Some(dk_ty) = dkids.get(i_u32) else { return Ok(false) };
                        let Ok(dc) = crate::RegionTypes::count(heads, dk_ty) else { return Ok(false) };
                        let Ok(dn) = usize::try_from(dc.get()) else { return Ok(false) };
                        let Some(ds) = dslots.get(doff..doff + dn) else { return Ok(false) };
                        doff += dn;
                        let pn = self.npos(ak_ty, e)?;
                        work.push((dk_ty, ds, ak_ty, poff));
                        poff += pn;
                    }
                    if doff != dslots.len() {
                        return Ok(false);
                    }
                }
                (PNode::Bool, PNode::Bool)
                | (PNode::Char, PNode::Char)
                | (PNode::Int(_), PNode::Int(_))
                | (PNode::Uint(_), PNode::Uint(_))
                | (PNode::Float(_), PNode::Float(_))
                | (PNode::Str, PNode::Str)
                | (PNode::Never, PNode::Never) => {}
                _ => return Ok(false),
            }
        }
        Ok(true)
    }

    fn align_impl_ty(
        &self,
        heads: &crate::Columns<'_>,
        decl_root: PTy,
        decl_slots: &[Region],
        act_root: PTy,
        param_span: &mut Vec<(u32, u32, u32), A>,
        reg_pos: &mut Vec<(u32, u32), A>,
        e: ExprId,
    ) -> Result<bool, Refusal> {
        let mut work: Vec<(PTy, &[Region], PTy, u32), A> = Vec::with_capacity_in(16, self.alloc);
        work.push((decl_root, decl_slots, act_root, 0));
        let mut steps = 0u32;
        while let Some((decl, dslots, act, pos_off)) = work.pop() {
            steps += 1;
            if steps > MOST_POSITIONS {
                return Ok(false);
            }
            let Ok(dnode) = crate::RegionTypes::node(heads, decl) else {
                return Ok(false);
            };
            match (dnode, self.node(act, e)?) {
                (PNode::Param(ip), _) => {
                    let len = self.npos(act, e)?;
                    if let Some(&(_, ps, pl)) = param_span.iter().find(|&&(q, _, _)| q == ip) {
                        if ps != pos_off || pl != len {
                            return Ok(false);
                        }
                    } else {
                        param_span.push((ip, pos_off, len));
                    }
                }
                (PNode::Ref(_, di), PNode::Ref(_, ai))
                | (PNode::OutRef(di), PNode::OutRef(ai)) => {
                    let Some(&r0) = dslots.first() else { return Ok(false) };
                    if let Region::Param(ir) = r0
                        && !reg_pos.iter().any(|&(q, _)| q == ir)
                    {
                        reg_pos.push((ir, pos_off));
                    }
                    work.push((di, &dslots[1..], ai, pos_off + 1));
                }
                (PNode::Ptr(_, di), PNode::Ptr(_, ai))
                | (PNode::Slice(di), PNode::Slice(ai))
                | (PNode::Array(di, _), PNode::Array(ai, _))
                | (PNode::Pat(di, _), PNode::Pat(ai, _)) => {
                    work.push((di, dslots, ai, pos_off));
                }
                (PNode::Tuple(_), PNode::Tuple(al))
                | (PNode::Union(_), PNode::Union(al)) => {
                    let Ok(dkids) = crate::RegionTypes::kids(heads, decl) else { return Ok(false) };
                    let alist = self.list(al, e)?;
                    let Ok(dkids_len) = usize::try_from(dkids.len()) else { return Ok(false) };
                    if dkids_len != alist.len() {
                        return Ok(false);
                    }
                    let mut doff = 0usize;
                    let mut poff = pos_off;
                    for (i, &ak) in alist.iter().enumerate() {
                        let Ok(i32_idx) = u32::try_from(i) else { return Ok(false) };
                        let Some(dk) = dkids.get(i32_idx) else { return Ok(false) };
                        let Ok(dc) = crate::RegionTypes::count(heads, dk) else { return Ok(false) };
                        let Ok(dn) = usize::try_from(dc.get()) else { return Ok(false) };
                        let Some(ds) = dslots.get(doff..doff + dn) else { return Ok(false) };
                        doff += dn;
                        let pn = self.npos(ak, e)?;
                        work.push((dk, ds, ak, poff));
                        poff += pn;
                    }
                    if doff != dslots.len() {
                        return Ok(false);
                    }
                }
                (PNode::Record(ds, _), PNode::Record(as_, al)) if ds == as_ => {
                    let Ok(dkids) = crate::RegionTypes::kids(heads, decl) else { return Ok(false) };
                    let alist = self.list(al, e)?;
                    let Ok(dkids_len) = usize::try_from(dkids.len()) else { return Ok(false) };
                    if dkids_len != alist.len() {
                        return Ok(false);
                    }
                    let mut doff = 0usize;
                    let mut poff = pos_off;
                    for (i, &ak) in alist.iter().enumerate() {
                        let Ok(i32_idx) = u32::try_from(i) else { return Ok(false) };
                        let Some(dk) = dkids.get(i32_idx) else { return Ok(false) };
                        let Ok(dc) = crate::RegionTypes::count(heads, dk) else { return Ok(false) };
                        let Ok(dn) = usize::try_from(dc.get()) else { return Ok(false) };
                        let Some(ds) = dslots.get(doff..doff + dn) else { return Ok(false) };
                        doff += dn;
                        let pn = self.npos(ak, e)?;
                        work.push((dk, ds, ak, poff));
                        poff += pn;
                    }
                    if doff != dslots.len() {
                        return Ok(false);
                    }
                }
                (PNode::Adt(dk, _), PNode::Adt(ak, al)) if dk == ak => {
                    let lts_u32 = self.adt_facts(ak, e)?.lifetimes;
                    let Ok(lts) = usize::try_from(lts_u32) else { return Ok(false) };
                    let Some(own_slots) = dslots.get(..lts) else { return Ok(false) };
                    for (i, &r) in own_slots.iter().enumerate() {
                        let Ok(i_u32) = u32::try_from(i) else { return Ok(false) };
                        if let Region::Param(ir) = r
                            && !reg_pos.iter().any(|&(q, _)| q == ir)
                        {
                            reg_pos.push((ir, pos_off + i_u32));
                        }
                    }
                    let Ok(dkids) = crate::RegionTypes::kids(heads, decl) else { return Ok(false) };
                    let alist = self.list(al, e)?;
                    let Ok(dkids_len) = usize::try_from(dkids.len()) else { return Ok(false) };
                    if dkids_len != alist.len() {
                        return Ok(false);
                    }
                    let mut doff = lts;
                    let mut poff = pos_off + lts_u32;
                    for (i, &ak_ty) in alist.iter().enumerate() {
                        let Ok(i_u32) = u32::try_from(i) else { return Ok(false) };
                        let Some(dk_ty) = dkids.get(i_u32) else { return Ok(false) };
                        let Ok(dc) = crate::RegionTypes::count(heads, dk_ty) else { return Ok(false) };
                        let Ok(dn) = usize::try_from(dc.get()) else { return Ok(false) };
                        let Some(ds) = dslots.get(doff..doff + dn) else { return Ok(false) };
                        doff += dn;
                        let pn = self.npos(ak_ty, e)?;
                        work.push((dk_ty, ds, ak_ty, poff));
                        poff += pn;
                    }
                    if doff != dslots.len() {
                        return Ok(false);
                    }
                }
                (PNode::Bool, PNode::Bool)
                | (PNode::Char, PNode::Char)
                | (PNode::Int(_), PNode::Int(_))
                | (PNode::Uint(_), PNode::Uint(_))
                | (PNode::Float(_), PNode::Float(_))
                | (PNode::Str, PNode::Str)
                | (PNode::Never, PNode::Never)
                | (PNode::ConstValue { .. } | PNode::ConstParam(_), _) => {}
                _ => return Ok(false),
            }
        }
        Ok(true)
    }

    /// Structurally aligns a head pattern type `pat` against a head argument type `arg` (both in
    /// `heads`), mapping `pat`'s `Param(jp)` to the `(start, len)` span of `arg` in `outer_params`.
    fn bind_head_ty(
        &self,
        heads: &crate::Columns<'_>,
        pat_root: PTy,
        arg_root: PTy,
        outer_params: &[(u32, u32, u32)],
        inner_params: &mut Vec<(u32, u32, u32), A>,
    ) -> bool {
        let mut work: Vec<(PTy, PTy), A> = Vec::with_capacity_in(16, self.alloc);
        work.push((pat_root, arg_root));
        let mut steps = 0u32;
        while let Some((pat, arg)) = work.pop() {
            steps += 1;
            if steps > MOST_POSITIONS {
                return false;
            }
            let (Ok(pn), Ok(an)) = (crate::RegionTypes::node(heads, pat), crate::RegionTypes::node(heads, arg)) else {
                return false;
            };
            match (pn, an) {
                (PNode::Param(jp), PNode::Param(ip)) => {
                    let Some(&(_, start, len)) = outer_params.iter().find(|&&(q, _, _)| q == ip) else {
                        return false;
                    };
                    if let Some(&(_, ps, pl)) = inner_params.iter().find(|&&(q, _, _)| q == jp) {
                        if ps != start || pl != len {
                            return false;
                        }
                    } else {
                        inner_params.push((jp, start, len));
                    }
                }
                (PNode::Param(jp), _) => {
                    // Concrete type with 0 slots (e.g. `usize` or `Range<usize>`).
                    if crate::RegionTypes::count(heads, arg).ok().map(|c| c.get()) != Some(0) {
                        return false;
                    }
                    if let Some(&(_, ps, pl)) = inner_params.iter().find(|&&(q, _, _)| q == jp) {
                        if ps != 0 || pl != 0 {
                            return false;
                        }
                    } else {
                        inner_params.push((jp, 0, 0));
                    }
                }
                (_, PNode::Param(ip)) => {
                    // An outer param (e.g. `I` in `impl<T, I: SliceIndex<[T]>, A> Index<I> for Vec<T, A>`)
                    // already matched against a 0-slot index type (`usize`, `Range<usize>`, ...), now
                    // unified by typeck with the inner impl's concrete pattern (`usize`, `Range<usize>`).
                    let Some(&(_, _, len)) = outer_params.iter().find(|&&(q, _, _)| q == ip) else {
                        return false;
                    };
                    if len != 0 || crate::RegionTypes::count(heads, pat).ok().map(|c| c.get()) != Some(0) {
                        return false;
                    }
                    let mut pwork: Vec<PTy, A> = Vec::with_capacity_in(16, self.alloc);
                    pwork.push(pat);
                    let mut psteps = 0u32;
                    while let Some(sub) = pwork.pop() {
                        psteps += 1;
                        if psteps > MOST_POSITIONS {
                            return false;
                        }
                        let Ok(sn) = crate::RegionTypes::node(heads, sub) else { return false };
                        if let PNode::Param(jp) = sn {
                            if let Some(&(_, ps, pl)) = inner_params.iter().find(|&&(q, _, _)| q == jp) {
                                if ps != 0 || pl != 0 {
                                    return false;
                                }
                            } else {
                                inner_params.push((jp, 0, 0));
                            }
                        } else {
                            let Ok(sk) = crate::RegionTypes::kids(heads, sub) else { return false };
                            for i in 0..sk.len() {
                                let Some(sc) = sk.get(i) else { return false };
                                pwork.push(sc);
                            }
                        }
                    }
                }
                (PNode::Slice(pi), PNode::Slice(ai))
                | (PNode::Ptr(_, pi), PNode::Ptr(_, ai))
                | (PNode::Array(pi, _), PNode::Array(ai, _))
                | (PNode::Pat(pi, _), PNode::Pat(ai, _)) => {
                    work.push((pi, ai));
                }
                (_, _) if crate::head_eq(pn, an) => {
                    let (Ok(pk), Ok(ak)) = (crate::RegionTypes::kids(heads, pat), crate::RegionTypes::kids(heads, arg)) else {
                        return false;
                    };
                    if pk.len() != ak.len() {
                        return false;
                    }
                    for i in 0..pk.len() {
                        let (Some(pc), Some(ac)) = (pk.get(i), ak.get(i)) else { return false };
                        work.push((pc, ac));
                    }
                }
                _ => return false,
            }
        }
        true
    }

    fn eval_assoc_slots(
        &self,
        heads: &crate::Columns<'_>,
        assoc_ty: PTy,
        assoc_slots: &[Region],
        param_span: &[(u32, u32, u32)],
        reg_pos: &[(u32, u32)],
        self_pos_count: u32,
        expected_out: u32,
    ) -> Option<Vec<ImplAssocSlot, A>> {
        enum OutStep<'r> {
            Ty(PTy, &'r [Region]),
            Slot(ImplAssocSlot),
        }
        let facts: &'b F = self.facts;
        let cap = usize::try_from(expected_out).ok()?;
        let mut out: Vec<ImplAssocSlot, A> = Vec::with_capacity_in(cap, self.alloc);
        let mut ostack: Vec<OutStep<'_>, A> = Vec::new_in(self.alloc);
        ostack.push(OutStep::Ty(assoc_ty, assoc_slots));
        let mut osteps = 0u32;
        while let Some(step) = ostack.pop() {
            osteps += 1;
            if osteps > MOST_POSITIONS || out.len() > cap {
                return None;
            }
            let (decl, dslots) = match step {
                OutStep::Slot(s) => {
                    out.push(s);
                    continue;
                }
                OutStep::Ty(d, ds) => (d, ds),
            };
            let Ok(dnode) = crate::RegionTypes::node(heads, decl) else { return None };
            let map_reg = |r: Region| -> Option<ImplAssocSlot> {
                match r {
                    Region::Static => Some(ImplAssocSlot::Static),
                    Region::Param(ir) => reg_pos.iter().find(|&&(q, _)| q == ir).map(|&(_, pos)| ImplAssocSlot::SelfPos(pos)),
                    Region::Late { .. } => None,
                }
            };
            match dnode {
                PNode::Param(ip) => {
                    let &(_, start, len) = param_span.iter().find(|&&(q, _, _)| q == ip)?;
                    if start + len > self_pos_count {
                        return None;
                    }
                    for j in 0..len {
                        out.push(ImplAssocSlot::SelfPos(start + j));
                    }
                }
                PNode::Ref(_, di) => {
                    let &r0 = dslots.first()?;
                    let s0 = map_reg(r0)?;
                    ostack.push(OutStep::Ty(di, &dslots[1..]));
                    ostack.push(OutStep::Slot(s0));
                }
                PNode::Ptr(_, di) | PNode::Slice(di) | PNode::Array(di, _) | PNode::Pat(di, _) => {
                    ostack.push(OutStep::Ty(di, dslots));
                }
                PNode::Tuple(_) => {
                    let Ok(dkids) = crate::RegionTypes::kids(heads, decl) else { return None };
                    let mut spans: Vec<(PTy, usize, usize), A> = Vec::new_in(self.alloc);
                    let mut off = 0usize;
                    for i in 0..dkids.len() {
                        let dk = dkids.get(i)?;
                        let Ok(dc) = crate::RegionTypes::count(heads, dk) else { return None };
                        let dn = usize::try_from(dc.get()).ok()?;
                        if off + dn > dslots.len() {
                            return None;
                        }
                        spans.push((dk, off, off + dn));
                        off += dn;
                    }
                    if off != dslots.len() {
                        return None;
                    }
                    for &(dk, lo, hi) in spans.iter().rev() {
                        ostack.push(OutStep::Ty(dk, dslots.get(lo..hi)?));
                    }
                }
                PNode::Adt(dk, _) => {
                    let af = facts.adt(dk)?;
                    let lts = usize::try_from(af.lifetimes).ok()?;
                    let own_slots = dslots.get(..lts)?;
                    let Ok(dkids) = crate::RegionTypes::kids(heads, decl) else { return None };
                    let mut spans: Vec<(PTy, usize, usize), A> = Vec::new_in(self.alloc);
                    let mut off = lts;
                    for i in 0..dkids.len() {
                        let dk_ty = dkids.get(i)?;
                        let Ok(dc) = crate::RegionTypes::count(heads, dk_ty) else { return None };
                        let dn = usize::try_from(dc.get()).ok()?;
                        if off + dn > dslots.len() {
                            return None;
                        }
                        spans.push((dk_ty, off, off + dn));
                        off += dn;
                    }
                    if off != dslots.len() {
                        return None;
                    }
                    for &(dk_ty, lo, hi) in spans.iter().rev() {
                        ostack.push(OutStep::Ty(dk_ty, dslots.get(lo..hi)?));
                    }
                    for &r in own_slots.iter().rev() {
                        let sr = map_reg(r)?;
                        ostack.push(OutStep::Slot(sr));
                    }
                }
                PNode::Bool
                | PNode::Char
                | PNode::Int(_)
                | PNode::Uint(_)
                | PNode::Float(_)
                | PNode::Str
                | PNode::Never
                | PNode::ConstValue { .. }
                | PNode::ConstParam(_) => {}
                _ => return None,
            }
        }
        (out.len() == cap).then_some(out)
    }

    /// The body's own signature's projections over its own type parameters (each one position,
    /// a placeholder: lib.rs `signature`): each is the meet of its inputs ("OPEN
    /// PROJECTIONS"), so every type parameter `U` its arguments hold outlives it (`ρ_U: ρ`),
    /// and, for `<Param(q) as Tr<'r..>>::Name`, each lifetime `'r` of the body's one read row
    /// for `(q, Tr)`. Known, as the signature's other implied bounds are. Call once the whole
    /// signature is laid (`param_origin` reads every implied bound). The rest of a local whose
    /// type holds a closure or coroutine is skipped: knowing less is never unsound.
    pub(crate) fn own_alias_known(&mut self, nparams: u32, root: ExprId) -> Result<(), Refusal> {
        if self.plant == Plant::NoKnown {
            return Ok(());
        }
        let facts: &'b F = self.facts;
        let Ok(sig) = facts.sig(self.body.owner) else { return Ok(()) };
        let own = facts.ties(self.body.owner);
        let mut stack: Vec<PTy, A> = Vec::new_in(self.alloc);
        let mut held: Vec<u32, A> = Vec::new_in(self.alloc);
        for l in 0..=nparams as usize {
            if l == 0 && !matches!(sig.body(), BodyOut::Output) {
                continue;
            }
            let (Some(&t), Some(&(start, n))) = (self.local_ty.get(l), self.local_origs.get(l)) else { continue };
            let mut at = start + u32::from(t.wrap.is_some());
            stack.clear();
            stack.push(t.ty);
            let mut steps = 0u32;
            while let Some(x) = stack.pop() {
                steps += 1;
                if steps > MOST_POSITIONS {
                    return self.refuse(Form::Bound, root);
                }
                match self.node(x, root)? {
                    PNode::Ref(_, i) => {
                        at += 1;
                        stack.push(i);
                    }
                    PNode::Ptr(_, i) | PNode::Slice(i) | PNode::Pat(i, _) | PNode::Array(i, _) => stack.push(i),
                    PNode::Tuple(xs) | PNode::Record(_, xs) | PNode::Union(xs) => {
                        for &y in self.list(xs, root)?.iter().rev() {
                            stack.push(y);
                        }
                    }
                    PNode::Adt(k, xs) => {
                        at += self.adt_facts(k, root)?.lifetimes;
                        for &y in self.list(xs, root)?.iter().rev() {
                            stack.push(y);
                        }
                    }
                    PNode::Opaque(..) | PNode::Dynamic(_) => at += 1,
                    // A fn pointer's positions (lane B15: lib.rs `npos`) are skipped whole: a
                    // projection in its inputs or output is no implied fact of the signature
                    // (a fn pointer's well-formedness does not hold its parameters'), and
                    // knowing less is never unsound.
                    PNode::FnPtr(..) => at += self.npos(x, root)?,
                    PNode::Alias { trait_, args, .. } => {
                        if at >= start + n {
                            break;
                        }
                        let o = self.origs[at as usize];
                        at += 1;
                        let xs = self.list(args, root)?;
                        held.clear();
                        for &y in xs {
                            self.unplaced(y, root, &mut held)?;
                        }
                        for h in 0..held.len() {
                            let u = self.param_origin(held[h]);
                            self.b.known(u, o);
                        }
                        let PNode::Param(q) = (match xs.first() {
                            Some(&f) => self.node(f, root)?,
                            None => continue,
                        }) else {
                            continue;
                        };
                        let Some(own) = own else { continue };
                        let mut rows = own.rows.iter().filter(|r| r.param == q && r.trait_ == trait_);
                        let (Some(row), None) = (rows.next(), rows.next()) else { continue };
                        if !row.read {
                            continue;
                        }
                        let Some(mine) = own.regions.get(row.lo as usize..row.hi as usize) else { return self.refuse(Form::Malformed, root) };
                        for &r in mine {
                            let x = self.universal(r);
                            self.b.known(x, o);
                        }
                    }
                    PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. } => break,
                    _ => {}
                }
            }
        }
        Ok(())
    }

    /// The `format_args!` aggregate into `dest` (`Arguments<'a>`): every position of every
    /// borrowed argument flows one way into every position of `dest` (the module's rule).
    pub(crate) fn fmt_args_flow(&mut self, parts: &[Val], dest: Place) {
        let d = self.info(dest);
        for v in parts {
            let At::Place(p) = v.at else { continue };
            let s = self.info(p);
            for k in s.start..s.start + s.len {
                let from = self.origs[k as usize];
                for j in d.start..d.start + d.len {
                    let into = self.origs[j as usize];
                    self.b.subset(from, into);
                }
            }
        }
    }
}
