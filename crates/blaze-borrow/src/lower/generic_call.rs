//! Maps impl lifetime and type parameters to positions in a receiver or index.
//! Deref forwarding needs the actual type as well as its span. Index output
//! needs only the span. Impl obligations go through the full relation.
//!
//! General signature instantiation and clause solving live in `one_call`.

use blaze_flow::flow::Place;
use blaze_flow::ScratchVec;
use blaze_own::BTreeMap;
use blaze_typeck::regions::Region;
use blaze_typeck::{ExprId, ItemKey, PNode, PTy};
use core::alloc::Allocator;

use crate::RegionTypes;
use crate::lower::{At, Facts, Form, Lower, MOST_POSITIONS, Refusal, Val};

/// One mapped position of an impl's associated type (`type Assoc = U;`) relative to the impl's
/// `Self` type's positions (`SelfPos(k)` or `Static`).
#[derive(Clone, Copy, Debug)]
pub(crate) enum ImplAssocSlot {
    SelfPos(u32),
    Static,
}

type Spans<A> = BTreeMap<u32, (u32, u32), A>;
type Positions<A> = BTreeMap<u32, Option<u32>, A>;

enum Bindings<'a, A: Allocator> {
    Deref(&'a mut BTreeMap<u32, (u32, u32, PTy), A>, &'a mut Positions<A>),
    Index(&'a mut Spans<A>, Option<&'a mut Positions<A>>),
}

impl<A: Allocator + Copy> Bindings<'_, A> {
    fn bind(&mut self, p: u32, start: u32, len: u32, ty: PTy) -> bool {
        // Repeated zero-slot parameters can straddle a lifetime-bearing
        // argument. Every empty span denotes the same set of positions.
        let start = if len == 0 { 0 } else { start };
        match self {
            Self::Deref(spans, _) => *spans.entry(p).or_insert((start, len, ty)) == (start, len, ty),
            Self::Index(spans, _) => *spans.entry(p).or_insert((start, len)) == (start, len),
        }
    }

    fn region(&mut self, r: Region, pos: u32) {
        match self {
            Self::Deref(_, regs) | Self::Index(_, Some(regs)) => {
                if let Region::Param(ir) = r {
                    // A repeated lifetime can draw from either occurrence. A single
                    // SelfPos cannot witness both. Only lose precision if the
                    // associated type actually uses this parameter.
                    let slot = regs.entry(ir).or_insert(Some(pos));
                    if *slot != Some(pos) {
                        *slot = None;
                    }
                }
            }
            Self::Index(_, None) => {}
        }
    }
}

/// Emit the node's own positions, then visit its children in declaration
/// order. A single cursor consumes the column without recounting subtrees.
fn schedule_output<A: Allocator + Copy>(
    heads: &crate::Columns<'_>,
    tys: blaze_typeck::PTys<'_>,
    (decl, node): (PTy, PNode),
    slots: &mut &[Region],
    stack: &mut ScratchVec<PTy, A>,
    out: &mut ScratchVec<ImplAssocSlot, A>,
    map: impl Fn(Region) -> Option<ImplAssocSlot>,
) -> Option<()> {
    if let PNode::Record(schema, list) = node {
        // Substituting an open tail can reorder the fields.
        if tys.record_names(schema)?.len() != crate::index32(list.len) {
            return None;
        }
    }
    match node {
        PNode::Ref(..) | PNode::OutRef(_) | PNode::Ptr(..) | PNode::Slice(_) | PNode::Array(..)
        | PNode::Pat(..) | PNode::Tuple(_) | PNode::Record(..) | PNode::Adt(..) => {
            let n = usize::try_from(heads.own(decl).ok()?.get()).ok()?;
            if n > slots.len() {
                return None;
            }
            let (regions, rest) = (*slots).split_at(n);
            *slots = rest;
            for &r in regions {
                out.push(map(r)?);
            }
            let kids = heads.kids(decl).ok()?;
            for i in (0..kids.len()).rev() {
                stack.push(kids.get(i)?);
            }
        }
        PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_) | PNode::Str
        | PNode::Never | PNode::ConstValue { .. } | PNode::ConstParam(_) => {}
        PNode::Union(_) | PNode::FnDef(..) | PNode::FnPtr(..)
        | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. } | PNode::Param(_)
        | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer | PNode::Error | PNode::Dynamic(_)
        | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(_) | PNode::Foreign(_) => return None,
    }
    Some(())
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
    ) -> Result<Option<ScratchVec<ImplAssocSlot, A>>, Refusal> {
        const MAX_ASSOC_DEPTH: usize = 8;
        struct AssocFrame<'r, A: Allocator + Copy> {
            param_span: BTreeMap<u32, (u32, u32, PTy), A>,
            reg_pos: Positions<A>,
            ostack: ScratchVec<PTy, A>,
            slots: &'r [Region],
            pos_base: u32,
            pos_len: u32,
        }
        let facts: &'b F = self.facts;
        let regions = facts.regions();
        let arity = crate::lower::one_call::FactsArity { facts };
        let head_tys = facts.region_tys().unwrap_or(self.tys);
        let heads = crate::Columns::new(head_tys, &arity, &arity);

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
            let mut param_span = BTreeMap::new_in(self.alloc);
            let mut reg_pos = BTreeMap::new_in(self.alloc);
            let bindings = Bindings::Deref(&mut param_span, &mut reg_pos);
            if !self.align_impl_ty(&heads, self_col.ty(), self_col.as_slice(), frame_arg_ty, pos_len, bindings, e)? {
                return Ok(None);
            }
            let mut ostack = ScratchVec::new_in(self.alloc);
            ostack.push(assoc_col.ty());
            Ok(Some(AssocFrame { param_span, reg_pos, ostack, slots: assoc_col.as_slice(), pos_base, pos_len }))
        };

        let Some(root_frame) = build_frame(imp, assoc_name, self_arg_ty, 0, self_pos_count)? else {
            return Ok(None);
        };
        // Step 2: walk each frame's `assoc_col.ty()` iteratively in pre-order to map each output position.
        let Ok(cap) = usize::try_from(expected_out) else {
            return Ok(None);
        };
        let mut out: ScratchVec<ImplAssocSlot, A> = ScratchVec::with_capacity_in(cap, self.alloc);
        let mut frames: ScratchVec<AssocFrame<'b, A>, A> = ScratchVec::new_in(self.alloc);
        frames.push(root_frame);
        let mut osteps = 0u32;
        while let Some(frame) = frames.last_mut() {
            let Some(decl) = frame.ostack.pop() else {
                if !frame.slots.is_empty() {
                    return Ok(None);
                }
                frames.pop();
                continue;
            };
            osteps += 1;
            if osteps > MOST_POSITIONS || out.len() > cap {
                return Ok(None);
            }
            let Ok(dnode) = crate::RegionTypes::node(&heads, decl) else {
                return Ok(None);
            };
            let pos_base = frame.pos_base;
            let pos_len = frame.pos_len;
            let reg_pos = &frame.reg_pos;
            let map_reg = |r: Region| -> Option<ImplAssocSlot> {
                match r {
                    Region::Static => Some(ImplAssocSlot::Static),
                    Region::Param(ir) => reg_pos.get(&ir).copied().flatten().and_then(|pos| {
                        if pos < pos_len {
                            pos_base.checked_add(pos).map(ImplAssocSlot::SelfPos)
                        } else {
                            None
                        }
                    }),
                    Region::Late { .. } => None,
                }
            };
            if let PNode::Param(ip) = dnode {
                let Some(&(start, len, _)) = frame.param_span.get(&ip) else {
                    return Ok(None);
                };
                if start.checked_add(len).map_or(true, |end| end > pos_len) {
                    return Ok(None);
                }
                let Some(abs_start) = pos_base.checked_add(start) else { return Ok(None) };
                let Some(end) = abs_start.checked_add(len) else { return Ok(None) };
                for pos in abs_start..end {
                    out.push(ImplAssocSlot::SelfPos(pos));
                }
            } else if let PNode::Alias { trait_: inner_tr, name: inner_name, .. } = dnode {
                if inner_name != blaze_typeck::Name::of("Target") {
                    return Ok(None);
                }
                // A same-named associated type of a different trait need not
                // project the referent, even when its Self is a reference.
                let Ok((_, Some(tc))) = regions.impl_header(imp) else { return Ok(None) };
                if !matches!(heads.node(tc.ty()), Ok(PNode::ExTrait(tr, _)) if tr == inner_tr) {
                    return Ok(None);
                }
                let Ok(dkids) = crate::RegionTypes::kids(&heads, decl) else { return Ok(None) };
                if dkids.len() != 1 {
                    return Ok(None);
                }
                let Some(d0) = dkids.get(0) else { return Ok(None) };
                let Ok(PNode::Param(ip)) = crate::RegionTypes::node(&heads, d0) else { return Ok(None) };
                let Some(&(start, len, act_ty)) = frame.param_span.get(&ip) else {
                    return Ok(None);
                };
                if start.checked_add(len).map_or(true, |end| end > pos_len) {
                    return Ok(None);
                }
                let Some(abs_start) = pos_base.checked_add(start) else { return Ok(None) };
                let actual = self.node(act_ty, e)?;
                // Builtin `impl<T: ?Sized> Deref for &T / &mut T { type Target = T; }`:
                // slot `start` is the reference's own lifetime; `start + 1 .. start + len`
                // are `T`'s exact positions in pre-order.
                if let PNode::Ref(_, inner_ty) = actual {
                    let Some(target_len) = len.checked_sub(1) else { return Ok(None) };
                    if self.npos(inner_ty, e)? != target_len {
                        return Ok(None);
                    }
                    let Some(end) = abs_start.checked_add(len) else { return Ok(None) };
                    for pos in (abs_start..end).skip(1) {
                        out.push(ImplAssocSlot::SelfPos(pos));
                    }
                } else if let PNode::Adt(inner_adt, _) = actual {
                    // Verify the forwarding impl's trait before entering its child frame.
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
                        Ok((_, None)) | Err(blaze_typeck::region_facts::RegionsUnread { .. }) => return Ok(None),
                    }
                    let Some(child_frame) = build_frame(inner_imp, inner_name, act_ty, abs_start, len)? else {
                        return Ok(None);
                    };
                    frames.push(child_frame);
                } else {
                    return Ok(None);
                }
            } else if schedule_output(&heads, head_tys, (decl, dnode), &mut frame.slots, &mut frame.ostack, &mut out, map_reg).is_none() {
                return Ok(None);
            }
        }
        Ok((out.len() == cap).then_some(out))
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
    ) -> Result<Option<ScratchVec<ImplAssocSlot, A>>, Refusal> {
        let out_name = blaze_typeck::Name::of("Output");
        let facts: &'b F = self.facts;
        let regions = facts.regions();
        let arity = crate::lower::one_call::FactsArity { facts };
        let heads = crate::Columns::new(facts.region_tys().unwrap_or(self.tys), &arity, &arity);
        let Some(imp) = self.index_impl(e, base_ty, idx_ty)? else { return Ok(None) };
        let Ok((self_col, trait_col)) = regions.impl_header(imp) else { return Ok(None) };
        let Ok(assoc_col) = regions.impl_assoc(imp, out_name) else { return Ok(None) };
        let mut param_span = BTreeMap::new_in(self.alloc);
        let mut reg_pos = BTreeMap::new_in(self.alloc);
        let bindings = Bindings::Index(&mut param_span, Some(&mut reg_pos));
        if !self.align_impl_ty(&heads, self_col.ty(), self_col.as_slice(), base_ty, base_pos_count, bindings, e)? {
            return Ok(None);
        }
        // Direct Output may use the base even when the index has its own positions.
        if let Some(slots) = self.eval_assoc_slots(&heads, assoc_col.ty(), assoc_col.as_slice(), &param_span, &reg_pos, base_pos_count, expected_out) {
            return Ok(Some(slots));
        }
        // One-level forwarding (`type Output = <I as SliceIndex<[T]>>::Output`).
        // Never keep partial bindings after a failed index alignment, or interpret
        // an index position as a position of the base.
        let Ok(PNode::Alias { trait_: inner_tr, name: inner_name, .. }) = heads.node(assoc_col.ty()) else {
            return Ok(None);
        };
        let Ok(crate::Kids::List(alias_kids)) = heads.kids(assoc_col.ty()) else { return Ok(None) };
        let Some(&arg0) = alias_kids.first() else { return Ok(None) };
        if !idx_has_slots {
            let Some(tc) = trait_col else { return Ok(None) };
            let Ok(crate::Kids::List(hkids)) = heads.kids(tc.ty()) else { return Ok(None) };
            let Some(&idx) = hkids.get(1) else { return Ok(None) };
            let Some(slots) = tc.child(1) else { return Ok(None) };
            if !self.align_impl_ty(&heads, idx, slots, idx_ty, 0, Bindings::Index(&mut param_span, None), e)? {
                return Ok(None);
            }
        }
        // Select once before walking any header. Multiple different answers
        // to the forwarded projection do not prove an exact position.
        let mut inner = None;
        for row in self.ck.selected_at(e) {
            if row.trait_ != inner_tr || row.name != Some(inner_name) {
                continue;
            }
            let blaze_typeck::Selected::Impl { imp, .. } = row.selected else { return Ok(None) };
            if inner.replace(imp).map_or(false, |prev| prev != imp) {
                return Ok(None);
            }
        }
        let Some(inner_imp) = inner else { return Ok(None) };
        let Ok((inner_self, inner_trait)) = regions.impl_header(inner_imp) else { return Ok(None) };
        let Ok(inner_assoc) = regions.impl_assoc(inner_imp, inner_name) else { return Ok(None) };
        let mut inner_params = BTreeMap::new_in(self.alloc);
        if !self.bind_head_ty(&heads, inner_self.ty(), arg0, &param_span, &mut inner_params) {
            return Ok(None);
        }
        let Some(itc) = inner_trait else { return Ok(None) };
        let Ok(PNode::ExTrait(tr, _)) = heads.node(itc.ty()) else { return Ok(None) };
        let Ok(crate::Kids::List(ihkids)) = heads.kids(itc.ty()) else { return Ok(None) };
        if tr != inner_tr || ihkids.len() != alias_kids.len() {
            return Ok(None);
        }
        for (&ih, &ak) in ihkids.iter().zip(alias_kids.iter()).skip(1) {
            if !self.bind_head_ty(&heads, ih, ak, &param_span, &mut inner_params) {
                return Ok(None);
            }
        }
        Ok(self.eval_assoc_slots(
            &heads, inner_assoc.ty(), inner_assoc.as_slice(), &inner_params,
            &BTreeMap::new_in(self.alloc), base_pos_count, expected_out,
        ))
    }

    fn index_impl(&self, e: ExprId, base: PTy, idx: PTy) -> Result<Option<ItemKey>, Refusal> {
        let mut found = None;
        for row in self.ck.selected_at(e) {
            if row.name == Some(blaze_typeck::Name::of("Output")) && self.list(row.args, e)? == [base, idx] {
                let blaze_typeck::Selected::Impl { imp, .. } = row.selected else { return Ok(None) };
                if found.replace(imp).map_or(false, |prev| prev != imp) {
                    return Ok(None);
                }
            }
        }
        Ok(found)
    }

    /// The receiver's first slot is the temporary autoref, never part of
    /// the impl's Self. Prove the selected header even for a zero-slot
    /// projection: e.g. `impl<T: 'static> Index<usize> for Wrap<T>`.
    pub(super) fn prove_place_operator(
        &mut self,
        base: crate::lower::TyD,
        borrow: crate::lower::PInfo,
        index: Option<Val>,
        output: crate::lower::TyD,
        mutable: bool,
        e: ExprId,
    ) -> Result<(), Refusal> {
        if !R::RELATES {
            return Ok(());
        }
        let (Some(start), Some(len)) = (borrow.start.checked_add(1), borrow.len.checked_sub(1)) else {
            return self.refuse(Form::Malformed, e);
        };
        let subject = (base, Some(crate::lower::PInfo { start, len, ..borrow }));
        let mut closed = self.closed_call_type(base, e)? && self.closed_call_type(output, e)?;
        let imp = if let Some(idx) = index {
            closed &= self.closed_call_type(idx.ty, e)?;
            let Some(imp) = self.index_impl(e, base.ty, idx.ty.ty)? else { return self.refuse(Form::CalleeUnknown, e) };
            Some(imp)
        } else if let PNode::Adt(adt, _) = self.node(base.ty, e)? {
            self.facts.deref_impl(adt)
        } else {
            None
        };
        let Some(imp) = imp else {
            return if closed { Ok(()) } else { self.refuse(Form::CalleeUnknown, e) };
        };
        // A closed application may have no region head (e.g. indexing
        // [u8] by RangeFull). A refused head still propagates below.
        if closed && matches!(self.facts.regions().impl_header(imp),
            Err(crate::lower::RegionsUnread { why: crate::lower::UnreadWhy::NoHead, .. })) {
            return Ok(());
        }
        if let Some(idx) = index {
            let at = match idx.at {
                At::Place(ip) => Some(self.info(ip)),
                At::Const => None,
            };
            self.prove_operator_impl(imp, &[subject, (idx.ty, at)], e)?;
        } else {
            self.prove_operator_impl(imp, &[subject], e)?;
        }
        // Typeck registers the additional DerefMut / IndexMut obligation
        // without exporting its impl. The shared impl cannot witness that
        // separate proof. Only closed operations have no region to constrain.
        if mutable && !closed {
            return self.refuse(Form::CalleeUnknown, e);
        }
        Ok(())
    }

    fn align_impl_ty(
        &self,
        heads: &crate::Columns<'_>,
        decl_root: PTy,
        decl_slots: &[Region],
        act_root: PTy,
        expected: u32,
        mut bindings: Bindings<'_, A>,
        e: ExprId,
    ) -> Result<bool, Refusal> {
        // Both columns are in preorder. Only a substituted parameter needs
        // its actual width; recounting every child revisits entire subtrees.
        let mut work = crate::lower::SmallStack::<(PTy, PTy), 8, A>::new_in(self.alloc);
        work.push((decl_root, act_root));
        let mut dslots = decl_slots;
        let mut pos_off = 0u32;
        let mut steps = 0u32;
        while let Some((decl, act)) = work.pop() {
            steps += 1;
            if steps > MOST_POSITIONS {
                return Ok(false);
            }
            let Ok(dnode) = heads.node(decl) else { return Ok(false) };
            let (al, own) = match (dnode, self.node(act, e)?) {
                (PNode::Param(ip), _) => {
                    let width = self.npos(act, e)?;
                    if !bindings.bind(ip, pos_off, width, act) {
                        return Ok(false);
                    }
                    let Some(next) = pos_off.checked_add(width) else { return Ok(false) };
                    pos_off = next;
                    continue;
                }
                (PNode::Ref(_, di), PNode::Ref(_, ai)) | (PNode::OutRef(di), PNode::OutRef(ai)) => {
                    let Some((&r, rest)) = dslots.split_first() else { return Ok(false) };
                    bindings.region(r, pos_off);
                    let Some(next) = pos_off.checked_add(1) else { return Ok(false) };
                    pos_off = next;
                    dslots = rest;
                    work.push((di, ai));
                    continue;
                }
                (PNode::Ptr(_, di), PNode::Ptr(_, ai)) | (PNode::Slice(di), PNode::Slice(ai))
                | (PNode::Array(di, _), PNode::Array(ai, _)) | (PNode::Pat(di, _), PNode::Pat(ai, _)) => {
                    work.push((di, ai));
                    continue;
                }
                (PNode::Tuple(_), PNode::Tuple(al)) => (al, 0),
                (PNode::Union(_), PNode::Union(al)) if matches!(&bindings, Bindings::Index(..)) => (al, 0),
                (PNode::Record(declared, _), PNode::Record(actual, al)) if declared == actual => (al, 0),
                (PNode::Adt(dk, _), PNode::Adt(ak, al)) if dk == ak => (al, self.adt_facts(ak, e)?.lifetimes),
                (PNode::Bool, PNode::Bool) | (PNode::Char, PNode::Char)
                | (PNode::Int(_), PNode::Int(_)) | (PNode::Uint(_), PNode::Uint(_))
                | (PNode::Float(_), PNode::Float(_)) | (PNode::Str, PNode::Str)
                | (PNode::Never, PNode::Never) => continue,
                (PNode::ConstValue { .. } | PNode::ConstParam(_), _) => continue,
                (PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_) | PNode::Str
                | PNode::Never | PNode::Ref(..) | PNode::OutRef(_) | PNode::Ptr(..) | PNode::Slice(_)
                | PNode::Array(..) | PNode::Pat(..) | PNode::Tuple(_) | PNode::Union(_) | PNode::Record(..)
                | PNode::Adt(..) | PNode::FnDef(..) | PNode::FnPtr(..) | PNode::Closure { .. } | PNode::Future(..)
                | PNode::Coroutine { .. } | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer | PNode::Error
                | PNode::Dynamic(_) | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(_) | PNode::Foreign(_), _) => {
                    return Ok(false);
                }
            };
            let Ok(n) = usize::try_from(own) else { return Ok(false) };
            if n > dslots.len() {
                return Ok(false);
            }
            let (regions, rest) = dslots.split_at(n);
            let Some(pos) = pos_off.checked_add(own) else { return Ok(false) };
            for (slot, &r) in (pos_off..pos).zip(regions) {
                bindings.region(r, slot);
            }
            pos_off = pos;
            dslots = rest;
            let Ok(kids) = heads.kids(decl) else { return Ok(false) };
            let actual = self.list(al, e)?;
            if usize::try_from(kids.len()).ok() != Some(actual.len()) {
                return Ok(false);
            }
            for (i, &ty) in actual.iter().enumerate().rev() {
                let Ok(i) = u32::try_from(i) else { return Ok(false) };
                let Some(child) = kids.get(i) else { return Ok(false) };
                work.push((child, ty));
            }
        }
        Ok(dslots.is_empty() && pos_off == expected)
    }

    /// Structurally aligns a head pattern type `pat` against a head argument type `arg` (both in
    /// `heads`), mapping `pat`'s `Param(jp)` to the `(start, len)` span of `arg` in `outer_params`.
    fn bind_head_ty(
        &self,
        heads: &crate::Columns<'_>,
        pat_root: PTy,
        arg_root: PTy,
        outer_params: &Spans<A>,
        inner_params: &mut Spans<A>,
    ) -> bool {
        let mut work: ScratchVec<(PTy, PTy), A> = ScratchVec::with_capacity_in(16, self.alloc);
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
                    let Some(&(start, len)) = outer_params.get(&ip) else {
                        return false;
                    };
                    if *inner_params.entry(jp).or_insert((start, len)) != (start, len) {
                        return false;
                    }
                }
                (PNode::Param(jp), _) => {
                    // Concrete type with 0 slots (e.g. `usize` or `Range<usize>`).
                    if crate::RegionTypes::count(heads, arg).ok().map(|c| c.get()) != Some(0) {
                        return false;
                    }
                    if *inner_params.entry(jp).or_insert((0, 0)) != (0, 0) {
                        return false;
                    }
                }
                (_, PNode::Param(ip)) => {
                    // An outer param (e.g. `I` in `impl<T, I: SliceIndex<[T]>, A> Index<I> for Vec<T, A>`)
                    // already matched against a 0-slot index type (`usize`, `Range<usize>`, ...), now
                    // unified by typeck with the inner impl's concrete pattern (`usize`, `Range<usize>`).
                    let Some(&(_, len)) = outer_params.get(&ip) else {
                        return false;
                    };
                    if len != 0 || crate::RegionTypes::count(heads, pat).ok().map(|c| c.get()) != Some(0) {
                        return false;
                    }
                    let mut pwork: ScratchVec<PTy, A> = ScratchVec::with_capacity_in(16, self.alloc);
                    pwork.push(pat);
                    let mut psteps = 0u32;
                    while let Some(sub) = pwork.pop() {
                        psteps += 1;
                        if psteps > MOST_POSITIONS {
                            return false;
                        }
                        let Ok(sn) = crate::RegionTypes::node(heads, sub) else { return false };
                        if let PNode::Param(jp) = sn {
                            if *inner_params.entry(jp).or_insert((0, 0)) != (0, 0) {
                                return false;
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
                (PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_) | PNode::Str
                | PNode::Never | PNode::Ref(..) | PNode::OutRef(_) | PNode::Ptr(..) | PNode::Slice(_)
                | PNode::Array(..) | PNode::Pat(..) | PNode::Tuple(_) | PNode::Union(_) | PNode::Record(..)
                | PNode::Adt(..) | PNode::FnDef(..) | PNode::FnPtr(..) | PNode::Closure { .. } | PNode::Future(..)
                | PNode::Coroutine { .. } | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer | PNode::Error
                | PNode::ConstValue { .. } | PNode::ConstParam(_) | PNode::Dynamic(_) | PNode::ExTrait(..)
                | PNode::ExProj { .. } | PNode::ExAuto(_) | PNode::Foreign(_), _) => {
                    if !crate::head_eq(pn, an) {
                        return false;
                    }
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
            }
        }
        true
    }

    fn eval_assoc_slots(
        &self,
        heads: &crate::Columns<'_>,
        assoc_ty: PTy,
        assoc_slots: &[Region],
        param_span: &Spans<A>,
        reg_pos: &Positions<A>,
        self_pos_count: u32,
        expected_out: u32,
    ) -> Option<ScratchVec<ImplAssocSlot, A>> {
        let cap = usize::try_from(expected_out).ok()?;
        let mut out: ScratchVec<ImplAssocSlot, A> = ScratchVec::with_capacity_in(cap, self.alloc);
        let mut ostack = ScratchVec::new_in(self.alloc);
        let mut slots = assoc_slots;
        let head_tys = self.facts.region_tys().unwrap_or(self.tys);
        ostack.push(assoc_ty);
        let mut osteps = 0u32;
        while let Some(decl) = ostack.pop() {
            osteps += 1;
            if osteps > MOST_POSITIONS || out.len() > cap {
                return None;
            }
            let Ok(dnode) = crate::RegionTypes::node(heads, decl) else { return None };
            let map_reg = |r: Region| -> Option<ImplAssocSlot> {
                match r {
                    Region::Static => Some(ImplAssocSlot::Static),
                    Region::Param(ir) => reg_pos.get(&ir).copied().flatten().filter(|&pos| pos < self_pos_count).map(ImplAssocSlot::SelfPos),
                    Region::Late { .. } => None,
                }
            };
            if let PNode::Param(ip) = dnode {
                let &(start, len) = param_span.get(&ip)?;
                let end = start.checked_add(len)?;
                if end > self_pos_count {
                    return None;
                }
                for pos in start..end {
                    out.push(ImplAssocSlot::SelfPos(pos));
                }
            } else {
                schedule_output(heads, head_tys, (decl, dnode), &mut slots, &mut ostack, &mut out, map_reg)?;
            }
        }
        (slots.is_empty() && out.len() == cap).then_some(out)
    }

    /// The `format_args!` aggregate into `dest` (`Arguments<'a>`): every position of every
    /// borrowed argument flows one way into every position of `dest` (the module's rule).
    pub(crate) fn fmt_args_flow(&mut self, parts: &[Val], dest: Place, e: ExprId) -> Result<(), Refusal> {
        let (places, origins) = (&self.pinfo, &self.origs);
        let slots = |p: Place| {
            let info = places.get(usize::try_from(p.0).ok()?)?;
            let end = info.start.checked_add(info.len)?;
            origins.get(usize::try_from(info.start).ok()?..usize::try_from(end).ok()?)
        };
        let Some(d) = slots(dest) else { return self.refuse(Form::Malformed, e) };
        if d.is_empty() {
            return Ok(());
        }
        // Keep the usual single lifetime direct. A fresh one-way join for
        // multiple slots preserves reachability without tying outputs together.
        let into = if let [only] = d {
            *only
        } else {
            let hub = self.b.origin(false);
            for &to in d {
                self.b.subset(hub, to);
            }
            hub
        };
        for v in parts {
            let At::Place(p) = v.at else { continue };
            let Some(s) = slots(p) else { return self.refuse(Form::Malformed, e) };
            for &from in s {
                self.b.subset(from, into);
            }
        }
        Ok(())
    }
}
