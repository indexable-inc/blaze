//! Maps impl lifetime and type parameters to positions in a receiver or index.
//! The same structural walk serves three consumers. Deref forwarding needs the
//! actual type as well as its span. Index output needs only the span. Relating
//! the index to the receiver needs every occurrence, including repeated and
//! static regions. Keep those policies separate from child and slot order.
//!
//! General signature instantiation and clause solving live in `one_call`.

use blaze_air::borrow::{BorrowAirBuilder, Origin, Place};
use blaze_own::{BTreeMap, Vec};
use blaze_typeck::regions::Region;
use blaze_typeck::{ExprId, ItemKey, PNode, PTy};
use core::alloc::Allocator;

use crate::RegionTypes;
use crate::lower::{At, BodyOut, Facts, Form, Lower, MOST_POSITIONS, Plant, Refusal, Val};

/// One mapped position of an impl's associated type (`type Assoc = U;`) relative to the impl's
/// `Self` type's positions (`SelfPos(k)` or `Static`).
#[derive(Clone, Copy, Debug)]
pub(crate) enum ImplAssocSlot {
    SelfPos(u32),
    Static,
}

type Spans<A> = BTreeMap<u32, (u32, u32), A>;
type Positions<A> = BTreeMap<u32, u32, A>;

enum Bindings<'a, A: Allocator> {
    Deref(&'a mut BTreeMap<u32, (u32, u32, PTy), A>, &'a mut Positions<A>),
    Index(&'a mut Spans<A>, Option<&'a mut Positions<A>>),
    Occurrences(&'a mut Vec<(u32, u32, u32), A>, &'a mut Vec<(Region, u32), A>),
}

impl<A: Allocator + Copy> Bindings<'_, A> {
    fn bind(&mut self, p: u32, start: u32, len: u32, ty: PTy) -> bool {
        match self {
            Self::Deref(spans, _) => *spans.entry(p).or_insert((start, len, ty)) == (start, len, ty),
            Self::Index(spans, _) => *spans.entry(p).or_insert((start, len)) == (start, len),
            Self::Occurrences(spans, _) => {
                spans.push((p, start, len));
                true
            }
        }
    }

    fn region(&mut self, r: Region, pos: u32) {
        match self {
            Self::Deref(_, regs) | Self::Index(_, Some(regs)) => {
                if let Region::Param(ir) = r {
                    regs.entry(ir).or_insert(pos);
                }
            }
            Self::Index(_, None) => {}
            Self::Occurrences(_, regs) => {
                if matches!(r, Region::Param(_) | Region::Static) {
                    regs.push((r, pos));
                }
            }
        }
    }
}

enum OutStep<'r> {
    Ty(PTy, &'r [Region]),
    Slot(ImplAssocSlot),
}

/// Schedule children in reverse so slots are emitted in declaration order.
/// Build the child spans directly on the work stack, without a temporary list.
fn schedule_output<'r, F: Facts, A: Allocator + Copy>(
    heads: &crate::Columns<'_>,
    facts: &F,
    decl: PTy,
    node: PNode,
    slots: &'r [Region],
    stack: &mut Vec<OutStep<'r>, A>,
    map: impl Fn(Region) -> Option<ImplAssocSlot>,
) -> Option<()> {
    match node {
        PNode::Ref(_, inner) => {
            let (&r, rest) = slots.split_first()?;
            stack.push(OutStep::Ty(inner, rest));
            stack.push(OutStep::Slot(map(r)?));
        }
        PNode::Ptr(_, inner) | PNode::Slice(inner) | PNode::Array(inner, _) | PNode::Pat(inner, _) => {
            stack.push(OutStep::Ty(inner, slots));
        }
        PNode::Tuple(_) | PNode::Adt(..) => {
            let own = if let PNode::Adt(k, _) = node { facts.adt(k)?.lifetimes } else { 0 };
            let (regions, mut rest) = slots.split_at_checked(usize::try_from(own).ok()?)?;
            let kids = heads.kids(decl).ok()?;
            let start = stack.len();
            for i in 0..kids.len() {
                let ty = kids.get(i)?;
                let n = usize::try_from(heads.count(ty).ok()?.get()).ok()?;
                let (child, after) = rest.split_at_checked(n)?;
                stack.push(OutStep::Ty(ty, child));
                rest = after;
            }
            if !rest.is_empty() {
                return None;
            }
            stack[start..].reverse();
            for &r in regions.iter().rev() {
                stack.push(OutStep::Slot(map(r)?));
            }
        }
        PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_) | PNode::Str
        | PNode::Never | PNode::ConstValue { .. } | PNode::ConstParam(_) => {}
        PNode::Record(..) | PNode::Union(_) | PNode::OutRef(_) | PNode::FnDef(..) | PNode::FnPtr(..)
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
    ) -> Result<Option<Vec<ImplAssocSlot, A>>, Refusal> {
        const MAX_ASSOC_DEPTH: usize = 8;
        struct AssocFrame<'r, A: Allocator + Copy> {
            param_span: BTreeMap<u32, (u32, u32, PTy), A>,
            reg_pos: Positions<A>,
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
            let mut param_span = BTreeMap::new_in(self.alloc);
            let mut reg_pos = BTreeMap::new_in(self.alloc);
            let bindings = Bindings::Deref(&mut param_span, &mut reg_pos);
            if !self.align_impl_ty(&heads, self_col.ty(), self_col.as_slice(), frame_arg_ty, bindings, e)? {
                return Ok(None);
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
            if osteps > MOST_POSITIONS || out.len() > cap {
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
            let reg_pos = &frame.reg_pos;
            let map_reg = |r: Region| -> Option<ImplAssocSlot> {
                match r {
                    Region::Static => Some(ImplAssocSlot::Static),
                    Region::Param(ir) => reg_pos.get(&ir).and_then(|&pos| {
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
                if start.checked_add(len).is_none_or(|end| end > pos_len) {
                    return Ok(None);
                }
                let Some(abs_start) = pos_base.checked_add(start) else { return Ok(None) };
                for j in 0..len {
                    out.push(ImplAssocSlot::SelfPos(abs_start + j));
                }
            } else if let PNode::Alias { trait_: inner_tr, name: inner_name, .. } = dnode
                && inner_name == blaze_typeck::Name::of("Target") && dslots.is_empty()
            {
                let Ok(dkids) = crate::RegionTypes::kids(&heads, decl) else { return Ok(None) };
                if dkids.len() != 1 {
                    return Ok(None);
                }
                let Some(d0) = dkids.get(0) else { return Ok(None) };
                let Ok(PNode::Param(ip)) = crate::RegionTypes::node(&heads, d0) else { return Ok(None) };
                let Some(&(start, len, act_ty)) = frame.param_span.get(&ip) else {
                    return Ok(None);
                };
                if start.checked_add(len).is_none_or(|end| end > pos_len) {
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
                    for j in 0..target_len {
                        out.push(ImplAssocSlot::SelfPos(abs_start + 1 + j));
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
                        Ok((_, None)) | Err(blaze_typeck::region_facts::RegionsUnread { .. }) => {}
                    }
                    let Some(child_frame) = build_frame(inner_imp, inner_name, act_ty, abs_start, len)? else {
                        return Ok(None);
                    };
                    frames.push(child_frame);
                } else {
                    return Ok(None);
                }
            } else if schedule_output(&heads, facts, decl, dnode, dslots, &mut frame.ostack, map_reg).is_none() {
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
            let mut param_span = BTreeMap::new_in(self.alloc);
            let mut reg_pos = BTreeMap::new_in(self.alloc);
            if !self.align_impl_ty(&heads, self_col.ty(), self_col.as_slice(), base_ty, Bindings::Index(&mut param_span, Some(&mut reg_pos)), e)? {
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
                    let _ = self.align_impl_ty(&heads, hkids[1], h_idx_slots, idx_ty, Bindings::Index(&mut param_span, None), e)?;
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
                    let mut inner_param_span = BTreeMap::new_in(self.alloc);
                    let inner_reg_pos = BTreeMap::new_in(self.alloc);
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
            if !self.align_impl_ty(&heads, self_col.ty(), self_col.as_slice(), base_ty, Bindings::Occurrences(&mut self_params, &mut self_regs), e)? {
                continue;
            }
            if !self.align_impl_ty(&heads, hkids[1], h_idx_slots, idx_ty, Bindings::Occurrences(&mut idx_params, &mut idx_regs), e)? {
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

        // Emit 'static first, then repeated lifetime parameters in first-use
        // order. Keep receiver positions before index positions within a group.
        let mut groups = BTreeMap::new_in(self.alloc);
        let mut uses = Vec::with_capacity_in(self_regs.len() + idx_regs.len(), self.alloc);
        for (is_base, regs) in [(true, &self_regs), (false, &idx_regs)] {
            for &(r, pos) in regs.iter() {
                let order = uses.len();
                let group = match r {
                    Region::Static => 0,
                    Region::Param(p) => *groups.entry(p).or_insert(order + 1),
                    Region::Late { .. } => continue,
                };
                uses.push((group, order, is_base, pos));
            }
        }
        uses.sort_unstable_by_key(|&(group, order, _, _)| (group, order));
        let mut rest = uses.as_slice();
        while let Some(&(group, ..)) = rest.first() {
            let count = rest.partition_point(|row| row.0 == group);
            let (rows, after) = rest.split_at(count);
            rest = after;
            if group != 0 && count < 2 {
                continue;
            }
            let mut formal = if group == 0 { None } else { Some(self.b.origin(false)) };
            for &(_, _, is_base, pos) in rows {
                let (start, vars) = if is_base { (base_origin_start, &base_vars) } else { (idx_origin_start, &idx_vars) };
                let Ok(p) = usize::try_from(pos) else { continue };
                let Some(at) = start.checked_add(p) else { continue };
                if let (Some(&actual), Some(&variance)) = (self.origs.get(at), vars.get(p)) {
                    let origin = *formal.get_or_insert_with(|| self.universal(Region::Static));
                    let v = if is_base && mutbl { crate::lower::Variance::In } else { variance };
                    relate_slot(&mut self.b, actual, origin, v);
                }
            }
        }

        // Only visit equal parameter/length pairs. Each such pair emits its
        // own formal origins, in the original index traversal order.
        let mut by_param = Vec::with_capacity_in(idx_params.len(), self.alloc);
        for (order, &(p, off, len)) in idx_params.iter().enumerate() {
            by_param.push(((p, len), order, off));
        }
        by_param.sort_unstable_by_key(|&(key, order, _)| (key, order));
        for &(bp, b_off, b_len) in self_params.iter() {
            if b_len == 0 {
                continue;
            }
            let key = (bp, b_len);
            let start = by_param.partition_point(|row| row.0 < key);
            for &(found, _, i_off) in &by_param[start..] {
                if found != key {
                    break;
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

    fn align_impl_ty(
        &self,
        heads: &crate::Columns<'_>,
        decl_root: PTy,
        decl_slots: &[Region],
        act_root: PTy,
        mut bindings: Bindings<'_, A>,
        e: ExprId,
    ) -> Result<bool, Refusal> {
        let mut work = crate::lower::SmallStack::<(PTy, &[Region], PTy, u32), 8, A>::new_in(self.alloc);
        work.push((decl_root, decl_slots, act_root, 0));
        let mut steps = 0u32;
        let index = !matches!(&bindings, Bindings::Deref(..));
        while let Some((decl, dslots, act, pos_off)) = work.pop() {
            steps += 1;
            if steps > MOST_POSITIONS {
                return Ok(false);
            }
            let Ok(dnode) = heads.node(decl) else { return Ok(false) };
            let (al, own) = match (dnode, self.node(act, e)?) {
                (PNode::Param(ip), _) => {
                    if !bindings.bind(ip, pos_off, self.npos(act, e)?, act) {
                        return Ok(false);
                    }
                    continue;
                }
                (PNode::Ref(_, di), PNode::Ref(_, ai)) | (PNode::OutRef(di), PNode::OutRef(ai)) => {
                    if !index && matches!(dnode, PNode::OutRef(_)) {
                        return Ok(false);
                    }
                    let Some((&r, rest)) = dslots.split_first() else { return Ok(false) };
                    bindings.region(r, pos_off);
                    work.push((di, rest, ai, pos_off + 1));
                    continue;
                }
                (PNode::Ptr(_, di), PNode::Ptr(_, ai)) | (PNode::Slice(di), PNode::Slice(ai))
                | (PNode::Array(di, _), PNode::Array(ai, _)) | (PNode::Pat(di, _), PNode::Pat(ai, _)) => {
                    work.push((di, dslots, ai, pos_off));
                    continue;
                }
                (PNode::Tuple(_), PNode::Tuple(al)) => (al, 0),
                (PNode::Union(_), PNode::Union(al)) if index => (al, 0),
                (PNode::Record(ds, _), PNode::Record(as_, al)) if index && ds == as_ => (al, 0),
                (PNode::Adt(dk, _), PNode::Adt(ak, al)) if dk == ak => (al, self.adt_facts(ak, e)?.lifetimes),
                (PNode::Bool, PNode::Bool) | (PNode::Char, PNode::Char)
                | (PNode::Int(_), PNode::Int(_)) | (PNode::Uint(_), PNode::Uint(_))
                | (PNode::Float(_), PNode::Float(_)) | (PNode::Str, PNode::Str)
                | (PNode::Never, PNode::Never) => continue,
                (PNode::ConstValue { .. } | PNode::ConstParam(_), _) => {
                    if matches!(&bindings, Bindings::Occurrences(..)) {
                        return Ok(false);
                    }
                    continue;
                }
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
            let Some((regions, mut rest)) = dslots.split_at_checked(n) else { return Ok(false) };
            for (i, &r) in regions.iter().enumerate() {
                let Ok(i) = u32::try_from(i) else { return Ok(false) };
                bindings.region(r, pos_off + i);
            }
            let Ok(kids) = heads.kids(decl) else { return Ok(false) };
            let actual = self.list(al, e)?;
            if usize::try_from(kids.len()).ok() != Some(actual.len()) {
                return Ok(false);
            }
            let mut pos = pos_off + own;
            for (i, &ty) in actual.iter().enumerate() {
                let Ok(i) = u32::try_from(i) else { return Ok(false) };
                let Some(child) = kids.get(i) else { return Ok(false) };
                let Ok(count) = heads.count(child) else { return Ok(false) };
                let Ok(len) = usize::try_from(count.get()) else { return Ok(false) };
                let Some((slots, after)) = rest.split_at_checked(len) else { return Ok(false) };
                rest = after;
                let width = self.npos(ty, e)?;
                work.push((child, slots, ty, pos));
                pos += width;
            }
            if !rest.is_empty() {
                return Ok(false);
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
        outer_params: &Spans<A>,
        inner_params: &mut Spans<A>,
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
    ) -> Option<Vec<ImplAssocSlot, A>> {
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
                    Region::Param(ir) => reg_pos.get(&ir).copied().map(ImplAssocSlot::SelfPos),
                    Region::Late { .. } => None,
                }
            };
            if let PNode::Param(ip) = dnode {
                let &(start, len) = param_span.get(&ip)?;
                if start + len > self_pos_count {
                    return None;
                }
                for j in 0..len {
                    out.push(ImplAssocSlot::SelfPos(start + j));
                }
            } else {
                schedule_output(heads, facts, decl, dnode, dslots, &mut ostack, map_reg)?;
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
                    PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_) | PNode::Str
                    | PNode::Never | PNode::OutRef(_) | PNode::FnDef(..) | PNode::Param(_) | PNode::Infer | PNode::Error
                    | PNode::ConstValue { .. } | PNode::ConstParam(_) | PNode::ExTrait(..) | PNode::ExProj { .. }
                    | PNode::ExAuto(_) | PNode::Foreign(_) => {}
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
