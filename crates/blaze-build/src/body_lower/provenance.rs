//! Ownership of projected storage follows the referent, not the pointer local.

use core::alloc::Allocator;

use super::{
    BuildError, CallCheckKind, CapVec, DropAction, DropRefusal, Lower, Mutbl, Operand, OriginRegion, PNode, PTy, PlaceId,
    Proj, PtyMap, RefTarget, WRONG_ALLOC_DROP, WrongAllocatorDrop, ix, malformed, scratch,
};

#[derive(Clone, Copy, PartialEq, Eq)]
enum TypeQuery {
    Leaf,
    ContextualRef,
    WritableContextualRef,
    ProviderRef,
    ProviderBehindConst,
    WritableProvider,
    WritableSlot,
    Reference,
}

fn is_deref(proj: Proj) -> bool {
    match proj {
        Proj::Deref | Proj::DerefBox => true,
        Proj::Field(_) | Proj::Fields(_) | Proj::Index(_) | Proj::ConstIndex { .. }
        | Proj::Subslice { .. } | Proj::Downcast(_) => false,
    }
}

impl<'a, A: Allocator + Copy> Lower<'a, '_, '_, '_, '_, '_, '_, A> {
    pub(super) fn is_reference(&self, place: PlaceId) -> Result<bool, BuildError> {
        Ok(matches!(self.node(self.place_row(place)?.ty)?, PNode::Ref(..) | PNode::Ptr(..)))
    }

    // A dynamic element may alias every constant index in the same array.
    // Retain the outermost such array without losing disjoint sibling fields.
    fn invalidation_root(&self, mut place: PlaceId) -> Result<PlaceId, BuildError> {
        let mut owner = place;
        loop {
            let row = self.place_row(place)?;
            let Some(parent) = row.parent else { return Ok(owner) };
            match row.projection.ok_or(malformed("an AIR child without a projection"))? {
                Proj::Index(_) | Proj::Subslice { .. } => owner = parent,
                Proj::Deref | Proj::DerefBox | Proj::Field(_) | Proj::Fields(_)
                | Proj::ConstIndex { .. } | Proj::Downcast(_) => {}
            }
            place = parent;
        }
    }

    pub(super) fn referent(&self, place: PlaceId) -> Result<Option<RefTarget>, BuildError> {
        if self.is_reference(place)? && self.invalidation_root(place)? != place {
            return Ok(Some(RefTarget::Ambiguous));
        }
        Ok(self.work.0.referents.get(place.index()).copied().flatten())
    }

    pub(super) fn set_referent(&mut self, place: PlaceId, target: RefTarget) -> Result<(), BuildError> {
        self.record_loop_write(place);
        let root = self.invalidation_root(place)?;
        let target = if root != place {
            self.invalidate_reference_fields(root)?;
            RefTarget::Ambiguous
        } else if self.control_depth == 0 {
            target
        } else {
            self.work.0.referents.get(place.index()).copied().flatten().map_or(target, |old| old.join(target))
        };
        let refs = &mut self.work.0.referents;
        if refs.len() <= place.index() {
            let len = place.index().checked_add(1).ok_or(malformed("an AIR referent index overflow"))?;
            with alloc = self.air.1 {
                refs.resize(len, None);
            }
        }
        *refs.get_mut(place.index()).ok_or(malformed("a missing AIR referent"))? = Some(target);
        Ok(())
    }

    pub(super) fn ty_reaches_contextual(&mut self, ty: PTy) -> Result<bool, BuildError> {
        self.type_reaches(ty, TypeQuery::Leaf)
    }

    pub(super) fn ty_contains_contextual_ref(&mut self, ty: PTy) -> Result<bool, BuildError> {
        self.type_reaches(ty, TypeQuery::ContextualRef)
    }

    pub(super) fn ty_contains_writable_contextual_ref(&mut self, ty: PTy) -> Result<bool, BuildError> {
        self.type_reaches(ty, TypeQuery::WritableContextualRef)
    }

    fn ty_contains_writable_ref_slot(&mut self, ty: PTy) -> Result<bool, BuildError> {
        self.type_reaches(ty, TypeQuery::WritableSlot)
    }

    fn ty_contains_ref(&mut self, ty: PTy) -> Result<bool, BuildError> {
        self.type_reaches(ty, TypeQuery::Reference)
    }

    fn type_reaches(&mut self, ty: PTy, query: TypeQuery) -> Result<bool, BuildError> {
        self.walk_types(ty, query, Self::ty_is_contextual)
    }

    pub(super) fn ty_reaches_provider(
        &mut self, ty: PTy, check_leaf: impl FnMut(&mut Self, PTy) -> Result<bool, BuildError>,
    ) -> Result<bool, BuildError> {
        self.walk_types(ty, TypeQuery::Leaf, check_leaf)
    }

    fn ty_reaches_writable_provider(&mut self, ty: PTy) -> Result<bool, BuildError> {
        self.walk_types(ty, TypeQuery::WritableProvider, |this, field| this.is_alloc_provider(field))
    }

    // Walk instantiated fields so that, for example, *mut T distinguishes
    // T = i32 from T = &G. Shared pointers can still lead to writable slots.
    fn walk_types(
        &mut self, ty: PTy, query: TypeQuery,
        mut check_leaf: impl FnMut(&mut Self, PTy) -> Result<bool, BuildError>,
    ) -> Result<bool, BuildError> {
        let mut pending = scratch(CapVec::new(), self.air.1);
        let mut seen = PtyMap::new_in(self.backing);
        let mut current = Some((ty, query, 0u32));
        let mut remaining = crate::drop_facts::SEEN_CAP;
        with alloc = self.air.1 {
            while let Some((field, query, depth)) = current.take().or_else(|| pending.pop()) {
                // After crossing the qualifying edge, the stronger query
                // subsumes the initial one. Revisit only in the other direction.
                if let Some(previous) = seen.get(field)
                    && (previous == query
                        || matches!(previous, TypeQuery::Reference | TypeQuery::Leaf | TypeQuery::WritableProvider)
                        || (previous == TypeQuery::ProviderRef && query == TypeQuery::ProviderBehindConst))
                {
                    continue;
                }
                if depth >= 256 {
                    return Err(BuildError::UnsupportedSig { what: "reference containment exceeds 256 nested types" });
                }
                remaining = remaining.checked_sub(1).ok_or(BuildError::UnsupportedSig {
                    what: "reference containment exceeds the type walk limit",
                })?;
                seen.set(field, query);
                if matches!(query, TypeQuery::Leaf | TypeQuery::WritableProvider) && check_leaf(self, field)? {
                    return Ok(true);
                }
                let types = self.subst.ground.view();
                match types.node(field).map_err(BuildError::Erasure)? {
                    node @ (PNode::Ref(_, inner) | PNode::Ptr(_, inner) | PNode::OutRef(inner)) => {
                        let next = match query {
                            TypeQuery::ProviderRef | TypeQuery::ProviderBehindConst | TypeQuery::WritableProvider => {
                                // Behind & or *const, only a nested *mut restores write access.
                                if matches!(node, PNode::Ptr(Mutbl::Mut, _)) {
                                    TypeQuery::WritableProvider
                                } else if query == TypeQuery::ProviderBehindConst
                                    || matches!(node, PNode::Ref(Mutbl::Not, _) | PNode::Ptr(Mutbl::Not, _))
                                {
                                    TypeQuery::ProviderBehindConst
                                } else if matches!(node, PNode::Ref(Mutbl::Mut, _)) {
                                    TypeQuery::WritableProvider
                                } else {
                                    query
                                }
                            }
                            TypeQuery::Reference => return Ok(true),
                            TypeQuery::WritableSlot if matches!(node,
                                PNode::Ref(Mutbl::Not, _) | PNode::Ptr(Mutbl::Not, _)
                            ) => TypeQuery::WritableSlot,
                            TypeQuery::WritableSlot => TypeQuery::Reference,
                            TypeQuery::WritableContextualRef if matches!(node,
                                PNode::Ref(Mutbl::Mut, _) | PNode::Ptr(Mutbl::Mut, _)
                            ) => TypeQuery::Leaf,
                            TypeQuery::WritableContextualRef => TypeQuery::WritableContextualRef,
                            TypeQuery::ContextualRef if matches!(node, PNode::OutRef(_)) => TypeQuery::ContextualRef,
                            TypeQuery::ContextualRef | TypeQuery::Leaf => TypeQuery::Leaf,
                        };
                        current = Some((inner, next, depth + 1));
                    }
                    PNode::Dynamic(_) | PNode::Alias { .. } | PNode::Opaque(..)
                    | PNode::Future(..) | PNode::Coroutine { .. } | PNode::Param(_)
                    | PNode::Infer | PNode::Error | PNode::Foreign(_) => {
                        // An unknown layout can hide a writable slot. Only
                        // ty_is_contextual establishes a drop obligation.
                        if matches!(query, TypeQuery::WritableSlot | TypeQuery::Reference) {
                            return Ok(true);
                        }
                    }
                    PNode::Array(elem, len) => {
                        if !matches!(
                            types.node(len).map_err(BuildError::Erasure)?,
                            PNode::ConstValue { bits: 0, .. }
                        ) {
                            current = Some((elem, query, depth + 1));
                        }
                    }
                    PNode::Pat(base, _) | PNode::Slice(base) => {
                        current = Some((base, query, depth + 1));
                    }
                    PNode::Tuple(list) | PNode::Record(_, list) | PNode::Union(list) => {
                        for &child in types.list(list).map_err(BuildError::Erasure)? {
                            pending.push((child, query, depth + 1));
                        }
                    }
                    PNode::Closure { .. } => {
                        current = Some((self.field_ground_type(field, 0, 0)?, query, depth + 1));
                    }
                    PNode::Adt(item, args) => {
                        let Some(adt) = self.adts.adt(item) else {
                            if !matches!(query, TypeQuery::WritableSlot | TypeQuery::Reference) {
                                return Err(BuildError::NoAdt { adt: item });
                            }
                            return Ok(true);
                        };
                        if args.len != adt.generics {
                            if !matches!(query, TypeQuery::WritableSlot | TypeQuery::Reference) {
                                return Err(malformed("an ADT with mismatched generic arguments"));
                            }
                            return Ok(true);
                        }
                        for (index, variant) in adt.variants.iter().enumerate() {
                            for i in 0..variant.fields.len {
                                let child = self.field_ground_type(field, ix(index)?, i)?;
                                pending.push((child, query, depth + 1));
                            }
                        }
                    }
                    PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_)
                    | PNode::Str | PNode::Never | PNode::FnDef(..) | PNode::FnPtr(..)
                    | PNode::ConstValue { .. } | PNode::ConstParam(_)
                    | PNode::ExAuto(_) | PNode::ExTrait(..) | PNode::ExProj { .. } => {}
                }
            }
        }
        Ok(false)
    }

    pub(super) fn invalidate_all_referents(&mut self) -> bool {
        let mut changed = false;
        for target in self.work.0.referents.as_mut_slice().iter_mut().flatten() {
            changed |= *target != RefTarget::Ambiguous;
            *target = RefTarget::Ambiguous;
        }
        changed
    }

    fn invalidate_reference_fields(&mut self, owner: PlaceId) -> Result<(), BuildError> {
        let owner = self.invalidation_root(owner)?;
        let root = self.root_place(self.place_row(owner)?.local)?;
        let mut next = self.work.0.reference_fields.get(root.index()).copied().flatten();
        while let Some(field) = next {
            next = *self.work.0.reference_fields.get(field.index()).ok_or(malformed("an AIR reference field"))?;
            let mut parent = self.place_row(field)?.parent;
            while let Some(base) = parent {
                if base == owner {
                    // Every reference projection is registered when interned.
                    // Clear directly so an indexed field cannot restart this walk.
                    let slot = self.work.0.referents.get_mut(field.index())
                        .ok_or(malformed("a missing AIR reference field target"))?;
                    *slot = Some(RefTarget::Ambiguous);
                    break;
                }
                parent = self.place_row(base)?.parent;
            }
        }
        Ok(())
    }

    fn invalidate_reference_tree(&mut self, owner: PlaceId) -> Result<(), BuildError> {
        if self.is_reference(owner)? {
            self.set_referent(owner, RefTarget::Ambiguous)?;
        }
        self.invalidate_reference_fields(owner)
    }

    fn invalidate_reachable_slots(&mut self, target: Option<RefTarget>) -> Result<(), BuildError> {
        match target {
            Some(RefTarget::Place(owner)) => self.invalidate_reference_tree(owner)?,
            Some(RefTarget::External(_) | RefTarget::Ambiguous) | None => {
                self.invalidate_all_referents();
            }
        }
        Ok(())
    }

    fn invalidate_writable_provider(
        &mut self, arg: Operand, ty: super::AirTy, verified_receiver: bool,
    ) -> Result<(), BuildError> {
        if self.work.0.provider_regions.is_empty() {
            return Ok(());
        }
        let mut root = self.ground_row(ty)?;
        if verified_receiver {
            // The dispatch borrow does not expose owned captures as external providers.
            if let PNode::Ref(_, inner) | PNode::Ptr(_, inner) = self.node(ty)? {
                root = inner;
            }
        } else if let PNode::Ref(Mutbl::Mut, inner) | PNode::Ptr(Mutbl::Mut, inner) = self.node(ty)?
            && let Operand::Copy(place) | Operand::Move(place) = arg
        {
            if !self.ty_reaches_writable_provider(inner)? {
                return Ok(());
            }
            self.record_indirect_ref_write(place)?;
            // An intermediate slot does not identify the provider it points to.
            if self.is_alloc_provider(inner)?
                && let Some(RefTarget::Place(owner)) = self.referent(place)?
            {
                return self.clear_provider_tree(owner);
            }
        }

        // An aggregate or an unknown pointer may reach several providers.
        // Keep walking after the first one to check every active scope.
        let mut writable = false;
        self.walk_types(root, TypeQuery::ProviderRef, |this, field| {
            if this.is_alloc_provider(field)? {
                writable = true;
                if this.work.0.alloc_scopes.is_empty() {
                    return Ok(true);
                }
                for scope in this.work.0.alloc_scopes.iter() {
                    if field == this.ground_row(this.place_row(scope.source)?.ty)?
                        || field == this.ground_row(this.place_row(scope.place)?.ty)?
                    {
                        return Err(BuildError::UnsupportedSig { what: WRONG_ALLOC_DROP });
                    }
                }
            }
            Ok(false)
        })?;
        if writable {
            self.clear_all_non_active_providers();
        }
        Ok(())
    }

    pub(super) fn clear_all_non_active_providers(&mut self) -> bool {
        let work = &mut self.work.0;
        let mut changed = false;
        for (i, region) in work.provider_regions.iter_mut().enumerate() {
            if !work.alloc_scopes.iter().any(|s| s.source.index() == i || s.place.index() == i) {
                changed |= region.take().is_some();
            }
        }
        changed
    }

    pub(super) fn invalidate_writable_argument(
        &mut self, arg: Operand, verified_receiver: bool,
    ) -> Result<(), BuildError> {
        let ty = self.operand_type(arg)?;
        self.invalidate_writable_provider(arg, ty, verified_receiver)?;
        self.invalidate_writable_reference_slots(arg, ty)
    }

    fn invalidate_writable_reference_slots(&mut self, arg: Operand, ty: super::AirTy) -> Result<(), BuildError> {
        if let PNode::Ref(Mutbl::Mut, inner) | PNode::Ptr(Mutbl::Mut, inner) | PNode::OutRef(inner) =
            self.node(ty)?
        {
            if self.ty_contains_writable_ref_slot(inner)? {
                self.invalidate_all_referents();
            } else if self.ty_contains_ref(inner)? {
                let target = match arg {
                    Operand::Copy(place) | Operand::Move(place) => {
                        self.record_indirect_ref_write(place)?;
                        self.referent(place)?
                    }
                    Operand::Const(_) => None,
                };
                self.invalidate_reachable_slots(target)?;
            }
        } else if self.ty_contains_writable_ref_slot(self.ground_row(ty)?)? {
            self.invalidate_all_referents();
        }
        Ok(())
    }

    pub(super) fn invalidate_aggregate_write(&mut self, dest: PlaceId) -> Result<(), BuildError> {
        // Invalidate cached projections of the written expression as well as
        // projections reached through the original binding of its pointee.
        self.invalidate_reference_fields(dest)?;
        if let (_, Some(base)) = self.deref_owner_path(dest)?
            && !self.is_reference(dest)?
            && self.ty_contains_ref(self.ground_row(self.place_row(dest)?.ty)?)?
        {
            self.record_indirect_ref_write(base)?;
            let target = self.referent(base)?;
            self.invalidate_reachable_slots(target)?;
        }
        Ok(())
    }

    pub(super) fn write_referent(
        &mut self, dest: PlaceId, incoming: RefTarget, source: Option<(PlaceId, bool)>,
    ) -> Result<(), BuildError> {
        if self.is_reference(dest)? && let Some((base, _)) = self.deref_base(dest)? {
            self.record_indirect_ref_write(base)?;
            // A projection can be reused after its base changes. Keep the
            // joined target on the actual reference slot, never on *base.
            if let Some(RefTarget::Place(owner)) = self.referent(base)?
                && self.is_reference(owner)?
            {
                let old = self.referent(owner)?.unwrap_or(RefTarget::Ambiguous);
                if let Some((src, borrow)) = source {
                    self.record_reference_flow(src, owner, borrow)?;
                }
                self.set_referent(owner, old.join(incoming))?;
            } else {
                // An unknown alias or an unresolved field may rebind any
                // local reference whose target we previously knew.
                self.invalidate_all_referents();
            }
            return self.set_referent(dest, RefTarget::Ambiguous);
        }
        if self.control_depth > 0 && let Some((src, borrow)) = source {
            self.record_reference_flow(src, dest, borrow)?;
        }
        self.set_referent(dest, incoming)
    }

    pub(super) fn deref_base(&self, mut place: PlaceId) -> Result<Option<(PlaceId, Proj)>, BuildError> {
        loop {
            let row = self.place_row(place)?;
            let Some(parent) = row.parent else { return Ok(None) };
            let proj = row.projection.ok_or(malformed("an AIR child without a projection"))?;
            if is_deref(proj) {
                return Ok(Some((parent, proj)));
            }
            place = parent;
        }
    }

    pub(super) fn has_deref(&self, place: PlaceId) -> Result<bool, BuildError> {
        Ok(self.deref_base(place)?.is_some())
    }

    // Replay fields only where a product has independent obligations. A
    // whole-value destructor owns all projections below it.
    fn projected_owner(&self, place: PlaceId, owner: PlaceId, depth: u32) -> Result<PlaceId, BuildError> {
        if depth >= 256 {
            return Err(BuildError::UnsupportedSig { what: "contextual drop exceeds 256 nested products" });
        }
        let row = self.place_row(place)?;
        let Some(Proj::Field(index)) = row.projection else { return Ok(owner) };
        let parent = row.parent.ok_or(malformed("a projected AIR field without a parent"))?;
        let base = self.projected_owner(parent, owner, depth + 1)?;
        if matches!(self.work.0.scheduled.get(base.index()), Some(Some(DropAction::Fields { .. }))) {
            return self.find_projection(base, Proj::Field(index), row.ty)
                .ok_or(malformed("a contextual referent without its projected field"));
        }
        Ok(base)
    }

    // Strip owned boxes until we reach a reference or direct storage. Keep
    // the path to the outer box so (*r).field can replay its field on r's owner.
    fn deref_owner_path(&self, mut place: PlaceId) -> Result<(PlaceId, Option<PlaceId>), BuildError> {
        for _ in 0..256 {
            let Some((base, projection)) = self.deref_base(place)? else { return Ok((place, None)) };
            if projection == Proj::Deref {
                return Ok((place, Some(base)));
            }
            place = base;
        }
        Err(BuildError::UnsupportedSig { what: "allocator provenance exceeds 256 nested dereferences" })
    }

    pub(super) fn deref_target(&mut self, place: PlaceId) -> Result<Option<RefTarget>, BuildError> {
        let (path, pointer) = self.deref_owner_path(place)?;
        let Some(base) = pointer else {
            return Ok((path != place).then_some(RefTarget::Place(path)));
        };
        let target = match self.referent(base)? {
            Some(RefTarget::Place(owner)) => RefTarget::Place(self.projected_owner(path, owner, 0)?),
            Some(RefTarget::External(region)) => RefTarget::External(region),
            Some(RefTarget::Ambiguous) | None => RefTarget::Ambiguous,
        };
        Ok(Some(target))
    }

    pub(super) fn enclosing_contextual_ancestor(&self, mut place: PlaceId) -> Option<PlaceId> {
        loop {
            let row = self.air.0.places.get(place.index())?;
            if is_deref(row.projection?) {
                return None;
            }
            place = row.parent?;
            if matches!(self.work.0.scheduled.get(place.index()),
                Some(Some(DropAction::Context { region: Some(_), .. } | DropAction::Unresolved)))
                || self.origin_region(place) != OriginRegion::Unwritten
            {
                return Some(place);
            }
        }
    }

    pub(super) fn owner_origin(&self, owner: PlaceId) -> Result<OriginRegion, BuildError> {
        let local = self.place_row(owner)?.local;
        let mut origin = OriginRegion::Unwritten;
        if let Some(Some(DropAction::Fields { start, end })) = self.work.0.scheduled.get(owner.index()) {
            let fields = self.work.0.drop_fields.get(*start..*end)
                .ok_or(malformed("an AIR referent field plan"))?;
            for &(field, _) in fields {
                origin = origin.join(self.origin_region(field), local);
            }
        }
        let mut current = Some(owner);
        let mut declared = None;
        while let Some(place) = current {
            origin = origin.join(self.origin_region(place), local);
            if let Some(Some(DropAction::Context { region: Some(region), .. })) =
                self.work.0.scheduled.get(place.index())
            {
                declared = Some(*region);
            }
            current = self.enclosing_contextual_ancestor(place);
        }
        if origin == OriginRegion::Unwritten {
            origin = declared.or(self.declaration_region(local)?)
                .map_or(OriginRegion::Unwritten, OriginRegion::Exact);
        }
        Ok(origin)
    }

    // Projected assignments can reuse a place ID after the pointer changed.
    // Recompute the binding at the use site instead of caching it on *r.
    fn projected_plan(&mut self, place: PlaceId, origin: OriginRegion) -> Result<DropAction, BuildError> {
        let scope = match origin {
            OriginRegion::Exact(region) => self.alloc_scope_for_region(region),
            OriginRegion::Unwritten | OriginRegion::Conflict(_) => None,
        };
        let drop = self.scheduled_drop_in_scope(place, scope)?;
        let action = self.product_drop_in_scope(place, drop, scope)?;
        if scope.is_some() || matches!(action, DropAction::None | DropAction::Ordinary) {
            return Ok(action);
        }
        let wrong = match origin {
            OriginRegion::Unwritten => return Ok(action),
            OriginRegion::Conflict(wrong) => wrong,
            OriginRegion::Exact(origin_region) => WrongAllocatorDrop {
                local: self.place_row(place)?.local, origin_region, active_region: self.active_alloc_region(),
            },
        };
        Ok(self.unresolved_drop(place, DropRefusal::WrongAllocator(wrong)))
    }

    pub(super) fn pointee_origin(&mut self, place: PlaceId) -> Result<OriginRegion, BuildError> {
        Ok(match self.deref_target(place)? {
            Some(RefTarget::Place(owner)) => self.owner_origin(owner)?,
            Some(RefTarget::External(Some(region))) => OriginRegion::Exact(region),
            Some(RefTarget::External(None) | RefTarget::Ambiguous) | None => OriginRegion::Unwritten,
        })
    }

    pub(super) fn pointee_plan(&mut self, place: PlaceId) -> Result<DropAction, BuildError> {
        let origin = self.pointee_origin(place)?;
        // Probe provider-specific obligations too. A positive answer does
        // not establish that the pointer came from the current allocator.
        if origin == OriginRegion::Unwritten {
            let ty = self.ground_row(self.place_row(place)?.ty)?;
            if self.ty_is_contextual(ty)? {
                return Err(BuildError::UnsupportedSig { what: WRONG_ALLOC_DROP });
            }
        }
        self.projected_plan(place, origin)
    }

    pub(super) fn assignment_drop(&mut self, place: PlaceId) -> Result<DropAction, BuildError> {
        if self.has_deref(place)? {
            return self.pointee_plan(place);
        }
        if let Some(owner) = self.enclosing_contextual_ancestor(place) {
            return self.projected_plan(place, self.owner_origin(owner)?);
        }
        let action = self.plan_in_scope(place, self.active_alloc_scope())?;
        self.resolve_drop_for_site(place, action, None)
    }

    pub(super) fn record_owner_origin(
        &mut self, place: PlaceId, incoming: OriginRegion,
    ) -> Result<(), BuildError> {
        let wrong = BuildError::UnsupportedSig { what: WRONG_ALLOC_DROP };
        let (region, owner) = match self.deref_target(place)? {
            Some(RefTarget::Place(owner)) => {
                // Never follow a cyclic or forward indirect owner.
                if owner == place || (owner.index() >= place.index() && self.has_deref(owner)?) {
                    return Err(wrong);
                }
                let OriginRegion::Exact(region) = self.owner_origin(owner)? else {
                    return Err(wrong);
                };
                (region, Some(owner))
            }
            Some(RefTarget::External(Some(region))) => (region, None),
            Some(RefTarget::External(None) | RefTarget::Ambiguous) => return Err(wrong),
            None => {
                // No dereference in the path. A missing reference target
                // on an actual dereference was classified as Ambiguous.
                if let Some(owner) = self.enclosing_contextual_ancestor(place) {
                    self.record_origin(owner, incoming)?;
                }
                return Ok(());
            }
        };
        if self.alloc_scope_for_region(region).is_none() || incoming != OriginRegion::Exact(region) {
            return Err(wrong);
        }
        self.record_checked_call(place, region, CallCheckKind::Owner)?;
        if let Some(owner) = owner {
            self.record_origin(owner, incoming)?;
        }
        Ok(())
    }
}
