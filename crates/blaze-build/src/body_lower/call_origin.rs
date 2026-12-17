use core::alloc::Allocator;

use blaze_typeck::typed_body::{Callee, Operand, PlaceId, Range};
use blaze_typeck::{PNode, PTy};

use super::{
    AllocRegionId, BuildError, CallAlloc, CallCheckKind, CallRequirement, CapVec, DropAction, Lower, Mutbl, OriginRegion,
    RefTarget, WRONG_ALLOC_DROP, malformed, scratch,
};
use crate::body_layout::{implements_drop_with, is_canonical_alloc};

enum ProviderArgument {
    Absent,
    Direct,
    Nested,
}

struct ExchangeInput {
    arg_place: Option<PlaceId>,
    source: Option<PlaceId>,
    writable: Option<(RefTarget, PTy)>,
    nested_writable: bool,
    origin: OriginRegion,
}

// Only the inherent zero-argument `new` on these exact result types is neutral.
const NEUTRAL_CONTAINERS: &[&str] = &[
    "blaze_own::cap::VecIdx",
    "blaze_own::cap::StringIdx",
    "blaze_own::cap::Soa",
    "blaze_own::cap::RawBuf",
    "blaze_own::cap::Heap4",
    "blaze_own::cap::Lists",
    "blaze_own::cap::BitCol",
    "blaze_own::cap::Buckets",
    "blaze_own::cap::SmallTagCol",
    "blaze_own::cap::VecDeque",
    "blaze_own::cap::BTreeMap",
    "blaze_own::cap::BTreeSet",
    "blaze_own::cap::FlatMap",
    "blaze_own::cap::FlatSet",
    "blaze_own::cap::Packed",
    "blaze_own::cap::SharedSegs",
    "blaze_hash::cap::Map",
    "blaze_hash::cap::Set",
    "blaze_hash::cap::OrderMap",
    "blaze_hash::cap::OrderSet",
];

// Consume one balanced argument list, including turbofish syntax. Keep
// everything after it so a trait qualification or extra segment cannot
// disappear when matching the inherent constructor.
fn after_generics(path: &str) -> Option<&str> {
    let args = path.strip_prefix("::<").or_else(|| path.strip_prefix('<'));
    let Some(args) = args else { return Some(path) };
    let mut depth = 1usize;
    let mut previous = None;
    for (offset, byte) in args.bytes().enumerate() {
        if byte == b'<' {
            depth = depth.checked_add(1)?;
        } else if byte == b'>' && previous != Some(b'-') {
            depth = depth.checked_sub(1)?;
            if depth == 0 {
                return args.get(offset.checked_add(1)?..);
            }
        }
        previous = Some(byte);
    }
    None
}

fn neutral_constructor_type(path: &str) -> Option<&'static str> {
    let wrapped = path.strip_prefix('<');
    let owner = wrapped.unwrap_or(path);
    let ty = NEUTRAL_CONTAINERS.iter().copied().find(|ty| owner.starts_with(*ty))?;
    let rest = after_generics(owner.strip_prefix(ty)?)?;
    let method = if wrapped.is_some() { rest.strip_prefix('>')? } else { rest };
    after_generics(method.strip_prefix("::new")?)?.is_empty().then_some(ty)
}

impl<'a, A: Allocator + Copy> Lower<'a, '_, '_, '_, '_, '_, '_, A> {
    pub(super) fn has_contextual_obligation(&mut self, place: PlaceId) -> Result<bool, BuildError> {
        let action = self.work.0.scheduled.get(place.index()).copied().flatten();
        Ok(matches!(action, Some(DropAction::Fields { .. } | DropAction::Context { region: Some(_), .. }
            | DropAction::Unresolved)) || self.ty_is_contextual(self.ground_row(self.place_row(place)?.ty)?)?)
    }

    // The field plan is flat. Whole-value destructors instead carry the
    // obligation on the enclosing owner, even for a projected argument.
    pub(super) fn contextual_origin(&mut self, place: PlaceId) -> Result<OriginRegion, BuildError> {
        let local = self.place_row(place)?.local;
        let mut origin = self.origin_region(place);
        let ancestor = self.enclosing_contextual_ancestor(place);
        // A deferred check may run after the provider's scope has closed.
        // Reading an origin must never schedule a new drop in that scope.
        let action = self.work.0.scheduled.get(place.index()).copied().flatten().unwrap_or(DropAction::None);
        if let DropAction::Fields { start, end } = action {
            let fields = self.work.0.drop_fields.get(start..end).ok_or(malformed("AIR argument fields"))?;
            for &(field, _) in fields {
                origin = origin.join(self.origin_region(field), local);
            }
        }
        // A direct operand such as **r has no intervening borrow temporary.
        // Re-resolve its owner here too, including on a deferred loop check.
        let indirect = self.has_deref(place)?;
        if (indirect || ancestor.is_some()) && self.has_contextual_obligation(place)? {
            if indirect {
                let pointee = self.pointee_origin(place)?;
                if pointee == OriginRegion::Unwritten {
                    return Err(BuildError::UnsupportedSig { what: WRONG_ALLOC_DROP });
                }
                origin = origin.join(pointee, local);
            } else if let Some(owner) = ancestor {
                origin = origin.join(self.origin_region(owner), local);
            }
        }
        Ok(origin)
    }

    pub(super) fn contextual_pointee(&mut self, place: PlaceId) -> Result<bool, BuildError> {
        let (PNode::Ref(_, inner) | PNode::Ptr(_, inner)) = self.node(self.place_row(place)?.ty)? else {
            return Ok(false);
        };
        self.ty_is_contextual(inner)
    }

    // An unknown target has no proof of an allocator, even at function entry.
    pub(super) fn checked_reference_origin(&mut self, place: PlaceId) -> Result<OriginRegion, BuildError> {
        // Re-resolve both edges on a deferred check. The declaration region
        // of a reference slot says nothing about the value it points to.
        let slot = if self.contextual_pointee(place)? {
            place
        } else {
            let (PNode::Ref(_, inner) | PNode::Ptr(_, inner)) = self.node(self.place_row(place)?.ty)? else {
                return Ok(OriginRegion::Unwritten);
            };
            let Some(RefTarget::Place(slot)) = self.referent(place)? else {
                return Ok(OriginRegion::Unwritten);
            };
            if self.ground_row(self.place_row(slot)?.ty)? != inner || !self.contextual_pointee(slot)? {
                return Ok(OriginRegion::Unwritten);
            }
            slot
        };
        match self.referent(slot)? {
            Some(RefTarget::Place(owner)) => {
                let origin = self.contextual_origin(owner)?;
                if origin != OriginRegion::Unwritten {
                    return Ok(origin);
                }
                Ok(self.declaration_region(self.place_row(owner)?.local)?
                    .map_or(OriginRegion::Unwritten, OriginRegion::Exact))
            }
            Some(RefTarget::External(Some(region))) => Ok(OriginRegion::Exact(region)),
            Some(RefTarget::External(None) | RefTarget::Ambiguous) | None => Ok(OriginRegion::Unwritten),
        }
    }

    fn is_allocator_neutral_ctor(&self, callee: Callee, dest: PlaceId) -> Result<bool, BuildError> {
        let Callee::FnItem { item, .. } = callee else { return Ok(false) };
        let PNode::Adt(adt, _) = self.node(self.place_row(dest)?.ty)? else { return Ok(false) };
        let Some(names) = self.adts.type_names() else { return Ok(false) };
        let &key = self.refs.get(item.index()).ok_or(malformed("an AIR constructor item"))?;
        let mut expected = None;
        if !names.item_path(key, &mut |path| expected = neutral_constructor_type(path)) {
            return Ok(false);
        }
        let Some(expected) = expected else { return Ok(false) };
        let mut verified = false;
        Ok(names.item_path(adt, &mut |path| verified = path == expected) && verified)
    }

    fn check_call_argument(
        &mut self, place: PlaceId, incoming: OriginRegion, active: Option<AllocRegionId>,
    ) -> Result<(), BuildError> {
        let ty = self.place_row(place)?.ty;
        let ground = self.ground_row(ty)?;
        let Some(region) = active else {
            if incoming != OriginRegion::Unwritten || self.ty_reaches_contextual(ground)? {
                return Err(BuildError::UnsupportedSig { what: WRONG_ALLOC_DROP });
            }
            return Ok(());
        };
        let contextual = self.ty_is_contextual(ground)?;
        if let PNode::Ref(_, inner) | PNode::Ptr(_, inner) = self.node(ty)? {
            if self.ty_reaches_contextual(inner)? {
                // The two tracked edges can prove &mut &mut G, but neither
                // edge proves the targets of fields inside the final owner.
                let payload = if let PNode::Ref(_, target) | PNode::Ptr(_, target) =
                    self.subst.ground.view().node(inner).map_err(BuildError::Erasure)?
                {
                    target
                } else {
                    inner
                };
                if self.ty_contains_contextual_ref(payload)?
                    || self.checked_reference_origin(place)? != OriginRegion::Exact(region)
                {
                    return Err(BuildError::UnsupportedSig { what: WRONG_ALLOC_DROP });
                }
                self.record_checked_call(place, region, CallCheckKind::Ref)?;
            }
        } else if self.ty_contains_contextual_ref(ground)? {
            // No per-field proof for references hidden in an aggregate.
            return Err(BuildError::UnsupportedSig { what: WRONG_ALLOC_DROP });
        }
        if contextual || incoming != OriginRegion::Unwritten {
            if incoming != OriginRegion::Exact(region) {
                return Err(BuildError::UnsupportedSig { what: WRONG_ALLOC_DROP });
            }
            self.record_checked_call(place, region, CallCheckKind::Owner)?;
        }
        Ok(())
    }

    fn exchange_input(
        &mut self, operand: Operand, origin: OriginRegion,
    ) -> Result<Option<ExchangeInput>, BuildError> {
        let place = match operand {
            Operand::Copy(p) | Operand::Move(p) => Some(p),
            Operand::Const(_) => None,
        };
        let ty = self.operand_type(operand)?;
        let ground = self.ground_row(ty)?;
        let node = self.node(ty)?;
        if let PNode::Ref(Mutbl::Mut, inner) | PNode::Ptr(Mutbl::Mut, inner) = node {
            if !self.ty_reaches_contextual(inner)? {
                return Ok(None);
            }
            // Compare owners before the call can rebind any intermediate slot.
            // An external slot's region does not prove its referent's region.
            let mut arg_place = place;
            let mut target = place.map(|p| self.referent(p)).transpose()?.flatten()
                .unwrap_or(RefTarget::Ambiguous);
            let mut payload = inner;
            let mut remaining = 16u8;
            while let PNode::Ref(Mutbl::Mut, pointee) | PNode::Ptr(Mutbl::Mut, pointee) =
                self.subst.ground.view().node(payload).map_err(BuildError::Erasure)?
            {
                let RefTarget::Place(slot) = target else {
                    target = RefTarget::Ambiguous;
                    break;
                };
                remaining = remaining.checked_sub(1)
                    .ok_or(BuildError::UnsupportedSig { what: WRONG_ALLOC_DROP })?;
                arg_place = Some(slot);
                target = self.referent(slot)?.unwrap_or(RefTarget::Ambiguous);
                payload = pointee;
            }
            if self.ty_contains_writable_contextual_ref(payload)?
                || (payload != inner && !self.ty_is_contextual(payload)?)
            {
                return Ok(Some(ExchangeInput {
                    arg_place, source: None, writable: Some((RefTarget::Ambiguous, payload)),
                    nested_writable: true, origin: OriginRegion::Unwritten,
                }));
            }
            let (source, origin) = match target {
                RefTarget::Place(owner) => (Some(owner), self.contextual_origin(owner)?),
                RefTarget::External(Some(region)) => (None, OriginRegion::Exact(region)),
                RefTarget::External(None) | RefTarget::Ambiguous => (None, OriginRegion::Unwritten),
            };
            return Ok(Some(ExchangeInput {
                arg_place, source, writable: Some((target, payload)), nested_writable: false, origin,
            }));
        }
        // A shared outer reference can still expose a writable pointer.
        let payload = if let PNode::Ref(Mutbl::Not, inner) | PNode::Ptr(Mutbl::Not, inner) = node {
            inner
        } else {
            ground
        };
        if self.ty_contains_writable_contextual_ref(payload)? {
            return Ok(Some(ExchangeInput {
                arg_place: place, source: None, writable: Some((RefTarget::Ambiguous, payload)),
                nested_writable: true, origin: OriginRegion::Unwritten,
            }));
        }
        if matches!(node, PNode::Ref(..) | PNode::Ptr(..)) {
            return Ok(None);
        }
        if origin == OriginRegion::Unwritten && !self.ty_is_contextual(ground)? {
            return Ok(None);
        }
        Ok(Some(ExchangeInput {
            arg_place: None, source: place, writable: None, nested_writable: false, origin,
        }))
    }

    fn provider_argument(
        &mut self, op: Operand, mut check_leaf: impl FnMut(&mut Self, PTy) -> Result<bool, BuildError>,
    ) -> Result<ProviderArgument, BuildError> {
        let ty = self.operand_type(op)?;
        let root = self.ground_row(ty)?;
        let node = self.node(ty)?;
        // The walk checks the root and then its immediate referent before
        // descending further. An aggregate cannot prove one provider region.
        let mut is_direct_provider = false;
        let supplies = self.ty_reaches_provider(root, |this, field| {
            is_direct_provider = field == root || matches!(node, PNode::Ref(_, inner) if field == inner);
            check_leaf(this, field)
        })?;
        Ok(if !supplies {
            ProviderArgument::Absent
        } else if is_direct_provider {
            ProviderArgument::Direct
        } else {
            ProviderArgument::Nested
        })
    }

    pub(super) fn operand_provider_region(&self, op: Operand) -> Result<Option<AllocRegionId>, BuildError> {
        match op {
            Operand::Copy(p) | Operand::Move(p) => {
                if let Some(region) = self.provider_region(p) {
                    return Ok(Some(region));
                }
                if let PNode::Ref(Mutbl::Not, _) = self.node(self.place_row(p)?.ty)? {
                    // A backedge can change the referent after the argument was copied.
                    match self.referent(p)? {
                        Some(RefTarget::Place(target)) => return Ok(self.provider_region(target)),
                        Some(RefTarget::Ambiguous) => return Ok(None),
                        Some(RefTarget::External(_)) | None => {}
                    }
                }
                Ok(None)
            }
            Operand::Const(_) => Ok(None),
        }
    }

    fn exchange_origins(
        &mut self, inputs: &[ExchangeInput], arguments: impl Iterator<Item = usize> + Clone,
    ) -> Result<(), BuildError> {
        let wrong = BuildError::UnsupportedSig { what: WRONG_ALLOC_DROP };
        // A single aggregate can hide two independently writable owners.
        if inputs.iter().any(|input| input.nested_writable) {
            return Err(wrong);
        }
        let Some((first, _)) = inputs.iter().find_map(|input| input.writable) else { return Ok(()) };
        // Even a unit-returning call can replace the pointee's storage.
        for input in inputs {
            let Some((target, pointee)) = input.writable else { continue };
            let mut expected = None;
            for i in arguments.clone() {
                let operand = *self.air.0.operands.get(i).ok_or(malformed("an AIR call argument"))?;
                match self.provider_argument(operand, |this, ty| this.pointee_provider(pointee, ty))? {
                    ProviderArgument::Absent => continue,
                    ProviderArgument::Nested => return Err(wrong),
                    ProviderArgument::Direct => {}
                }
                let region = match target {
                    RefTarget::Place(_) => {
                        let OriginRegion::Exact(region) = input.origin else { return Err(wrong) };
                        region
                    }
                    RefTarget::External(Some(region)) => region,
                    RefTarget::External(None) | RefTarget::Ambiguous => return Err(wrong),
                };
                if self.operand_provider_region(operand)? != Some(region) {
                    return Err(wrong);
                }
                if let Operand::Copy(p) | Operand::Move(p) = operand {
                    self.record_checked_provider(p, region)?;
                }
                expected = Some(region);
            }
            if inputs.len() == 1 && let (Some(place), Some(region)) = (input.arg_place, expected) {
                self.record_checked_call(place, region, CallCheckKind::Ref)?;
            }
        }
        if inputs.len() < 2 {
            if first == RefTarget::Ambiguous && self.active_alloc_region().is_some() {
                return Err(wrong);
            }
            return Ok(());
        }
        // Unwritten means unknown here. It cannot prove a same-region exchange.
        if inputs.iter().any(|input| input.origin == OriginRegion::Unwritten) {
            return Err(wrong);
        }
        let exchange = match first {
            RefTarget::Place(owner) => {
                let local = self.place_row(owner)?.local;
                inputs.iter().fold(OriginRegion::Unwritten, |acc, input| acc.join(input.origin, local))
            }
            RefTarget::External(Some(region)) => {
                if inputs.iter().any(|input| input.origin != OriginRegion::Exact(region)) {
                    return Err(wrong);
                }
                OriginRegion::Exact(region)
            }
            RefTarget::External(None) | RefTarget::Ambiguous => return Err(wrong),
        };
        if matches!(exchange, OriginRegion::Conflict(_)) {
            return Err(wrong);
        }
        for input in inputs {
            let Some((target, _)) = input.writable else { continue };
            if let (Some(arg_place), OriginRegion::Exact(common_r)) = (input.arg_place, exchange) {
                self.record_checked_call(arg_place, common_r, CallCheckKind::Ref)?;
            }
            match target {
                RefTarget::Place(owner) => {
                    for other in inputs {
                        if let Some(src) = other.source && src != owner {
                            self.record_flow(src, owner)?;
                        }
                    }
                    self.record_origin(owner, exchange)?;
                    // Product drops consult the leaves independently of the root.
                    if let Some(Some(DropAction::Fields { start, end })) =
                        self.work.0.scheduled.get(owner.index()).copied()
                    {
                        for i in start..end {
                            let &(field, drop) = self.work.0.drop_fields.get(i)
                                .ok_or(malformed("an AIR exchange field"))?;
                            if matches!(drop, DropAction::Context { region: Some(_), .. } | DropAction::Unresolved) {
                                self.record_flow(owner, field)?;
                                self.join_origin(field, exchange)?;
                            }
                        }
                    }
                }
                RefTarget::External(Some(region)) => {
                    if exchange != OriginRegion::Exact(region) {
                        return Err(wrong);
                    }
                    for other in inputs {
                        if let Some(src) = other.source {
                            self.record_checked_call(src, region, CallCheckKind::Owner)?;
                        }
                    }
                }
                RefTarget::External(None) | RefTarget::Ambiguous => return Err(wrong),
            }
        }
        Ok(())
    }

    // A consumed owner can be released even when the call returns unit.
    fn check_consumed_owner(
        &mut self, owner: PlaceId, origin: OriginRegion, arguments: impl Iterator<Item = usize>,
    ) -> Result<(), BuildError> {
        let ty = self.ground_row(self.place_row(owner)?.ty)?;
        for j in arguments {
            let op = *self.air.0.operands.get(j).ok_or(malformed("an AIR call argument"))?;
            if let ProviderArgument::Direct =
                self.provider_argument(op, |this, field| this.pointee_provider(ty, field))?
            {
                if matches!(origin, OriginRegion::Conflict(_)) {
                    return Err(BuildError::UnsupportedSig { what: WRONG_ALLOC_DROP });
                }
                if let Some(region) = self.operand_provider_region(op)? {
                    if origin != OriginRegion::Unwritten && origin != OriginRegion::Exact(region) {
                        return Err(BuildError::UnsupportedSig { what: WRONG_ALLOC_DROP });
                    }
                    if let Operand::Copy(place) | Operand::Move(place) = op {
                        self.record_checked_call(owner, region, CallCheckKind::Owner)?;
                        self.record_checked_provider(place, region)?;
                    }
                } else {
                    // A plain provider can lose its region after leaving the scope.
                    self.defer_call_check(owner, CallRequirement::NoConflict)?;
                }
            }
        }
        Ok(())
    }

    pub(super) fn call_origin(
        &mut self, dest: Option<PlaceId>, args: Range, using_args: Range, mut call_alloc: CallAlloc, callee: Callee,
        closure_dispatch: bool,
    ) -> Result<OriginRegion, BuildError> {
        let mut origin = OriginRegion::Unwritten;
        let action = match dest {
            Some(place) => self.write_action(place)?,
            None => DropAction::None,
        };
        let contextual = matches!(action, DropAction::Fields { .. } | DropAction::Unresolved
            | DropAction::Context { region: Some(_), .. });
        // A closure's environment supplies its allocator independently of
        // the caller's binding. Its receiver can still consume captured owners.
        let mut explicit_args = args.range();
        let mut captured = None;
        let mut receiver_index = None;
        let mut receiver_place = None;
        let mut receiver_target = None;
        if closure_dispatch {
            let i = explicit_args.next().ok_or(malformed("a missing AIR closure receiver"))?;
            receiver_index = Some(i);
            let receiver = *self.air.0.operands.get(i).ok_or(malformed("an AIR call receiver"))?;
            let ty = self.ground_row(self.operand_type(receiver)?)?;
            if self.ty_reaches_provider(ty, |this, field| this.is_alloc_provider(field))? {
                captured = self.operand_provider_region(receiver)?;
                if let Some(region) = captured && let Operand::Copy(p) | Operand::Move(p) = receiver {
                    self.record_checked_provider(p, region)?;
                    if self.provider_region(p) == Some(region) {
                        receiver_place = Some(p);
                    }
                    if let PNode::Ref(Mutbl::Mut, _) = self.node(self.place_row(p)?.ty)?
                        && let Some(RefTarget::Place(target)) = self.referent(p)?
                        && self.provider_region(target) == Some(region)
                    {
                        receiver_target = Some(target);
                    }
                } else {
                    call_alloc = CallAlloc::Foreign;
                }
            }
        }
        let mut explicit_provider = false;
        let mut foreign_provider = false;
        // Only the verified allocator position is exempt. Another capability
        // may alias it without being the allocator parameter.
        let provider = match call_alloc {
            CallAlloc::Active { ordinal, .. } => {
                Some(using_args.range().nth(ordinal).ok_or(malformed("an AIR allocator ordinal"))?)
            }
            CallAlloc::Foreign | CallAlloc::None => None,
        };
        let arguments = explicit_args.clone().chain(using_args.range().filter(|&i| Some(i) != provider));
        if let Some(dest) = dest && contextual && call_alloc != CallAlloc::Foreign {
            for i in arguments.clone() {
                let operand = *self.air.0.operands.get(i).ok_or(malformed("an AIR call argument"))?;
                match self.provider_argument(operand, |this, ty| this.result_provider(dest, action, ty))? {
                    ProviderArgument::Absent => continue,
                    ProviderArgument::Nested => foreign_provider = true,
                    ProviderArgument::Direct => {
                        if let Some(region) = self.operand_provider_region(operand)?
                            && Some(region) == captured.or_else(|| self.active_alloc_region())
                            && let Operand::Copy(p) | Operand::Move(p) = operand
                        {
                            self.record_checked_provider(p, region)?;
                        } else {
                            foreign_provider = true;
                        }
                    }
                }
                explicit_provider = true;
            }
        }
        // A foreign binding admits no contextual input, even when the
        // caller discards the result. No region can satisfy either check.
        // An explicit provider can validate consumption without tying the
        // result to the input, even on a later backedge.
        let (check_inputs, active, inherit_inputs) = match call_alloc {
            CallAlloc::Active { region, .. } => (true, Some(region), !foreign_provider),
            CallAlloc::Foreign => (true, None, false),
            CallAlloc::None if captured.is_some() => (true, captured, !foreign_provider),
            CallAlloc::None => (explicit_provider && !foreign_provider, self.active_alloc_region(), false),
        };
        let mut inputs = scratch(CapVec::new(), self.air.1);
        let explicit = args.range().map(|i| (i, Some(i) != receiver_index));
        let capabilities = using_args.range().map(|i| (i, check_inputs && Some(i) != provider));
        for (i, validate) in explicit.chain(capabilities) {
            let operand = *self.air.0.operands.get(i).ok_or(malformed("an AIR call argument"))?;
            if Some(i) == receiver_index {
                // A writable capture does not erase the closure's by-value owners.
                if call_alloc == CallAlloc::None && let Operand::Move(place) | Operand::Copy(place) = operand {
                    let owner = if self.is_reference(place)? {
                        let Some(RefTarget::Place(target)) = self.referent(place)? else { continue };
                        target
                    } else {
                        place
                    };
                    let incoming = self.contextual_origin(owner)?;
                    self.check_consumed_owner(owner, incoming, arguments.clone())?;
                }
                continue;
            }
            let incoming = match operand {
                Operand::Move(place) | Operand::Copy(place) => self.contextual_origin(place)?,
                Operand::Const(_) => OriginRegion::Unwritten,
            };
            if let Some(input) = self.exchange_input(operand, incoming)? {
                if call_alloc == CallAlloc::None && input.writable.is_none() && !input.nested_writable
                    && let Some(owner) = input.source
                {
                    self.check_consumed_owner(owner, input.origin, arguments.clone().filter(|&j| j != i))?;
                }
                with alloc = self.air.1 { inputs.push(input); }
            }
            if !validate {
                continue;
            }
            if let Operand::Move(place) | Operand::Copy(place) = operand {
                if check_inputs {
                    self.check_call_argument(place, incoming, active)?;
                }
                if let Some(dest) = dest && contextual {
                    if inherit_inputs {
                        self.record_flow(place, dest)?;
                        origin = origin.join(incoming, self.place_row(dest)?.local);
                    } else if let OriginRegion::Conflict(_) = incoming {
                        origin = incoming;
                    }
                }
            } else if check_inputs {
                // A constant has no tracked owner or referent to prove its region.
                let ty = self.operand_type(operand)?;
                if self.ty_reaches_contextual(self.ground_row(ty)?)? {
                    return Err(BuildError::UnsupportedSig { what: WRONG_ALLOC_DROP });
                }
            }
        }
        // Every argument sees the same pre-call provenance, including aliases
        // of writable slots. Unit-returning calls can also rebind those slots.
        self.exchange_origins(inputs.as_slice(), arguments)?;
        for i in args.range().chain(using_args.range()) {
            let operand = *self.air.0.operands.get(i).ok_or(malformed("an AIR call argument"))?;
            self.invalidate_writable_argument(operand, captured.is_some() && Some(i) == receiver_index)?;
        }
        // The generated call_mut borrow preserves the closure identity, but
        // no such proof applies to writable slots in the environment.
        for place in receiver_place.into_iter().chain(receiver_target) {
            self.set_provider_region(place, captured)?;
        }
        let Some(dest) = dest else { return Ok(OriginRegion::Unwritten) };
        if self.is_reference(dest)? {
            // A callee may extract a reference hidden inside an aggregate.
            self.write_referent(dest, RefTarget::Ambiguous, None)?;
        }
        if !contextual || matches!(origin, OriginRegion::Conflict(_)) {
            return Ok(origin);
        }
        if call_alloc == CallAlloc::Foreign || foreign_provider {
            return Ok(OriginRegion::Exact(self.fresh_alloc_region()?));
        }
        if let Some(region) = captured {
            return Ok(OriginRegion::Exact(region));
        }

        if matches!(call_alloc, CallAlloc::Active { .. })
            || (args.is_empty() && using_args.is_empty() && self.is_allocator_neutral_ctor(callee, dest)?)
        {
            return Ok(origin);
        }
        // Opaque factories cannot borrow the caller's allocator implicitly.
        Ok(OriginRegion::Exact(self.fresh_alloc_region()?))
    }

    pub(super) fn is_alloc_provider(&self, provider: PTy) -> Result<bool, BuildError> {
        Ok(is_canonical_alloc(self.adts.type_names(), provider, self.subst.ground.view())?
            || self.adts.is_bump_alloc(provider, self.subst.ground))
    }

    fn pointee_provider(&mut self, pointee: PTy, provider: PTy) -> Result<bool, BuildError> {
        Ok(self.is_alloc_provider(provider)?
            || implements_drop_with(self.adts, pointee, provider, self.subst.ground)?)
    }

    fn result_provider(
        &mut self, dest: PlaceId, action: DropAction, provider: PTy,
    ) -> Result<bool, BuildError> {
        if self.is_alloc_provider(provider)? {
            return Ok(true);
        }
        if let DropAction::Fields { start, end } = action {
            let fields = self.work.0.drop_fields.get(start..end).ok_or(malformed("AIR result fields"))?;
            for &(field, drop) in fields {
                if matches!(drop, DropAction::Context { region: Some(_), .. } | DropAction::Unresolved) {
                    let ty = self.ground_row(self.place_row(field)?.ty)?;
                    if implements_drop_with(self.adts, ty, provider, self.subst.ground)? {
                        return Ok(true);
                    }
                }
            }
            return Ok(false);
        }
        let ty = self.ground_row(self.place_row(dest)?.ty)?;
        implements_drop_with(self.adts, ty, provider, self.subst.ground)
    }
}

#[cfg(test)]
mod tests {
    use super::neutral_constructor_type;

    #[test]
    fn inherent_new_preserves_the_canonical_container_path() {
        for path in [
            "blaze_own::cap::VecIdx::new",
            "blaze_own::cap::VecIdx::<u8, u32>::new",
            "blaze_own::cap::VecIdx::<fn() -> u8, usize>::new",
            "<blaze_own::cap::VecIdx<app::Pair<u8, app::Id<u32>>, usize>>::new",
        ] {
            assert_eq!(neutral_constructor_type(path), Some("blaze_own::cap::VecIdx"), "{path}");
        }
        assert_eq!(neutral_constructor_type("blaze_hash::cap::Map::new::<u8, i32>"),
            Some("blaze_hash::cap::Map"));
        for (path, owner) in [
            ("blaze_own::cap::RawBuf::new", "blaze_own::cap::RawBuf"),
            ("blaze_own::cap::Heap4::new", "blaze_own::cap::Heap4"),
            ("blaze_own::cap::Lists::new", "blaze_own::cap::Lists"),
        ] {
            assert_eq!(neutral_constructor_type(path), Some(owner));
        }
    }

    #[test]
    fn only_an_inherent_new_on_the_exact_container_is_neutral() {
        for path in [
            "<blaze_own::cap::VecIdx<u8, usize> as app::Factory>::new",
            "blaze_own::cap::VecIdx<u8, usize>::Other::new",
            "blaze_own::cap::VecIdxExtra::new",
            "blaze_own::cap::VecIdx::new_in",
            "blaze_own::cap::VecIdx::<u8, usize::new",
            "app::blaze_own::cap::VecIdx::new",
        ] {
            assert_eq!(neutral_constructor_type(path), None, "{path}");
        }
    }
}
