use core::alloc::Allocator;

use blaze_own::blaze_int::idx;
use blaze_typeck::typed_body::{
    Block, BlockKind, Callee, Operand, PlaceId, Range, StmtKind, SuspendKind, Unwind, Value, air_stmt_succs,
};

use super::{
    AllocRegionId, BuildError, CallCheckKind, CallRequirement, CapVec, CheckedCall, CheckedCapture, CheckedReturn,
    DropAction, DropRefusal,
    EmittedDrop, ExprId, IndirectRefWrite, Lower, OriginEdge, OriginRegion, RefTarget, Target, WRONG_ALLOC_DROP,
    WrongAllocatorDrop, ix, malformed, scratch,
};

impl<'a, 'b, 'v, 'c, 'g, 's, 't, A: Allocator + Copy> Lower<'a, 'b, 'v, 'c, 'g, 's, 't, A> {
    // Projected drops share the epoch of the root that a whole move consumes.
    fn current_epoch(&self, place: PlaceId) -> Result<u32, BuildError> {
        let root = self.root_place(self.place_row(place)?.local)?;
        Ok(self.work.0.place_epochs.get(root.index()).copied().unwrap_or(0))
    }

    pub(super) fn record_emitted_drop(&mut self, kind: StmtKind, at: u32) -> Result<(), BuildError> {
        let StmtKind::DropWith { place, ctx, .. } = kind else { return Ok(()) };
        let mut binding = None;
        for scope in self.work.0.alloc_scopes.iter().rev() {
            if self.place_row(scope.place)?.local == ctx {
                binding = Some(scope.region);
                break;
            }
        }
        // Snapshot the referent before a subsequent rebind. The statement
        // retains the actual projection for the liveness check.
        let owner = match self.deref_target(place)? {
            Some(RefTarget::Place(owner)) => owner,
            Some(RefTarget::External(_) | RefTarget::Ambiguous) | None => place,
        };
        // Freeze both the statement local and any distinct borrowed owner.
        // Explicit providers also pin a binding, even without a lexical region.
        let local = self.place_row(place)?.local;
        let owner_local = self.place_row(owner)?.local;
        let pinned = &mut self.work.0.emitted_drop_locals;
        if pinned.len() < self.air.0.locals.len() {
            with alloc = self.air.1 { pinned.resize(self.air.0.locals.len(), false); }
        }
        *pinned.get_mut(local.index()).ok_or(malformed("an AIR drop local"))? = true;
        *pinned.get_mut(owner_local.index()).ok_or(malformed("an AIR drop owner"))? = true;
        let Some(region) = binding else { return Ok(()) };
        if self.has_deref(place)? {
            self.record_checked_call(place, region, CallCheckKind::Owner)?;
        }
        let emitted = EmittedDrop {
            stmt_index: at, place: owner, region, epoch: self.current_epoch(owner)?,
        };
        with alloc = self.air.1 {
            self.work.0.emitted_drops.push(emitted);
        }
        Ok(())
    }

    pub(super) fn verify_emitted_drops(&mut self) -> Result<(), BuildError> {
        for i in 0..self.work.0.emitted_drops.len() {
            let emitted = *self.work.0.emitted_drops.get(i).ok_or(malformed("an AIR emitted drop"))?;
            if emitted.epoch == self.current_epoch(emitted.place)? {
                self.verify_drop_epoch(emitted)?;
            }
        }
        Ok(())
    }

    fn verify_drop_epoch(&mut self, emitted: EmittedDrop) -> Result<(), BuildError> {
        let mut owner = emitted.place;
        let wrong = loop {
            match self.origin_region(owner) {
                OriginRegion::Conflict(wrong) => break wrong,
                OriginRegion::Exact(region) if region != emitted.region => {
                    break WrongAllocatorDrop {
                        local: self.place_row(owner)?.local,
                        origin_region: region,
                        active_region: Some(emitted.region),
                    };
                }
                OriginRegion::Exact(_) | OriginRegion::Unwritten => {}
            }
            let Some(parent) = self.enclosing_contextual_ancestor(owner) else { return Ok(()) };
            owner = parent;
        };
        let stmt = self.air.0.statements.get_mut(idx(emitted.stmt_index))
            .ok_or(malformed("an AIR emitted drop statement"))?;
        let StmtKind::DropWith { place, next, .. } = stmt.kind else {
            return Err(malformed("a recorded allocator drop without DropWith"));
        };
        stmt.kind = StmtKind::DropPlace { place, next, unwind: Unwind::Unreachable };
        self.unresolved_drop(place, DropRefusal::WrongAllocator(wrong));
        Ok(())
    }

    // Run after write tracking so all arguments and product fields still
    // describe the old values while the destination's origin is computed.
    pub(super) fn reset_moves(&mut self, kind: StmtKind) -> Result<(), BuildError> {
        if self.control_depth != 0 {
            return Ok(());
        }
        // Cleanup lowering can duplicate a move from the normal continuation.
        if self.current.and_then(|block| self.work.0.blocks.get(block.index()))
            .is_some_and(|block| block.kind != BlockKind::Normal)
        {
            return Ok(());
        }
        match kind {
            StmtKind::Assign { dest, value } => match value {
                Value::Use(operand) | Value::Unary { operand, .. } | Value::Cast { operand, .. }
                | Value::Repeat { operand, .. } => self.reset_operand(operand, Some(dest))?,
                Value::Binary { lhs, rhs, .. } | Value::CheckedBinary { lhs, rhs, .. } => {
                    self.reset_operand(lhs, Some(dest))?;
                    self.reset_operand(rhs, Some(dest))?;
                }
                Value::Aggregate { operands, .. } | Value::FormatArgs { args: operands, .. } => {
                    self.reset_operands(operands, Some(dest))?;
                }
                Value::RawAddress { .. } | Value::Len(_) | Value::Discriminant(_)
                | Value::SizeOf(_) | Value::AlignOf(_) | Value::ThreadLocalAddr(_)
                | Value::OffsetOf { .. } => {}
            },
            StmtKind::StorePlace { place, value } => self.reset_operand(value, Some(place))?,
            StmtKind::MovePlace { dest, place } => self.reset_operand(Operand::Move(place), Some(dest))?,
            StmtKind::CallPoly { callee, args, dest, .. } | StmtKind::Intrinsic { callee, args, dest, .. } => {
                match self.callee_row(callee)? {
                    Callee::Value(op) | Callee::WitnessMethod { witness: op, .. } => self.reset_operand(op, dest)?,
                    Callee::FnItem { .. } | Callee::Method { .. } | Callee::Intrinsic { .. } => {}
                }
                if let StmtKind::CallPoly { witness_args, using_args, .. } = kind {
                    self.reset_operands(witness_args, dest)?;
                    self.reset_operands(using_args, dest)?;
                }
                self.reset_operands(args, dest)?;
            }
            StmtKind::MakeClosure { dest, captures, .. } => self.reset_operands(captures, Some(dest))?,
            StmtKind::Suspend { kind: SuspendKind::Do { operand, dest }, .. } => {
                self.reset_operand(operand, Some(dest))?;
            }
            StmtKind::SwitchInt { on, .. } | StmtKind::Assert { cond: on, .. }
            | StmtKind::RefineCheck { cond: on, .. } | StmtKind::Assume(on) => self.reset_operand(on, None)?,
            StmtKind::InlineAsm { operands, .. } | StmtKind::TailCall { args: operands, .. } => {
                self.reset_operands(operands, None)?;
            }
            StmtKind::Suspend { kind: SuspendKind::Await, .. } | StmtKind::LoadPlace { .. }
            | StmtKind::Nop | StmtKind::BorrowPlace { .. } | StmtKind::TwoPhaseActivate(_)
            | StmtKind::DropPlace { .. } | StmtKind::DropWith { .. }
            | StmtKind::StorageLive(_) | StmtKind::StorageDead(_) | StmtKind::Goto(_) | StmtKind::Return
            | StmtKind::Resume | StmtKind::Unreachable | StmtKind::SetDiscriminant { .. }
            | StmtKind::Cancelled | StmtKind::Terminate | StmtKind::FakeRead(_)
            | StmtKind::Deinit(_) | StmtKind::Defer(_) => {}
        }
        Ok(())
    }

    fn reset_operands(&mut self, range: Range, dest: Option<PlaceId>) -> Result<(), BuildError> {
        for i in range.range() {
            let op = *self.air.0.operands.get(i).ok_or(malformed("an AIR moved operand"))?;
            self.reset_operand(op, dest)?;
        }
        Ok(())
    }

    fn has_emitted_drop_for_local(&self, local: super::Local) -> bool {
        self.work.0.emitted_drop_locals.get(local.index()).copied().unwrap_or(false)
    }

    fn reset_operand(&mut self, op: Operand, dest: Option<PlaceId>) -> Result<(), BuildError> {
        let Operand::Move(place) = op else { return Ok(()) };
        let row = self.place_row(place)?;
        if Some(place) == dest || row.parent.is_some() || self.has_emitted_drop_for_local(row.local) {
            return Ok(());
        }
        let fields = self.work.0.scheduled.get(place.index()).copied().flatten();
        let origin = self.origin_region(place);
        let epoch = self.current_epoch(place)?;
        let epochs = &mut self.work.0.place_epochs;
        if epochs.len() <= place.index() {
            let len = place.index().checked_add(1).ok_or(malformed("an AIR epoch index overflow"))?;
            with alloc = self.air.1 { epochs.resize(len, 0); }
        }
        *epochs.get_mut(place.index()).ok_or(malformed("a missing AIR epoch"))? =
            epoch.checked_add(1).ok_or(malformed("an AIR move epoch past u32"))?;
        self.air.0.locals.get_mut(row.local.index()).ok_or(malformed("an AIR moved local"))?.drop_context = None;
        if let Some(slot) = self.work.0.origin_regions.get_mut(place.index()) {
            *slot = OriginRegion::Unwritten;
        }
        if let Some(DropAction::Fields { start, end }) = fields {
            for i in start..end {
                let &(child, _) = self.work.0.drop_fields.get(i).ok_or(malformed("an AIR moved field"))?;
                if let Some(slot) = self.work.0.origin_regions.get_mut(child.index()) {
                    *slot = OriginRegion::Unwritten;
                }
            }
        }
        if origin != OriginRegion::Unwritten || matches!(fields, Some(DropAction::Fields { .. })) {
            self.invalidate_cleanup(place)?;
        }
        Ok(())
    }

    fn edge(&self, src: PlaceId, dest: PlaceId) -> Result<OriginEdge, BuildError> {
        Ok(OriginEdge { src, src_epoch: self.current_epoch(src)?, dest, dest_epoch: self.current_epoch(dest)? })
    }

    fn current_edge(&self, edge: OriginEdge) -> Result<bool, BuildError> {
        Ok(edge.src_epoch == self.current_epoch(edge.src)? && edge.dest_epoch == self.current_epoch(edge.dest)?)
    }

    pub(super) fn record_reference_flow(
        &mut self, src: PlaceId, dest: PlaceId, borrow: bool,
    ) -> Result<(), BuildError> {
        // A direct borrow has a fixed target. Only reborrows and copies
        // can inherit a changed target across a backedge.
        if borrow && !self.has_deref(src)? {
            return Ok(());
        }
        let edge = self.edge(src, dest)?;
        with alloc = self.air.1 { self.work.0.reference_edges.push((edge, borrow)); }
        Ok(())
    }

    // Snapshot both sides at the write. Rebinding a pointer later cannot
    // redirect an earlier write to a different owner.
    pub(super) fn record_flow(&mut self, src: PlaceId, dest: PlaceId) -> Result<(), BuildError> {
        // Even a scalar projection with no origin still writes its destination.
        self.record_loop_write(dest);
        let src = match self.deref_target(src)? {
            Some(RefTarget::Place(owner)) => {
                // A whole-value destructor makes every projection resolve to
                // its owner. Reading (*r).len must not transfer the allocator
                // of *r to a call result on the next propagation pass.
                if !self.has_contextual_obligation(src)? {
                    return Ok(());
                }
                owner
            }
            Some(RefTarget::Ambiguous | RefTarget::External(_)) | None => src,
        };
        let edge = self.edge(src, dest)?;
        with alloc = self.air.1 { self.work.0.origin_edges.push(edge); }
        if let Some(RefTarget::Place(owner)) = self.deref_target(dest)? {
            self.record_loop_write(owner);
            let edge = self.edge(src, owner)?;
            with alloc = self.air.1 { self.work.0.origin_edges.push(edge); }
        }
        Ok(())
    }

    pub(super) fn active_loop(&self) -> Option<Target> {
        self.work.0.targets.iter().rev().find(|t| t.head.is_some()).copied()
    }

    pub(super) fn record_checked_provider(
        &mut self, place: PlaceId, expected_region: AllocRegionId,
    ) -> Result<(), BuildError> {
        self.record_checked_call(place, expected_region, CallCheckKind::Provider)
    }

    pub(super) fn record_checked_call(
        &mut self, place: PlaceId, expected_region: AllocRegionId, kind: CallCheckKind,
    ) -> Result<(), BuildError> {
        self.defer_call_check(place, CallRequirement::Region(kind, expected_region))
    }

    pub(super) fn defer_call_check(
        &mut self, mut place: PlaceId, mut requirement: CallRequirement,
    ) -> Result<(), BuildError> {
        if let Some(target) = self.active_loop() {
            if let CallRequirement::Region(CallCheckKind::Ref, region) = requirement {
                // For &mut r the argument temporary is fresh even when r is
                // loop-carried. Both must die before the backedge.
                let slot = if self.contextual_pointee(place)? {
                    Some(RefTarget::Place(place))
                } else {
                    self.referent(place)?
                };
                let live = self.work.0.live.get(target.mark..).ok_or(malformed("an AIR loop scope"))?;
                let fresh = |p| live.iter().any(|entry| entry.storage && entry.place == p);
                if let Some(RefTarget::Place(slot)) = slot
                    && fresh(place) && (slot == place || fresh(slot))
                    && !self.work.0.reference_edges.iter().any(|(edge, _)| edge.dest == place || edge.dest == slot)
                    && let Some(RefTarget::Place(owner)) = self.referent(slot)?
                {
                    // Snapshot the owner before the call invalidates the slot.
                    place = owner;
                    requirement = CallRequirement::Region(CallCheckKind::Owner, region);
                }
            }
            let check = CheckedCall {
                loop_id: target.loop_id, place, epoch: self.current_epoch(place)?, requirement,
            };
            with alloc = self.air.1 { self.work.0.checked_calls.push(check); }
        }
        Ok(())
    }

    pub(super) fn record_checked_capture(
        &mut self, expr: ExprId, place: PlaceId, expected_region: Option<AllocRegionId>, is_ref: bool,
    ) -> Result<(), BuildError> {
        if let Some(target) = self.active_loop() {
            let check = CheckedCapture {
                loop_id: target.loop_id, expr, place, epoch: self.current_epoch(place)?, expected_region, is_ref,
            };
            with alloc = self.air.1 { self.work.0.checked_captures.push(check); }
        }
        Ok(())
    }

    pub(super) fn validate_return_origin(
        &mut self, place: PlaceId, entry: AllocRegionId,
    ) -> Result<(), BuildError> {
        let origin = self.contextual_origin(place)?;
        if origin != OriginRegion::Unwritten && origin != OriginRegion::Exact(entry) {
            return Err(BuildError::UnsupportedSig { what: WRONG_ALLOC_DROP });
        }
        Ok(())
    }

    pub(super) fn record_checked_return(
        &mut self, place: PlaceId, entry_region: AllocRegionId,
    ) -> Result<(), BuildError> {
        if let Some(target) = self.active_loop() {
            let check = CheckedReturn {
                loop_id: target.loop_id, place, epoch: self.current_epoch(place)?, entry_region,
            };
            with alloc = self.air.1 { self.work.0.checked_returns.push(check); }
        }
        Ok(())
    }

    pub(super) fn record_indirect_ref_write(&mut self, base: PlaceId) -> Result<(), BuildError> {
        if let (Some(target), Some(block)) = (self.active_loop(), self.current) {
            let write = IndirectRefWrite { base, block, epoch: self.current_epoch(base)?, loop_id: target.loop_id };
            with alloc = self.air.1 { self.work.0.indirect_ref_writes.push(write); }
        }
        Ok(())
    }

    fn propagate_references(&mut self) -> Result<(), BuildError> {
        // Each initialized target can become ambiguous only once.
        for _ in 0..=self.air.0.places.len() {
            let mut changed = false;
            for i in 0..self.work.0.reference_edges.len() {
                let &(edge, borrow) = self.work.0.reference_edges.get(i)
                    .ok_or(malformed("an AIR reference edge"))?;
                if self.current_edge(edge)? {
                    let target = if borrow {
                        self.deref_target(edge.src)?.unwrap_or(RefTarget::Place(edge.src))
                    } else {
                        self.referent(edge.src)?.unwrap_or(RefTarget::Ambiguous)
                    };
                    let old = self.referent(edge.dest)?.unwrap_or(RefTarget::Ambiguous);
                    if old.join(target) != old {
                        self.set_referent(edge.dest, RefTarget::Ambiguous)?;
                        changed = true;
                    }
                }
            }
            // A later rebind can redirect an earlier store on the next iteration.
            for entry in self.work.0.indirect_ref_writes.iter() {
                if entry.epoch == self.current_epoch(entry.base)?
                    && matches!(self.referent(entry.base)?, None | Some(RefTarget::External(_) | RefTarget::Ambiguous))
                {
                    changed |= self.invalidate_all_referents();
                    changed |= self.clear_all_non_active_providers();
                    break;
                }
            }
            if !changed {
                return Ok(());
            }
        }
        Err(malformed("nonconvergent AIR reference targets"))
    }

    fn propagate_origins(&mut self) -> Result<(), BuildError> {
        // Each place ascends Unwritten -> Exact -> Conflict at most once.
        let bound = self.air.0.places.len().checked_mul(2).ok_or(malformed("AIR flow bound overflow"))?;
        for _ in 0..=bound {
            let mut changed = false;
            for i in 0..self.work.0.origin_edges.len() {
                let edge = *self.work.0.origin_edges.get(i).ok_or(malformed("an AIR origin edge"))?;
                if self.current_edge(edge)? {
                    let incoming = self.contextual_origin(edge.src)?;
                    if incoming != OriginRegion::Unwritten {
                        changed |= self.join_flow(edge.dest, incoming)?;
                    }
                }
            }
            if !changed {
                return Ok(());
            }
        }
        Err(malformed("nonconvergent AIR allocator origins"))
    }

    fn join_flow(&mut self, dest: PlaceId, incoming: OriginRegion) -> Result<bool, BuildError> {
        let mut changed = false;
        let mut next = Some(dest);
        while let Some(place) = next {
            let old = self.origin_region(place);
            self.join_origin(place, incoming)?;
            changed |= old != self.origin_region(place);
            next = self.enclosing_contextual_ancestor(place);
        }
        Ok(changed)
    }

    fn propagate_origin_flows(&mut self) -> Result<(), BuildError> {
        self.propagate_references()?;
        self.propagate_origins()
    }

    fn mark_backedge_writes(&self, target: Target, head: Block, written: &mut [bool]) -> Result<(), BuildError> {
        // Block ranges are packed only after lowering. The pending tail is
        // the terminator, whose targets record_statement already validated.
        let blocks = self.work.0.blocks.get(head.index()..).ok_or(malformed("an AIR loop head"))?;
        let exit = target.exit.index().checked_sub(head.index());
        let mut reaches_head = scratch(CapVec::new(), self.air.1);
        with alloc = self.air.1 { reaches_head.resize(blocks.len(), false); }
        let reaches = |block: Block, flags: &[bool]| {
            block.index().checked_sub(head.index()).and_then(|i| flags.get(i)) == Some(&true)
        };
        loop {
            let mut changed = false;
            for (i, block) in blocks.iter().enumerate().rev() {
                if Some(i) == exit || reaches_head.get(i) == Some(&true) {
                    continue;
                }
                let Some(last) = block.last else { continue };
                let stmt = self.air.0.statements.get(idx(last)).ok_or(malformed("an AIR loop terminator"))?;
                let mut found = false;
                air_stmt_succs(&self.air.0.cases, stmt.kind, |next, _| {
                    found |= next == head.0 || reaches(Block(next), &reaches_head);
                });
                if found {
                    *reaches_head.get_mut(i).ok_or(malformed("an AIR loop block"))? = true;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        for entry in self.work.0.loop_writes.iter() {
            if entry.loop_id == target.loop_id && reaches(entry.block, &reaches_head) {
                *written.get_mut(entry.place.index()).ok_or(malformed("an AIR loop write"))? = true;
            }
        }
        // Resolve stores after reference propagation, before invalidating
        // any targets. A store can affect both an owner and its projections.
        for entry in self.work.0.indirect_ref_writes.iter() {
            if entry.loop_id == target.loop_id && reaches(entry.block, &reaches_head)
                && let Some(RefTarget::Place(owner)) = self.referent(entry.base)?
                && self.place_row(owner)?.local.index() < target.local_mark
            {
                for (i, slot) in written.iter_mut().enumerate() {
                    if !*slot && self.places_overlap(owner, PlaceId(ix(i)?))? {
                        *slot = true;
                    }
                }
            }
        }
        Ok(())
    }

    pub(super) fn propagate_loop_backedge(&mut self, target: Target) -> Result<(), BuildError> {
        self.propagate_origin_flows()?;
        if self.work.0.scoped_regions.len() == target.alloc_scope_mark {
            return Ok(());
        }
        let Some(head) = target.head else { return Ok(()) };
        let mut written = scratch(CapVec::new(), self.air.1);
        with alloc = self.air.1 { written.resize(self.air.0.places.len(), false); }
        self.mark_backedge_writes(target, head, &mut written)?;
        // Opaque result IDs share the counter but can never identify a live scope.
        let carried = |this: &Self, region: AllocRegionId| -> Result<bool, BuildError> {
            let scopes = this.work.0.scoped_regions.get(target.alloc_scope_mark..)
                .ok_or(malformed("an AIR loop allocator scope mark"))?;
            Ok(scopes.binary_search_by_key(&region.0, |id| id.0).is_ok())
        };
        // Each iteration may instantiate the same lexical region with a different
        // allocator. Only storage that predates the loop can carry its old identity.
        let mut changed = false;
        for (i, &was_written) in written.iter().enumerate() {
            if !was_written {
                continue;
            }
            let place = PlaceId(ix(i)?);
            let local = self.place_row(place)?.local;
            if local.index() < target.local_mark {
                if let OriginRegion::Exact(region) = self.origin_region(place)
                    && carried(self, region)?
                {
                    self.join_origin(place, OriginRegion::Conflict(WrongAllocatorDrop {
                        local, origin_region: region, active_region: self.active_alloc_region(),
                    }))?;
                    changed = true;
                }
                if let Some(Some(RefTarget::External(Some(region)))) = self.work.0.referents.get(i)
                    && carried(self, *region)?
                {
                    self.set_referent(place, RefTarget::Ambiguous)?;
                    changed = true;
                }
                if let Some(Some(region)) = self.work.0.provider_regions.get(i)
                    && carried(self, *region)?
                {
                    self.set_provider_region(place, None)?;
                    changed = true;
                }
            }
        }
        if changed {
            self.propagate_origin_flows()?;
        }
        Ok(())
    }

    pub(super) fn validate_loop_checks(&mut self, loop_id: u32) -> Result<(), BuildError> {
        for i in 0..self.work.0.checked_calls.len() {
            let check = *self.work.0.checked_calls.get(i).ok_or(malformed("an AIR call check"))?;
            if check.loop_id == loop_id && check.epoch == self.current_epoch(check.place)? {
                let valid = match check.requirement {
                    CallRequirement::Region(CallCheckKind::Owner, region) => {
                        if matches!(self.deref_target(check.place)?, Some(RefTarget::Ambiguous | RefTarget::External(None))) {
                            return Err(BuildError::UnsupportedSig { what: WRONG_ALLOC_DROP });
                        }
                        let origin = self.contextual_origin(check.place)?;
                        origin == OriginRegion::Unwritten || origin == OriginRegion::Exact(region)
                    }
                    CallRequirement::NoConflict => {
                        !matches!(self.contextual_origin(check.place)?, OriginRegion::Conflict(_))
                    }
                    CallRequirement::Region(CallCheckKind::Ref, region) => {
                        self.checked_reference_origin(check.place)? == OriginRegion::Exact(region)
                    }
                    CallRequirement::Region(CallCheckKind::Provider, region) => {
                        self.operand_provider_region(Operand::Copy(check.place))? == Some(region)
                    }
                };
                if !valid {
                    return Err(BuildError::UnsupportedSig { what: WRONG_ALLOC_DROP });
                }
            }
        }
        for i in 0..self.work.0.checked_captures.len() {
            let check = *self.work.0.checked_captures.get(i).ok_or(malformed("an AIR capture check"))?;
            if check.loop_id == loop_id && check.epoch == self.current_epoch(check.place)? {
                self.validate_capture(check.expr, check.place, check.expected_region, check.is_ref)?;
            }
        }
        for i in 0..self.work.0.checked_returns.len() {
            let check = *self.work.0.checked_returns.get(i).ok_or(malformed("an AIR return check"))?;
            if check.loop_id == loop_id && check.epoch == self.current_epoch(check.place)? {
                self.validate_return_origin(check.place, check.entry_region)?;
            }
        }
        Ok(())
    }

    pub(super) fn finish_origin_flows(&mut self) -> Result<(), BuildError> {
        self.propagate_origin_flows()?;
        self.work.0.reference_edges.clear();
        self.work.0.indirect_ref_writes.clear();
        self.work.0.origin_edges.clear();
        Ok(())
    }
}
