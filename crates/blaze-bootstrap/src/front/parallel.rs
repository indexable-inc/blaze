//! Dispatch ready rows across a bounded FIFO window. A first check can run
//! CTFE, allocate ground IDs or fail, so leave a hole for the coordinator.
//! Discard the remaining results if filling a hole changes lowering facts.

use super::{
    Alloc, BodyBuildAdts, BodyConsts, BootstrapWorld, Buffer, BuildAbi, Built, Bump, FixedState,
    FnSig, FnTrait, Instance, InstanceKey, ItemKey, LangItem, List, Map, MapOpts, Name, PNode,
    PTy, PTys, PortableTys, Subst, Vec, VtableRef, build, build_builtin_clone, build_closure,
    build_ctor_fn, build_drop_glue, build_fn_shim, build_table_helper, closure_of, coroutines,
    fn_trait_of_item, holds, instance_key, item_symbol_id, pointer_candidate, ready_constants,
};
use blaze_own::{Heap, HeapArena};

pub trait BodyRunner {
    fn jobs(&self) -> usize;
    fn run<'a, 'b>(&self, input: &FrozenBodies<'_, 'a>, slots: &mut [BodySlot<'b>]);
}

pub struct SerialRunner;

impl BodyRunner for SerialRunner {
    fn jobs(&self) -> usize { 1 }

    fn run<'a, 'b>(&self, input: &FrozenBodies<'_, 'a>, slots: &mut [BodySlot<'b>]) {
        let mut arena = HeapArena::new();
        let mut edge = HeapArena::new();
        for slot in slots.iter_mut() {
            input.lower_slot(slot, &mut arena, &mut edge);
        }
    }
}

enum Outcome<'a> {
    NeedCoordinator,
    Built(Built<Alloc<'a>>, Delta<'a>, Buffer<'a, InstanceKey>),
}

pub struct BodySlot<'a> {
    output: Alloc<'a>,
    index: usize,
    row: usize,
    job: Job,
    instance: Instance,
    outcome: Option<Outcome<'a>>,
}

/// Closed operation for the binary's scoped dispatcher. The only shared
/// tables are owned (never Stable) portable types and frozen declarations.
/// Only the frozen key cache is shared from reachability. Layouts, Codes and
/// the source provider stay on the coordinator.
pub struct FrozenBodies<'w, 'a> {
    world: &'w BootstrapWorld<'w, 'a>,
    ground: &'w PortableTys<'a>,
    constants: &'w [BodyConsts<'w>],
    known: &'w Map<Instance, InstanceKey, FixedState, Alloc<'w>>,
}

#[derive(Clone, Copy)]
pub(super) enum Job {
    Ordinary,
    DropGlue,
    Closure(blaze_build::ClosureOf, FnTrait),
    FnShim(FnTrait),
    Constructor(u32),
    CloneGlue,
    Outline(blaze_build::MonoOutlineTarget),
    Table,
}

impl Job {
    pub(super) fn checked_owner(self, instance: Instance) -> Option<Instance> {
        match self {
            Self::Ordinary | Self::DropGlue => Some(instance),
            Self::Closure(cl, _) => Some(Instance { item: cl.owner, args: cl.owner_args }),
            Self::Constructor(_) | Self::FnShim(_) | Self::CloneGlue | Self::Outline(_) | Self::Table => None,
        }
    }

    // Mirror the walk's precedence. Never speculate through a world mutation.
    pub(super) fn prepare(
        world: &BootstrapWorld<'_, '_>,
        instance: Instance,
        view: PTys<'_>,
        drop_fn: Option<ItemKey>,
        clone_fn: Option<ItemKey>,
    ) -> Option<Self> {
        let item = instance.item;
        if coroutines::part(world, instance, view).is_some() { return None; }
        if item == blaze_build::MONO_OUTLINE_ITEM {
            let target = blaze_build::mono_outline_of(instance, view)?;
            world.checked_bodies.get(&target.owner)?;
            return Some(Self::Outline(target));
        }
        if blaze_build::vtable_shim_of(instance, view).is_some()
            || blaze_build::vtable::VwtEnumTag::of(instance, view).is_some()
        {
            return Some(Self::Table);
        }
        if Some(item) == drop_fn {
            return Some(Self::DropGlue);
        }
        let args = view.list(instance.args).ok()?;
        if let Some(which) = fn_trait_of_item(world, item) {
            let [receiver, _, ..] = args else { return None };
            if let Some(cl) = closure_of(view, *receiver) {
                return Some(Self::Closure(cl, which));
            }
            if matches!(view.node(*receiver), Ok(PNode::FnDef(..) | PNode::FnPtr(..))) {
                return Some(Self::FnShim(which));
            }
            return None;
        }
        if let Some(&(_, index)) = world.ctor_fns.get(&item) {
            return Some(Self::Constructor(index));
        }
        if Some(item) == clone_fn && args.len() == 1 && matches!(view.node(*args.first()?),
            Ok(PNode::Tuple(_) | PNode::Closure { .. } | PNode::FnDef(..) | PNode::FnPtr(..)))
        {
            return Some(Self::CloneGlue);
        }
        world.items.get(&item)?;
        let sig = world.fn_sigs.get(&item)?;
        if !sig.has_body || sig.symbol.is_err() || sig.header.abi == blaze_typeck::Abi::LlvmIntrinsic
            || BuildAbi::from_typeck(sig.header.abi).is_none()
        {
            return None;
        }
        Some(Self::Ordinary)
    }
}

impl<'a> FrozenBodies<'_, 'a> {
    pub fn lower_slot(&self, slot: &mut BodySlot<'_>, arena: &mut HeapArena, edge: &mut HeapArena) {
        arena.reset();
        let Some(constants) = self.constants.get(slot.index) else {
            slot.outcome = Some(Outcome::NeedCoordinator);
            return;
        };
        slot.outcome = Some(match lower(self, slot, constants, arena.bump(), edge) {
            Some(outcome) => outcome,
            None => Outcome::NeedCoordinator,
        });
    }
}

fn lower<'s, 'a>(
    input: &FrozenBodies<'_, '_>,
    slot: &BodySlot<'a>,
    constants: &BodyConsts<'s>,
    bump: Bump<'s>,
    edge: &mut HeapArena,
) -> Option<Outcome<'a>> {
    let world = input.world;
    let base = input.ground;
    let scratch = bump.alloc();
    let mut ground = PortableTys::over(base, scratch).ok()?;
    let before = base.view();
    let instance = slot.instance;
    let item = instance.item;
    let args = before.list(instance.args).ok()?;
    let empty: &[PTy] = &[];
    let mut body = match slot.job {
        Job::Table => {
            let helper = build_table_helper(instance, world, &mut ground, scratch, bump).ok()?;
            helper?
        }
        Job::Ordinary | Job::Closure(..) | Job::Outline(_) | Job::DropGlue => {
            let (owner, params) = match slot.job {
                Job::Closure(cl, _) => (cl.owner, before.list(cl.owner_args).ok()?),
                Job::Outline(target) => (target.owner, empty),
                Job::Ordinary | Job::DropGlue => (item, args),
                Job::Table | Job::Constructor(_) | Job::FnShim(_) | Job::CloneGlue => return None,
            };
            let entry = world.checked_bodies.get(&owner)?;
            let sig = world.fn_sig_view(owner)?;
            let zir = entry.zir.view();
            let source = if matches!(slot.job, Job::DropGlue) { None } else { Some(&zir) };
            let adts = BodyBuildAdts::new(world, owner, source, constants, bump);
            let mut subst = Subst { args: params, ground: &mut ground, scratch };
            let bv = entry.body_view();
            let built = match slot.job {
                Job::Ordinary => build(&bv, &entry.checked, &sig, &mut subst, &adts, scratch),
                Job::Closure(cl, which) => build_closure(&bv, &entry.checked, cl.ordinal, which,
                    &sig, &mut subst, &adts, scratch),
                Job::Outline(target) => blaze_build::build_mono_outline(&bv, &entry.checked,
                    &sig, target, &mut subst, &adts, scratch),
                Job::DropGlue => build_drop_glue(&bv, &entry.checked, &sig, &mut subst, &adts, scratch),
                Job::Table | Job::Constructor(_) | Job::FnShim(_) | Job::CloneGlue => return None,
            }.ok()?;
            adts.finish(built)
        }
        Job::FnShim(which) => {
            let receiver = *args.first()?;
            let tuple = *args.get(1)?;
            let mut params = empty;
            let mut sig: Option<FnSig<'_>> = None;
            if let PNode::FnDef(target, list) = before.node(receiver).ok()? {
                params = before.list(list).ok()?;
                sig = world.fn_sig_view(target);
            }
            let mut subst = Subst { args: params, ground: &mut ground, scratch };
            let adts = BodyBuildAdts::new(world, item, None, constants, bump);
            let built = build_fn_shim(receiver, tuple, which, sig.as_ref(), &mut subst, &adts, scratch).ok()?;
            adts.finish(built)
        }
        Job::Constructor(index) => {
            let sig = world.fn_sig_view(item)?;
            let mut subst = Subst { args, ground: &mut ground, scratch };
            let adts = BodyBuildAdts::new(world, item, None, constants, bump);
            let built = build_ctor_fn(item, index, &sig, &mut subst, &adts, scratch).ok()?;
            adts.finish(built)
        }
        Job::CloneGlue => {
            let copy = match world.lang_item_raw(LangItem::Copy) {
                Some(tr) => holds(world, tr, args, &ground, scratch).ok()?,
                None => false,
            };
            let mut subst = Subst { args, ground: &mut ground, scratch };
            let adts = BodyBuildAdts::new(world, item, None, constants, bump);
            let built = build_builtin_clone(item, copy, &mut subst, &adts, scratch).ok()?;
            adts.finish(built)
        }
    };
    // The serial walk selects targets in reference order immediately after
    // lowering. Include those writes in the same delta, reusing track_caller.
    // Keys hash the type DAG, never overlay indices. Read the frozen cache
    // before hashing a miss. Publication waits for canonical argument lists.
    let mut keys = Buffer::with_capacity_in(body.built.refs.len(), slot.output);
    // Keep the first scratch chunk across all references and bodies on this lane.
    for callee in body.built.refs.iter_mut() {
        edge.reset();
        let target = body.callees.resolve(world, *callee, &mut ground, edge.alloc()).ok()?;
        *callee = target;
        let key = match input.known.get(&target) {
            Some(&key) => key,
            None => instance_key(item_symbol_id(target.item), target.args, ground.view(), edge.alloc()).ok()?,
        };
        keys.push(key);
    }
    let built = body.built;
    let delta = with alloc = slot.output { Delta::capture(before, &mut ground, &built.refs, &built.vtables) }?;
    Some(Outcome::Built(built.copy_in(slot.output), delta, keys))
}

pub(super) struct Batch<'a> {
    arenas: &'a [HeapArena],
    used: usize,
    revision: usize,
    slots: Buffer<'a, BodySlot<'a>>,
}

impl<'a> Batch<'a> {
    pub(super) fn new(heap: &'a Heap, arenas: &'a [HeapArena]) -> Self {
        Self { arenas, slots: Buffer::new_in(heap.alloc()), used: 0, revision: 0 }
    }

    pub(super) fn used(&self) -> usize { self.used }

    pub(super) fn invalidate(&mut self) { self.slots.clear(); }

    pub(super) fn is_empty(&self) -> bool { self.slots.is_empty() }

    pub(super) fn can_commit(&self, revision: usize) -> bool {
        !self.is_empty() && self.revision == revision
    }

    // Queue growth can relocate the slice. Its absolute row numbers are
    // stable, even if two entries happen to carry identical instances.
    fn pop_at(&mut self, cursor: usize) -> Option<BodySlot<'a>> {
        if self.slots.last()?.row != cursor { return None; }
        self.slots.pop()
    }

    pub(super) fn next<'n>(
        &mut self,
        runner: &impl BodyRunner,
        world: &mut BootstrapWorld<'_, 'n>,
        ground: &mut PortableTys<'n>,
        cursor: usize,
        skipped_until: &mut usize,
        ready: &[(InstanceKey, Instance)],
        known: &Map<Instance, InstanceKey, FixedState, Alloc<'_>>,
        drop_fn: Option<ItemKey>,
        clone_fn: Option<ItemKey>,
        candidates: &mut Map<ItemKey, Option<bool>, FixedState, Alloc<'_>>,
    ) -> Option<(Job, Built<Alloc<'a>>, Buffer<'a, InstanceKey>)> {
        if self.arenas.len() < 2 { return None; }
        if self.slots.is_empty() {
            if ready.len() < 2 { return None; }
            let arena = HeapArena::new();
            let mut constants = Buffer::new_in(arena.alloc());
            cursor.checked_add(ready.len())?;
            world.freeze_heads()?;
            for (offset, &(_, instance)) in ready.iter().take(self.arenas.len()).enumerate() {
                let Some(job) = Job::prepare(world, instance, ground.view(), drop_fn, clone_fn) else { break };
                if matches!(job, Job::Ordinary) && pointer_candidate(world, instance, candidates).is_some() {
                    break;
                }
                let owner = job.checked_owner(instance);
                if let Some(target) = owner {
                    if world.checked_bodies.get(&target.item).is_none() {
                        // Cross each unchecked row at most once. A cold or
                        // invalidated window must not be rescanned in full
                        // after every serial check.
                        if cursor + offset < *skipped_until { break; }
                        *skipped_until = cursor + offset + 1;
                        continue;
                    }
                }
                let map = match owner {
                    Some(target) if !matches!(job, Job::DropGlue) => {
                        let Some(map) = ready_constants(world, target, ground, arena.alloc()) else { break };
                        map
                    }
                    Some(_) | None => Map::new(MapOpts { hasher: FixedState, alloc: arena.alloc(), capacity: None }),
                };
                let index = self.slots.len();
                let Some(output_arena) = self.arenas.get(index) else { break };
                let output = output_arena.alloc();
                constants.push(map);
                self.slots.push(BodySlot { output, index, row: cursor + offset, job, instance, outcome: None });
            }
            if self.slots.len() < 2 {
                world.thaw_heads()?;
                self.invalidate();
                return None;
            }
            self.used = self.slots.len();
            self.revision = world.lowering_revision;
            let input = FrozenBodies { world, ground, constants: &constants, known };
            runner.run(&input, self.slots.as_mut_slice());
            world.thaw_heads()?;
            self.slots.reverse();
        }
        let slot = self.pop_at(cursor)?;
        if slot.instance != ready.first()?.1 {
            self.invalidate();
            return None;
        }
        match slot.outcome? {
            Outcome::Built(mut built, delta, keys) => {
                delta.commit(ground, &mut built.refs, &mut built.vtables)?;
                Some((slot.job, built, keys))
            }
            Outcome::NeedCoordinator => None,
        }
    }
}

/// Keep both columns in insertion order, even temporary rows not referenced by
/// Built. Diagnostics can print numeric PTys and List offsets. Calling copy_from
/// on just the escaping roots would lose rows, reorder lists and repeatedly
/// traverse deep frozen types. Instead copy the DAG once, children before parents.
struct Delta<'a> {
    base_nodes: usize,
    base_lists: usize,
    alloc: Alloc<'a>,
    nodes: Vec<(PNode, u64)>,
    entries: Vec<PTy>,
    lists: Vec<List>,
    schemas: Vec<(blaze_typeck::RecordSchema, usize)>,
    names: Vec<Name>,
}

impl Drop for Delta<'_> {
    fn drop(&mut self) {
        with alloc = self.alloc {
            self.nodes.clear_and_free();
            self.entries.clear_and_free();
            self.lists.clear_and_free();
            self.schemas.clear_and_free();
            self.names.clear_and_free();
        }
    }
}

fn node_list(node: &mut PNode) -> Option<&mut List> {
    match node {
        PNode::Tuple(l) | PNode::Record(_, l) | PNode::Union(l) | PNode::Adt(_, l)
        | PNode::FnDef(_, l) | PNode::FnPtr(l, _) | PNode::Pat(_, l) | PNode::Opaque(_, l)
        | PNode::Closure { args: l, .. } | PNode::Coroutine { args: l, .. }
        | PNode::Alias { args: l, .. } | PNode::ExProj { args: l, .. }
        | PNode::Dynamic(l) | PNode::ExTrait(_, l) => Some(l),
        PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_)
        | PNode::Str | PNode::Never | PNode::Param(_) | PNode::ConstParam(_) | PNode::Infer
        | PNode::Error | PNode::ExAuto(_) | PNode::Foreign(_) | PNode::ConstValue { .. }
        | PNode::Ref(..) | PNode::OutRef(_) | PNode::Ptr(..) | PNode::Slice(_)
        | PNode::Future(..) | PNode::Array(..) => None,
    }
}

impl<'a> Delta<'a> {
    fn note(&mut self, list: List) -> Option<()> {
        let start = crate::index(list.start);
        if list.len != 0 && start >= self.base_lists {
            let slot = self.lists.get_mut(start - self.base_lists)?;
            if slot.len != 0 && *slot != list { return None; }
            *slot = list;
        }
        Some(())
    }

    fn capture(
        before: PTys<'_>,
        ground: &mut PortableTys<'_>,
        refs: &[Instance],
        vtables: &[VtableRef],
    ) -> Option<Self> using alloc: Alloc<'a> {
        let after = ground.view();
        let base_nodes = before.len();
        let base_lists = before.lists_len();
        let count = after.lists_len().checked_sub(base_lists)?;
        let mut delta = Self {
            base_nodes, base_lists, alloc,
            nodes: Vec::new(),
            entries: Vec::new(),
            lists: Vec::new(),
            schemas: Vec::new(),
            names: Vec::new(),
        };
        delta.nodes.reserve_exact(after.len().checked_sub(base_nodes)?);
        delta.entries.reserve_exact(count);
        delta.lists.reserve_exact(count);
        if after.record_schemas_len() != before.record_schemas_len() {
            for (schema, names) in after.record_schemas().skip(before.record_schemas_len()) {
                delta.names.extend_from_slice(names);
                delta.schemas.push((schema, delta.names.len()));
            }
        }
        if count != 0 {
            delta.entries.extend_from_slice(after.list_at(base_lists..after.lists_len())?);
            delta.lists.resize(count, List::EMPTY);
            for callee in refs.iter() {
                delta.note(callee.args)?;
            }
            for table in vtables.iter() {
                delta.note(table.args)?;
            }
        }
        for i in base_nodes..after.len() {
            let ty = PTy(u32::try_from(i).ok()?);
            let mut node = after.node(ty).ok()?;
            if let Some(list) = node_list(&mut node) {
                delta.note(*list)?;
            }
            let tag = if matches!(node, PNode::Record(..)) { after.record_defaults_tag(ty) } else { 0 };
            delta.nodes.push((node, tag));
        }

        // PortableTys exposes the entries but keeps its list index private.
        // For an unreferenced row, only the exact key can return this start.
        // Probe the disposable overlay after snapshotting it. New probe rows
        // start beyond the snapshot and can never be mistaken for real rows.
        let mut i = 0;
        while i < count {
            let list = delta.lists.get_mut(i)?;
            if list.len == 0 {
                for len in 1..=(count - i).min(32) {
                    let row = ground.intern_list(delta.entries.get(i..i + len)?).ok()?;
                    if crate::index(row.start) == base_lists + i {
                        *list = row;
                        break;
                    }
                }
                if list.len == 0 { return None; }
            } else {
                // A subrange is not an interned key. Reject it even when its
                // offset happens to be the start of a longer row.
                let row = *list;
                let end = i.checked_add(crate::index(row.len))?;
                let entries = delta.entries.get(i..end)?;
                if ground.intern_list(entries).ok()? != row { return None; }
            }
            let end = i.checked_add(crate::index(list.len))?;
            if delta.lists.get(i + 1..end)?.iter().any(|row| row.len != 0) { return None; }
            i = end;
        }
        Some(delta)
    }

    fn list(&self, list: List) -> Option<List> {
        let start = crate::index(list.start);
        if list.len == 0 || start < self.base_lists { return Some(list); }
        let row = *self.lists.get(start - self.base_lists)?;
        if row.len != list.len { return None; }
        Some(row)
    }

    fn commit(
        mut self,
        ground: &mut PortableTys<'_>,
        refs: &mut [Instance],
        vtables: &mut [VtableRef],
    ) -> Option<()> {
        if self.nodes.is_empty() && self.entries.is_empty() && self.schemas.is_empty() {
            return Some(());
        }
        // Reserve the worst case (no duplicates) in each u32 address space
        // before publishing anything. Only the serial walk can diagnose
        // exhaustion at the exact operation that exceeds a table limit.
        let view = ground.view();
        let limit = crate::index(u32::MAX);
        if view.len().checked_add(self.nodes.len())? > limit
            || view.lists_len().checked_add(self.entries.len())? > limit
            || view.record_schemas_len().checked_add(self.schemas.len())? > limit
            || view.record_names_len().checked_add(self.names.len())? > limit
            || view.record_defaults_len().checked_add(self.nodes.len())? > limit
        {
            return None;
        }
        let mut start = 0;
        for &(schema, end) in self.schemas.iter() {
            ground.register_record_schema(schema, self.names.get(start..end)?).ok()?;
            start = end;
        }
        let mut mapped = Buffer::with_capacity_in(self.nodes.len(), self.alloc);
        let mut at = 0usize;
        let mut cursor = 0;
        // Lists and nodes have separate number spaces. Consume each list
        // as soon as its children are available, keeping both orders intact.
        loop {
            while at < self.entries.len() {
                let end = at.checked_add(crate::index(self.lists.get(at)?.len))?;
                if end <= at || end > self.entries.len() { return None; }
                while cursor < end {
                    let ty = self.entries.get_mut(cursor)?;
                    let Some(mapped_ty) = remap(*ty, self.base_nodes, &mapped) else { break };
                    *ty = mapped_ty;
                    cursor += 1;
                }
                if cursor < end { break; }
                *self.lists.get_mut(at)? = ground.intern_list(self.entries.get(at..end)?).ok()?;
                at = end;
            }
            if mapped.len() == self.nodes.len() { break; }
            let (mut node, tag) = *self.nodes.get(mapped.len())?;
            if let Some(list) = node_list(&mut node) {
                *list = self.list(*list)?;
            }
            match &mut node {
                PNode::Ref(_, t) | PNode::OutRef(t) | PNode::Ptr(_, t) | PNode::Slice(t)
                | PNode::ConstValue { ty: t, .. } | PNode::Pat(t, _) | PNode::ExProj { term: t, .. } => {
                    *t = remap(*t, self.base_nodes, &mapped)?;
                }
                PNode::Future(_, a, b) | PNode::Array(a, b) => {
                    *a = remap(*a, self.base_nodes, &mapped)?;
                    *b = remap(*b, self.base_nodes, &mapped)?;
                }
                PNode::Tuple(_) | PNode::Record(..) | PNode::Union(_) | PNode::Adt(..)
                | PNode::FnDef(..) | PNode::FnPtr(..) | PNode::Opaque(..)
                | PNode::Closure { .. } | PNode::Coroutine { .. } | PNode::Alias { .. }
                | PNode::Dynamic(_) | PNode::ExTrait(..) | PNode::Bool | PNode::Char
                | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_) | PNode::Str | PNode::Never
                | PNode::Param(_) | PNode::ConstParam(_) | PNode::Infer | PNode::Error
                | PNode::ExAuto(_) | PNode::Foreign(_) => {}
            }
            let canonical = if let PNode::Record(schema, list) = node {
                ground.intern_record_with_defaults(schema, list, tag).ok()?
            } else {
                ground.intern(node).ok()?
            };
            mapped.push(canonical);
        }
        if at != self.entries.len() { return None; }
        // Verified LIR uses reference places, scalar types and byte offsets.
        // Statics/TLS and traps carry item keys. Only these two directories
        // refer to the ground table. A pending coroutine never returns Built.
        for callee in refs.iter_mut() {
            callee.args = self.list(callee.args)?;
        }
        for table in vtables.iter_mut() {
            table.args = self.list(table.args)?;
            table.concrete = remap(table.concrete, self.base_nodes, &mapped)?;
        }
        Some(())
    }
}

fn remap(ty: PTy, base: usize, mapped: &[PTy]) -> Option<PTy> {
    let index = crate::index(ty.0);
    if index < base { Some(ty) } else { mapped.get(index - base).copied() }
}

#[cfg(test)]
mod tests {
    use super::{
        Batch, BodySlot, Buffer, Delta, HeapArena, Instance, ItemKey, Job, List, Name, Outcome,
        PNode, PortableTys, VtableRef, instance_key, item_symbol_id,
    };

    #[test]
    fn sparse_batch_keeps_later_aliases_at_their_fifo_rows() {
        let storage = HeapArena::new();
        let arenas = [HeapArena::new(), HeapArena::new()];
        let mut batch = Batch {
            arenas: &arenas, used: 2, revision: 7, slots: Buffer::new_in(storage.alloc()),
        };
        let instance = Instance { item: ItemKey(1), args: List::EMPTY };
        for index in 0..2 {
            batch.slots.push(BodySlot {
                output: arenas[index].alloc(), index, row: 10 + 2 * index,
                job: Job::Ordinary, instance, outcome: Some(Outcome::NeedCoordinator),
            });
        }
        batch.slots.reverse();
        assert_eq!(crate::must_some(batch.pop_at(10), "first FIFO row").index, 0);
        assert!(batch.pop_at(11).is_none());
        assert!(!batch.can_commit(8));
        assert!(batch.can_commit(7));
        assert_eq!(crate::must_some(batch.pop_at(12), "FIFO row after the gap").index, 1);
        assert!(!batch.can_commit(7));
    }

    fn insert_rows(ground: &mut PortableTys<'_>) -> (Instance, VtableRef) {
        let flag = crate::must_ok(ground.intern(PNode::Bool), "intern bool");
        let ch = crate::must_ok(ground.intern(PNode::Char), "intern char");
        // An unreferenced list shares a prefix with the function's arguments.
        crate::must_ok(ground.intern_list(&[ch, flag, flag]), "intern unreferenced list");
        let args = crate::must_ok(ground.intern_list(&[ch, flag]), "intern callee arguments");
        let schema = blaze_typeck::RecordSchema(42);
        crate::must_ok(
            ground.register_record_schema(schema, &[Name(10), Name(20)]),
            "register record schema",
        );
        let record = crate::must_ok(
            ground.intern_record_with_defaults(schema, args, 99),
            "intern record with defaults",
        );
        let concrete = crate::must_ok(ground.intern(PNode::Slice(record)), "intern record slice");
        let table = VtableRef {
            principal: ItemKey(2), concrete,
            args: crate::must_ok(ground.intern_list(&[record]), "intern vtable arguments"),
            slot_mask: Some(3),
        };
        (Instance { item: ItemKey(1), args }, table)
    }

    #[test]
    fn commit_after_an_earlier_slot_interned_overlapping_types_and_lists() {
        let arena = HeapArena::new();
        let alloc = arena.alloc();
        let mut ground = PortableTys::new_in(alloc);
        crate::must_ok(ground.intern(PNode::Bool), "seed base table with bool");
        let (delta, mut callee, mut table, key) = {
            let mut worker = crate::must_ok(PortableTys::over(&ground, alloc), "create worker overlay");
            let (callee, table) = insert_rows(&mut worker);
            let key = crate::must_ok(
                instance_key(item_symbol_id(callee.item), callee.args, worker.view(), alloc),
                "compute worker instance key",
            );
            let delta = with alloc = alloc {
                crate::must_some(
                    Delta::capture(ground.view(), &mut worker, &[callee], &[table]),
                    "capture worker delta",
                )
            };
            (delta, [callee], [table], key)
        };
        let noise = crate::must_ok(ground.intern(PNode::Str), "intern unrelated str");
        crate::must_ok(ground.intern_list(&[noise]), "intern unrelated list");
        let ch = crate::must_ok(ground.intern(PNode::Char), "intern overlapping char");
        crate::must_ok(ground.intern_list(&[ch]), "intern overlapping list");
        let mut serial = crate::must_ok(ground.fork_in(alloc), "fork serial reference table");
        let expected = insert_rows(&mut serial);
        crate::must_some(delta.commit(&mut ground, &mut callee, &mut table), "commit worker delta");
        assert_eq!(ground, serial);
        assert_eq!((callee[0], table[0]), expected);
        assert_eq!(key, crate::must_ok(
            instance_key(item_symbol_id(expected.0.item), expected.0.args, serial.view(), alloc),
            "compute serial instance key",
        ));
    }
}
