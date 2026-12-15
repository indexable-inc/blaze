//! Speculate only across a prefix whose preparation cannot change the world.
//! In particular a first body check can run CTFE, allocate ground IDs or fail.
//! Doing that ahead of even one uncommitted body changes serial semantics.

use super::*;
use blaze_own::{Heap, HeapArena, Vec};

pub trait BodyRunner {
    fn jobs(&self) -> usize;
    fn run<'a, 'b>(&self, input: &FrozenBodies<'_, 'a>, slots: &mut [BodySlot<'b>]);
}

pub struct SerialRunner;

impl BodyRunner for SerialRunner {
    fn jobs(&self) -> usize { 1 }

    fn run<'a, 'b>(&self, input: &FrozenBodies<'_, 'a>, slots: &mut [BodySlot<'b>]) {
        input.lower_chunk(slots);
    }
}

enum Outcome<'a> {
    NeedCoordinator,
    Built(Built<Alloc<'a>>, Delta<'a>),
}

pub struct BodySlot<'a> {
    output: Alloc<'a>,
    row: usize,
    instance: Instance,
    outcome: Option<Outcome<'a>>,
}

/// Closed operation for the binary's scoped dispatcher. The only shared
/// tables are owned (never Stable) portable types and frozen declarations.
/// No access to Layouts, Codes, reachability, or the source provider is needed.
pub struct FrozenBodies<'w, 'a> {
    world: &'w BootstrapWorld<'w, 'a>,
    ground: &'w PortableTys<'a>,
    head: &'w BodyConsts<'w>,
    rest: &'w [BodyConsts<'w>],
}

impl<'a> FrozenBodies<'_, 'a> {
    pub fn lower_chunk(&self, slots: &mut [BodySlot<'_>]) {
        let mut arena = HeapArena::new();
        for slot in slots.iter_mut() {
            arena.reset();
            let constants = if slot.row == 0 { self.head } else { &self.rest[slot.row - 1] };
            slot.outcome = Some(match lower(self.world, self.ground, slot.instance, constants, arena.bump(), slot.output) {
                Some(outcome) => outcome,
                None => Outcome::NeedCoordinator,
            });
        }
    }
}

fn lower<'s, 'a>(
    world: &BootstrapWorld<'_, '_>,
    base: &PortableTys<'_>,
    instance: Instance,
    constants: &BodyConsts<'s>,
    bump: Bump<'s>,
    alloc: Alloc<'a>,
) -> Option<Outcome<'a>> {
    let scratch = bump.alloc();
    let mut ground = PortableTys::over(base, scratch).ok()?;
    let before = base.view();
    let args = before.list(instance.args).ok()?;
    let entry = world.checked_bodies.get(&instance.item)?;
    let sig = world.fn_sig_view(instance.item)?;
    let zir = entry.zir.view();
    let adts = BodyBuildAdts::new(world, instance.item, Some(&zir), constants, bump);
    let mut subst = Subst { args, ground: &mut ground, scratch };
    // Even a malformed-table error may only mean that an AIR query needed
    // a nested overlay. Only the serial path can issue a diagnostic.
    let built = build(&entry.body_view(), &entry.checked, &sig, &mut subst, &adts, scratch).ok()?;
    let delta = Delta::capture(before, &mut ground, &built.refs, &built.vtables, alloc)?;
    Some(Outcome::Built(built.copy_in(alloc), delta))
}

pub(super) struct Batch<'a> {
    arenas: &'a [HeapArena],
    used: usize,
    slots: AVec<'a, BodySlot<'a>>,
}

impl<'a> Batch<'a> {
    pub(super) fn new(heap: &'a Heap, arenas: &'a [HeapArena]) -> Self {
        Self { arenas, slots: AVec::new_in(heap.alloc()), used: 0 }
    }

    pub(super) fn used(&self) -> usize {
        self.used
    }

    pub(super) fn invalidate(&mut self) {
        self.slots.clear();
    }

    pub(super) fn is_empty(&self) -> bool {
        self.slots.is_empty()
    }

    pub(super) fn prepared(&self, instance: Instance) -> bool {
        self.slots.last().is_some_and(|slot| {
            slot.instance == instance && matches!(&slot.outcome, Some(Outcome::Built(..)))
        })
    }

    pub(super) fn next(
        &mut self,
        runner: &impl BodyRunner,
        world: &mut BootstrapWorld<'_, '_>,
        ground: &mut PortableTys<'_>,
        constants: &BodyConsts<'_>,
        ready: &[(InstanceKey, Instance)],
        drop_fn: Option<ItemKey>,
        clone_fn: Option<ItemKey>,
    ) -> Option<Built<Alloc<'a>>> {
        if self.arenas.len() < 2 { return None; }
        if self.slots.is_empty() {
            let arena = HeapArena::new();
            let mut rest = AVec::new_in(arena.alloc());
            world.freeze_heads();
            let view = ground.view();
            for &(_, instance) in ready.iter().take(self.arenas.len()) {
                let item = instance.item;
                if Some(item) == drop_fn || Some(item) == clone_fn
                    || item == blaze_build::MONO_OUTLINE_ITEM
                    || world.ctor_fns.get(&item).is_some()
                    || fn_trait_of_item(world, item).is_some()
                    || coroutines::part(world, instance, view).is_some()
                    || blaze_build::vtable_shim_of(instance, view).is_some()
                    || blaze_build::vtable::VwtEnumTag::of(instance, view).is_some()
                    || !world.fn_sigs.get(&item).is_some_and(|sig| sig.has_body)
                {
                    break;
                }
                let row = self.slots.len();
                if row != 0 {
                    let Some(map) = ready_constants(world, instance, ground, arena.alloc()) else { break };
                    rest.push(map);
                }
                // Each output arena belongs to a single slot until the batch
                // and all results have been dropped after the join.
                let output = self.arenas[row].alloc();
                self.slots.push(BodySlot { output, row, instance, outcome: None });
            }
            if self.slots.len() < 2 {
                world.thaw_heads();
                self.invalidate();
                return None;
            }
            self.used = self.slots.len();
            let input = FrozenBodies { world, ground, head: constants, rest: &rest };
            runner.run(&input, self.slots.as_mut_slice());
            world.thaw_heads();
            self.slots.reverse();
        }
        let slot = self.slots.pop().expect("nonempty ordinary batch");
        assert!(slot.instance == ready[0].1);
        match slot.outcome.expect("bootstrap worker skipped an ordinary body") {
            Outcome::Built(mut built, delta) => {
                delta.commit(ground, &mut built.refs, &mut built.vtables)?;
                Some(built)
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
    nodes: Vec<(PNode, u64), Alloc<'a>>,
    entries: Vec<PTy, Alloc<'a>>,
    lists: Vec<List, Alloc<'a>>,
    schemas: Vec<(blaze_typeck::RecordSchema, usize), Alloc<'a>>,
    names: Vec<Name, Alloc<'a>>,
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
        if list.len != 0 && list.start as usize >= self.base_lists {
            let slot = self.lists.get_mut(list.start as usize - self.base_lists)?;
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
        alloc: Alloc<'a>,
    ) -> Option<Self> {
        let after = ground.view();
        let base_nodes = before.len();
        let base_lists = before.lists_len();
        let count = after.lists_len() - base_lists;
        let mut delta = Self {
            base_nodes, base_lists,
            nodes: Vec::with_capacity_in(after.len() - base_nodes, alloc),
            entries: Vec::with_capacity_in(count, alloc),
            lists: Vec::with_capacity_in(count, alloc),
            schemas: Vec::new_in(alloc),
            names: Vec::new_in(alloc),
        };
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
            let ty = PTy(i as u32);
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
            if delta.lists[i].len == 0 {
                for len in 1..=(count - i).min(32) {
                    let row = ground.intern_list(&delta.entries[i..i + len]).ok()?;
                    if row.start as usize == base_lists + i {
                        delta.lists[i] = row;
                        break;
                    }
                }
                if delta.lists[i].len == 0 { return None; }
            } else {
                // A subrange is not an interned key. Reject it even when its
                // offset happens to be the start of a longer row.
                let row = delta.lists[i];
                let entries = delta.entries.get(i..i + row.len as usize)?;
                if ground.intern_list(entries).ok()? != row { return None; }
            }
            let end = i + delta.lists[i].len as usize;
            if delta.lists[i + 1..end].iter().any(|row| row.len != 0) { return None; }
            i = end;
        }
        Some(delta)
    }

    fn list(&self, list: List) -> List {
        if list.len == 0 || (list.start as usize) < self.base_lists { return list; }
        self.lists[list.start as usize - self.base_lists]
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
        let limit = u32::MAX as usize;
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
            ground.register_record_schema(schema, &self.names[start..end]).ok()?;
            start = end;
        }
        let mut mapped = Vec::with_capacity_in(self.nodes.len(), *self.nodes.allocator());
        let mut at = 0;
        let mut cursor = 0;
        // Lists and nodes have separate number spaces. Consume each list
        // as soon as its children are available, keeping both orders intact.
        loop {
            while at < self.entries.len() {
                let end = at + self.lists[at].len as usize;
                while cursor < end {
                    let ty = self.entries[cursor];
                    if ty.0 as usize >= self.base_nodes + mapped.len() { break; }
                    self.entries[cursor] = remap(ty, self.base_nodes, &mapped);
                    cursor += 1;
                }
                if cursor < end { break; }
                self.lists[at] = ground.intern_list(&self.entries[at..end]).ok()?;
                at = end;
            }
            if mapped.len() == self.nodes.len() { break; }
            let (mut node, tag) = self.nodes[mapped.len()];
            if let Some(list) = node_list(&mut node) {
                *list = self.list(*list);
            }
            match &mut node {
                PNode::Ref(_, t) | PNode::OutRef(t) | PNode::Ptr(_, t) | PNode::Slice(t)
                | PNode::ConstValue { ty: t, .. } | PNode::Pat(t, _) | PNode::ExProj { term: t, .. } => {
                    *t = remap(*t, self.base_nodes, &mapped);
                }
                PNode::Future(_, a, b) | PNode::Array(a, b) => {
                    *a = remap(*a, self.base_nodes, &mapped);
                    *b = remap(*b, self.base_nodes, &mapped);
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
        assert!(at == self.entries.len());
        // Verified LIR uses reference places, scalar types and byte offsets.
        // Statics/TLS and traps carry item keys. Only these two directories
        // refer to the ground table. A pending coroutine never returns Built.
        for callee in refs.iter_mut() {
            callee.args = self.list(callee.args);
        }
        for table in vtables.iter_mut() {
            table.args = self.list(table.args);
            table.concrete = remap(table.concrete, self.base_nodes, &mapped);
        }
        Some(())
    }
}

fn remap(ty: PTy, base: usize, mapped: &[PTy]) -> PTy {
    if (ty.0 as usize) < base { ty } else { mapped[ty.0 as usize - base] }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn insert_rows(ground: &mut PortableTys<'_>) -> (Instance, VtableRef) {
        let flag = ground.intern(PNode::Bool).unwrap();
        let ch = ground.intern(PNode::Char).unwrap();
        // An unreferenced list shares a prefix with the function's arguments.
        ground.intern_list(&[ch, flag, flag]).unwrap();
        let args = ground.intern_list(&[ch, flag]).unwrap();
        let schema = blaze_typeck::RecordSchema(42);
        ground.register_record_schema(schema, &[Name(10), Name(20)]).unwrap();
        let record = ground.intern_record_with_defaults(schema, args, 99).unwrap();
        let concrete = ground.intern(PNode::Slice(record)).unwrap();
        let table = VtableRef {
            principal: ItemKey(2), concrete, args: ground.intern_list(&[record]).unwrap(),
            slot_mask: Some(3),
        };
        (Instance { item: ItemKey(1), args }, table)
    }

    #[test]
    fn commit_after_an_earlier_slot_interned_overlapping_types_and_lists() {
        let arena = HeapArena::new();
        let alloc = arena.alloc();
        let mut ground = PortableTys::new_in(alloc);
        ground.intern(PNode::Bool).unwrap();
        let (delta, mut callee, mut table) = {
            let mut worker = PortableTys::over(&ground, alloc).unwrap();
            let (callee, table) = insert_rows(&mut worker);
            let delta = Delta::capture(ground.view(), &mut worker, &[callee], &[table], alloc).unwrap();
            (delta, [callee], [table])
        };
        let noise = ground.intern(PNode::Str).unwrap();
        ground.intern_list(&[noise]).unwrap();
        let ch = ground.intern(PNode::Char).unwrap();
        ground.intern_list(&[ch]).unwrap();
        let mut serial = ground.fork_in(alloc).unwrap();
        let expected = insert_rows(&mut serial);
        delta.commit(&mut ground, &mut callee, &mut table).unwrap();
        assert_eq!(ground, serial);
        assert_eq!((callee[0], table[0]), expected);
    }
}
