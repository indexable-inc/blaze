//! The coordinator appends columns between waves. Workers borrow an immutable view
//! until the join. No frame packing, store lookup or drive-record decoding on this path.

use bstd::int::idx;
use blaze_build::compiled_world::{
    CompiledWorldBuf, CompiledWorldBuilder, CompiledWorldView, HeadRow, NameRow, OutlineRow,
    item_key_from_content_id,
};
use blaze_drive::{Key, Kind, Name, Part};
use blaze_engine::{SMap, SVec, Stage, Task};
use blaze_own::{Heap, SharedAlloc, Vec};
use bstd::{Cx, mem::Frame};

use super::{EngineCheckError, RecordKeys};
use crate::{CliError, engine_heads::HeadsStage, engine_store::Ledger, store::CommandStore};

type Shared = SharedAlloc<'static>;
type Store<'m, 'r> = CommandStore<'m, 'r, bstd::io::LentDriver>;

pub(super) struct Builder<'f> {
    columns: CompiledWorldBuilder<Shared>,
    rows: SVec<'static, (Key, Option<Part>)>,
    seen: SMap<'static, Key, Name>,
    buckets: SMap<'static, Key, &'f [u8]>,
    children: SMap<'static, Key, std::vec::Vec<Key, Shared>>,
    heap: &'static Heap,
}

#[derive(Clone, Copy)]
pub(crate) struct World<'a, Image = ()> {
    view: CompiledWorldView<'a, Image>,
    rows: &'a [(Key, Option<Part>)],
}

impl<'f> Builder<'f> {
    pub(super) fn new(heap: &'static Heap) -> Self {
        let alloc = heap.shared();
        Self {
            columns: CompiledWorldBuilder::new_in(alloc),
            rows: SVec::new_in(alloc),
            seen: SMap::new_in(alloc),
            buckets: SMap::new_in(alloc),
            children: SMap::new_in(alloc),
            heap,
        }
    }

    pub(super) fn view(&mut self) -> Result<World<'_>, CliError> {
        Ok(World { view: self.columns.view().map_err(EngineCheckError::World)?, rows: &self.rows })
    }

    // The record identity includes the task key, observations and output. A re-entered
    // task may legitimately produce a new version while an old version is still indexed.
    fn append(&mut self, task: &Task, key: Key, payload: &[u8], part: Option<Part>) -> Result<(), CliError> {
        let name = task.planned.name;
        if let Some(previous) = self.seen.insert(key, name) {
            if previous != name {
                return Err(EngineCheckError::Twice { task: name }.into());
            }
            return Ok(());
        }
        let kind = u16::from(name.kind.wire_byte());
        let id = self.columns.push_outline(OutlineRow {
            item_key: item_key_from_content_id(key.0).0,
            content_hash: task.planned.source.fingerprint().0,
            parent_item: u32::MAX,
            kind,
            ..OutlineRow::default()
        }).map_err(EngineCheckError::World)?;
        self.columns.push_name(NameRow {
            item_id: id.0, path_hash: name.subject.fingerprint().0, dense_target: id.0,
            def_kind: kind, ..NameRow::default()
        }).map_err(EngineCheckError::World)?;
        self.columns.push_head(HeadRow {
            item_id: id.0, sig_hash: key.0.fingerprint().0, head_kind: kind,
            ..HeadRow::default()
        }, payload).map_err(EngineCheckError::World)?;
        self.rows.push((key, part));
        Ok(())
    }

    pub(super) fn scope(&mut self, task: &Task, key: Key, children: std::vec::Vec<Key, Shared>) -> Result<(), CliError> {
        self.children.insert(key, children);
        // Exports already occupy aligned request storage in NamesStage. Reference
        // that record by its full digest rather than duplicating the export tables.
        self.append(task, key, &key.0.0, None)
    }

    pub(super) fn heads<'m>(
        &mut self, tasks: &[Task], heads: &HeadsStage, records: &mut RecordKeys<'_>,
        store: &mut Store<'m, '_>, frame: &'f Frame,
    ) -> Result<(), CliError> where 'f: 'm {
        for task in tasks {
            let name = task.planned.name;
            let Some(one) = heads.result(name) else {
                records.changes.insert(name, None);
                continue;
            };
            let key = match one.semantic_deps_part.as_ref() {
                Some(part) => crate::engine_store::listed_record_key(task.key, one.out, &one.reads, core::slice::from_ref(part), &one.payload),
                None => crate::engine_store::record_key(task.key, one.out, &one.reads, &one.payload),
            };
            if name.kind == Kind::ImplBucket {
                // The shelf lends a whole, aligned drive record even during construction.
                let encoded = blaze_drive::record::write_plain(name, task.planned.source, one.out, &one.reads, &one.payload, self.heap.alloc());
                let bytes = encoded.try_as_slice().map_err(CliError::RecordEncode)?;
                let capacity = bytes.len().checked_add(15).filter(|&n| isize::try_from(n).is_ok())
                    .ok_or_else(|| CliError::Text { what: "aligned implementation bucket exceeds the address space" })?;
                let mut buffer = Vec::<u8, _>::with_capacity_in(capacity, frame);
                let pad = buffer.as_ptr().align_offset(16);
                if pad > 15 {
                    return Err(CliError::Text { what: "cannot align implementation bucket" });
                }
                buffer.resize(pad, 0u8);
                buffer.extend_from_slice(bytes);
                let live: &'f [u8] = &buffer.into_bump_slice()[pad..];
                store.live_record(key, live)?;
                self.buckets.insert(key, live);
                self.append(task, key, &key.0.0, None)?;
            } else {
                self.append(task, key, &one.payload, one.semantic_deps_part)?;
            }
            records.changes.insert(name, Some(key));
        }
        Ok(())
    }

    // Release the transient indexes and child lists before building the partition.
    pub(super) fn finish(&mut self) -> Result<Final, CliError> {
        let alloc = self.heap.shared();
        let empty = Self::new(self.heap);
        let Self { columns, rows, .. } = core::mem::replace(self, empty);
        Ok(Final { columns: columns.finish_in(alloc).map_err(EngineCheckError::World)?, rows })
    }

    pub(super) fn commit(
        &self, cx: &Cx, store: &mut Store<'_, '_>, names: Option<&crate::engine_names::NamesStage<'_>>,
        ledger: &mut Ledger,
    ) -> Result<u32, CliError> {
        use crate::store::Store as _;
        let mut count = 0u32;
        store.clear_live_records();
        // Phase merges have already sampled the store. Measure each deferred
        // batch separately so sidecars and global shards stay out of these totals.
        let copies = |stage: Stage, before: crate::store::StoreKept, after: crate::store::StoreKept, ledger: &mut Ledger| {
            let line = ledger.lines.get_mut(stage.index()).ok_or_else(|| CliError::Text { what: "invalid ledger stage" })?;
            line.copies = line.copies.saturating_add(after.copies.saturating_sub(before.copies));
            line.copy_bytes = line.copy_bytes.saturating_add(after.copy_bytes.saturating_sub(before.copy_bytes));
            Ok::<(), CliError>(())
        };
        // Both stages released their result buffers at the wave boundary.
        // These bytes belong to the request, so only count the store write.
        if let Some(names) = names {
            let before = store.kept();
            for (_, key, bytes) in names.live_records() {
                store.put_head_parts(cx, key, &[bytes])?;
                if let Some(children) = self.children.get(&key).filter(|children| !children.is_empty()) {
                    store.index_beside(cx, key, children)?;
                }
                ledger.put(Stage::Names, key, &[bytes], 0);
                count = count.saturating_add(1);
            }
            copies(Stage::Names, before, store.kept(), ledger)?;
        }
        let before = store.kept();
        for (&key, &bytes) in self.buckets.iter() {
            store.put_head_parts(cx, key, &[bytes])?;
            ledger.put(Stage::Heads, key, &[bytes], 0);
            count = count.saturating_add(1);
        }
        copies(Stage::Heads, before, store.kept(), ledger)?;
        Ok(count)
    }
}

pub(super) struct Final {
    columns: CompiledWorldBuf<Shared>,
    rows: SVec<'static, (Key, Option<Part>)>,
}

impl Final {
    pub(super) fn view(&self) -> World<'_, &[u8]> {
        World { view: self.columns.view(), rows: &self.rows }
    }
}

impl<'a, Image> World<'a, Image> {
    pub(crate) fn head(&self, key: Key) -> Option<&'a [u8]> {
        let id = self.view.lookup_item(item_key_from_content_id(key.0))?;
        (self.rows.get(idx(id.0))?.0 == key).then(|| self.view.head_bytes(id))?
    }

    pub(super) fn part(&self, key: Key) -> Option<Part> {
        let id = self.view.lookup_item(item_key_from_content_id(key.0))?;
        let &(full, part) = self.rows.get(idx(id.0))?;
        (full == key).then_some(part)?
    }
}

#[cfg(test)]
mod tests {
    use super::{Builder, Key, Kind, Name, Stage, Task, World, item_key_from_content_id};
    use blaze_engine::{Phase, Planned};
    use blaze_ids::ContentId;

    fn check_heads<Image>(world: World<'_, Image>) {
        assert_eq!(world.rows.len(), 3);
        for (ordinal, byte) in [9, 2, 7].into_iter().enumerate() {
            let key = Key(ContentId([byte; 32]));
            let item = item_key_from_content_id(key.0);
            assert_eq!(world.rows[ordinal].0, key);
            assert_eq!(world.view.lookup_item(item).map(|id| usize::try_from(id.0)), Some(Ok(ordinal)));
            assert_eq!(world.head(key), Some([byte].as_slice()));

            let mut collision = key;
            collision.0.0[31] ^= 1;
            assert_eq!(item_key_from_content_id(collision.0), item);
            assert_eq!(world.head(collision), None);
        }
    }

    #[test]
    fn heads_keep_append_order_and_require_the_full_key_before_and_after_finish() -> Result<(), crate::CliError> {
        let mut builder = Builder::new(blaze_own::testing::heap());
        let file = Name::new(Kind::FileItems, ContentId([0; 32]));
        // The canonical signature order deliberately differs from record-key order.
        for (signature, byte) in [(1, 9), (2, 2), (3, 7), (1, 9)] {
            let source = ContentId([signature; 32]);
            let task = Task {
                planned: Planned {
                    name: Name::new(Kind::Signature, source),
                    phase: Phase::new(Stage::Heads, 0),
                    file,
                    source,
                },
                key: Key(source),
            };
            builder.append(&task, Key(ContentId([byte; 32])), &[byte], None)?;
        }
        check_heads(builder.view()?);
        check_heads(builder.finish()?.view());
        Ok(())
    }
}
