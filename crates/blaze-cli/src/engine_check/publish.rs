//! Publish the current answer's complete Names/Heads partition. Answer pages keep
//! individual CrateScope and ImplBucket keys for their existing record readers.
//! Signatures share a constructor/semantic-dependency record within each shard.

use blaze_build::compiled_world::{ItemShardView, ShardId, item_key_from_content_id, shard_count_for_items, shard_index_for_key};
use blaze_drive::record::{Stored, WholeView};
use blaze_drive::{Key, Kind, Locate, Name, Part};
use blaze_engine::{Answer, EngineError, SMap, SVec};
use blaze_ids::ContentId;
use blaze_own::{Alloc, SharedAlloc};
use blaze_typeck::ItemKey;
use bstd::cx::Cx;

use super::{RecordKeys, groups, shard_delta, world::World};
use crate::CliError;
use crate::store::{CommandStore, Store};

pub(crate) fn frame_key(bytes: &[u8]) -> Key {
    Key(ContentId::of("blaze-cli Names/Heads shard", bytes))
}

fn item_key(name: Name) -> ItemKey {
    let id = match name.kind {
        Kind::CrateScope => ContentId::of("blaze-cli shard scope", &name.subject.0),
        Kind::ImplBucket => ContentId::of("blaze-cli shard impl tables", &name.subject.0),
        _ => name.subject,
    };
    item_key_from_content_id(id)
}

struct Head<'m> {
    payload: &'m [u8],
    part: Option<Part>,
    hash: u128,
    previous: Option<Key>,
}

impl<'m> Head<'m> {
    fn new(name: Name, payload: &'m [u8], part: Option<Part>) -> Self {
        // A different semantic sidecar invalidates the group even if its runs are unchanged.
        let key = crate::engine_store::listed_record_key(Key(name.subject), name.subject, &[], part.as_slice(), payload);
        Self { payload, part, hash: key.0.fingerprint().0, previous: None }
    }
}

/// A standing group can supply hundreds of signatures. Validate each backing
/// frame and parse each group's listed parts once, even when rows are interleaved.
struct Standing<'a, 'm> {
    groups: SMap<'a, Key, WholeView<'m>>,
    parts: SMap<'a, (Key, Name), Part>,
    frames: SMap<'a, Key, ItemShardView<'m>>,
}

impl<'m> Standing<'_, 'm> {
    fn head(
        &mut self,
        cx: &Cx,
        store: &mut dyn Store<'m>,
        name: Name,
        key: Key,
    ) -> Result<Head<'m>, CliError> {
        let record = match self.groups.get(&key) {
            Some(record) => *record,
            None => {
                let held = store.get(cx, key)?.ok_or(super::EngineCheckError::MissingRecord { name })?;
                let Ok(Stored::Whole(record)) = blaze_drive::record::open(held.bytes) else {
                    return Err(CliError::Text { what: "invalid standing Signature record at shard commit" });
                };
                if record.name != name && groups::record_key(held.bytes) != key {
                    return Err(CliError::Text { what: "standing Signature group has the wrong digest" });
                }
                for part in record.parts() {
                    if self.parts.insert((key, part.name), part).is_some() {
                        return Err(CliError::Text { what: "duplicate semantic dependency in standing Signature group" });
                    }
                }
                self.groups.insert(key, record);
                record
            }
        };
        let part = self.parts.get(&(key, crate::unused_deps::semantic_deps_part_name(name))).copied();
        if record.name == name {
            return Ok(Head::new(name, record.payload, part));
        }
        if record.name != Name::new(Kind::Signature, record.source) {
            return Err(CliError::Text { what: "standing Signature record belongs to another task" });
        }
        let shard = Key(record.source);
        let frame = match self.frames.get(&shard) {
            Some(frame) => *frame,
            None => {
                let held = store.get(cx, shard)?.ok_or(super::EngineCheckError::MissingRecord { name })?;
                let frame = ItemShardView::from_bytes(held.bytes)
                    .map_err(|_| CliError::Text { what: "invalid standing Signature shard" })?;
                if frame_key(held.bytes) != shard {
                    return Err(CliError::Text { what: "standing Signature group names a different shard" });
                }
                self.frames.insert(shard, frame);
                frame
            }
        };
        let item = frame.lookup_item(item_key(name)).ok_or(super::EngineCheckError::MissingRecord { name })?;
        // Different groups in a shard share its key. Check that this row's
        // trailer and semantic dependency really belong to the selected group.
        let head = Head::new(name, item.payload, part);
        let (runs, _) = crate::engine_seeds::runs_from(item.payload).map_err(|what| CliError::Text { what })?;
        if head.hash != item.content_hash || &item.payload[runs.len()..] != record.payload {
            return Err(CliError::Text { what: "standing Signature group disagrees with its shard item" });
        }
        Ok(Head { previous: Some(shard), ..head })
    }
}

/// Ready saves carry the preceding beside indexes. If the overlay did not
/// touch this partition (including removals), retain it without reading any
/// task pages, reconstructing the manifest or copying shard payloads.
pub(super) fn unchanged<'a>(
    answer: &Answer<'_>, records: &RecordKeys<'_>, old: &[&[u8]], alloc: SharedAlloc<'a>,
) -> Result<bool, CliError> {
    let Some(work) = answer.work() else { return Ok(false) };
    if old.is_empty() || work.rows.keys().chain(records.changes.keys()).any(|name| {
        matches!(name.kind, Kind::Signature | Kind::CrateScope | Kind::ImplBucket)
    }) {
        return Ok(false);
    }
    let mut slots = SVec::with_capacity_in(old.len(), alloc);
    slots.resize(old.len(), false);
    for &bytes in old {
        let header = ItemShardView::from_bytes(bytes)
            .map_err(|_| CliError::Text { what: "invalid retained Names/Heads shard" })?.header();
        let slot = header.shard_index as usize;
        if header.shard_count as usize != old.len() || slot >= slots.len() || slots[slot] {
            return Err(CliError::Text { what: "inconsistent retained Names/Heads partition" });
        }
        slots[slot] = true;
    }
    Ok(true)
}

pub(super) fn publish<'a>(
    cx: &Cx,
    store: &mut CommandStore<'_, '_, bstd::io::LentDriver>,
    records: &mut RecordKeys<'a>,
    answer: &Answer<'_>,
    world: &World<'_, &[u8]>,
    old: &[&[u8]],
    alloc: SharedAlloc<'a>,
) -> Result<(SVec<'a, Key>, SVec<'a, Key>, SVec<'a, Name>, u32), CliError> {
    // visit_rows applies tombstones before visiting the old pages. A removed
    // row is absent from the updated manifest even when no replacement ran.
    let mut names = SVec::new_in(alloc);
    answer.visit_rows(|name| {
        if matches!(name.kind, Kind::Signature | Kind::CrateScope | Kind::ImplBucket) {
            names.push(name);
        }
        Ok(())
    }).map_err(EngineError::from)?;
    let mut rows = SVec::with_capacity_in(names.len(), alloc);
    for name in names {
        if let Some(key) = records.get(name)? {
            rows.push((name, key));
        } else if answer.row_facts(name).map_err(EngineError::from)?.is_some_and(|row| {
            !(row.failed || (name.kind == Kind::Signature && row.out == crate::engine_heads::no_units_out(name)))
        }) {
            return Err(super::EngineCheckError::MissingRecord { name }.into());
        }
    }
    let mut standing = Standing {
        groups: SMap::new_in(alloc),
        parts: SMap::new_in(alloc),
        frames: SMap::new_in(alloc),
    };
    let mut updated = SVec::with_capacity_in(rows.len(), alloc);
    let count = if old.is_empty() {
        shard_count_for_items(rows.len())
    } else {
        u32::try_from(old.len()).ok().filter(|count| count.is_power_of_two())
            .ok_or_else(|| CliError::Text { what: "invalid standing Names/Heads shard count" })?
    };
    let mut partitions = SVec::with_capacity_in(count as usize, alloc);
    partitions.resize_with(count as usize, || SVec::new_in(alloc));
    let mut extra = SVec::new_in(alloc);
    for (name, key) in &rows {
        let item = item_key(*name);
        if name.kind != Kind::Signature {
            // Scope reach already covers expansions and D189. BSD1 is a
            // separate listed part and must survive a phases save as well.
            if name.kind == Kind::CrateScope && !records.changes.contains_key(name) {
                let held = store.get(cx, *key)?.ok_or(super::EngineCheckError::MissingRecord { name: *name })?;
                let Ok(Stored::Whole(record)) = blaze_drive::record::open(held.bytes) else {
                    return Err(CliError::Text { what: "invalid standing CrateScope record at shard commit" });
                };
                if record.name != *name {
                    return Err(CliError::Text { what: "standing CrateScope record belongs to another task" });
                }
                if let Some(key) = crate::unused_deps::semantic_deps_key_from_parts(*name, &record) {
                    extra.push(key);
                }
            }
            updated.push((item, key.0.fingerprint().0, &key.0.0[..]));
            continue;
        }
        let Head { payload, part, hash, previous } = match world.head(*key) {
            Some(bytes) => Head::new(*name, bytes, world.part(*key)),
            None => standing.head(cx, store, *name, *key)?,
        };
        if let Some(part) = part {
            let Locate::Source(id) = part.locate else {
                return Err(CliError::Text { what: "Signature semantic dependency is not a content key" });
            };
            extra.push(Key(id));
        }
        updated.push((item, hash, payload));
        let id = shard_index_for_key(item, count);
        partitions[id.0 as usize].push((*name, payload, part, previous));
    }
    let local = Alloc::from(alloc);
    let mut dirty = SMap::new_in(alloc);
    let set = shard_delta::build(old, &updated, local, |id, bytes| {
        let key = frame_key(bytes);
        store.put_local(cx, key, bytes)?;
        dirty.insert(id, key);
        Ok(())
    })?;
    if count != set.manifest().shard_count() {
        return Err(CliError::Text { what: "Names/Heads partition changed during commit" });
    }
    let mut keys = SVec::with_capacity_in(count as usize, alloc);
    let mut puts = u32::try_from(dirty.len()).unwrap_or(u32::MAX);
    let mut relocated = SVec::new_in(alloc);
    let mut members = SVec::new_in(alloc);
    for (frame, group) in set.shards().iter().zip(partitions) {
        let id = ShardId(frame.view().header().shard_index);
        let shard = match dirty.get(&id) {
            Some(key) => *key,
            None => {
                let key = frame_key(frame.as_bytes());
                if !store.contains(cx, key)? {
                    return Err(CliError::Text { what: "missing clean Names/Heads shard at answer commit" });
                }
                key
            }
        };
        keys.push(shard);
        members.clear();
        let mut rewrite = dirty.contains_key(&id);
        for (name, payload, part, previous) in group {
            members.push((name, payload, part));
            if rewrite || previous == Some(shard) {
                continue;
            }
            // A task may have re-entered with identical bytes. Restore the
            // standing record key in place of its temporary in-memory key.
            let base = match records.base {
                Some(base) => base.header(name).map_err(crate::engine_answer::page_error)?.and_then(|header| header.record),
                None => None,
            };
            if let Some(key) = base
                && standing.head(cx, store, name, key)?.previous == Some(shard)
            {
                records.changes.insert(name, Some(key));
            } else {
                rewrite = true;
            }
        }
        if rewrite {
            let written = groups::publish(cx, store, shard, &members, local, |name, key| {
                if records.changes.insert(name, Some(key)).is_none() {
                    relocated.push(name);
                }
            })?;
            puts = puts.saturating_add(written);
        }
    }
    Ok((keys, extra, relocated, puts))
}

pub(super) fn frame_index_key(root: Key) -> Key {
    Key(blaze_cas::plain::beside_key(blaze_cas::Key(root.0)).0)
}

/// Root keys are sorted by CAS. Membership of the answer root binds the
/// partition to its answer. A projected
/// answer or another checkout can have a different directory under the same name.
/// The answer retains the frames independently, including when pinned by JIT.
pub(super) fn reopen<'a, 'm>(
    cx: &Cx,
    store: &mut CommandStore<'m, '_, bstd::io::LentDriver>,
    directory: &str,
    base: Option<Key>,
    alloc: SharedAlloc<'a>,
) -> Result<(SVec<'a, &'m [u8]>, SVec<'a, Key>), CliError> {
    let mut frames = SVec::new_in(alloc);
    let mut verified = SVec::new_in(alloc);
    let Some(base) = base else { return Ok((frames, verified)) };
    let Some(keys) = store.named(directory)? else { return Ok((frames, verified)) };
    if !keys.len().is_multiple_of(32) || keys.len() < 64 {
        return Err(CliError::Text { what: "invalid workspace shard directory" });
    }
    if !keys.chunks_exact(32).any(|key| key == base.0.0) {
        return Ok((frames, verified));
    }
    // from_existing_shards_in orders validated frames by their shard index.
    let index = frame_index_key(base);
    for bytes in keys.chunks_exact(32).filter(|key| *key != base.0.0 && *key != index.0.0) {
        let key = Key(ContentId(bytes.try_into().expect("one content ID")));
        let held = store.get(cx, key)?.ok_or_else(|| CliError::Text { what: "workspace shard missing from the standing answer" })?;
        if frame_key(held.bytes) != key {
            return Err(CliError::Text { what: "workspace shard digest disagrees with the standing answer" });
        }
        frames.push(held.bytes);
        verified.push(key);
    }
    Ok((frames, verified))
}

/// A save can adopt a newer manifest. Renew only when the current directory
/// still binds this answer and its export index to exactly the verified frames.
pub(super) fn same_directory(directory: &[u8], root: Key, index: Key, frames: &[Key]) -> bool {
    let (keys, tail) = directory.as_chunks::<32>();
    tail.is_empty() && keys.len() == frames.len() + 2
        && keys.binary_search(&root.0.0).is_ok() && keys.binary_search(&index.0.0).is_ok()
        && keys.iter().filter(|key| **key != root.0.0 && **key != index.0.0).eq(frames.iter().map(|key| &key.0.0))
}

#[cfg(test)]
#[test]
fn renewal_requires_the_same_answer_index_and_every_frame() {
    let [root, index, a, b, other] = [1, 3, 2, 4, 5].map(|n| Key(ContentId([n; 32])));
    let bytes = [root.0.0, a.0.0, index.0.0, b.0.0];
    let directory = bytes.as_flattened();
    assert!(same_directory(directory, root, index, &[a, b]));
    assert!(!same_directory(directory, other, index, &[a, b]));
    assert!(!same_directory(directory, root, other, &[a, b]));
    assert!(!same_directory(directory, root, index, &[a, other]));
    assert!(!same_directory(directory, root, index, &[a]));
    assert!(!same_directory(&directory[..127], root, index, &[a, b]));
}

/// A sibling's bytes can move without a logical task having run. Include its
/// page in the edit while preserving the original generation and cause.
pub(super) fn carry_causes(
    kept: &mut blaze_engine::pages::Kept<'_>,
    stored: Option<&crate::engine_answer::Stored<'_>>,
    relocated: &[Name],
) -> Result<(), CliError> {
    use blaze_engine::StoredPages as _;
    use crate::engine_answer::page_error;
    for &name in relocated {
        if kept.causes.contains_key(&name) {
            continue;
        }
        let missing = || super::EngineCheckError::MissingIndexedRow { name };
        let base = stored.ok_or_else(missing)?;
        let page = base.page(name).map_err(page_error)?.ok_or_else(missing)?;
        let old = if page.is_compact() {
            page.cause_with_tasks(name, base.task_table().map_err(page_error)?.ok_or_else(missing)?)
        } else {
            page.cause(name)
        }.map_err(page_error)?.ok_or_else(missing)?;
        kept.causes.insert(name, old);
    }
    Ok(())
}
