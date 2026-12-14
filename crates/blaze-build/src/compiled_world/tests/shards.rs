use std::alloc::Global;

use blaze_ids::ContentId;
use blaze_ids::extent::MANIFEST_MAGIC;
use blaze_typeck::ItemKey;

use crate::compiled_world::shards::{HEADER, SEALED_TAG, STRIDE, TAG, checksum};
use crate::compiled_world::*;

const EDIT: ItemKey = ItemKey(7_391);
const NEW_HASH: u128 = u128::MAX;
const REPLACEMENT: &[u8] = b"longer replacement";

fn global_key(source: &[u8]) -> GlobalShardKey {
    GlobalShardKey {
        source_content_hash: ContentId::of("test source", source),
        target_triple_hash: target_triple_hash("aarch64-apple-darwin"),
        cfg_hash: 1 << 100,
        semantic_producer_id: 0x1234,
    }
}

#[test]
fn global_shard_key_commits_to_all_inputs_in_canonical_order() {
    let key = global_key(b"core");
    let mut input = [0; 80];
    input[..32].copy_from_slice(&key.source_content_hash.0);
    input[32..48].copy_from_slice(&key.target_triple_hash.to_le_bytes());
    input[48..64].copy_from_slice(&key.cfg_hash.to_le_bytes());
    input[64..].copy_from_slice(&key.semantic_producer_id.to_le_bytes());
    let id = key.store_id();
    assert_eq!(id, ContentId::of("blaze global shard 1", &input));
    assert_eq!(id, global_key(b"core").store_id());
    for changed in [
        global_key(b"alloc"),
        GlobalShardKey { target_triple_hash: target_triple_hash("x86_64-apple-darwin"), ..key },
        GlobalShardKey { cfg_hash: 0, ..key },
        GlobalShardKey { semantic_producer_id: 0, ..key },
    ] {
        assert_ne!(id, changed.store_id());
    }
}

#[test]
fn unaligned_shards_resolve_imports_without_relocating_tables_or_payloads() {
    let core_id = global_key(b"core").store_id();
    let dep_id = global_key(b"dep").store_id();
    let target = ShardItem { key: ItemKey(u128::MAX), content_hash: 2, payload: b"core fn" };
    let other = ShardItem { key: ItemKey(1), content_hash: 1, payload: b"other" };
    let core_buf = SealedShardBuf::new_in(&[other, target], &[], Global).unwrap();
    let import = ShardImportEntry {
        source_shard: core_id.0,
        item_key: target.key.0,
        local_slot: 7,
        kind: 0x1234,
        flags: 0xabcd,
    };
    let dep_buf = SealedShardBuf::new_in(&[other], &[import], Global).unwrap();
    let mut storage = Vec::new_in(Global);
    storage.push(0);
    storage.extend_from_slice(core_buf.as_bytes());
    let split = storage.len();
    storage.extend_from_slice(dep_buf.as_bytes());
    let core_bytes = &storage[1..split];
    let dep_bytes = &storage[split..];
    assert_eq!(&dep_bytes[..6], &MANIFEST_MAGIC);
    let core_view = SealedShardView::from_bytes(core_bytes).unwrap();
    let dep_view = SealedShardView::from_bytes(dep_bytes).unwrap();
    assert!(core::ptr::eq(core_view.as_bytes(), core_bytes));
    assert!(core::ptr::eq(dep_view.as_bytes(), dep_bytes));
    let imports = dep_view.imports();
    assert_eq!(imports.len(), 1);
    assert_eq!(imports.as_bytes().len(), 56);
    assert!(dep_bytes.as_ptr_range().contains(&imports.as_bytes().as_ptr()));
    assert_eq!(imports.get(1), None);
    let entry = imports.get(0).unwrap();
    assert_eq!(entry, import);

    let mut builder = ShardSetBuilder::new_in(Global);
    builder.push_item(target.key, 3, b"workspace fn");
    let workspace = builder.finish().unwrap();
    let mut mounts = ShardMountSet::new_in(Global);
    let dep = mounts.mount(dep_id, dep_view).unwrap();
    assert_eq!(mounts.resolve(&entry), Err(ShardError::MissingShard(core_id)));
    let source = mounts.mount(core_id, core_view).unwrap();
    assert_ne!(source, dep);
    assert_eq!(mounts.mount(core_id, core_view), Err(ShardError::DuplicateShard(core_id)));
    let resolved = mounts.resolve(&entry).unwrap();
    assert_eq!(resolved, MountedItemRef { mount: source, local: LocalShardId(1) });
    let item = mounts.item(resolved).unwrap();
    assert_eq!(item, target);
    assert!(core_bytes.as_ptr_range().contains(&item.payload.as_ptr()));
    let missing = ShardImportEntry { item_key: 42, ..entry };
    assert_eq!(mounts.resolve(&missing), Err(ShardError::MissingItem(ItemKey(42))));

    let workspace_id = ContentId([0; 32]);
    let local = mounts.mount_workspace(workspace_id, workspace.shards()[0].view()).unwrap();
    let local_ref = ShardImportEntry { source_shard: workspace_id.0, ..entry };
    let local_item = mounts.resolve(&local_ref).unwrap();
    assert_eq!(local_item, MountedItemRef { mount: local, local: LocalShardId(0) });
    assert_eq!(mounts.item(local_item).unwrap().payload, b"workspace fn");
    assert_eq!(mounts.resolve(&entry), Ok(resolved));
}

#[test]
fn sealed_shard_rejects_a_resealed_partial_import_row() {
    let empty = SealedShardBuf::new_in(&[], &[], Global).unwrap();
    let mut bytes = empty.as_bytes().to_vec_in(Global);
    bytes.push(0);
    let body = &mut bytes[FRAME_LEN..];
    let end = (body.len() as u32).to_le_bytes();
    // With no items, the row offset, payload offset and length all equal the end.
    for offset in [20, 24, 28] {
        body[offset..offset + 4].copy_from_slice(&end);
    }
    let hash = checksum(body);
    body[32..HEADER].copy_from_slice(&hash);
    seal_frame(&mut bytes, SEALED_TAG).unwrap();
    assert_eq!(SealedShardView::from_bytes(&bytes).unwrap_err(), ShardError::HeaderBounds);
}

fn fixture(groups: u128, edited: bool) -> ShardSet<Global> {
    let mut builder = ShardSetBuilder::new_in(Global);
    // Assign round-robin to crates, then submit one crate at a time.
    for group in 0..groups {
        let mut n = group;
        while n < 10_000 {
            let key = ItemKey(n);
            if edited && key == EDIT {
                builder.push_item(key, NEW_HASH, REPLACEMENT);
            } else {
                builder.push_item(key, n + 1, if n % 2 == 0 { b"even" } else { b"odd" });
            }
            n += groups;
        }
    }
    builder.finish().unwrap()
}

#[test]
fn shard_images_ignore_crate_partition_and_rewrite_only_the_edited_shard() {
    for (items, count) in [(0, 1), (256, 1), (257, 2), (513, 4), (51_717, 256)] {
        assert_eq!(shard_count_for_items(items), count);
    }

    let mega = fixture(1, false);
    let mut tiny = fixture(100, false);
    let count = shard_count_for_items(10_000);
    assert_eq!(mega.shards().len(), count as usize);
    assert_eq!(tiny.shards().len(), mega.shards().len());
    let mut original = Vec::new_in(Global);
    for (i, shard) in mega.shards().iter().enumerate() {
        let bytes = shard.as_bytes();
        assert_eq!(&bytes[..6], &MANIFEST_MAGIC);
        assert_eq!(bytes, tiny.shards()[i].as_bytes());
        original.push(tiny.shards()[i].as_bytes().as_ptr());
        let view = ItemShardView::from_bytes(bytes).unwrap();
        assert_eq!(view.as_bytes().as_ptr(), bytes.as_ptr());
        assert_eq!(view.as_bytes(), bytes);
        assert_eq!(view.header().shard_index as usize, i);
        assert_eq!(view.header().shard_count, count);
        // A partitioner returning shard zero would also produce identical images.
        assert!(view.header().item_count > 0);
    }
    let mut digests = Vec::new_in(Global);
    for n in 0..10_000 {
        let key = ItemKey(n);
        let idx = shard_index_for_key(key, count).0 as usize;
        let row = mega.shards()[idx].view().lookup_item(key).unwrap();
        assert_eq!(row.key, key);
        assert_eq!(row.content_hash, n + 1);
        let expected: &[u8] = if n % 2 == 0 { b"even" } else { b"odd" };
        assert_eq!(row.payload, expected);
        digests.push((key, if key == EDIT { NEW_HASH } else { n + 1 }));
    }

    let plan = mega.manifest().single_edit(EDIT, NEW_HASH).unwrap();
    let dirty = shard_index_for_key(EDIT, count);
    assert_eq!(plan.dirty_shards.as_slice(), &[dirty]);
    assert_eq!(plan.changed_items.as_slice(), &[EDIT]);
    assert!(plan.added_items.is_empty() && plan.removed_items.is_empty());
    let full = mega.manifest().diff(&digests).unwrap();
    assert_eq!(full.dirty_shards, plan.dirty_shards);
    assert_eq!(full.changed_items, plan.changed_items);
    let index = dirty.0 as usize;
    let before = mega.shards()[index].view();
    let replacement = before.rewrite_item_in(EDIT, NEW_HASH, REPLACEMENT, Global).unwrap();
    assert_ne!(replacement.as_bytes(), before.as_bytes());
    let fresh = fixture(1, true);
    assert_eq!(tiny.rewrite_item(EDIT, NEW_HASH, REPLACEMENT), Ok(dirty));
    assert!(tiny.manifest().diff(&digests).unwrap().dirty_shards.is_empty());
    let mut queued = Vec::new_in(Global);
    tiny.enqueue_dirty(&plan, |id, bytes| {
        assert!(core::ptr::eq(bytes, tiny.shards()[index].as_bytes()));
        queued.push(id);
        Ok::<(), ()>(())
    })
    .unwrap();
    assert_eq!(queued.as_slice(), &[dirty]);
    assert_eq!(tiny.enqueue_dirty(&plan, |_, _| Err(7)), Err(EnqueueError::Sink(7)));
    for (i, shard) in mega.shards().iter().enumerate() {
        let incremental = if i == index { &replacement } else { shard };
        assert_eq!(incremental.as_bytes(), fresh.shards()[i].as_bytes());
        assert_eq!(tiny.shards()[i].as_bytes(), fresh.shards()[i].as_bytes());
        if i != index {
            assert_eq!(tiny.shards()[i].as_bytes().as_ptr(), original[i]);
        }
    }
}

#[test]
fn manifest_diff_classifies_changes_and_refuses_ambiguous_keys() {
    let empty = ShardSetBuilder::new_in(Global).finish().unwrap();
    assert_eq!(empty.shards().len(), 1);
    let view = ItemShardView::from_bytes(empty.shards()[0].as_bytes()).unwrap();
    assert_eq!(view.lookup_item(ItemKey(0)), None);
    assert!(matches!(
        view.rewrite_item_in(ItemKey(0), 0, b"", Global),
        Err(ShardError::MissingItem(ItemKey(0)))
    ));
    let mut builder = ShardSetBuilder::new_in(Global);
    for n in 0..3 {
        builder.push_item(ItemKey(n), n, b"");
    }
    let set = builder.finish().unwrap();
    let manifest = set.manifest();
    assert!(manifest.single_edit(ItemKey(0), 0).unwrap().dirty_shards.is_empty());
    assert!(matches!(
        manifest.single_edit(ItemKey(4), 1),
        Err(ShardError::MissingItem(ItemKey(4)))
    ));
    let delta = manifest.diff(&[(ItemKey(3), 3), (ItemKey(2), 2), (ItemKey(0), 5)]).unwrap();
    assert_eq!(delta.dirty_shards.as_slice(), &[ShardId(0)]);
    assert_eq!(delta.changed_items.as_slice(), &[ItemKey(0)]);
    assert_eq!(delta.removed_items.as_slice(), &[ItemKey(1)]);
    assert_eq!(delta.added_items.as_slice(), &[ItemKey(3)]);
    assert!(matches!(
        manifest.diff(&[(ItemKey(0), 0), (ItemKey(0), 1)]),
        Err(ShardError::DuplicateItem(ItemKey(0)))
    ));
    let mut duplicate = ShardSetBuilder::new_in(Global);
    duplicate.push_item(ItemKey(1), 0, b"a");
    duplicate.push_item(ItemKey(1), 1, b"b");
    assert!(matches!(duplicate.finish(), Err(ShardError::DuplicateItem(ItemKey(1)))));
}

#[test]
fn shard_rejects_torn_bytes_bad_digests_and_authenticated_out_of_order_keys() {
    let mut builder = ShardSetBuilder::new_in(Global);
    builder.push_item(ItemKey(1), 1, b"a");
    builder.push_item(ItemKey(2), 2, b"bc");
    let set = builder.finish().unwrap();
    let bytes = set.shards()[0].as_bytes();
    for cut in 0..bytes.len() {
        assert!(ItemShardView::from_bytes(&bytes[..cut]).is_err());
    }
    let mut bad = bytes.to_vec_in(Global);
    bad[0] ^= 1;
    assert!(ItemShardView::from_bytes(&bad).is_err());
    bad.copy_from_slice(bytes);
    bad[bytes.len() - 1] ^= 1;
    assert!(ItemShardView::from_bytes(&bad).is_err());
    seal_frame(&mut bad, TAG).unwrap();
    assert!(matches!(ItemShardView::from_bytes(&bad), Err(ShardError::Checksum)));

    // Re-sign both layers so each structural check has to catch its own fault.
    for (offset, value, error) in [
        (4, 2_u32, ShardError::Version(2)),
        (16, u32::MAX, ShardError::HeaderBounds),
        (HEADER, 3, ShardError::UnsortedKeys),
        (HEADER + STRIDE - 4, u32::MAX, ShardError::PayloadBounds),
    ] {
        bad.copy_from_slice(bytes);
        let body = &mut bad[FRAME_LEN..];
        body[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
        let hash = checksum(body);
        body[32..HEADER].copy_from_slice(&hash);
        seal_frame(&mut bad, TAG).unwrap();
        assert_eq!(ItemShardView::from_bytes(&bad).unwrap_err(), error);
    }
}
