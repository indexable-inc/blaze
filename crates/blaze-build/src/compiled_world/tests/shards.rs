use alloc::alloc::Global;

use blaze_ids::ContentId;
use blaze_ids::extent::MANIFEST_MAGIC;
use blaze_typeck::ItemKey;

use crate::compiled_world::ShardVisibility::{PrivateImpl, PublicApi};
use crate::compiled_world::reloc_image::tests::{fixture as reloc_fixture, writer};
use crate::compiled_world::shards::{HEADER, SEALED_TAG, STRIDE, TAG, checksum};
use crate::compiled_world::{
    ApiShardView, CONTRACT_API_SHARD, CONTRACT_PRIV_SHARD, CrateApiSummary, CrateShardSplit,
    DependencyHeads, DependencyHeadsError, EnqueueError, FRAME_LEN, GlobalShardKey, ItemShardView,
    LocalShardId, MountId, MountedItemRef, PrivShardView, RelocCrate, RelocError, RelocItem,
    RelocMountError, RelocWorldWriter, SealedShardBuf, SealedShardView, ShardError, ShardId,
    ShardImportEntry, ShardItem, ShardMountSet, ShardSet, ShardSetBuilder, ShardVisibility,
    ToolchainShard, VerifiedRelocWorld, VisibleShardItem, WorldFormatError, WorldItemId, seal_frame,
    shard_count_for_items, shard_index_for_key, target_triple_hash,
};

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
    let core_buf = match SealedShardBuf::new_in(&[other, target], &[], Global) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    let import = ShardImportEntry {
        source_shard: core_id.0,
        item_key: target.key.0,
        local_slot: 7,
        kind: 0x1234,
        flags: 0xabcd,
    };
    let dep_buf = match SealedShardBuf::new_in(&[other], &[import], Global) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    let mut storage = Vec::new_in(Global);
    storage.push(0);
    storage.extend_from_slice(core_buf.as_bytes());
    let split = storage.len();
    storage.extend_from_slice(dep_buf.as_bytes());
    let core_bytes = &storage[1..split];
    let dep_bytes = &storage[split..];
    assert_eq!(&dep_bytes[..6], &MANIFEST_MAGIC);
    let core_view = match SealedShardView::from_bytes(core_bytes) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    let dep_view = match SealedShardView::from_bytes(dep_bytes) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    assert!(core::ptr::eq(core_view.as_bytes(), core_bytes));
    assert!(core::ptr::eq(dep_view.as_bytes(), dep_bytes));
    let imports = dep_view.imports();
    assert_eq!(imports.len(), 1);
    assert_eq!(imports.as_bytes().len(), 56);
    assert!(dep_bytes.as_ptr_range().contains(&imports.as_bytes().as_ptr()));
    assert_eq!(imports.get(1), None);
    let Some(entry) = imports.get(0) else {
        panic!("missing entry");
    };
    assert_eq!(entry, import);

    let export = visible(target.key.0, b"workspace fn", PublicApi);
    let workspace = match CrateShardSplit::build_in(&[export], &[], Global) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    let mut mounts = ShardMountSet::new_in(Global);
    let dep = match mounts.mount(dep_id, dep_view) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    assert_eq!(mounts.resolve(&entry), Err(ShardError::MissingShard(core_id)));
    let source = match mounts.mount(core_id, core_view) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    assert_ne!(source, dep);
    assert_eq!(mounts.mount(core_id, core_view), Err(ShardError::DuplicateShard(core_id)));
    let resolved = match mounts.resolve(&entry) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    assert_eq!(resolved, MountedItemRef { mount: source, local: LocalShardId(1) });
    let Some(item) = mounts.item(resolved) else {
        panic!("missing item");
    };
    assert_eq!(item, target);
    assert!(core_bytes.as_ptr_range().contains(&item.payload.as_ptr()));
    let missing = ShardImportEntry { item_key: 42, ..entry };
    assert_eq!(mounts.resolve(&missing), Err(ShardError::MissingItem(ItemKey(42))));

    let workspace_id = workspace.summary.api_digest;
    let local = match mounts.mount_api(workspace_id, workspace.api.view()) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    assert_eq!(mounts.api_mount_count(), 1);
    assert_eq!(mounts.mount_visibility(source), None);
    assert_eq!(mounts.mount_visibility(local), Some(PublicApi));
    let local_ref = ShardImportEntry { source_shard: workspace_id.0, ..entry };
    let local_item = match mounts.resolve(&local_ref) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    assert_eq!(local_item, MountedItemRef { mount: local, local: LocalShardId(0) });
    let Some(workspace_item) = mounts.item(local_item) else { panic!("missing workspace item") };
    assert_eq!(workspace_item.payload, b"workspace fn");
    assert_eq!(mounts.resolve(&entry), Ok(resolved));
}

fn visible(key: u128, payload: &[u8], visibility: ShardVisibility) -> VisibleShardItem<'_> {
    VisibleShardItem {
        item: ShardItem { key: ItemKey(key), content_hash: key, payload },
        visibility,
    }
}

fn dependency(source: ContentId, key: u128) -> ShardImportEntry {
    ShardImportEntry { source_shard: source.0, item_key: key, local_slot: 7, kind: 1, flags: 0 }
}

// The decoder owns the bytes following BZFZ. Use a one-byte mock record there.
const FIRST_HEAD: &[u8] = b"0123456789abcdef0123456789abcdefBZFZa";
const SECOND_HEAD: &[u8] = b"0123456789abcdef0123456789abcdefBZFZb";

fn head_item(key: u128, payload: &[u8]) -> ShardItem<'_> {
    let content_hash = ContentId::of("blaze frozen dependency payload", payload).fingerprint().0;
    ShardItem { key: ItemKey(key), content_hash, payload }
}

#[test]
fn dependency_heads_borrow_rows_and_preserve_the_full_payload_range() {
    let items = [head_item(7, FIRST_HEAD), head_item(9, SECOND_HEAD)];
    let sealed = match SealedShardBuf::new_in(&items, &[], Global) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    let bytes = sealed.as_bytes();
    let raw: SealedShardView<'_> = match SealedShardView::from_bytes(bytes) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    let Ok(Some(candidate)) = SealedShardView::classify_dependency_heads(bytes) else {
        panic!("valid dependency shard rejected");
    };
    let mut calls = 0;
    let Ok(heads) = candidate
        .verify_with(|row| {
            assert_eq!(row.index(), calls);
            let Ok(index) = usize::try_from(calls) else { panic!("invalid row index") };
            assert_eq!(row.head(), &items[index].payload[32..]);
            calls += 1;
            Ok::<(), ()>(())
        }) else {
        panic!("valid dependency heads rejected");
    };
    assert_eq!(calls, 2);
    assert_eq!(heads.names_key(), *b"0123456789abcdef0123456789abcdef");
    assert_eq!(heads.head_count(), 2);
    assert!(heads.head_row(2).is_none());
    assert!(heads.head_row(u32::MAX).is_none());
    let mut rows = heads.rows();
    assert_eq!(rows.len(), 2);
    for index in 0..2 {
        let Some(item) = raw.item(LocalShardId(index)) else {
            panic!("missing item");
        };
        let Some(row) = rows.next() else {
            panic!("missing row");
        };
        assert_eq!(row.index(), index);
        assert_eq!(row.names_key(), heads.names_key());
        assert_eq!(row.key(), item.key);
        assert!(core::ptr::eq(row.head(), &item.payload[32..]));
        assert!(core::ptr::eq(row.payload(), item.payload));
        let Some(indexed) = heads.head_row(index) else { panic!("missing head row {index}") };
        assert!(core::ptr::eq(indexed.payload(), item.payload));
        assert_eq!(heads.payload_range(row), Some(row.payload_range()));
        assert!(core::ptr::eq(&bytes[row.payload_range()], item.payload));
    }
    assert_eq!(rows.len(), 0);
    assert!(rows.next().is_none());

    // Identical bytes and offsets in a different allocation cannot grant access.
    let copy = match SealedShardBuf::new_in(&items, &[], Global) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    let Ok(foreign) = SealedShardView::<DependencyHeads>::from_bytes_with(copy.as_bytes(), |_| {
        Ok::<(), ()>(())
    }) else {
        panic!("valid dependency heads rejected");
    };
    let Some(row) = foreign.head_row(0) else {
        panic!("missing row");
    };
    assert_eq!(heads.payload_range(row), None);
    assert_eq!(&copy.as_bytes()[row.payload_range()], FIRST_HEAD);

    let mut count = 0;
    let Ok(decoded) = SealedShardView::<DependencyHeads>::from_bytes_with(bytes, |row| {
        assert_eq!(row.index(), count);
        count += 1;
        Ok::<(), ()>(())
    }) else {
        panic!("valid dependency heads rejected");
    };
    assert_eq!(count, 2);
    assert_eq!(decoded.names_key(), heads.names_key());
    let result = SealedShardView::<DependencyHeads>::from_bytes_with(bytes, |row| {
        if row.head() == b"BZFZb" { Err("wrong want") } else { Ok(()) }
    });
    assert!(matches!(result, Err(DependencyHeadsError::Decode { index: 1, source: "wrong want" })));
}

#[test]
fn dependency_probe_distinguishes_other_contracts_and_mixed_shards() -> Result<(), ShardError> {
    let names = ShardItem { key: ItemKey(2), content_hash: 42, payload: b"global Names" };
    let other = SealedShardBuf::new_in(&[names], &[], Global)?;
    let api = CrateShardSplit::build_in(&[], &[], Global)?;
    for bytes in [&b"unframed"[..], api.api.as_bytes(), other.as_bytes()] {
        assert!(matches!(SealedShardView::classify_dependency_heads(bytes), Ok(None)));
        assert!(SealedShardView::<DependencyHeads>::from_bytes_with(bytes, |_| Ok::<(), ()>(()))
            .is_err());
    }
    for items in [[head_item(1, FIRST_HEAD), names], [names, head_item(3, SECOND_HEAD)]] {
        let mixed = SealedShardBuf::new_in(&items, &[], Global)?;
        assert!(SealedShardView::classify_dependency_heads(mixed.as_bytes()).is_err());
    }
    let empty = SealedShardBuf::new_in(&[], &[], Global)?;
    assert!(matches!(
        SealedShardView::classify_dependency_heads(empty.as_bytes()),
        Err(DependencyHeadsError::Empty)
    ));
    let imports = [dependency(ContentId([1; 32]), 2)];
    let open = SealedShardBuf::new_in(&[head_item(1, FIRST_HEAD)], &imports, Global)?;
    assert!(matches!(
        SealedShardView::classify_dependency_heads(open.as_bytes()),
        Err(DependencyHeadsError::Imports)
    ));
    let bytes = open.as_bytes();
    assert!(matches!(
        SealedShardView::classify_dependency_heads(&bytes[..bytes.len() - 1]),
        Err(DependencyHeadsError::Shard(_))
    ));
    Ok(())
}

#[test]
fn dependency_heads_reject_resealed_bad_rows_even_after_a_valid_first_row() -> Result<(), ShardError> {
    use DependencyHeadsError::{Digest, Magic, Names, Truncated};

    let second = head_item(2, SECOND_HEAD);
    let bad_digest = ShardItem { content_hash: second.content_hash ^ 1, ..second };
    let wrong_names = head_item(2, b"1123456789abcdef0123456789abcdefBZFZb");
    let wrong_magic = head_item(2, b"0123456789abcdef0123456789abcdefBZFQb");
    // Either signal alone must fail classification even without a valid sibling.
    for (row, expected) in [(wrong_magic, Magic(0)), (bad_digest, Digest(0))] {
        let sealed = SealedShardBuf::new_in(&[row], &[], Global)?;
        assert!(SealedShardView::classify_dependency_heads(sealed.as_bytes()).err() == Some(expected));
    }
    for (row, expected) in [
        (head_item(2, &SECOND_HEAD[..31]), Truncated(1)),
        (head_item(2, &SECOND_HEAD[..35]), Truncated(1)),
        (wrong_magic, Magic(1)),
        (wrong_names, Names(1)),
        (bad_digest, Digest(1)),
    ] {
        let sealed = SealedShardBuf::new_in(&[head_item(1, FIRST_HEAD), row], &[], Global)?;
        let bytes = sealed.as_bytes();
        assert!(SealedShardView::classify_dependency_heads(bytes).err() == Some(expected));
        let mut calls = 0;
        let result = SealedShardView::<DependencyHeads>::from_bytes_with(bytes, |_| {
            calls += 1;
            Ok::<(), core::convert::Infallible>(())
        });
        assert!(result.err() == Some(expected));
        assert_eq!(calls, 0, "invalid shard must not publish even the first row");
    }
    Ok(())
}

#[test]
fn sealed_import_resolves_a_relocatable_world_without_copying_its_head() {
    let bytes = reloc_fixture();
    let world = match VerifiedRelocWorld::mount_verified(&bytes) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    let id = world.content_id();
    let other = global_key(b"registry").store_id();
    // The same key has different contents in the importing shard.
    let local = ShardItem { key: ItemKey(42), content_hash: 17, payload: b"local" };
    let sealed = match SealedShardBuf::new_in(&[local], &[dependency(id, 42)], Global) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    let view = match SealedShardView::from_bytes(sealed.as_bytes()) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    let Some(entry) = view.imports().get(0) else {
        panic!("missing entry");
    };
    let alloc = blaze_own::testing::FailAt::never(Global);
    let mut mounts = ShardMountSet::with_capacity_in(2, &alloc);
    let reserved = alloc.seen();
    assert_eq!(reserved, 2);
    assert_eq!(
        mounts.mount_reloc(other, world),
        Err(ShardError::DigestMismatch { expected: other, actual: id })
    );
    let importer = match mounts.mount(other, view) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    assert_eq!(importer, MountId(0));
    assert!(mounts.reloc(importer).is_none());
    assert_eq!(mounts.resolve(&entry), Err(ShardError::MissingShard(id)));

    let remounted = match VerifiedRelocWorld::mount_preverified(world.preverified()) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    let source = match mounts.mount_reloc(id, remounted) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    assert_eq!(mounts.mount_reloc(id, world), Err(ShardError::DuplicateShard(id)));
    assert_eq!(mounts.api_mount_count(), 0);
    assert_eq!(mounts.mount_visibility(source), None);
    let resolved = match mounts.resolve(&entry) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    assert_eq!(resolved, MountedItemRef { mount: source, local: LocalShardId(0) });
    let Some(item) = mounts.item(resolved) else {
        panic!("missing item");
    };
    assert_eq!(item, ShardItem { key: ItemKey(42), content_hash: 99, payload: b"head" });
    assert!(bytes.as_ptr_range().contains(&item.payload.as_ptr()));
    let Some(world) = mounts.reloc(source) else { panic!("missing world") };
    let Some(direct) = world.item(WorldItemId(0)) else { panic!("missing world item") };
    assert!(core::ptr::eq(item.payload, direct.payload));
    let local_ref = match mounts.resolve(&dependency(other, 42)) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    assert_eq!(mounts.item(local_ref), Some(local));
    assert_eq!(mounts.resolve(&dependency(id, 43)), Err(ShardError::MissingItem(ItemKey(43))));
    assert_eq!(mounts.item(MountedItemRef { local: LocalShardId(u32::MAX), ..resolved }), None);
    assert_eq!(alloc.seen(), reserved, "mounts and probes must not grow the directories");
}

#[test]
fn bad_reloc_bytes_never_publish_a_mount() {
    let bytes = reloc_fixture();
    let actual = match VerifiedRelocWorld::mount_verified(&bytes) {
        Ok(world) => world.content_id(),
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    let mut damaged = bytes.clone();
    let Some(last) = damaged.last_mut() else { panic!("empty relocation image") };
    *last ^= 1;
    let alloc = blaze_own::Alloc::global();
    let encoded = match writer().encode_signed(alloc, |_| [1; 64]) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    let signed = crate::guarded::scratch(encoded, alloc);
    let mut mounts = ShardMountSet::new_in(Global);
    assert_eq!(
        mounts.mount_reloc_bytes(actual, &damaged),
        Err(RelocMountError::Image(RelocError::ContentDigest))
    );
    assert_eq!(
        mounts.mount_reloc_bytes(actual, &signed),
        Err(RelocMountError::Image(RelocError::SignatureRequired))
    );
    let expected = global_key(b"other").store_id();
    assert_eq!(
        mounts.mount_reloc_bytes(expected, &bytes),
        Err(RelocMountError::Mount(ShardError::DigestMismatch { expected, actual }))
    );
    assert_eq!(mounts.resolve(&dependency(actual, 42)), Err(ShardError::MissingShard(actual)));
    assert_eq!(mounts.mount_reloc_bytes(actual, &bytes), Ok(MountId(0)));
    let Some(mounted) = mounts.reloc(MountId(0)) else { panic!("missing mounted world") };
    assert!(core::ptr::eq(mounted.as_bytes(), bytes.as_slice()));
}

#[test]
fn mixed_mounts_keep_world_ordinals_and_api_visibility_separate() {
    let base = writer();
    let empty = match (RelocWorldWriter {
        crates: &[],
        items: &[],
        symbols: &[],
        impls: &[],
        code: &[],
        ..writer()
    })
    .fixture_bytes() {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    let empty_view = match VerifiedRelocWorld::mount_verified(&empty) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    let bytes = reloc_fixture();
    let first = match VerifiedRelocWorld::mount_verified(&bytes) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    // Key 42 sorts first but lives at ordinal one in the second mapping.
    let items = [
        RelocItem { head: visible(43, b"other", PublicApi).item, ..base.items[0] },
        RelocItem { head: visible(42, b"new", PublicApi).item, ..base.items[0] },
    ];
    let changed = match (RelocWorldWriter {
        crates: &[RelocCrate { item_count: 2, ..base.crates[0] }],
        items: &items,
        symbols: &[],
        impls: &[],
        code: &[],
        ..base
    })
    .fixture_bytes() {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    let second = match VerifiedRelocWorld::mount_verified(&changed) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    let api = match CrateShardSplit::build_in(
        &[visible(42, b"api", PublicApi)],
        &[dependency(second.content_id(), 42)],
        Global,
    ) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    let mut mounts = ShardMountSet::new_in(Global);
    let missing = MountedItemRef { mount: MountId(0), local: LocalShardId(0) };
    assert_eq!(mounts.item(missing), None);
    assert!(mounts.reloc(missing.mount).is_none());
    assert_eq!(mounts.mount_reloc(empty_view.content_id(), empty_view), Ok(missing.mount));
    assert_eq!(mounts.item(missing), None);
    assert_eq!(
        mounts.resolve(&dependency(empty_view.content_id(), 42)),
        Err(ShardError::MissingItem(ItemKey(42)))
    );
    let original = match mounts.mount_reloc(first.content_id(), first) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    let old = match mounts.resolve(&dependency(first.content_id(), 42)) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    let public = match mounts.mount_api(api.summary.api_digest, api.api.view()) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    let Some(import) = api.api.view().imports().get(0) else {
        panic!("missing import");
    };
    assert_eq!(mounts.resolve(&import), Err(ShardError::MissingShard(second.content_id())));
    let updated = match mounts.mount_reloc(second.content_id(), second) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    assert_eq!(mounts.api_mount_count(), 1);
    assert!(mounts.reloc(public).is_none());
    assert_eq!(mounts.mount_visibility(public), Some(PublicApi));
    let new = match mounts.resolve(&import) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    assert_eq!(old, MountedItemRef { mount: original, local: LocalShardId(0) });
    assert_eq!(new, MountedItemRef { mount: updated, local: LocalShardId(1) });
    let local = match mounts.resolve(&dependency(api.summary.api_digest, 42)) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    let Some(api_item) = mounts.item(local) else { panic!("missing api item") };
    assert_eq!(api_item.payload, b"api");
    let Some(old_item) = mounts.item(old) else { panic!("missing old item") };
    assert_eq!(old_item.payload, b"head");
    let Some(new_item) = mounts.item(new) else { panic!("missing new item") };
    let head = new_item.payload;
    assert_eq!(head, b"new");
    assert!(changed.as_ptr_range().contains(&head.as_ptr()));
}

#[test]
fn reverse_mounts_preserve_handles_across_directory_growth() -> Result<(), ShardError> {
    let item = ShardItem { key: ItemKey(7), content_hash: 1, payload: b"fn" };
    let sealed = SealedShardBuf::new_in(&[item], &[], Global)?;
    let mut mounts = ShardMountSet::new_in(Global);
    let key = |i: u16| {
        let mut id = ContentId([0; 32]);
        id.0[30..].copy_from_slice(&i.to_be_bytes());
        id
    };
    assert_eq!(mounts.resolve(&dependency(key(0), 7)), Err(ShardError::MissingShard(key(0))));
    for i in (0..=1024u16).rev() {
        assert_eq!(mounts.mount(key(i), sealed.view()), Ok(MountId(1024 - i)));
    }
    for i in 0..=1024u16 {
        let entry = mounts.resolve(&dependency(key(i), 7))?;
        assert_eq!(entry.mount, MountId(1024 - i));
        assert_eq!(mounts.item(entry), Some(item));
        assert_eq!(mounts.mount(key(i), sealed.view()), Err(ShardError::DuplicateShard(key(i))));
    }
    Ok(())
}

#[test]
fn mount_ids_never_wrap_or_replace_an_earlier_export() {
    let sealed = match SealedShardBuf::new_in(&[], &[], Global) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    let bytes = reloc_fixture();
    let world = match VerifiedRelocWorld::mount_verified(&bytes) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    let mut mounts = ShardMountSet::with_capacity_in(usize::MAX, Global);
    for index in 0..=u16::MAX {
        let mut id = ContentId([0; 32]);
        id.0[..2].copy_from_slice(&index.to_be_bytes());
        assert_eq!(mounts.mount(id, sealed.view()), Ok(MountId(index)));
    }
    assert_eq!(mounts.mount_reloc(world.content_id(), world), Err(ShardError::TooManyMounts));
    assert!(mounts.reloc(MountId(0)).is_none());
    assert_eq!(
        mounts.resolve(&dependency(world.content_id(), 42)),
        Err(ShardError::MissingShard(world.content_id()))
    );
}

#[test]
fn private_edits_and_partition_boundaries_leave_the_api_byte_identical() {
    let mut items = Vec::new_in(Global);
    items.push(visible(0, b"api", PublicApi));
    for i in 1..=513 {
        items.push(visible(i, b"body", PrivateImpl));
    }
    let imports = [dependency(ContentId([1; 32]), 2)];
    let mut before = match CrateShardSplit::build_in(&items[..2], &imports, Global) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    // Keep the supplied content hash fixed so the digest must cover the payload.
    items[1].item.payload = b"edit";
    for count in [1, 2, 1, 0, 255, 256, 257, 511, 512, 513, 512, 256] {
        let after = match CrateShardSplit::build_in(&items[..=count], &imports, Global) {
            Ok(value) => value,
            Err(err) => panic!("unexpected error: {err:?}"),
        };
        assert_eq!(after.summary.api_item_count, 1);
        assert_eq!(usize::try_from(after.summary.priv_item_count), Ok(count));
        assert_eq!(before.api.as_bytes(), after.api.as_bytes());
        assert_eq!(before.summary.api_digest, after.summary.api_digest);
        assert!(!before.summary.api_changed(&after.summary));
        assert_ne!(before.priv_impl.as_bytes(), after.priv_impl.as_bytes());
        assert_ne!(before.summary.priv_digest, after.summary.priv_digest);
        assert!(before.summary.priv_changed(&after.summary));
        before = after;
    }
}

#[test]
fn split_is_canonical_and_public_inputs_only_change_the_api() -> Result<(), ShardError> {
    let mut items = [
        visible(4, b"d", PrivateImpl),
        visible(2, b"b", PublicApi),
        visible(1, b"a", PublicApi),
        visible(3, b"c", PrivateImpl),
    ];
    let first = dependency(ContentId([1; 32]), 1);
    let second = ShardImportEntry { local_slot: 8, ..first };
    let split = CrateShardSplit::build_in(&items, &[second, first], Global)?;
    items.reverse();
    let reordered = CrateShardSplit::build_in(&items, &[first, second], Global)?;
    assert_eq!(split.summary, reordered.summary);
    assert_eq!(split.api.as_bytes(), reordered.api.as_bytes());
    assert_eq!(split.priv_impl.as_bytes(), reordered.priv_impl.as_bytes());
    let api = ApiShardView::from_bytes(split.api.as_bytes())?;
    let private = PrivShardView::from_bytes(split.priv_impl.as_bytes())?;
    assert_eq!(api.visibility(), PublicApi);
    assert_eq!(private.visibility(), PrivateImpl);
    assert_eq!(api.header().item_count, 2);
    assert_eq!(private.header().item_count, 2);
    assert_eq!(api.digest(), split.summary.api_digest);
    assert_eq!(private.digest(), split.summary.priv_digest);
    assert_eq!(api.digest(), ContentId::of("blaze api shard 1", api.as_bytes()));
    assert_eq!(private.digest(), ContentId::of("blaze private shard 1", private.as_bytes()));
    assert_eq!(api.imports().get(0), Some(first));
    assert_eq!(api.imports().get(1), Some(second));
    assert!(private.imports().is_empty());
    assert_eq!(api.item(0), Some(items[1].item));
    assert_eq!(private.item(0), Some(items[0].item));
    assert_eq!(private.lookup_item(ItemKey(4)), Some(items[3].item));
    assert_eq!(api.lookup_item(ItemKey(4)), None);

    let changed = ShardImportEntry { flags: 1, ..first };
    let import_edit = CrateShardSplit::build_in(&items, &[changed, second], Global)?;
    items[1].item.payload = b"x";
    let public_edit = CrateShardSplit::build_in(&items, &[first, second], Global)?;
    for other in [&import_edit, &public_edit] {
        assert_ne!(split.api.as_bytes(), other.api.as_bytes());
        assert_ne!(split.summary.api_digest, other.summary.api_digest);
        assert!(split.summary.api_changed(&other.summary));
        assert_eq!(split.priv_impl.as_bytes(), other.priv_impl.as_bytes());
        assert!(!split.summary.priv_changed(&other.summary));
    }
    Ok(())
}

#[test]
fn upstream_fetch_and_resolution_are_api_only() {
    let items = [visible(1, b"private", PrivateImpl), visible(2, b"public", PublicApi)];
    let split = match CrateShardSplit::build_in(&items, &[], Global) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    let summary = &split.summary;
    let mut mounts = ShardMountSet::new_in(Global);
    let mut requests = Vec::new_in(Global);
    let mount = match mounts
        .mount_upstream_api(summary, |id| {
            assert_ne!(id, summary.priv_digest);
            assert_eq!(id, summary.api_digest);
            requests.push(id);
            Some(split.api.as_bytes())
        }) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    assert_eq!(requests.as_slice(), &[summary.api_digest]);
    assert_eq!(mounts.api_mount_count(), 1);
    let public = match mounts.resolve(&dependency(summary.api_digest, 2)) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    assert_eq!(public, MountedItemRef { mount, local: LocalShardId(0) });
    let Some(item) = mounts.item(public) else {
        panic!("missing item");
    };
    assert_eq!(item, items[1].item);
    assert!(split.api.as_bytes().as_ptr_range().contains(&item.payload.as_ptr()));
    assert_eq!(
        mounts.resolve(&dependency(summary.api_digest, 1)),
        Err(ShardError::MissingItem(ItemKey(1)))
    );
    assert_eq!(
        mounts.resolve(&dependency(summary.priv_digest, 1)),
        Err(ShardError::MissingShard(summary.priv_digest))
    );
}

#[test]
fn api_mount_rejects_other_contracts_and_wrong_digests_before_insertion() -> Result<(), ShardError> {
    let split = CrateShardSplit::build_in(&[], &[], Global)?;
    let sealed = SealedShardBuf::new_in(&[], &[], Global)?;
    let raw = ShardSetBuilder::new_in(Global).finish()?;
    let mut mounts = ShardMountSet::new_in(Global);
    let actual = split.summary.api_digest;
    let expected = split.summary.priv_digest;
    assert_ne!(expected, actual);
    let contract = ShardError::Frame(WorldFormatError::Invalid("BZEX01 store bundle contract"));
    for bytes in [split.priv_impl.as_bytes(), sealed.as_bytes(), raw.shards()[0].as_bytes()] {
        assert_eq!(ApiShardView::from_bytes(bytes).err(), Some(contract));
        assert_eq!(mounts.mount_api_bytes(actual, bytes), Err(contract));
    }
    assert_eq!(PrivShardView::from_bytes(split.api.as_bytes()).err(), Some(contract));
    let mismatch = ShardError::DigestMismatch { expected, actual };
    assert_eq!(mounts.mount_api(expected, split.api.view()), Err(mismatch));
    assert_eq!(mounts.mount_api_bytes(expected, split.api.as_bytes()), Err(mismatch));
    let aliased = CrateApiSummary { api_digest: expected, ..split.summary };
    assert_eq!(
        mounts.mount_upstream_api(&aliased, |_| panic!("requested a private digest")),
        Err(ShardError::AliasedDigests)
    );
    assert_eq!(
        mounts.mount_upstream_api(&split.summary, |_| None),
        Err(ShardError::MissingShard(actual))
    );
    assert_eq!(
        mounts.mount_upstream_api(&split.summary, |_| Some(split.priv_impl.as_bytes())),
        Err(contract)
    );
    let wrong_count = CrateApiSummary { api_item_count: 1, ..split.summary };
    assert_eq!(
        mounts.mount_upstream_api(&wrong_count, |_| Some(split.api.as_bytes())),
        Err(ShardError::ApiCountMismatch { expected: 1, actual: 0 })
    );
    assert_eq!(mounts.api_mount_count(), 0);
    assert_eq!(mounts.mount_api_bytes(actual, split.api.as_bytes()), Ok(MountId(0)));
    Ok(())
}

#[test]
fn split_rejects_duplicate_inputs_and_resealed_corrupt_tables() {
    for (a, b) in [(PublicApi, PublicApi), (PrivateImpl, PrivateImpl), (PublicApi, PrivateImpl)] {
        let duplicate = [visible(1, b"x", a), visible(1, b"y", b)];
        assert_eq!(
            CrateShardSplit::build_in(&duplicate, &[], Global).err(),
            Some(ShardError::DuplicateItem(ItemKey(1)))
        );
    }
    let items = [visible(1, b"a", PublicApi), visible(2, b"b", PublicApi)];
    let imports = [
        dependency(ContentId([1; 32]), 1),
        ShardImportEntry { local_slot: 8, ..dependency(ContentId([2; 32]), 2) },
    ];
    let repeated = [imports[0], imports[1], imports[0]];
    assert_eq!(
        CrateShardSplit::build_in(&items, &repeated, Global).err(),
        Some(ShardError::DuplicateImport)
    );
    let split = match CrateShardSplit::build_in(&items, &imports, Global) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    let bytes = split.api.as_bytes();
    let mut bad = bytes.to_vec_in(Global);
    bad[bytes.len() - 1] ^= 1;
    assert_eq!(seal_frame(&mut bad, CONTRACT_API_SHARD), Ok(()));
    assert_eq!(ApiShardView::from_bytes(&bad).err(), Some(ShardError::Checksum));

    let rows = match usize::try_from(split.api.view().header().delta_table_off) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    bad.copy_from_slice(bytes);
    let body = &mut bad[FRAME_LEN..];
    let second = HEADER + (rows - HEADER) / 2;
    body.copy_within(HEADER..second, second);
    let hash = checksum(body);
    body[32..HEADER].copy_from_slice(&hash);
    assert_eq!(seal_frame(&mut bad, CONTRACT_API_SHARD), Ok(()));
    assert_eq!(ApiShardView::from_bytes(&bad).err(), Some(ShardError::DuplicateImport));

    for (offset, value, error) in [
        (rows, 2, ShardError::UnsortedKeys),
        (rows, 3, ShardError::UnsortedKeys),
        (HEADER, 3, ShardError::UnsortedImports),
    ] {
        bad.copy_from_slice(bytes);
        let body = &mut bad[FRAME_LEN..];
        body[offset] = value;
        let hash = checksum(body);
        body[32..HEADER].copy_from_slice(&hash);
        assert_eq!(seal_frame(&mut bad, CONTRACT_API_SHARD), Ok(()));
        assert_eq!(ApiShardView::from_bytes(&bad).err(), Some(error));
    }
    bad.copy_from_slice(bytes);
    assert_eq!(seal_frame(&mut bad, CONTRACT_PRIV_SHARD), Ok(()));
    assert_eq!(PrivShardView::from_bytes(&bad).err(), Some(ShardError::HeaderBounds));
}

#[test]
fn sealed_shard_rejects_a_resealed_partial_import_row() {
    let empty = match SealedShardBuf::new_in(&[], &[], Global) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    let mut bytes = empty.as_bytes().to_vec_in(Global);
    bytes.push(0);
    let body = &mut bytes[FRAME_LEN..];
    let Ok(len) = u32::try_from(body.len()) else { panic!("body too large") };
    let end = len.to_le_bytes();
    // With no items, the row offset, payload offset and length all equal the end.
    for offset in [20, 24, 28] {
        body[offset..offset + 4].copy_from_slice(&end);
    }
    let hash = checksum(body);
    body[32..HEADER].copy_from_slice(&hash);
    assert_eq!(seal_frame(&mut bytes, SEALED_TAG), Ok(()));
    assert_eq!(SealedShardView::from_bytes(&bytes).err(), Some(ShardError::HeaderBounds));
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
    match builder.finish() {
        Ok(set) => set,
        Err(err) => panic!("unexpected error: {err:?}"),
    }
}

#[test]
fn shard_images_ignore_crate_partition_and_rewrite_only_the_edited_shard() {
    for (items, count) in [(0, 1), (256, 1), (257, 2), (513, 4), (51_717, 256)] {
        assert_eq!(shard_count_for_items(items), count);
    }

    let mega = fixture(1, false);
    let mut tiny = fixture(100, false);
    let count = shard_count_for_items(10_000);
    assert_eq!(Ok(mega.shards().len()), usize::try_from(count));
    assert_eq!(tiny.shards().len(), mega.shards().len());
    let mut original = Vec::new_in(Global);
    for (i, shard) in mega.shards().iter().enumerate() {
        let bytes = shard.as_bytes();
        assert_eq!(&bytes[..6], &MANIFEST_MAGIC);
        assert_eq!(bytes, tiny.shards()[i].as_bytes());
        original.push(tiny.shards()[i].as_bytes().as_ptr());
        let view = match ItemShardView::from_bytes(bytes) {
            Ok(value) => value,
            Err(err) => panic!("unexpected error: {err:?}"),
        };
        assert_eq!(view.as_bytes().as_ptr(), bytes.as_ptr());
        assert_eq!(view.as_bytes(), bytes);
        assert_eq!(usize::try_from(view.header().shard_index), Ok(i));
        assert_eq!(view.header().shard_count, count);
        // A partitioner returning shard zero would also produce identical images.
        assert!(view.header().item_count > 0);
    }
    let mut digests = Vec::new_in(Global);
    for n in 0..10_000 {
        let key = ItemKey(n);
        let idx = match usize::try_from(shard_index_for_key(key, count).0) {
            Ok(value) => value,
            Err(err) => panic!("unexpected error: {err:?}"),
        };
        let Some(row) = mega.shards()[idx].view().lookup_item(key) else {
            panic!("missing row");
        };
        assert_eq!(row.key, key);
        assert_eq!(row.content_hash, n + 1);
        let expected: &[u8] = if n % 2 == 0 { b"even" } else { b"odd" };
        assert_eq!(row.payload, expected);
        digests.push((key, if key == EDIT { NEW_HASH } else { n + 1 }));
    }

    let plan = match mega.manifest().single_edit(EDIT, NEW_HASH) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    let dirty = shard_index_for_key(EDIT, count);
    assert_eq!(plan.dirty_shards.as_slice(), &[dirty]);
    assert_eq!(plan.changed_items.as_slice(), &[EDIT]);
    assert!(plan.added_items.is_empty() && plan.removed_items.is_empty());
    let full = match mega.manifest().diff(&digests) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    assert_eq!(full.dirty_shards, plan.dirty_shards);
    assert_eq!(full.changed_items, plan.changed_items);
    let index = match usize::try_from(dirty.0) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    let before = mega.shards()[index].view();
    let replacement = match before.rewrite_item_in(EDIT, NEW_HASH, REPLACEMENT, Global) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    assert_ne!(replacement.as_bytes(), before.as_bytes());
    let fresh = fixture(1, true);
    assert_eq!(tiny.rewrite_item(EDIT, NEW_HASH, REPLACEMENT), Ok(dirty));
    assert!(matches!(tiny.manifest().diff(&digests), Ok(plan) if plan.dirty_shards.is_empty()));
    let mut queued = Vec::new_in(Global);
    if let Err(err) = tiny.enqueue_dirty(&plan, |id, bytes| {
        assert!(core::ptr::eq(bytes, tiny.shards()[index].as_bytes()));
        queued.push(id);
        Ok::<(), ()>(())
    }) {
        panic!("unexpected error: {err:?}");
    }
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
fn reopen_preserves_a_sparse_partition_and_rejects_invalid_frames() {
    let mut builder = ShardSetBuilder::new_in(Global);
    for n in 0..257 {
        builder.push_item(ItemKey(n), n, b"old");
    }
    let mut set = match builder.finish() {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    let remaining = [(ItemKey(0), 0)];
    let plan = match set.manifest().diff(&remaining) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    assert_eq!(set.apply_delta(&plan, &[]), Ok(()));
    // A cold build would collapse the empty partition.
    assert_eq!(shard_count_for_items(remaining.len()), 1);
    let frames = [set.shards()[0].as_bytes(), set.shards()[1].as_bytes()];
    let reopened = match ShardSet::from_existing_shards_in(&[frames[1], frames[0]], Global) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    assert_eq!(reopened.manifest().shard_count(), 2);
    assert!(matches!(reopened.manifest().diff(&remaining), Ok(plan) if plan.dirty_shards.is_empty()));
    for (shard, frame) in reopened.shards().iter().zip(frames) {
        assert_eq!(shard.as_bytes(), frame);
        assert_ne!(shard.as_bytes().as_ptr(), frame.as_ptr());
    }

    let Ok(index) = usize::try_from(shard_index_for_key(ItemKey(0), 2).0) else {
        panic!("invalid shard index");
    };
    let occupied = frames[index];
    for invalid in [&[][..], &[occupied][..], &[occupied, occupied][..]] {
        assert!(matches!(
            ShardSet::from_existing_shards_in(invalid, Global),
            Err(ShardError::InvalidPartition { .. })
        ));
    }
    let torn = &frames[1][..frames[1].len() - 1];
    assert!(matches!(
        ShardSet::from_existing_shards_in(&[frames[0], torn], Global),
        Err(ShardError::Frame(_))
    ));
}

#[test]
fn mixed_delta_matches_a_fresh_build_and_only_queues_dirty_frames() {
    let mut before = ShardSetBuilder::new_in(Global);
    let mut after = ShardSetBuilder::new_in(Global);
    let mut digests = Vec::new_in(Global);
    let key_in = |start: u128, id| {
        match (start..start + 513).map(ItemKey).find(|&key| shard_index_for_key(key, 4) == id) {
            Some(key) => key,
            None => panic!("missing shard key"),
        }
    };
    let removed = key_in(0, ShardId(0));
    let edit =
        ShardItem { key: key_in(0, ShardId(1)), content_hash: NEW_HASH, payload: REPLACEMENT };
    let add = ShardItem { key: key_in(513, ShardId(0)), content_hash: 77, payload: b"new" };
    for n in 0..513 {
        let key = ItemKey(n);
        before.push_item(key, n, b"old");
        if key != removed && key != edit.key {
            after.push_item(key, n, b"old");
            digests.push((key, n));
        }
    }
    for item in [edit, add] {
        after.push_item(item.key, item.content_hash, item.payload);
        digests.push((item.key, item.content_hash));
    }
    let before = match before.finish() {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    let after = match after.finish() {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    let mut frames = Vec::new_in(Global);
    for shard in before.shards() {
        frames.push(shard.as_bytes());
    }
    let mut set = match ShardSet::from_existing_shards_in(&frames, Global) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    let mut plan = match set.manifest().diff(&digests) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    assert_eq!(plan.dirty_shards.as_slice(), &[ShardId(0), ShardId(1)]);
    assert_eq!(plan.removed_items.as_slice(), &[removed]);
    assert_eq!(plan.changed_items.as_slice(), &[edit.key]);
    assert_eq!(plan.added_items.as_slice(), &[add.key]);
    for (provided, missing) in [(add, edit), (edit, add)] {
        assert_eq!(
            set.apply_delta(&plan, &[provided]),
            Err(ShardError::MissingUpsert(missing.key))
        );
        for (shard, original) in set.shards().iter().zip(&frames) {
            assert_eq!(shard.as_bytes(), *original);
        }
        let retry = match set.manifest().diff(&digests) {
            Ok(value) => value,
            Err(err) => panic!("unexpected error: {err:?}"),
        };
        assert_eq!(retry.removed_items, plan.removed_items);
        assert_eq!(retry.changed_items, plan.changed_items);
        assert_eq!(retry.added_items, plan.added_items);
    }
    assert_eq!(plan.dirty_shards.pop(), Some(ShardId(1)));
    assert_eq!(set.apply_delta(&plan, &[add, edit]), Err(ShardError::InvalidDelta));
    plan.dirty_shards.push(ShardId(1));
    assert_eq!(set.apply_delta(&plan, &[add, edit, add]), Err(ShardError::DuplicateItem(add.key)));
    let clean = [2, 3].map(|i| set.shards()[i].as_bytes().as_ptr());
    assert_eq!(set.apply_delta(&plan, &[add, edit]), Ok(()));
    assert_eq!(clean, [2, 3].map(|i| set.shards()[i].as_bytes().as_ptr()));
    assert!(matches!(set.manifest().diff(&digests), Ok(plan) if plan.dirty_shards.is_empty()));
    assert!(matches!(set.manifest().single_edit(add.key, add.content_hash), Ok(plan) if plan.dirty_shards.is_empty()));
    assert!(matches!(set.manifest().single_edit(removed, 0), Err(ShardError::MissingItem(_))));
    for (i, shard) in set.shards().iter().enumerate() {
        assert_eq!(shard.as_bytes(), after.shards()[i].as_bytes());
        assert_eq!(shard.as_bytes() != frames[i], i < 2);
    }
    let mut queued = Vec::new_in(Global);
    if let Err(err) = set.enqueue_dirty(&plan, |id, bytes| {
        assert_eq!(set.shard_bytes(id), Some(bytes));
        assert_eq!(&bytes[..6], &MANIFEST_MAGIC);
        let view = match ItemShardView::from_bytes(bytes) {
            Ok(view) => view,
            Err(err) => panic!("unexpected error: {err:?}"),
        };
        assert_eq!(view.header().shard_index, id.0);
        queued.push(id);
        Ok::<(), ()>(())
    }) {
        panic!("unexpected error: {err:?}");
    }
    assert_eq!(queued, plan.dirty_shards);
}

#[test]
fn manifest_diff_classifies_changes_and_refuses_ambiguous_keys() -> Result<(), ShardError> {
    let empty = ShardSetBuilder::new_in(Global).finish()?;
    assert_eq!(empty.shards().len(), 1);
    let view = ItemShardView::from_bytes(empty.shards()[0].as_bytes())?;
    assert_eq!(view.lookup_item(ItemKey(0)), None);
    assert!(matches!(
        view.rewrite_item_in(ItemKey(0), 0, b"", Global),
        Err(ShardError::MissingItem(ItemKey(0)))
    ));
    let mut builder = ShardSetBuilder::new_in(Global);
    for n in 0..3 {
        builder.push_item(ItemKey(n), n, b"");
    }
    let set = builder.finish()?;
    let manifest = set.manifest();
    assert!(manifest.single_edit(ItemKey(0), 0)?.dirty_shards.is_empty());
    assert!(matches!(
        manifest.single_edit(ItemKey(4), 1),
        Err(ShardError::MissingItem(ItemKey(4)))
    ));
    let delta = manifest.diff(&[(ItemKey(3), 3), (ItemKey(2), 2), (ItemKey(0), 5)])?;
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
    Ok(())
}

#[test]
fn shard_rejects_torn_bytes_bad_digests_and_authenticated_out_of_order_keys() {
    let mut builder = ShardSetBuilder::new_in(Global);
    builder.push_item(ItemKey(1), 1, b"a");
    builder.push_item(ItemKey(2), 2, b"bc");
    let set = match builder.finish() {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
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
    assert_eq!(seal_frame(&mut bad, TAG), Ok(()));
    assert!(matches!(ItemShardView::from_bytes(&bad), Err(ShardError::Checksum)));

    // Re-sign both layers so each structural check has to catch its own fault.
    for (offset, value, error) in [
        (0, 0, ShardError::Magic),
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
        assert_eq!(seal_frame(&mut bad, TAG), Ok(()));
        assert_eq!(ItemShardView::from_bytes(&bad).err(), Some(error));
    }
    bad.copy_from_slice(bytes);
    let body = &mut bad[FRAME_LEN..];
    let wrong = shard_index_for_key(ItemKey(1), 2).0 ^ 1;
    body[8..12].copy_from_slice(&wrong.to_le_bytes());
    body[12..16].copy_from_slice(&2_u32.to_le_bytes());
    let hash = checksum(body);
    body[32..HEADER].copy_from_slice(&hash);
    assert_eq!(seal_frame(&mut bad, TAG), Ok(()));
    assert_eq!(ItemShardView::from_bytes(&bad).err(), Some(ShardError::WrongShard(ItemKey(1))));
}

#[test]
fn sealed_length_overflow_is_rejected_before_copying_payloads() {
    // Repeated borrows represent four GiB without allocating a large image.
    const PAYLOAD: &[u8] = &[0; 65_536];
    let mut items = Vec::with_capacity_in(65_536, Global);
    for i in 0..65_536 {
        items.push(ShardItem { key: ItemKey(i), content_hash: i, payload: PAYLOAD });
    }
    assert_eq!(SealedShardBuf::new_in(&items, &[], Global).err(), Some(ShardError::Overflow));
}

#[test]
fn portable_std_directory_binds_scope_and_rejects_torn_or_ambiguous_rows() {
    let scope = ContentId([1; 32]);
    let id = ContentId([2; 32]);
    let generation = ContentId([3; 32]);
    let image = match SealedShardBuf::new_in(
        &[ShardItem { key: ItemKey(1), content_hash: 42, payload: b"std" }],
        &[],
        Global,
    ) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    let row = (id, generation, image.as_bytes());
    assert_eq!(ToolchainShard::encode(scope, &[]), Err(ShardError::HeaderBounds));
    assert_eq!(
        ToolchainShard::encode(scope, &[(id, generation, &[])]),
        Err(ShardError::PayloadBounds)
    );
    assert_eq!(ToolchainShard::encode(scope, &[row, row]), Err(ShardError::UnsortedKeys));
    let bytes = match ToolchainShard::encode(scope, &[row]) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    assert!(bytes.starts_with(&MANIFEST_MAGIC));
    let index = match ToolchainShard::open(&bytes, scope) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    let Some((stored, range)) = index.lookup(id) else {
        panic!("missing directory entry");
    };
    assert_eq!(stored, generation);
    assert_eq!(&bytes[range.clone()], image.as_bytes());
    assert_eq!(index.lookup(generation), None);
    let view = match SealedShardView::from_bytes(&bytes[range.clone()]) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    let mut mounts = ShardMountSet::new_in(Global);
    let mount = match mounts.mount(id, view) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    let reference = match mounts.resolve(&dependency(id, 1)) {
        Ok(value) => value,
        Err(err) => panic!("unexpected error: {err:?}"),
    };
    assert_eq!(reference.mount, mount);
    let Some(first) = mounts.item(reference) else { panic!("missing mounted item") };
    let payload = first.payload;
    assert_eq!(payload, b"std");
    assert!(bytes[range.clone()].as_ptr_range().contains(&payload.as_ptr()));
    assert_eq!(mounts.mount(id, view), Err(ShardError::DuplicateShard(id)));
    let Some(again) = mounts.item(reference) else { panic!("mounted item disappeared") };
    assert!(core::ptr::eq(again.payload, payload));
    assert!(matches!(ToolchainShard::open(&bytes, id), Err(ShardError::DigestMismatch { .. })));
    for offset in [0, 24, range.start - 1, range.start, range.end - 1] {
        let mut bad = bytes.clone();
        bad[offset] ^= 1;
        assert!(ToolchainShard::open(&bad, scope).is_err());
    }
    assert!(ToolchainShard::open(&bytes[..bytes.len() - 1], scope).is_err());
    let mut invalid = bytes.clone();
    invalid[range.start - 4..range.start].fill(0xff);
    assert_eq!(seal_frame(&mut invalid, ToolchainShard::CONTRACT), Ok(()));
    assert!(matches!(ToolchainShard::open(&invalid, scope), Err(ShardError::PayloadBounds)));

    // The reader must enforce ordering even when the outer digest is valid.
    let mut repeated = bytes.clone();
    repeated.extend_from_slice(&bytes[FRAME_LEN + scope.0.len()..]);
    assert_eq!(seal_frame(&mut repeated, ToolchainShard::CONTRACT), Ok(()));
    assert!(matches!(ToolchainShard::open(&repeated, scope), Err(ShardError::UnsortedKeys)));
}

#[test]
fn registry_feature_sets_targets_and_compilers_use_disjoint_addresses() {
    let mut ids = alloc::collections::BTreeSet::new();
    for triple in ["aarch64-apple-darwin", "x86_64-unknown-linux-gnu"] {
        for compiler in [1, 2] {
            for features in ["default", "default,simd", "simd"] {
                let key = GlobalShardKey {
                    target_triple_hash: target_triple_hash(triple),
                    cfg_hash: ContentId::of("test registry features", features.as_bytes())
                        .fingerprint()
                        .0,
                    semantic_producer_id: compiler,
                    ..global_key(b"registry/regex-1")
                };
                assert!(ids.insert(key.store_id()));
            }
        }
    }
}
