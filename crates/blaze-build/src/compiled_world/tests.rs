mod dense;
mod scheduler;
mod shards;

use std::alloc::Global;

use blaze_ids::ContentId;
use blaze_sim::Config;
use blaze_typeck::ItemKey;

use super::*;

#[test]
fn item_keys_are_the_first_sixteen_content_bytes_in_little_endian_order() {
    let mut id = ContentId([0xff; 32]);
    id.0[..16].copy_from_slice(b"0123456789abcdef");
    let key = item_key_from_content_id(id);
    assert_eq!(key, ItemKey(0x6665_6463_6261_3938_3736_3534_3332_3130));
    id.0[16..].fill(0);
    assert_eq!(content_id_from_item_key(key).0, id.0);
}

fn outline(key: u128) -> OutlineRow {
    OutlineRow {
        item_key: key,
        content_hash: !key,
        file_id: 7,
        parent_item: u32::MAX,
        span_start: 0x1234,
        span_len: 37,
        kind: 4,
        flags: 0x100,
    }
}

#[test]
fn refused_builder_growth_releases_all_columns() {
    let events = blaze_own::testing::every_failure(&Global, |alloc| {
        let mut builder = CompiledWorldBuilder::new_in(alloc);
        builder.push_outline(outline(17))?;
        builder.push_head(HeadRow::default(), b"head")?;
        let id = builder.push_checked_body(CheckedBodyRow::default(), b"body", &[], &[], &[], &[])?;
        builder.push_air(AirRow::default(), b"air", &[id])?;
        builder.view()?;
        let image = builder.finish_in(alloc)?;
        assert_eq!(image.view().fn_emit_view(id).unwrap().air_bytes, b"air");
        Ok::<(), WorldFormatError>(())
    }).unwrap();
    assert!(events > 0);
}

#[test]
fn live_stages_borrow_columns_and_refresh_the_index_after_new_outlines() {
    let mut builder = CompiledWorldBuilder::new_in(Global);
    let first = builder.push_outline(outline(17)).unwrap();
    let rows = builder.view().unwrap().outlines().as_bytes().as_ptr();
    builder.push_head(HeadRow::default(), b"head").unwrap();
    let stage = builder.view().unwrap();
    assert_eq!(stage.outlines().as_bytes().as_ptr(), rows);
    assert_eq!(stage.lookup_item(ItemKey(17)), Some(first));
    assert_eq!(stage.head_bytes(first).unwrap(), b"head");

    let second = builder.push_outline(outline(19)).unwrap();
    assert_eq!(builder.view().unwrap().lookup_item(ItemKey(19)), Some(second));
    let image = builder.finish_in(Global).unwrap();
    let mapped = CompiledWorldView::from_bytes(image.as_bytes()).unwrap();
    assert_eq!(mapped.lookup_item(ItemKey(19)), Some(second));
    assert_eq!(mapped.head_bytes(first).unwrap(), b"head");
}

/// The refinement: after reopening, every key still maps to its insertion ordinal.
#[test]
fn embedded_index_round_trips_sparse_keys_and_rejects_misses() {
    blaze_sim::check(Config::cases(64), |tape| {
        let count = tape.int_in(0_u32..=129, "outline count");
        let salt = u128::from(tape.below(u64::MAX, "key suffix"));
        let mut builder = CompiledWorldBuilder::new_in(Global);
        for i in 0..count {
            let row = outline((u128::from(i) << 96) | salt);
            assert_eq!(builder.push_outline(row).unwrap(), WorldItemId(i));
        }
        let image = builder.finish_in(Global).unwrap();
        let view = CompiledWorldView::from_bytes(image.as_bytes()).unwrap();
        for i in 0..count {
            let key = (u128::from(i) << 96) | salt;
            assert_eq!(view.lookup_item(ItemKey(key)), Some(WorldItemId(i)));
            assert_eq!(view.outline(WorldItemId(i)), Some(outline(key)));
        }
        assert_eq!(view.lookup_item(ItemKey((u128::from(count) << 96) | salt)), None);
        assert_eq!(view.outline(WorldItemId(count)), None);
    });
}

const CALL: CalleeRefRow = CalleeRefRow { target_fn: 0, site_expr: 0x1234, kind: 3, flags: 4 };
const TAG: [u8; 8] = *b"BZWRLD01";

fn world() -> CompiledWorldBuf<Global> {
    let mut builder = CompiledWorldBuilder::new_in(Global);
    for i in 0..5_u32 {
        builder.push_outline(outline(u128::from(i))).unwrap();
        builder
            .push_name(NameRow {
                item_id: i,
                path_hash: u128::MAX - u128::from(i),
                dense_target: i,
                ..NameRow::default()
            })
            .unwrap();
        builder
            .push_head(
                HeadRow { item_id: i, generics_count: i, ..HeadRow::default() },
                &i.to_le_bytes(),
            )
            .unwrap();
    }
    let adt = builder
        .push_adt(AdtRow { item_id: 2, layout_hash: u128::MAX, ..AdtRow::default() })
        .unwrap();
    let opaque = builder
        .push_opaque(OpaqueRow { item_id: 3, owner_fn: 1, ..OpaqueRow::default() }, b"hidden")
        .unwrap();
    let value = builder
        .push_const(ConstRow { item_id: 4, value_hash: 99, ..ConstRow::default() }, b"value")
        .unwrap();

    // A nonempty first function forces every slice in the second to have a nonzero start.
    for i in 0..2 {
        let call = CalleeRefRow { site_expr: i, ..CALL };
        let row =
            CheckedBodyRow { fn_item: i, body_hash: !u128::from(i), ..CheckedBodyRow::default() };
        let body = if i == 0 { &b"first"[..] } else { &b"second"[..] };
        builder.push_checked_body(row, body, &[adt], &[call, CALL], &[opaque], &[value]).unwrap();
        let air = AirRow { fn_id: i, stage_flags: 0x101, ..AirRow::default() };
        builder.push_air(air, &i.to_le_bytes(), &[WorldFnId(0)]).unwrap();
    }
    builder.finish_in(Global).unwrap()
}

#[test]
fn emit_reads_the_same_rows_and_payloads_directly_from_unaligned_bytes() {
    let cold = world();
    let mut storage = Vec::new_in(Global);
    storage.push(0);
    storage.extend_from_slice(cold.as_bytes());
    let bytes = &storage[1..];
    assert_eq!(&bytes[..6], b"BZEX01");
    let warm = CompiledWorldView::from_bytes(bytes).unwrap();
    assert_eq!(warm.as_bytes(), world().as_bytes());
    assert!(core::ptr::eq(warm.as_bytes(), bytes));

    let item = warm.lookup_item(ItemKey(1)).unwrap();
    assert_eq!(warm.name(item).unwrap().path_hash, u128::MAX - 1);
    assert_eq!(warm.head(item).unwrap().generics_count, 1);
    assert_eq!(warm.head_bytes(item).unwrap(), 1_u32.to_le_bytes());
    let id = WorldFnId(1);
    let emit = warm.fn_emit_view(id).unwrap();
    assert_eq!(cold.view().checked_body(id), Some(emit.checked));
    assert_eq!(cold.view().air_body(id), Some(emit.air));
    assert_eq!(emit.checked.fn_item, item.0);
    assert_eq!(emit.checked.body_hash, u128::MAX - 1);
    assert_eq!(emit.air.stage_flags, 0x101);
    assert_eq!(emit.body_bytes, b"second");
    assert_eq!(emit.air_bytes, 1_u32.to_le_bytes());
    assert!(bytes.as_ptr_range().contains(&emit.body_bytes.as_ptr()));
    assert!(bytes.as_ptr_range().contains(&emit.air_bytes.as_ptr()));

    let adt = emit.adts.get(0).unwrap();
    assert_eq!(warm.adt(adt).unwrap().layout_hash, u128::MAX);
    assert_eq!(emit.adts.get(1), None);
    assert_eq!(emit.callees.get(0).unwrap().site_expr, 1);
    assert_eq!(emit.callees.get(1), Some(CALL));
    assert_eq!(emit.callees.get(2), None);
    let opaque = emit.opaques.get(0).unwrap();
    assert_eq!(warm.opaque(opaque).unwrap().owner_fn, 1);
    assert_eq!(warm.opaque_bytes(opaque).unwrap(), b"hidden");
    let value = emit.consts.get(0).unwrap();
    assert_eq!(warm.const_entry(value).unwrap().value_hash, 99);
    assert_eq!(warm.const_bytes(value).unwrap(), b"value");
    assert_eq!(emit.air_deps.get(0), Some(WorldFnId(0)));
    assert!(warm.fn_emit_view(WorldFnId(2)).is_none());
}

#[test]
fn rejects_torn_frames_bad_magic_root_and_payload_corruption() {
    let image = world();
    let bytes = image.as_bytes();
    for end in 0..bytes.len() {
        assert!(CompiledWorldView::from_bytes(&bytes[..end]).is_err(), "accepted {end} bytes");
    }
    let mut changed = bytes.to_vec_in(Global);
    for at in [0, 5, 24, FRAME_LEN, bytes.len() - 1] {
        changed[at] ^= 1;
        assert!(CompiledWorldView::from_bytes(&changed).is_err(), "accepted corruption at {at}");
        changed[at] ^= 1;
    }
    changed.push(0);
    assert!(CompiledWorldView::from_bytes(&changed).is_err());
}

/// The oracle must also reject a malformed producer that computed valid checksums.
#[test]
fn the_oracle_catches_resealed_directory_and_index_damage() {
    let mut builder = CompiledWorldBuilder::new_in(Global);
    builder.push_outline(outline(17)).unwrap();
    let image = builder.finish_in(Global).unwrap();
    let original = image.as_bytes();
    const INDEX_COUNT: usize = FRAME_LEN + 13 * 4;
    // For one outline the only nonempty sections are the 52-byte row and two index slots.
    const ROW: usize = FRAME_LEN + 15 * 4;
    const INDEX: usize = ROW + 52;
    assert_eq!(original.len(), INDEX + 8);
    assert_eq!(original[ROW..ROW + 16], 17_u128.to_le_bytes());
    assert_eq!(original[ROW + 48..INDEX], [4, 0, 0, 1]);

    let mut changed = original.to_vec_in(Global);
    changed[INDEX..].fill(0xff);
    assert!(matches!(
        CompiledWorldView::from_bytes(&changed),
        Err(WorldFormatError::ChecksumMismatch)
    ));
    seal_frame(&mut changed, TAG).unwrap();
    assert!(matches!(CompiledWorldView::from_bytes(&changed), Err(WorldFormatError::Invalid(_))));

    changed.copy_from_slice(original);
    changed[INDEX_COUNT..INDEX_COUNT + 4].copy_from_slice(&3_u32.to_le_bytes());
    changed.extend_from_slice(&u32::MAX.to_le_bytes());
    seal_frame(&mut changed, TAG).unwrap();
    assert!(CompiledWorldView::from_bytes(&changed).is_err());

    let mut changed = original.to_vec_in(Global);
    seal_frame(&mut changed, *b"BZWRLD00").unwrap();
    assert!(CompiledWorldView::from_bytes(&changed).is_err());
    changed[FRAME_LEN..FRAME_LEN + 4].fill(0xff);
    seal_frame(&mut changed, TAG).unwrap();
    assert!(CompiledWorldView::from_bytes(&changed).is_err());
}

#[test]
fn reopening_refuses_invalid_spans_and_dangling_targets_in_each_edge_column() {
    let image = world();
    let bytes = image.as_bytes();
    let view = image.view();
    let emit = view.fn_emit_view(WorldFnId(1)).unwrap();
    // Pin the first byte of each u32 offset in the v1 wire format.
    for (column, field) in [
        (view.heads().as_bytes(), 8),
        (view.opaques().as_bytes(), 8),
        (view.consts().as_bytes(), 4),
        (view.checked_bodies().as_bytes(), 4),
        (view.checked_bodies().as_bytes(), 36),
        (view.air_bodies().as_bytes(), 8),
        (view.air_bodies().as_bytes(), 16),
        (emit.adts.as_bytes(), 0),
        (emit.callees.as_bytes(), 0),
        (emit.opaques.as_bytes(), 0),
        (emit.consts.as_bytes(), 0),
        (emit.air_deps.as_bytes(), 0),
    ] {
        let offset = column.as_ptr() as usize - bytes.as_ptr() as usize + field;
        let mut changed = bytes.to_vec_in(Global);
        changed[offset..offset + 4].fill(0xff);
        seal_frame(&mut changed, TAG).unwrap();
        assert!(
            CompiledWorldView::from_bytes(&changed).is_err(),
            "accepted invalid u32 at {offset}"
        );
    }
}

#[test]
fn duplicate_item_keys_cannot_alias_an_index_slot() {
    let mut builder = CompiledWorldBuilder::new_in(Global);
    builder.push_outline(outline(42)).unwrap();
    builder.push_outline(outline(42)).unwrap();
    // A failed lookup index build must never publish its partial contents.
    for _ in 0..2 {
        assert_eq!(builder.view().unwrap_err(), WorldFormatError::DuplicateItem(ItemKey(42)));
    }
    assert!(matches!(builder.finish_in(Global), Err(WorldFormatError::DuplicateItem(ItemKey(42)))));
}
