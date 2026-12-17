//! The read-back harness on hand-made records written at the layout's offsets: the leaves the
//! emitted code loads are the values written, in declaration order.

use alloc::alloc::Global;

use blaze_own::Alloc;
use blaze_typeck::{AdtKind, ItemKey, List, PNode, UintTy};

use super::read_back;
use crate::data::{DataAlloc, DataRecord, DataReloc, DataTarget};
use crate::layout::tests::{F, G, World, lay};
use crate::layout::{IntRepr, LayoutCx, Layouts, ReprAttrs};

fn record(allocs: Vec<(Vec<u8>, u8, Vec<DataReloc>)>) -> DataRecord<Global> {
    let mut v = Vec::new_in(Global);
    for (bytes, align, relocs) in allocs {
        v.push(DataAlloc { bytes: bytes.to_vec_in(Global), align, mutable: false, relocs: relocs.to_vec_in(Global) });
    }
    DataRecord { allocs: v }
}

fn put(bytes: &mut [u8], at: u64, value: u64, size: usize) {
    let Ok(at) = usize::try_from(at) else { panic!("offset too large") };
    bytes[at..at + size].copy_from_slice(&value.to_le_bytes()[..size]);
}

/// `struct Mixed { a: u8, b: u64, c: u16, d: bool }`: repr(Rust) reorders the fields; the leaves
/// come back in declaration order.
#[test]
fn a_reordered_struct_reads_back_by_declaration() {
    let mut w = World::default();
    let mut g = G::new();
    let mixed = w.def(
        AdtKind::Struct,
        0,
        &[&[F::Leaf(PNode::Uint(UintTy::U8)), F::Leaf(PNode::Uint(UintTy::U64)), F::Leaf(PNode::Uint(UintTy::U16)), F::Leaf(PNode::Bool)]],
        ReprAttrs::RUST,
    );
    let t = g.adt(mixed, &[]);
    let mut ls = Layouts::new_in(Global);
    let id = match lay(&w, &mut g, &mut ls, t) {
        Ok(id) => id,
        Err(err) => panic!("layout failed: {err:?}"),
    };
    let Ok(len) = usize::try_from(ls.get(id).size) else { panic!("layout too large") };
    let mut bytes = vec![0u8; len];
    for (i, (v, size)) in [(1u64, 1), (0x0102_0304_0506_0708, 8), (0xbeef, 2), (1, 1)].into_iter().enumerate() {
        let Ok(field) = u32::try_from(i) else { panic!("field index too large") };
        let Some(offset) = ls.field_offset(id, field) else { panic!("missing field {field}") };
        put(&mut bytes, offset, v, size);
    }
    assert_ne!(ls.field_offset(id, 1), Some(8), "the u64 is moved ahead of the u8 by repr(Rust)");
    let rec = record(vec![(bytes, ls.get(id).align, vec![])]);
    let mut cx = LayoutCx { ground: &mut g.t, facts: &w, scratch: Alloc::global() };
    let got = match read_back(t, &rec, &mut ls, &mut cx) {
        Ok(values) => values,
        Err(err) => panic!("read-back failed: {err:?}"),
    };
    assert_eq!(got, [1, 0x0102_0304_0506_0708, 0xbeef, 1]);
}

/// `#[repr(u8)] enum E { A = 3, B(u32) = 9, C }` and `[E::A, E::B(7), E::C]`: each element's
/// tag, then its variant's fields.
#[test]
fn an_array_of_a_tagged_enum_reads_tags_and_payloads() {
    let mut w = World::default();
    let mut g = G::new();
    let repr = ReprAttrs { int: Some(IntRepr::Unsigned(UintTy::U8)), ..ReprAttrs::RUST };
    let e = w.def(AdtKind::Enum, 0, &[&[], &[F::Leaf(PNode::Uint(UintTy::U32))], &[]], repr);
    w.def_mut(e).discrs = vec![Some(3), Some(9), None];
    let et = g.adt(e, &[]);
    let at = g.array(et, 3);
    let mut ls = Layouts::new_in(Global);
    let eid = match lay(&w, &mut g, &mut ls, et) {
        Ok(id) => id,
        Err(err) => panic!("layout failed: {err:?}"),
    };
    let aid = match lay(&w, &mut g, &mut ls, at) {
        Ok(id) => id,
        Err(err) => panic!("layout failed: {err:?}"),
    };
    let stride = ls.get(eid).size;
    let Ok(len) = usize::try_from(ls.get(aid).size) else { panic!("layout too large") };
    let mut bytes = vec![0u8; len];
    for v in [0u32, 1, 2] {
        let Some(tw) = ls.tag_write(eid, v) else { panic!("missing tag for variant {v}") };
        let Ok(value) = u64::try_from(tw.value) else { panic!("tag too large") };
        let Ok(size) = usize::try_from(tw.scalar.prim.size()) else { panic!("tag size too large") };
        put(&mut bytes, u64::from(v) * stride + tw.offset, value, size);
    }
    let Some(variant) = ls.variant(eid, 1) else { panic!("missing second variant") };
    let Some(payload) = ls.field_offset(variant, 0) else { panic!("missing payload") };
    put(&mut bytes, stride + payload, 7, 4);
    let rec = record(vec![(bytes, ls.get(aid).align, vec![])]);
    let mut cx = LayoutCx { ground: &mut g.t, facts: &w, scratch: Alloc::global() };
    let got = match read_back(at, &rec, &mut ls, &mut cx) {
        Ok(values) => values,
        Err(err) => panic!("read-back failed: {err:?}"),
    };
    assert_eq!(got, [3, 9, 7, 10], "tags 3, 9 (then B's 7), 10");
}

#[test]
fn high_tag_word_selects_the_payload() {
    let mut w = World::default();
    let mut g = G::new();
    let repr = ReprAttrs { int: Some(IntRepr::Unsigned(UintTy::U128)), ..ReprAttrs::RUST };
    let e = w.def(AdtKind::Enum, 0, &[&[], &[F::Leaf(PNode::Uint(UintTy::U8))]], repr);
    w.def_mut(e).discrs = vec![Some(0), Some(i128::MIN)];
    let ty = g.adt(e, &[]);
    let mut ls = Layouts::new_in(Global);
    let id = match lay(&w, &mut g, &mut ls, ty) {
        Ok(id) => id,
        Err(err) => panic!("layout failed: {err:?}"),
    };
    let Ok(len) = usize::try_from(ls.get(id).size) else { panic!("layout too large") };
    let mut bytes = vec![0u8; len];
    bytes[..16].copy_from_slice(&i128::MIN.to_le_bytes());
    let Some(variant) = ls.variant(id, 1) else { panic!("missing second variant") };
    let Some(payload) = ls.field_offset(variant, 0) else { panic!("missing payload") };
    put(&mut bytes, payload, 7, 1);
    let rec = record(vec![(bytes, ls.get(id).align, vec![])]);
    let mut cx = LayoutCx { ground: &mut g.t, facts: &w, scratch: Alloc::global() };
    let got = match read_back(ty, &rec, &mut ls, &mut cx) {
        Ok(values) => values,
        Err(err) => panic!("read-back failed: {err:?}"),
    };
    assert_eq!(got, [0, 1u64 << 63, 7]);
}

/// `&(u16, &[u8])` = `&(5, &[1, 2, 3])`: two relocations and a wide pointer.
#[test]
fn references_and_a_slice_are_followed() {
    let w = World::default();
    let mut g = G::new();
    let u8t = g.n(PNode::Uint(UintTy::U8));
    let u16t = g.n(PNode::Uint(UintTy::U16));
    let slice = g.n(PNode::Slice(u8t));
    let sref = g.r(slice);
    let tup = g.tuple(&[u16t, sref]);
    let t = g.r(tup);
    let mut ls = Layouts::new_in(Global);
    let tid = match lay(&w, &mut g, &mut ls, tup) {
        Ok(id) => id,
        Err(err) => panic!("layout failed: {err:?}"),
    };
    let Ok(len) = usize::try_from(ls.get(tid).size) else { panic!("layout too large") };
    let mut tb = vec![0u8; len];
    let Some(first) = ls.field_offset(tid, 0) else { panic!("missing first field") };
    put(&mut tb, first, 5, 2);
    let Some(wide) = ls.field_offset(tid, 1) else { panic!("missing wide field") };
    put(&mut tb, wide + 8, 3, 8);
    let Ok(offset) = u32::try_from(wide) else { panic!("relocation offset too large") };
    let rec = record(vec![
        (vec![0; 8], 3, vec![DataReloc { offset: 0, target: DataTarget::Local(1) }]),
        (tb, ls.get(tid).align, vec![DataReloc { offset, target: DataTarget::Local(2) }]),
        (vec![1, 2, 3], 0, vec![]),
    ]);
    let mut cx = LayoutCx { ground: &mut g.t, facts: &w, scratch: Alloc::global() };
    let got = match read_back(t, &rec, &mut ls, &mut cx) {
        Ok(values) => values,
        Err(err) => panic!("read-back failed: {err:?}"),
    };
    assert_eq!(got, [5, 3, 1, 2, 3]);
}

#[test]
fn a_relocation_free_wasm32_empty_slice_is_refused() {
    let w = World::default();
    let mut g = G::new();
    let byte = g.n(PNode::Uint(UintTy::U8));
    let slice = g.n(PNode::Slice(byte));
    let wide = g.r(slice);
    let mut ls = Layouts::with_ptr_bytes_in(4, Global);
    let mut cx = LayoutCx { ground: &mut g.t, facts: &w, scratch: Alloc::global() };
    // A non-null dangling address followed by a zero length, both u32.
    let rec = record(vec![(vec![1, 0, 0, 0, 0, 0, 0, 0], 2, vec![])]);
    assert!(matches!(read_back(wide, &rec, &mut ls, &mut cx),
        Err(super::ReadBackError::Refused { ty, .. }) if ty == wide));
}

#[test]
fn reads_must_fit_one_allocation_including_after_relocation() {
    let w = World::default();
    let mut g = G::new();
    let word = g.n(PNode::Uint(UintTy::U16));
    let reference = g.r(word);
    let slice = g.n(PNode::Slice(word));
    let wide = g.r(slice);
    let mut ls = Layouts::new_in(Global);
    let mut cx = LayoutCx { ground: &mut g.t, facts: &w, scratch: Alloc::global() };
    let local = DataReloc { offset: 0, target: DataTarget::Local(1) };
    let mut narrow = Layouts::with_ptr_bytes_in(4, Global);
    for len in [4, 8] {
        let rec = record(vec![(vec![0; len], 2, vec![local]), (vec![0; 2], 1, vec![])]);
        assert!(matches!(
            read_back(reference, &rec, &mut narrow, &mut cx),
            Err(super::ReadBackError::Refused { ty, .. }) if ty == reference
        ));
    }
    assert!(matches!(
        read_back(word, &record(vec![]), &mut ls, &mut cx),
        Err(super::ReadBackError::Data(crate::data::DataError::Empty))
    ));
    for (ty, rec) in [
        (word, record(vec![(vec![0], 0, vec![]), (vec![1], 0, vec![])])),
        (reference, record(vec![(vec![0; 8], 3, vec![])])),
        (reference, record(vec![
            (2u64.to_le_bytes().to_vec(), 3, vec![local]),
            (vec![0; 2], 1, vec![]),
            (vec![0; 2], 1, vec![]),
        ])),
    ] {
        assert!(matches!(read_back(ty, &rec, &mut ls, &mut cx), Err(super::ReadBackError::Record { .. })));
    }
    for n in [2, u64::MAX] {
        let mut bytes = vec![0; 16];
        put(&mut bytes, 8, n, 8);
        let rec = record(vec![(bytes, 3, vec![local]), (vec![0; 2], 1, vec![])]);
        assert!(matches!(read_back(wide, &rec, &mut ls, &mut cx),
            Err(super::ReadBackError::Record { .. } | super::ReadBackError::Refused { .. })));
    }
}

#[test]
fn a_trait_object_is_not_a_zero_sized_referent() {
    let w = World::default();
    let mut g = G::new();
    let principal = g.n(PNode::ExTrait(ItemKey(0x77), List::EMPTY));
    let Ok(predicates) = g.t.intern_list(&[principal]) else { panic!("cannot intern trait predicates") };
    let object = g.n(PNode::Dynamic(predicates));
    let reference = g.r(object);
    let mut ls = Layouts::new_in(Global);
    let mut cx = LayoutCx { ground: &mut g.t, facts: &w, scratch: Alloc::global() };
    let rec = record(vec![(vec![0; 16], 3, vec![])]);
    assert!(matches!(read_back(reference, &rec, &mut ls, &mut cx),
        Err(super::ReadBackError::Refused { ty, .. }) if ty == reference));
}

#[test]
fn a_slice_of_zero_sized_elements_only_reads_the_length() {
    let w = World::default();
    let mut g = G::new();
    let unit = g.tuple(&[]);
    let slice = g.n(PNode::Slice(unit));
    let wide = g.r(slice);
    let mut ls = Layouts::new_in(Global);
    let mut cx = LayoutCx { ground: &mut g.t, facts: &w, scratch: Alloc::global() };
    let mut bytes = vec![0; 16];
    put(&mut bytes, 0, 1, 8);
    put(&mut bytes, 8, u64::MAX, 8);
    let rec = record(vec![(bytes, 3, vec![])]);
    let got = match read_back(wide, &rec, &mut ls, &mut cx) {
        Ok(values) => values,
        Err(err) => panic!("read-back failed: {err:?}"),
    };
    assert_eq!(got, [u64::MAX]);
}

#[test]
fn a_wide_array_must_leave_budget_for_its_pending_sibling() {
    let w = World::default();
    let mut g = G::new();
    let byte = g.n(PNode::Uint(UintTy::U8));
    let array = g.array(byte, super::MAX_READ_PARTS - 2);
    let pair = g.tuple(&[array, byte]);
    let mut ls = Layouts::new_in(Global);
    let mut cx = LayoutCx { ground: &mut g.t, facts: &w, scratch: Alloc::global() };
    let Ok(len) = usize::try_from(super::MAX_READ_PARTS) else { panic!("part limit too large") };
    let rec = record(vec![(vec![0; len], 0, vec![])]);
    assert!(matches!(read_back(pair, &rec, &mut ls, &mut cx),
        Err(super::ReadBackError::Refused { ty, .. }) if ty == array));
}

#[test]
fn packed_word_reads_at_a_byte_offset() {
    let mut w = World::default();
    let mut g = G::new();
    let packed = w.strukt(
        0,
        &[F::Leaf(PNode::Uint(UintTy::U8)), F::Leaf(PNode::Uint(UintTy::U64))],
        ReprAttrs { c: true, packed: Some(0), ..ReprAttrs::RUST },
    );
    let t = g.adt(packed, &[]);
    let mut ls = Layouts::new_in(Global);
    let id = match lay(&w, &mut g, &mut ls, t) {
        Ok(id) => id,
        Err(err) => panic!("layout failed: {err:?}"),
    };
    assert_eq!(ls.field_offset(id, 1), Some(1));
    let mut bytes = vec![0; 9];
    bytes[0] = 7;
    let word = 0x0102_0304_0506_0708;
    put(&mut bytes, 1, word, 8);
    let rec = record(vec![(bytes, 0, vec![])]);
    let mut cx = LayoutCx { ground: &mut g.t, facts: &w, scratch: Alloc::global() };
    let got = match read_back(t, &rec, &mut ls, &mut cx) {
        Ok(values) => values,
        Err(err) => panic!("read-back failed: {err:?}"),
    };
    assert_eq!(got, [7, word]);
}
