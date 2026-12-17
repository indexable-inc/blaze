use super::tests::open_store;
use super::{
    PgoStoreError, encode_bpg3_from_sketches, hot_symbols_in, load_pgo, load_pgo_record,
    pgo_ptr_key, record_jit_pgo_sketches, verify_pgo_record,
};
use crate::sketch::{ContextSketch, FnCallsiteKey, FnCallsiteSketch, tests::context};
use blaze_ids::ContentId;

#[test]
fn per_core_sketches_round_trip_exactly_into_verified_bpg3_records() -> Result<(), PgoStoreError> {
    let alloc = blaze_own::testing::heap().alloc();
    let lent = open_store(73, alloc);
    let forward_ptr = pgo_ptr_key(ContentId::of("per-core sketch test", b"forward"));
    let reverse_ptr = pgo_ptr_key(ContentId::of("per-core sketch test", b"reverse"));
    let a = [11; 32];
    let b = [12; 32];
    let x = context(3);
    let y = context(4);
    let mut bodies = [FnCallsiteSketch::new(); 2];
    bodies[0].observe(FnCallsiteKey::new(a, 1), 40);
    bodies[1].observe(FnCallsiteKey::new(a, 1), 32);
    bodies[1].observe(FnCallsiteKey::new(a, 2), 24);
    bodies[1].observe(FnCallsiteKey::body_only(b), 16);
    let mut contexts = [ContextSketch::new(); 2];
    contexts[0].observe(x, 80);
    contexts[1].observe(x, 64);
    contexts[1].observe(y, 48);

    assert_eq!(record_jit_pgo_sketches(&lent, &forward_ptr, &[], &[], alloc)?, None);
    let expected =
        encode_bpg3_from_sketches(None, &bodies, &contexts, alloc).map_err(PgoStoreError::Decode)?;
    let Some((ptr, first_key)) =
        record_jit_pgo_sketches(&lent, &forward_ptr, &bodies, &contexts, alloc)?
    else {
        panic!("missing first profile");
    };
    assert_eq!(ptr, forward_ptr);
    bodies.reverse();
    contexts.reverse();
    let reversed =
        encode_bpg3_from_sketches(None, &bodies, &contexts, alloc).map_err(PgoStoreError::Decode)?;
    assert_eq!(expected.as_slice(), reversed.as_slice());
    let Some((ptr, reverse_key)) =
        record_jit_pgo_sketches(&lent, &reverse_ptr, &bodies, &contexts, alloc)?
    else {
        panic!("missing reversed profile");
    };
    assert_eq!(ptr, reverse_ptr);
    assert_eq!(first_key, reverse_key);

    let Some((loaded, first)) = load_pgo_record(&lent, &forward_ptr)? else {
        panic!("missing first BPG3");
    };
    assert_eq!(loaded, first_key);
    let Some(held) = lent.get(&loaded).map_err(PgoStoreError::Store)? else {
        panic!("load first CAS bytes");
    };
    assert_eq!(held.bytes, expected.as_slice());
    verify_pgo_record(loaded, held.bytes, alloc).map_err(PgoStoreError::Decode)?;
    assert_eq!(&held.bytes[8..12], &2u32.to_le_bytes());
    let Some((_, flat)) = load_pgo(&lent, &forward_ptr)? else {
        panic!("missing first BPG1");
    };
    let weights = hot_symbols_in(flat, alloc).map_err(PgoStoreError::Decode)?;
    assert_eq!(weights.len(), 2);
    assert_eq!(weights.get(&a), Some(&64));
    assert_eq!(weights.get(&b), Some(&16));
    assert_eq!(first.context_weight(x), 80);
    assert_eq!(first.context_weight(y), 48);

    let mut next_body = FnCallsiteSketch::new();
    next_body.observe(FnCallsiteKey::new(a, 2), 10);
    let mut next_context = ContextSketch::new();
    next_context.observe(x, 12);
    let Some((_, second_key)) =
        record_jit_pgo_sketches(&lent, &forward_ptr, &[next_body], &[next_context], alloc)?
    else {
        panic!("missing second profile");
    };
    assert_ne!(first_key, second_key);
    let Some((loaded, second)) = load_pgo_record(&lent, &forward_ptr)? else {
        panic!("missing second BPG3");
    };
    assert_eq!(loaded, second_key);
    let Some(held) = lent.get(&loaded).map_err(PgoStoreError::Store)? else {
        panic!("load second CAS bytes");
    };
    verify_pgo_record(loaded, held.bytes, alloc).map_err(PgoStoreError::Decode)?;
    assert_eq!(&held.bytes[8..12], &2u32.to_le_bytes());
    let Some((_, flat)) = load_pgo(&lent, &forward_ptr)? else {
        panic!("missing second BPG1");
    };
    let weights = hot_symbols_in(flat, alloc).map_err(PgoStoreError::Decode)?;
    assert_eq!(weights.len(), 2);
    assert_eq!(weights.get(&a), Some(&66));
    assert_eq!(weights.get(&b), Some(&14));
    assert_eq!(second.context_weight(x), 82);
    assert_eq!(second.context_weight(y), 42);
    Ok(())
}
