use blaze_int::Int;
use blaze_own::testing::TestHeap;
use blaze_sim::Config;

use super::{Fuse8, FuseError, HEADER, checked_slot_counts};
use crate::rng::SplitMix64;

fn random(seed: u64, n: usize) -> Vec<u64> {
    let mut rng = SplitMix64::new(seed);
    (0..n).map(|_| rng.next_u64()).collect()
}

/// The model: a filter never hides a key it was built of, at any size, with keys repeated,
/// and the same after an encoding and decoding.
#[test]
fn a_filter_never_hides_a_key_it_was_built_of() {
    blaze_sim::check(Config::cases(if cfg!(miri) { 16 } else { 256 }), |tape| {
        let most = if cfg!(miri) { 60 } else { 3000 };
        let mut keys: Vec<u64> = tape.vec(0..=most, "keys", |tape| tape.int("key"));
        let repeated: usize = tape.int_in(0..=keys.len(), "repeated");
        keys.extend_from_within(..repeated);
        let filter = Fuse8::of_in(&keys, TestHeap);
        let mut bytes = blaze_own::Vec::new_in(TestHeap);
        filter.encode_into(&mut bytes);
        assert_eq!(bytes.len(), filter.encoded_len());
        let decoded = Fuse8::decode_in(&bytes, TestHeap).unwrap();
        assert_eq!(decoded, filter);
        for key in keys {
            assert!(filter.contains(key), "{key:#x} hidden");
        }
    });
}

#[test]
fn every_size_up_to_a_thousand_holds_its_keys() {
    for n in 0..if cfg!(miri) { 40 } else { 1000 } {
        let keys = random(n.widen_to::<u64>(), n);
        let filter = Fuse8::of_in(&keys, TestHeap);
        assert!(keys.iter().all(|&key| filter.contains(key)), "a filter of {n} keys");
    }
}

#[test]
#[cfg_attr(miri, ignore = "a statistic over 200,000 keys of safe code; the filter's build is the smaller tests'")]
fn a_large_filter_is_about_nine_bits_a_key_and_rarely_wrong() {
    const N: usize = 200_000;
    let keys = random(1, N);
    let filter = Fuse8::of_in(&keys, TestHeap);
    assert!(keys.iter().all(|&key| filter.contains(key)));
    let count = |n: usize| f64::from(u32::try_from(n).unwrap());
    let bits = 8.0 * count(filter.encoded_len()) / count(N);
    assert!(bits < 9.5, "{bits} bits a key");
    let wrong = random(2, N).into_iter().filter(|&key| filter.contains(key)).count();
    let rate = count(wrong) / count(N);
    assert!(rate < 0.006, "{rate} of keys not in it are said to be");
}

#[test]
fn decode_refuses_what_a_build_does_not_make() {
    let mut encoded = blaze_own::Vec::new_in(TestHeap);
    Fuse8::of_in(&random(3, 100), TestHeap).encode_into(&mut encoded);
    let good: Vec<u8> = encoded.as_slice().to_vec();
    let refused = |bytes: &[u8], why: &str| {
        let error: FuseError = Fuse8::decode_in(bytes, TestHeap).unwrap_err();
        assert!(error.what().contains(why), "{error:?} does not say {why:?}");
    };
    refused(&good[..HEADER - 1], "shorter");
    refused(&good[..good.len() - 1], "another length");
    let mut long = good.clone();
    long.push(0);
    refused(&long, "another length");
    let mut length = good.clone();
    length[8..12].copy_from_slice(&3u32.to_le_bytes());
    refused(&length, "power of two");
    length[8..12].copy_from_slice(&(1u32 << 19).to_le_bytes());
    refused(&length, "power of two");
    let mut none = good.clone();
    none[12..16].copy_from_slice(&0u32.to_le_bytes());
    refused(&none, "no segments");
    let mut huge = good;
    huge[8..16].copy_from_slice(&[0, 0, 4, 0, 0, 0, 0, 1]);
    refused(&huge, "at least 2^32");
}

#[test]
fn decode_rejects_overflow_in_trailing_segments_before_checking_payload() {
    for (length, segments) in [(4u32, (1u32 << 30) - 1), (1u32 << 18, (1u32 << 14) - 1)] {
        assert!(segments.checked_mul(length).is_some());
        let mut header = [0u8; HEADER];
        header[8..12].copy_from_slice(&length.to_le_bytes());
        header[12..].copy_from_slice(&segments.to_le_bytes());
        assert_eq!(Fuse8::decode_in(&header, TestHeap).unwrap_err(), FuseError::SegmentCount);
    }
}

#[test]
fn slot_counts_include_both_trailing_segments() {
    assert_eq!(checked_slot_counts(0, 4), None);
    assert_eq!(checked_slot_counts(1, 1 << 31), None);
    for length in [1u32, 4, 1 << 18] {
        let largest = u32::MAX / length - 2;
        assert_eq!(
            checked_slot_counts(largest, length),
            Some((largest * length, (largest + 2) * length)),
        );
        assert_eq!(checked_slot_counts(largest + 1, length), None);
    }
}
