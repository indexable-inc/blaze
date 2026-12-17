use crate::{
    lthash::LtHash, must_ok, must_some,
    ptrhash::{PtrHash, PtrHashRef},
    ribbon::{RibbonFilter, RibbonFilterRef, Width},
};
use blaze_ids::ContentId;
use blaze_own::{Alloc, cap::Vec};
use blaze_sim::Tape;

fn mmap(name: &str, bytes: &[u8]) -> blaze_core::Mapping {
    let path = std::env::temp_dir().join(format!("blaze-cas-frontier-{name}-{}", std::process::id()));
    must_ok(std::fs::write(&path, bytes), "write filter bytes");
    let mapped = blaze_core::Mapping::map_file(&path);
    must_ok(std::fs::remove_file(&path), "unlink filter file");
    let mapped = must_ok(mapped, "map filter bytes");
    assert_eq!(mapped.bytes(), bytes);
    mapped
}

fn key(n: u64) -> [u8; 32] {
    ContentId::of("blaze frontier test key", &n.to_le_bytes()).0
}

fn key_range(range: core::ops::Range<u64>) -> Vec<[u8; 32]> using alloc: Alloc<'_> {
    let mut keys = Vec::new();
    keys.extend_from_iter(range.map(key));
    keys
}

#[test]
fn lthash_incremental_matches_recompute() {
    let a = key(1);
    let b = key(2);
    let mut left = LtHash::zero();
    left.add(&a);
    left.add(&b);
    let mut right = LtHash::zero();
    right.add(&b);
    right.add(&a);
    assert_eq!(left, right);
    left.subtract(&right);
    assert_eq!(left, LtHash::zero());
    left.add(&a);
    left.remove(&a);
    assert_eq!(left, LtHash::zero());

    let keys: [[u8; 32]; 32] = core::array::from_fn(|i| key(blaze_int::Cast::<usize, u64>::widen(i)));
    let mut present = [false; 32];
    let tape = Tape::seeded(9128);
    // Visit the full and empty sets, toggling every key in both directions before the
    // seeded mixed history. Recomputing a full hash on every step dominates the test cost.
    let every_key_both_ways = (0..keys.len()).chain((0..keys.len()).rev());
    let mixed = (0..512).map(|_| {
        let index = tape.below(blaze_int::Cast::<usize, u64>::widen(keys.len()), "multiset member");
        must_ok(usize::try_from(index), "member index fits usize")
    });
    for at in every_key_both_ways.chain(mixed) {
        if present[at] {
            left.remove(&keys[at]);
        } else {
            left.add(&keys[at]);
        }
        present[at] = !present[at];
        let mut recomputed = LtHash::zero();
        for (key, &included) in keys.iter().zip(&present) {
            if included {
                recomputed.add(key);
            }
        }
        assert_eq!(left, recomputed);
        assert_eq!(LtHash::from_bytes(&left.to_bytes()), recomputed);
    }
}

#[test]
fn ribbon_round_trip_is_deterministic_at_block_boundaries() {
    let frame = crate::plain::test_root();
    with alloc = Alloc::of(&frame) {
        let keys = key_range(0..65_536);
        for width in [Width::Eight, Width::Ten] {
            for n in [0, 1, 7, 61, 62, 63, 125, 126, 1024, keys.len()] {
                let members = &keys[..n];
                let filter = must_some(RibbonFilter::build(members, width, &frame), "build Ribbon");
                let again = must_some(RibbonFilter::build(members, width, &frame), "build Ribbon");
                assert_eq!(filter.as_bytes(), again.as_bytes());
                let view = must_some(RibbonFilterRef::from_bytes(filter.as_bytes()), "read Ribbon");
                assert!(members.iter().all(|key| view.may_contain(key)));
                let mut legacy = Vec::from_slice(filter.as_bytes());
                for tag in [0, 0x80] {
                    legacy[4] = tag | width.bits();
                    assert!(RibbonFilterRef::from_bytes(&legacy).is_none());
                }
            }
        }
    }
}

#[test]
fn ribbon_size_and_false_positive_rate() {
    let frame = crate::plain::test_root();
    with alloc = Alloc::of(&frame) {
        let keys = key_range(0..10_000);
        let negatives = key_range(10_000..410_000);
        for (width, limit, bloom_bits) in [(Width::Eight, 8.3, 12.0), (Width::Ten, 10.4, 15.0)] {
            let empty = must_some(RibbonFilter::build(&[], width, &frame), "build empty Ribbon");
            assert!(!empty.as_ref().may_contain(&keys[0]));
            let repeated = must_some(RibbonFilter::build(&[keys[0]; 2], width, &frame), "build Ribbon with duplicates");
            assert!(repeated.as_ref().may_contain(&keys[0]));
            let filter = must_some(RibbonFilter::build(&keys, width, &frame), "build Ribbon");
            let mapped = mmap("ribbon", filter.as_bytes());
            assert!(RibbonFilterRef::from_bytes(&mapped.bytes()[..mapped.bytes().len() - 1]).is_none());
            let view = must_some(RibbonFilterRef::from_bytes(mapped.bytes()), "borrow mapped Ribbon bytes");
            assert!(keys.iter().all(|key| view.may_contain(key)));
            let positives = negatives.iter().filter(|key| view.may_contain(key)).count();
            let bits = f64::from(must_ok(u32::try_from(filter.as_bytes().len() * 8), "bit count"))
                / f64::from(must_ok(u32::try_from(keys.len()), "key count"));
            let expected = f64::from(must_ok(u32::try_from(negatives.len()), "negative count")) / f64::from(1u16 << width.bits());
            let reduction = 1.0 - bits * core::f64::consts::LN_2 / f64::from(width.bits());
            println!("Ribbon r={} bits/key={bits:.4}, false positives={positives}/{}, Bloom reduction={:.3}%", width.bits(), negatives.len(), 100.0 * reduction);
            assert!(bits <= limit);
            assert!(reduction >= 0.28);
            assert!(1.0 - bits / bloom_bits >= 0.30);
            assert!((f64::from(must_ok(u32::try_from(positives), "positive count")) - expected).abs() <= 4.0 * expected.sqrt());
        }
    }
}

#[test]
fn ptrhash_builds_100k_bounded() {
    let frame = crate::plain::test_root();
    with alloc = Alloc::of(&frame) {
        let keys = key_range(0..100_000);
        let start = std::time::Instant::now();
        let hash = must_some(PtrHash::build(&keys, &frame), "build PtrHash at 100k");
        let elapsed = start.elapsed();
        let view = must_some(PtrHashRef::from_bytes(hash.as_bytes()), "valid PtrHash");
        let mut occupied = Vec::new();
        occupied.resize(keys.len(), false);
        for key in keys.iter() {
            let at = view.index(key);
            assert!(!occupied[at]);
            occupied[at] = true;
        }
        assert!(occupied.iter().all(|&used| used));
        let bits = f64::from(must_ok(u32::try_from(hash.as_bytes().len() * 8), "bit count"))
            / f64::from(must_ok(u32::try_from(keys.len()), "key count"));
        println!("PtrHash n=100000 build={elapsed:?} bits/key={bits:.4}");
        assert!(bits <= 3.0);
    }
}

#[test]
fn ptrhash_remap_decodes_across_u16_boundary() {
    let frame = crate::plain::test_root();
    with alloc = Alloc::of(&frame) {
        for (count, width) in [(65_536u32, 2), (65_537, 3)] {
            let buckets = crate::ceil_ratio(blaze_int::idx(count) * 4, 13);
            let remap = 8 + buckets;
            let mut bytes = Vec::new();
            bytes.resize(remap + blaze_int::idx(count) / 50 * width, 0u8);
            bytes[..4].copy_from_slice(&count.to_le_bytes());
            bytes[7] = 0xc0;
            bytes[remap..remap + width].copy_from_slice(&(count - 1).to_le_bytes()[..width]);
            assert!(PtrHashRef::from_bytes(&bytes).is_some());
            assert!(PtrHashRef::from_bytes(&bytes[..bytes.len() - 1]).is_none());
            if width == 3 {
                bytes[remap..remap + width].copy_from_slice(&count.to_le_bytes()[..width]);
                assert!(PtrHashRef::from_bytes(&bytes).is_none());
            }
        }
    }
}

#[test]
fn ptrhash_round_trip_is_bijective() {
    let frame = crate::plain::test_root();
    with alloc = Alloc::of(&frame) {
        let keys = key_range(0..20_000);
        assert!(PtrHash::build(&[keys[0]; 2], &frame).is_none());
        for n in [0, 1, 17, 1000, 20_000] {
            let hash = must_some(PtrHash::build(&keys[..n], &frame), "build PtrHash");
            let mapped = mmap("ptrhash", hash.as_bytes());
            assert!(PtrHashRef::from_bytes(&mapped.bytes()[..mapped.bytes().len() - 1]).is_none());
            let view = must_some(PtrHashRef::from_bytes(mapped.bytes()), "borrow mapped PtrHash bytes");
            let mut legacy = Vec::from_slice(hash.as_bytes());
            legacy[7] = 0;
            assert!(PtrHashRef::from_bytes(&legacy).is_none());
            if n == 1000 {
                let mut corrupt = Vec::from_slice(mapped.bytes());
                let end = corrupt.len();
                corrupt[end - 2..].fill(0xff);
                assert!(PtrHashRef::from_bytes(&corrupt).is_none());
            }
            if n == 0 {
                assert_eq!(view.index(&key(0)), 0);
                continue;
            }
            let mut occupied = Vec::new();
            occupied.resize(n, false);
            for key in &keys[..n] {
                let at = view.index(key);
                assert!(!occupied[at], "collision at {at} for {n} keys");
                occupied[at] = true;
            }
            assert!(occupied.iter().all(|&used| used));
            let bits = f64::from(must_ok(u32::try_from(hash.as_bytes().len() * 8), "bit count"))
                / f64::from(must_ok(u32::try_from(n), "key count"));
            println!("PtrHash n={n} bits/key={bits:.4}");
            if n == 20_000 {
                assert!(bits <= 3.0);
            }
        }
    }
}
