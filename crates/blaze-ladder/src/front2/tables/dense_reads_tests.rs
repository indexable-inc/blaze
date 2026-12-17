//! Probe equality, generation rollover and worker capacity regressions.

use core::hash::{Hash, Hasher};

use super::dense_reads::{BodyReadScratch, DenseReadIndex};
use super::head_tests::a;
use super::recorder::{MOST_READS, ReadKey, TableRead};

#[derive(Clone, Copy, PartialEq, Eq)]
struct Collision(u32);

impl Hash for Collision {
    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_u32(0);
    }
}

#[test]
fn zero_and_colliding_keys_survive_promotion_and_rehash() {
    let mut index = DenseReadIndex::new(a());
    for value in 0..256 {
        assert!(index.insert(Collision(value)));
        assert!(!index.insert(Collision(value)));
        assert!(!index.contains(&Collision(value + 1)));
        if value < 4 {
            assert_eq!(index.bytes(), 0);
        }
    }
    assert_eq!(index.len(), 256);
    for value in (0..256).rev() {
        assert!(index.contains(&Collision(value)));
    }
}

#[test]
fn stale_probe_chains_cannot_resurrect_on_generation_wrap() {
    let mut index = DenseReadIndex::new(a());
    // Leave a long tail of first-generation slots untouched until generation one
    // recurs. A stale slot on our probe path would index beyond the new keys.
    for value in 0..32 {
        assert!(index.insert(Collision(value)));
    }
    for _ in 0..(u32::MAX / crate::must_ok(u32::try_from(MOST_READS), "read limit")) {
        index.clear();
        for value in 0..5 {
            assert!(index.insert(Collision(value)));
        }
        assert!(!index.contains(&Collision(31)));
    }
}

#[test]
fn worker_resets_spilled_words_and_reuses_dense_capacity() {
    let mut scratch = BodyReadScratch::new(a());
    let mut first = None;
    for _ in 0..3 {
        assert_eq!(scratch.seen.len(), 0);
        assert_eq!(scratch.mapped.len(), 0);
        assert!(scratch.seen.as_slice().is_empty());
        for slot in [0, 63, 64, 255, 256, 257, 10_000, 10_001] {
            assert!(!scratch.coarse.test_and_set(slot));
            assert!(scratch.coarse.test_and_set(slot));
        }
        for file in 0..1024 {
            let read = TableRead::File { krate: [0; 8], file };
            assert!(scratch.seen.insert(ReadKey::Raw(read)));
            assert!(scratch.mapped.insert(read));
            assert_eq!(scratch.seen.as_slice()[blaze_own::blaze_int::idx(file)], ReadKey::Raw(read));
        }
        let buffers = (scratch.bytes(), scratch.seen.as_slice().as_ptr());
        assert_eq!(buffers, *first.get_or_insert(buffers));
        scratch.reset();
        assert_eq!(scratch.bytes(), buffers.0);
    }
}

#[test]
fn a_macro_outlier_is_released_before_the_next_entry() {
    let mut scratch = BodyReadScratch::new(a());
    for file in 0..65_536 {
        assert!(scratch.mapped.insert(TableRead::File { krate: [0; 8], file }));
    }
    assert!(scratch.bytes() > 2 << 20);
    assert!(!scratch.coarse.test_and_set(256));
    scratch.reset();
    assert_eq!(scratch.bytes(), 0);
    assert!(!scratch.coarse.test_and_set(256));
}
