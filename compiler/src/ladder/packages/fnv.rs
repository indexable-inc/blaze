//! fnv = "=1.0.7"
use fnv::{FnvHashMap, FnvHashSet, FnvHasher};
use std::hash::{Hash, Hasher};
fn hash<T: Hash>(x: T) -> u64 { let mut h = FnvHasher::default(); x.hash(&mut h); h.finish() }
fn main() {
    for text in ["", "a", "foobar"] { let mut h = FnvHasher::default(); h.write(text.as_bytes()); println!("{:016x}", h.finish()); }
    println!("{:x} {:x} {:x} {:x}", hash(7u32), hash("seven"), hash((1u8, 'x', [2u16, 3])), hash(Some(-1i64)));
    let mut map = FnvHashMap::with_capacity_and_hasher(2, Default::default());
    for i in 0..500u32 { map.insert(i * i, i); }
    map.retain(|k, _| k % 3 == 1);
    println!("{} {:?} {:?} {}", map.len(), map.get(&49), map.get(&9), map.values().sum::<u32>());
    // The hasher has no seed, so the order is the same in every run.
    println!("{:?}", map.keys().take(12).collect::<Vec<_>>());
    println!("{:?}", "the cat sat on the mat".split(' ').collect::<FnvHashSet<_>>());
}
