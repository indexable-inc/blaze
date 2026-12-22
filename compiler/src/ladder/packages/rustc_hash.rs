//! rustc-hash = "=2.1.5"
use rustc_hash::{FxBuildHasher, FxHashMap, FxHashSet, FxHasher};
use std::hash::{BuildHasher, Hash, Hasher};
fn main() {
    for n in [0, 1, 3, 4, 7, 8, 15, 16, 17, 40, 100] {
        let bytes: Vec<u8> = (0..n).map(|x| x as u8 ^ 0x5a).collect();
        let mut h = FxHasher::default(); h.write(&bytes); println!("{n} {:x}", h.finish());
    }
    println!("{:x} {:x}", FxBuildHasher.hash_one((1u8, "two", 3i128, [4u16; 3])), FxBuildHasher.hash_one(Some('x')));
    let mut h = FxHasher::with_seed(9); u64::MAX.hash(&mut h); println!("{:x}", h.finish());
    let mut m: FxHashMap<u32, u32> = (0..100).map(|n| (n * n, n)).collect(); m.remove(&81);
    println!("{:?} {:?} {:?}", m.iter().take(9).collect::<Vec<_>>(), m.get(&81), ["b", "a", "b"].into_iter().collect::<FxHashSet<_>>());
}
