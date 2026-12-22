//! foldhash = "=0.2.0"
use foldhash::{fast, quality};
use std::hash::BuildHasher;
fn main() {
    let (f, q) = (fast::FixedState::with_seed(42), quality::FixedState::with_seed(42));
    for n in [0, 1, 4, 8, 16, 17, 40, 200, 300] {
        let bytes: Vec<u8> = (0..n).map(|x| (x * 7) as u8).collect();
        println!("{n} {:x} {:x}", f.hash_one(&bytes), q.hash_one(&bytes));
    }
    println!("{:x} {:x} {:x}", f.hash_one(7u8), q.hash_one(u128::MAX), fast::FixedState::default().hash_one(("a", 1u64, false)));
}
