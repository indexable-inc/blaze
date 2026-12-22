//! xxhash-rust = { version = "=0.8.21", features = ["xxh32", "xxh64", "xxh3", "const_xxh3"] }
use xxhash_rust::{const_xxh3, xxh3::*, xxh32::xxh32, xxh64::xxh64};
const K: u64 = const_xxh3::xxh3_64(b"known at build time");
fn main() {
    let d: Vec<u8> = (0..3000u32).map(|i| (i * i >> 3) as u8).collect(); println!("{K:x} {}", K == xxh3_64(b"known at build time"));
    for n in [0, 2, 7, 15, 16, 65, 127, 130, 241, 512, 999, 3000] { let mut h = Xxh3::with_seed(9); for p in d[..n].chunks(101) { h.update(p); } println!("{n} {:x} {:x} {:x} {:x} {:x}", xxh32(&d[..n], 1), xxh64(&d[..n], 1), xxh3_64_with_seed(&d[..n], 9), h.digest(), xxh3_128(&d[..n])); }
}
