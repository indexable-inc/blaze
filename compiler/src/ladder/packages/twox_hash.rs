//! twox-hash = { version = "=2.1.5", default-features = false, features = ["alloc", "std", "xxhash32", "xxhash64", "xxhash3_64", "xxhash3_128"] }
use std::hash::Hasher;
use twox_hash::*;
fn main() {
    let d: Vec<u8> = (0..5000u32).map(|i| (i.wrapping_mul(2654435761) >> 13) as u8).collect();
    for n in [0, 1, 3, 4, 8, 9, 16, 17, 31, 32, 33, 128, 129, 240, 241, 255, 1024, 1025, 5000] {
        println!("{n} {:08x} {:016x} {:016x} {:032x}", XxHash32::oneshot(7, &d[..n]), XxHash64::oneshot(7, &d[..n]), XxHash3_64::oneshot_with_seed(7, &d[..n]), XxHash3_128::oneshot(&d[..n]));
        let (mut a, mut b, mut c) = (XxHash32::with_seed(7), XxHash64::with_seed(7), XxHash3_64::with_seed(7)); for p in d[..n].chunks(37) { a.write(p); b.write(p); c.write(p); } println!("{:x} {:x} {:x}", a.finish(), b.finish(), c.finish());
    }
}
