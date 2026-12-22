//! rand_xorshift = "=0.5.0"
//! rand_core = "=0.10.1"
use rand_xorshift::XorShiftRng;
use rand_core::{Rng, SeedableRng};
fn main() {
    let mut r = XorShiftRng::from_seed([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]); for _ in 0..4 { println!("{:x} {:x}", r.next_u32(), r.next_u64()); }
    let mut z = XorShiftRng::from_seed([0; 16]); let mut b = [0; 11]; z.fill_bytes(&mut b); println!("{b:?}"); println!("{:x}", XorShiftRng::seed_from_u64(9).next_u64());
}
