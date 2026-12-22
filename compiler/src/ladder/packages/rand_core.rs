//! rand_core = "=0.9.3"
use rand_core::{RngCore, SeedableRng, impls, le};
struct Mix(u64);
impl RngCore for Mix {
    fn next_u32(&mut self) -> u32 { self.next_u64() as u32 }
    fn next_u64(&mut self) -> u64 { self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15); let mut z = self.0; z = (z ^ z >> 30).wrapping_mul(0xbf58476d1ce4e5b9); z = (z ^ z >> 27).wrapping_mul(0x94d049bb133111eb); z ^ z >> 31 }
    fn fill_bytes(&mut self, dst: &mut [u8]) { impls::fill_bytes_via_next(self, dst) }
}
impl SeedableRng for Mix { type Seed = [u8; 8]; fn from_seed(seed: [u8; 8]) -> Self { let mut n = [0]; le::read_u64_into(&seed, &mut n); Mix(n[0]) } }
fn main() {
    let mut r = Mix::from_seed(*b"seedling");
    println!("{:x} {:x}", r.next_u64(), r.next_u32());
    let mut s = Mix::seed_from_u64(42);
    let mut bytes = [0u8; 21];
    s.fill_bytes(&mut bytes);
    println!("{bytes:?}");
    let mut t = Mix::from_rng(&mut s);
    println!("{} {}", t.next_u64(), (&mut t as &mut dyn RngCore).next_u64());
}
