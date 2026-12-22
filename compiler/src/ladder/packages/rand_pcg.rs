//! rand_pcg = "=0.10.3"
use rand_pcg::{Lcg64Xsh32, Mcg128Xsl64, Pcg64, Lcg128CmDxsm64, rand_core::{Rng, SeedableRng}};
fn main() {
    let mut a = Lcg64Xsh32::new(42, 54); let mut b = Pcg64::new(42, 54); let mut c = Mcg128Xsl64::new(42); let mut d = Lcg128CmDxsm64::new(42, 54);
    for _ in 0..5 { println!("{:x} {:x} {:x} {:x}", a.next_u32(), b.next_u64(), c.next_u64(), d.next_u64()); }
    a.advance(1 << 40); b.advance(u128::MAX / 5); println!("{:x} {:x}", a.next_u64(), b.next_u32()); let mut x = [0; 13]; Pcg64::seed_from_u64(1).fill_bytes(&mut x); println!("{x:?}");
}
