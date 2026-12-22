//! rand = { version = "=0.10.5", default-features = false }
use rand::{Rng, RngExt, SeedableRng, distr::{Alphanumeric, Bernoulli, Distribution, Uniform}, rand_core::TryRng, seq::{IndexedRandom, SliceRandom}};
struct Step(u64);
impl TryRng for Step { type Error = std::convert::Infallible; fn try_next_u32(&mut self) -> Result<u32, Self::Error> { Ok((self.try_next_u64()? >> 32) as u32) } fn try_next_u64(&mut self) -> Result<u64, Self::Error> { self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15); let z = (self.0 ^ self.0 >> 30).wrapping_mul(0xbf58_476d_1ce4_e5b9); Ok(z ^ z >> 27) } fn try_fill_bytes(&mut self, b: &mut [u8]) -> Result<(), Self::Error> { for x in b { *x = self.try_next_u64()? as u8; } Ok(()) } }
fn main() {
    let mut r = Step(1); println!("{} {} {:?} {:?}", r.random::<u8>(), r.random::<i128>(), r.random::<f64>(), r.random::<(bool, char)>());
    println!("{:?}", (0..12).map(|_| r.random_range(-5i32..=5)).collect::<Vec<_>>()); println!("{:?} {:?}", r.random_range(0.0..1e-3f32), r.random_range(0u64..u64::MAX / 3 * 2));
    let mut v: Vec<u32> = (0..20).collect(); v.shuffle(&mut r); println!("{v:?} {:?}", v.choose(&mut r)); println!("{:?}", v.sample_array::<_, 5>(&mut r));
    let u = Uniform::new_inclusive(10u16, 20).unwrap(); println!("{:?} {}", u.sample_iter(&mut r).take(8).collect::<Vec<_>>(), Bernoulli::new(1.5).is_err()); println!("{}", (0..12).map(|_| r.sample(Alphanumeric) as char).collect::<String>());
    println!("{} {}", (0..1000).filter(|_| r.random_bool(0.25)).count(), r.random_ratio(1, 3)); let _ = r.next_u32();
}
