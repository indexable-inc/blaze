//! rand_chacha = "=0.10.1"
use rand_chacha::{ChaCha8Rng, ChaCha12Rng, ChaCha20Rng, rand_core::{Rng, SeedableRng}};
fn go<R: Rng + SeedableRng>() where R::Seed: Default { let mut r = R::from_seed(Default::default()); let mut b = [0u8; 37]; r.fill_bytes(&mut b); println!("{b:02x?} {:x} {:x}", r.next_u32(), r.next_u64()); let mut s = 0u64; for _ in 0..1000 { s = s.rotate_left(7) ^ r.next_u64(); } println!("{s:x}"); }
fn main() {
    go::<ChaCha8Rng>(); go::<ChaCha12Rng>(); go::<ChaCha20Rng>();
    let mut r = ChaCha20Rng::seed_from_u64(42); r.set_stream(7); r.set_word_pos(1 << 34 | 5); println!("{:x} {} {}", r.next_u64(), r.get_word_pos(), r.get_stream()); let mut c = r.clone(); println!("{} {}", c.next_u32() == r.next_u32(), c == r);
}
