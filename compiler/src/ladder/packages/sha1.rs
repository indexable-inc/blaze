//! sha1 = "=0.11.0"
use sha1::{Digest, Sha1};
fn main() { let d: Vec<u8> = (0..300u32).map(|i| (i * 7) as u8).collect(); for n in [0, 1, 55, 56, 64, 300] { println!("{n} {:02x?}", &Sha1::digest(&d[..n])[..]); } let mut s = Sha1::new_with_prefix(b"ab"); s.update(b"c"); println!("{:02x?} {}", &s.finalize_reset()[..], <Sha1 as Digest>::output_size()); println!("{:?}", s); }
