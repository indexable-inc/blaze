//! md-5 = "=0.11.0"
use md5::{Digest, Md5};
fn main() { let d: Vec<u8> = (0..300u32).map(|i| (i * 7) as u8).collect(); for n in [0, 1, 55, 56, 64, 300] { println!("{n} {:02x?}", &Md5::digest(&d[..n])[..]); } let mut s = Md5::new(); for c in d.chunks(13) { s.update(c); } println!("{:02x?}", &s.finalize()[..]); }
