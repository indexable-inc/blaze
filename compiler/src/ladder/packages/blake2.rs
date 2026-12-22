//! md-5 = "=0.11.0"
//! blake2 = "=0.11.0"
use blake2::{Blake2b512, Blake2s256};
use md5::{Digest, Md5};
fn one<D: Digest>(name: &str) {
    for n in [0usize, 1, 63, 64, 71, 72, 127, 128, 129, 135, 136, 137, 500] { let d: Vec<u8> = (0..n).map(|i| (i * 13 + 5) as u8).collect(); let mut h = D::new(); for c in d.chunks(29) { h.update(c); } let r = h.finalize(); println!("{name} {n} {} {}", r.iter().map(|b| format!("{b:02x}")).collect::<String>(), r == D::digest(&d)); }
}
fn main() { one::<Md5>("md5"); one::<Blake2b512>("2b"); one::<Blake2s256>("2s"); }
