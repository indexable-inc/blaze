//! polyval = "=0.7.3"
use polyval::{Polyval, universal_hash::{KeyInit, UniversalHash}};
fn main() { let k: [u8; 16] = std::array::from_fn(|i| (i * 11 + 1) as u8); let mut p = Polyval::new(&k.into()); p.update_padded(b"hello world, this is longer than a block"); println!("{:02x?}", &p.finalize()[..]); }
