//! ghash = "=0.6.0"
use ghash::{GHash, universal_hash::{KeyInit, UniversalHash}};
fn main() { let k: [u8; 16] = std::array::from_fn(|i| (i * 29 + 3) as u8); let mut p = GHash::new(&k.into()); p.update_padded(b"hello world, this is longer than a block"); println!("{:02x?}", &p.finalize()[..]); }
