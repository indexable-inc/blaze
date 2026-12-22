//! siphasher = "=1.0.5"
use std::hash::{Hash, Hasher};
use siphasher::{sip::*, sip128::{self, Hasher128}};
fn main() {
    let key: [u8; 16] = std::array::from_fn(|i| i as u8); let data: Vec<u8> = (0..70).collect();
    for n in 0..data.len() { print!("{:x} {:x} ", SipHasher13::new_with_key(&key).hash(&data[..n]), SipHasher24::new_with_key(&key).hash(&data[..n])); }
    println!();
    let mut h = SipHasher::new_with_keys(1, 2); (1u8, "text", [3u64, 4], Some('c'), -7i128).hash(&mut h); println!("{:x} {:?}", h.finish(), h.keys());
    let mut h = sip128::SipHasher13::new_with_key(&key); for c in data.chunks(9) { h.write(c); } let r = h.finish128(); println!("{:x} {:x} {:?}", r.h1, r.h2, r.as_bytes());
    let mut h = sip128::SipHasher24::new(); h.write_u32(5); println!("{:x}", u128::from(h.finish128()));
}
