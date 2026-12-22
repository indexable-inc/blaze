//! phf_shared = "=0.14.0"
use phf_shared::{PhfHash, displace, get_index, hash};
fn main() { for k in ["", "a", "hello world"] { let h = hash(k, &0x1234_5678_9abc_def0); println!("{:x} {:x} {:x} {}", h.g, h.f1, h.f2, get_index(&h, &[(1, 2), (3, 4)], 17)); } println!("{} {:x}", displace(1, 2, 3, 4), hash(&77u32, &5).g); let mut s = std::hash::DefaultHasher::new(); (1u8, 'x').phf_hash(&mut s); println!("{:x}", std::hash::Hasher::finish(&s)); }
