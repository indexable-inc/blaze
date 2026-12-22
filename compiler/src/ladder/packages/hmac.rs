//! hmac = "=0.13.0"
//! sha2 = "=0.11.3"
use hmac::{Hmac, KeyInit, Mac};
use sha2::{Sha256, Sha512};
fn main() { for k in [&b""[..], b"key", &[0xaa; 131]] { let mut m = Hmac::<Sha256>::new_from_slice(k).unwrap(); m.update(b"The quick brown "); m.update(b"fox jumps over the lazy dog"); let t = m.clone().finalize().into_bytes(); println!("{:02x?} {} {}", &t[..], m.clone().verify_slice(&t).is_ok(), m.verify_slice(&t[1..]).is_err()); let mut m = Hmac::<Sha512>::new_from_slice(k).unwrap(); m.update(b"x"); println!("{:02x?}", &m.finalize().into_bytes()[..]); } }
