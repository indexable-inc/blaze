//! aes-gcm = "=0.11.1"
use aes_gcm::{Aes128Gcm, Aes256Gcm, KeyInit, aead::{Aead, Payload}};
fn main() { let c = Aes256Gcm::new(&[3; 32].into()); let n = [9u8; 12]; let t = c.encrypt(&n.into(), &b"attack at dawn, attack at dawn, attack"[..]).unwrap(); println!("{t:02x?}"); println!("{:?}", c.decrypt(&n.into(), &t[..]).map(|v| String::from_utf8(v).unwrap())); let mut u = t.clone(); u[3] ^= 1; println!("{:?}", c.decrypt(&n.into(), &u[..])); let p = Aes128Gcm::new(&[0; 16].into()).encrypt(&n.into(), Payload { msg: b"", aad: b"head" }).unwrap(); println!("{p:02x?}"); }
