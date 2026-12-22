//! ctr = "=0.10.1"
//! aes = "=0.9.4"
use ctr::cipher::{KeyIvInit, StreamCipher, StreamCipherSeek};
fn main() { let mut c = ctr::Ctr128BE::<aes::Aes128>::new(&[7; 16].into(), &[0xff; 16].into()); let mut b = vec![0u8; 100]; c.apply_keystream(&mut b); println!("{b:02x?}"); c.seek(50u32); let mut d = [0; 9]; c.apply_keystream(&mut d); println!("{}", d[..] == b[50..59]); let mut l = ctr::Ctr32LE::<aes::Aes256>::new(&[1; 32].into(), &[2; 16].into()); let mut e = [5u8; 40]; l.apply_keystream(&mut e); println!("{e:02x?}"); }
