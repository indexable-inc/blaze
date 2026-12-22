//! hkdf = "=0.13.0"
//! sha2 = "=0.11.3"
use hkdf::Hkdf;
use sha2::Sha256;
fn main() { let h = Hkdf::<Sha256>::new(Some(&[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]), &[0x0b; 22]); let mut o = [0u8; 42]; h.expand(&[0xf0, 0xf1, 0xf2, 0xf3, 0xf4, 0xf5, 0xf6, 0xf7, 0xf8, 0xf9], &mut o).unwrap(); println!("{o:02x?}"); let (p, _) = Hkdf::<Sha256>::extract(None, b"ikm"); println!("{:02x?}", &p[..]); println!("{:?}", h.expand(b"", &mut vec![0; 255 * 32 + 1]).map_err(|e| e.to_string())); }
