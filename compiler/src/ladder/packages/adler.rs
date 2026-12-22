//! adler = "=1.0.2"
fn main() { let d: Vec<u8> = (0..20000u32).map(|i| (i * i >> 3) as u8).collect(); for n in [0, 1, 3, 4, 5, 5552, 5553, 20000] { println!("{n} {:08x}", adler::adler32_slice(&d[..n])); } let mut a = adler::Adler32::from_checksum(0x1234_5678); a.write_slice(&d[7..99]); println!("{:x} {:?}", a.checksum(), adler::adler32(&b"line\nmore"[..]).unwrap()); }
