//! brotli-decompressor = "=6.4.2"
use std::io::Read;
fn main() { let z = [0x1bu8, 0x0e, 0x00, 0xf8, 0x25, 0xc2, 0x82, 0x28, 0x5c, 0x02]; let mut o = vec![]; let r = brotli_decompressor::Decompressor::new(&z[..], 64).read_to_end(&mut o); println!("{:?} {o:?}", r.map_err(|e| e.kind())); let raw = [0x0b, 0x02, 0x80, b'h', b'e', b'l', b'l', b'o', 0x03]; let mut o = vec![]; println!("{:?} {:?}", brotli_decompressor::Decompressor::new(&raw[..], 8).read_to_end(&mut o).map_err(|e| e.to_string()), String::from_utf8_lossy(&o)); }
