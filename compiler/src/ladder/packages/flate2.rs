//! flate2 = "=1.1.11"
use flate2::{Compression, Crc, read::{DeflateDecoder, GzDecoder, ZlibEncoder}, write::{DeflateEncoder, GzEncoder, ZlibDecoder}, GzBuilder};
use std::io::{Read, Write};
fn main() {
    let d: Vec<u8> = (0..9000u32).map(|i| (i * i % 97 + i / 100) as u8).collect();
    for l in [0, 1, 6, 9] { let mut e = DeflateEncoder::new(Vec::new(), Compression::new(l)); e.write_all(&d).unwrap(); let z = e.finish().unwrap(); let mut o = vec![]; DeflateDecoder::new(&z[..]).read_to_end(&mut o).unwrap(); println!("{l} {} {} {}", z.len(), o == d, z.iter().fold(0u32, |a, b| a.wrapping_mul(31) + *b as u32)); }
    let mut z = vec![]; ZlibEncoder::new(&d[..500], Compression::best()).read_to_end(&mut z).unwrap(); let mut w = ZlibDecoder::new(Vec::new()); w.write_all(&z).unwrap(); println!("{} {}", z.len(), w.finish().unwrap() == d[..500]);
    let mut g = GzBuilder::new().filename("a.txt").comment("c").mtime(7).write(Vec::new(), Compression::fast()); g.write_all(b"hello hello hello").unwrap(); let g = g.finish().unwrap(); println!("{g:?}"); let mut r = GzDecoder::new(&g[..]); let mut s = String::new(); r.read_to_string(&mut s).unwrap(); println!("{s} {:?}", r.header().unwrap().filename());
    let mut c = Crc::new(); c.update(&d); println!("{:x} {}", c.sum(), c.amount()); println!("{:?}", GzDecoder::new(&g[..20]).read_to_end(&mut vec![]).map_err(|e| e.to_string())); let _ = GzEncoder::new(Vec::new(), Compression::none());
}
