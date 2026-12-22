//! brotli = "=9.1.6"
use std::io::{Read, Write};
fn main() { let d: Vec<u8> = (0..6000u32).map(|i| b"the quick brown fox "[(i * i % 53 % 20) as usize]).collect(); for q in [0, 2, 5, 9, 11] { let mut z = vec![]; { let mut w = brotli::CompressorWriter::new(&mut z, 512, q, 18); w.write_all(&d).unwrap(); } let mut o = vec![]; brotli::Decompressor::new(&z[..], 100).read_to_end(&mut o).unwrap(); println!("{q} {} {} {:x}", z.len(), o == d, z.iter().fold(7u32, |a, b| a.wrapping_mul(33) ^ *b as u32)); } }
