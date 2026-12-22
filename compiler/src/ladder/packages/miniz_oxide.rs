//! miniz_oxide = "=0.9.1"
use miniz_oxide::{deflate::{compress_to_vec, compress_to_vec_zlib}, inflate::{decompress_to_vec, decompress_to_vec_zlib, decompress_to_vec_with_limit}};
fn main() {
    let mut n = 1u32;
    let noise: Vec<u8> = (0..3000).map(|_| { n = n.wrapping_mul(1664525).wrapping_add(1013904223); (n >> 24) as u8 }).collect();
    let text = "the quick brown fox jumps over the lazy dog. ".repeat(200).into_bytes();
    for data in [&b""[..], b"a", &[0; 70000], &noise, &text] {
        for level in [0, 1, 6, 9] {
            let z = compress_to_vec(data, level);
            let sum = z.iter().fold(7u32, |h, b| h.wrapping_mul(31).wrapping_add(*b as u32));
            println!("{} {level} {} {sum:x} {}", data.len(), z.len(), decompress_to_vec(&z).unwrap() == data);
        }
    }
    let mut z = compress_to_vec_zlib(&text, 6);
    println!("{:?} {:?}", decompress_to_vec_zlib(&z).map(|v| v.len()), decompress_to_vec_with_limit(&z[2..], 100).map_err(|e| (e.status, e.output.len())));
    let last = z.len() - 1; z[last] ^= 1;
    println!("{:?} {:?}", decompress_to_vec_zlib(&z).map_err(|e| e.status), decompress_to_vec(&[7, 7]).map_err(|e| e.status));
}
