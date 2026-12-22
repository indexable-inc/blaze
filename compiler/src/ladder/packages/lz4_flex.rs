//! lz4_flex = { version = "=0.14.2", default-features = false, features = ["std"] }
use lz4_flex::block::*;
fn main() {
    let mut x = 1u32; let noise: Vec<u8> = (0..4000).map(|_| { x ^= x << 13; x ^= x >> 17; x ^= x << 5; x as u8 }).collect();
    let text = "the quick brown fox jumps over the lazy dog, the quick brown fox ".repeat(300);
    for d in [&b""[..], b"a", b"abcabcabcabcabcabcabcabcabc", &[0; 70000], &noise, text.as_bytes()] { let c = compress_prepend_size(d); println!("{} {} {:x}", d.len(), c.len(), c.iter().fold(7u32, |a, b| a.wrapping_mul(31) ^ *b as u32)); println!("{:?}", decompress_size_prepended(&c).map(|o| o == d)); }
    println!("{:?} {:?} {:?}", decompress(&[0x10], 5), decompress(&[0x14, b'a', 9, 0], 20), decompress_size_prepended(&[1])); println!("{:?}", get_maximum_output_size(1000));
}
