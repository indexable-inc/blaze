//! adler2 = "=2.0.1"
fn main() {
    let mut a = adler2::Adler32::new(); let data: Vec<u8> = (0..70000u32).map(|n| (n.wrapping_mul(n) >> 3) as u8).collect();
    for part in data.chunks(5555) { a.write_slice(part); }
    println!("{:x} {} {:x} {:?}", a.checksum(), a.checksum() == adler2::adler32_slice(&data), adler2::adler32_slice(b"Wikipedia"), adler2::Adler32::from_checksum(7));
}
