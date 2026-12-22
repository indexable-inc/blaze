//! simd-adler32 = "=0.3.10"
use simd_adler32::*;
fn main() {
    let d: Vec<u8> = (0..20000u32).map(|i| (i.wrapping_mul(2654435761) >> 23) as u8).collect();
    for n in [0, 1, 15, 16, 31, 32, 33, 63, 64, 65, 5551, 5552, 5553, 20000] { let mut a = Adler32::new(); let (x, y) = d[..n].split_at(n / 3); a.write(x); a.write(y); println!("{:08x} {:08x}", adler32(&&d[..n]), a.finish()); }
    println!("{:08x}", adler32(&vec![255u8; 70000].as_slice())); let mut a = Adler32::from_checksum(0x00620062); a.write(b"b"); println!("{:x}", a.finish());
}
