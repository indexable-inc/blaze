//! weezl = "=0.2.1"
use weezl::{decode::Decoder, encode::Encoder, BitOrder};
fn main() {
    let d: Vec<u8> = (0..20000u32).map(|i| ((i * i) >> 6) as u8 & 0x3f).collect();
    for o in [BitOrder::Msb, BitOrder::Lsb] { for size in [6, 7, 8] { for n in [0, 1, 2, 500, 20000] { let c = Encoder::new(o, size).encode(&d[..n]).unwrap(); let r = Decoder::new(o, size).decode(&c).unwrap(); println!("{size} {n} {} {:x} {}", c.len(), c.iter().fold(7u32, |a, b| a.wrapping_mul(31) ^ *b as u32), r == d[..n]); } } }
    println!("{:?} {:?}", Encoder::new(BitOrder::Lsb, 2).encode(&[9]), Decoder::new(BitOrder::Msb, 8).decode(&[0xff, 0xff, 0xff]));
}
