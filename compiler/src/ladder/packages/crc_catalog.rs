//! crc-catalog = "=2.5.0"
use crc_catalog::*;
fn main() { for a in [&CRC_32_ISCSI, &CRC_32_BZIP2, &CRC_32_MPEG_2] { println!("{} {:x} {:x} {} {} {:x} {:x}", a.width, a.poly, a.init, a.refin, a.refout, a.xorout, a.check); let mut c = a.init; for b in b"123456789" { let b = if a.refin { b.reverse_bits() } else { *b }; c ^= (b as u32) << 24; for _ in 0..8 { c = if c >> 31 != 0 { c << 1 ^ a.poly } else { c << 1 }; } } let c = if a.refout { c.reverse_bits() } else { c } ^ a.xorout; println!("{}", c == a.check); } println!("{:?} {:x}", CRC_5_USB.check, CRC_82_DARC.poly); }
