//! crc = "=3.4.0"
use crc::*;
const C32: Crc<u32> = Crc::<u32>::new(&CRC_32_ISCSI);
fn main() {
    let d: Vec<u8> = (0..300u32).map(|i| (i * 7) as u8).collect();
    for n in [0, 1, 9, 15, 16, 17, 300] {
        println!("{n} {:x} {:x} {:x} {:x} {:x}", Crc::<u8>::new(&CRC_8_SMBUS).checksum(&d[..n]), Crc::<u16>::new(&CRC_16_IBM_SDLC).checksum(&d[..n]), C32.checksum(&d[..n]), Crc::<u64>::new(&CRC_64_XZ).checksum(&d[..n]), Crc::<u128>::new(&CRC_82_DARC).checksum(&d[..n]));
        println!("{:x} {:x}", Crc::<u32, Table<16>>::new(&CRC_32_BZIP2).checksum(&d[..n]), Crc::<u32, Table<0>>::new(&CRC_32_BZIP2).checksum(&d[..n]));
    }
    let mut g = C32.digest(); for c in d.chunks(11) { g.update(c); } println!("{:x} {:x} {:?}", g.finalize(), CRC_32_ISCSI.check, Crc::<u16>::new(&CRC_12_UMTS).checksum(b"123456789") == CRC_12_UMTS.check);
}
