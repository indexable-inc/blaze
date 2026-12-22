//! gimli = { version = "=0.34.1", default-features = false, features = ["read", "write", "std"] }
use gimli::{leb128, write::{Writer, EndianVec}, EndianSlice, LittleEndian, BigEndian, Reader};
fn main() {
    let mut w = EndianVec::new(LittleEndian); for x in [0u64, 1, 127, 128, 16384, u64::MAX] { w.write_uleb128(x).unwrap(); } for x in [0i64, -1, 63, 64, -64, -65, i64::MIN, i64::MAX] { w.write_sleb128(x).unwrap(); } w.write_u16(0x1234).unwrap(); println!("{:x?}", w.slice());
    let mut r = EndianSlice::new(w.slice(), LittleEndian); for _ in 0..6 { print!("{:?} ", r.read_uleb128()); } for _ in 0..8 { print!("{:?} ", r.read_sleb128()); } println!("{:?} {:?}", r.read_u16(), r.read_u8().is_err()); println!("{:?} {:?}", leb128::read::unsigned(&mut EndianSlice::new(&[0xff; 11], BigEndian)), EndianSlice::new(&[1, 2, 3, 4], BigEndian).read_u32()); println!("{} {:?} {}", gimli::DW_TAG_subprogram, gimli::DW_AT_name.static_string(), gimli::DwTag(0x9999)); println!("{:?}", gimli::Error::BadUtf8.to_string());
}
