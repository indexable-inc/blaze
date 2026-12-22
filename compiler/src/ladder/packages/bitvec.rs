//! bitvec = "=1.1.1"
use bitvec::prelude::*;
fn main() {
    let mut v = bitvec![u8, Msb0; 1, 0, 1, 1, 0]; v.extend_from_bitslice(bits![u8, Msb0; 1, 1, 1, 0]); println!("{v} {:?}", v.as_raw_slice());
    let mut a = [0u16; 3]; let s = a.view_bits_mut::<Lsb0>(); s[5..19].store_le(0x2abcu16); println!("{:04x?}", a); println!("{:x}", a.view_bits::<Lsb0>()[5..19].load_le::<u16>());
    let mut b = [0u8; 4]; b.view_bits_mut::<Msb0>()[3..21].store_be(0x1f0f3u32); println!("{b:02x?} {:x}", b.view_bits::<Msb0>()[3..21].load_be::<u32>());
    println!("{:?} {:?} {}", v.first_one(), v.last_zero(), v.count_ones()); println!("{:?}", v.iter_ones().collect::<Vec<_>>());
    v.rotate_left(2); println!("{v}"); v.insert(3, true); v.remove(0); v.shift_right(1); println!("{v}"); let w = !v.clone() & v.clone(); println!("{} {}", w.any(), w.len());
    for c in v.chunks(4) { print!("{c} "); } println!("{:?}", v.pop());
}
