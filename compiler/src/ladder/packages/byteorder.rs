//! byteorder = "=1.5.1"
use byteorder::{BE, BigEndian, ByteOrder, LE, LittleEndian, NativeEndian, ReadBytesExt, WriteBytesExt};
fn main() {
    let mut out = Vec::new();
    out.write_u16::<BE>(0x1234).unwrap();
    out.write_i24::<LE>(-2).unwrap();
    out.write_u32::<LE>(0xdeadbeef).unwrap();
    out.write_f64::<BE>(-1.5e300).unwrap();
    out.write_u128::<LE>(u128::MAX / 3).unwrap();
    out.write_uint::<BE>(0x0102030405, 5).unwrap();
    println!("{out:x?}");
    let mut r = &out[..];
    println!("{:x} {} {:x}", r.read_u16::<BE>().unwrap(), r.read_i24::<LE>().unwrap(), r.read_u32::<LE>().unwrap());
    println!("{:e} {:x} {:x}", r.read_f64::<BE>().unwrap(), r.read_u128::<LE>().unwrap(), r.read_uint::<BE>(5).unwrap());
    println!("{:?}", r.read_u8().map_err(|e| e.kind()));
    let mut n = [0u32; 3];
    BigEndian::read_u32_into(&[0, 0, 0, 1, 0xff, 0, 0, 0, 1, 2, 3, 4], &mut n);
    println!("{n:x?} {}", LittleEndian::read_int(&[0xfe, 0xff, 0xff], 3));
    NativeEndian::from_slice_u32(&mut n);
    println!("{}", std::panic::catch_unwind(|| BE::read_u64(&[1, 2, 3])).is_err());
}
