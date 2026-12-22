//! cast = "=0.3.0"
use cast::{From as _, i8, u8, u16, f32, usize};
fn main() { println!("{:?} {:?} {:?} {:?}", u8(300i32), u8(-1i8), i8(127u8), i8(128u16)); println!("{:?} {:?} {:?} {}", u16(65535.9f32), u16(f64::NAN), u16(-1.0f32), f32(1e10f64).is_ok()); println!("{} {:?} {:?}", usize(7u8), u8::cast(1e300f64), cast::u64(i128::MAX)); println!("{:?} {}", f32(f64::MAX), u8(-3i32).unwrap_err()); }
