//! num-conv = "=0.2.2"
use num_conv::prelude::*;
fn main() { println!("{} {} {}", 200u8.extend::<u32>(), (-3i8).extend::<i64>(), 0x1_02u16.truncate::<u8>()); println!("{} {}", 200u8.cast_signed(), (-1i32).cast_unsigned()); }
