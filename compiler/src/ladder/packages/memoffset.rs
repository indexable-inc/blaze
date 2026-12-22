//! memoffset = "=0.9.1"
use memoffset::{offset_of, offset_of_tuple, offset_of_union, span_of};
#[repr(C)] struct S { a: u8, b: u32, c: [u16; 3], d: u64 } #[repr(C, packed)] struct P { a: u8, b: u32 } union U { x: u8, y: u64 }
fn main() { println!("{} {} {} {}", offset_of!(S, b), offset_of!(S, c), offset_of!(S, d), offset_of!(P, b)); println!("{:?} {:?} {:?} {}", span_of!(S, b..d), span_of!(S, ..c), span_of!(S, c), offset_of_union!(U, y)); println!("{}", offset_of_tuple!((u8, u8), 0) < 2); let _ = (S { a: 0, b: 0, c: [0; 3], d: 0 }.a, P { a: 0, b: 0 }.a, U { x: 0 }); }
