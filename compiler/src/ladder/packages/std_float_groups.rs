// Groups of floats through `extern "C"`: each shape as argument and result, called directly, through a pointer and
// through a transmuted pointer, with integers beside it, and with more floats before it than registers are left.
#![allow(dead_code)]
use std::{hint::black_box, mem::transmute};
#[repr(C)] #[derive(Clone, Copy, Debug)] struct Point { x: f64, y: f64 }
#[repr(C)] #[derive(Clone, Copy, Debug)] struct Size { w: f64, h: f64 }
#[repr(C)] #[derive(Clone, Copy, Debug)] struct Near { x: f32, y: f32 }
macro_rules! groups { ($($m:ident $body:tt = $n:ident => $make:expr;)*) => {
    $(mod $m {
        use super::*;
        #[repr(C)] #[derive(Clone, Copy, Debug)] pub struct G $body
        pub fn make($n: f32) -> G { $make }
        extern "C" fn beside(k: u32, g: G, by: f64, j: u8, h: G) -> G { println!("{k} {g:?} {by} {j} {h:?}"); if j == 1 { g } else { h } }
        extern "C" fn late(a: f64, c: f32, d: f64, e: f64, f: f64, g: G, z: f64, k: i32, h: G, y: f32) -> G { println!("{a} {c} {d} {e} {f} {g:?} {z} {k} {h:?} {y}"); if k < 0 { g } else { h } }
        type Beside = extern "C" fn(u32, G, f64, u8, G) -> G;
        type Late = unsafe extern "C" fn(f64, f32, f64, f64, f64, G, f64, i32, G, f32) -> G;
        pub fn run() {
            println!("{:?}", beside(7, make(1.0), 0.5, 1, make(20.0)));
            println!("{:?}", late(0.1, 0.2, 0.3, 0.4, 0.5, make(1.0), 0.6, -9, make(20.0), 0.7));
            let p: Beside = black_box(beside);
            println!("{:?}", p(8, make(2.0), 1.5, 2, make(30.0)));
            let q: Late = unsafe { transmute(black_box(late as *const ())) };
            println!("{:?}", unsafe { q(1.1, 1.2, 1.3, 1.4, 1.5, make(3.0), 1.6, 9, make(40.0), 1.7) });
        }
    })*
    fn main() { $($m::run();)* }
} }
groups! {
    one { a: f64 } = n => G { a: n as f64 };
    two { a: f64, b: f64 } = n => G { a: n as f64, b: n as f64 + 0.25 };
    three { a: f64, b: Size } = n => G { a: n as f64, b: Size { w: n as f64 + 0.25, h: n as f64 + 0.5 } };
    four { a: Point, b: Size } = n => G { a: Point { x: n as f64, y: n as f64 + 0.25 }, b: Size { w: n as f64 + 0.5, h: n as f64 + 0.75 } };
    small_two { a: f32, b: f32 } = n => G { a: n, b: n + 0.25 };
    small_three { a: Near, b: f32 } = n => G { a: Near { x: n, y: n + 0.25 }, b: n + 0.5 };
    small_four { a: [f32; 4] } = n => G { a: [n, n + 0.25, n + 0.5, n + 0.75] };
    wide_array { a: [f64; 3] } = n => G { a: [n as f64, n as f64 + 0.25, n as f64 + 0.5] };
    points { a: [Point; 2] } = n => G { a: [Point { x: n as f64, y: n as f64 + 0.25 }, Point { x: n as f64 + 0.5, y: n as f64 + 0.75 }] };
    five { a: [f64; 5] } = n => G { a: [n as f64, n as f64 + 0.25, n as f64 + 0.5, n as f64 + 0.75, n as f64 + 1.0] };
    with_integer { a: f64, b: u32, c: f32 } = n => G { a: n as f64, b: n as u32, c: n + 0.25 };
    unlike { a: f64, b: f32 } = n => G { a: n as f64, b: n + 0.25 };
}
