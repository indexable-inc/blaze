// Values that C has no type for, through `extern "C"`. Each function is also called as one that takes the C struct with
// the same bytes, so both sides must pass the bytes and not the words that Rust code holds.
#![allow(improper_ctypes_definitions)]
use std::{hint::black_box, mem::transmute};
#[repr(C)] #[derive(Clone, Copy, Debug, PartialEq)] struct Two<A, B> { a: A, b: B }
#[derive(Clone, Copy, Debug)] struct Loose { a: u8, b: u64, c: u16 }
#[derive(Clone, Copy, Debug)] struct Whole([u8; 4]);
#[derive(Clone, Copy, Debug)] enum Data { Unit, One(u32), Pair(u8, u16) }

macro_rules! through { ($($t:ty, $n:literal: $($v:expr),+;)*) => { $({
    extern "C" fn first(x: $t, n: u32) -> $t { println!("{x:?} {n}"); x }
    extern "C" fn late(a: u64, b: u64, c: u64, d: u64, e: u64, f: u64, g: u64, x: $t, h: u8, y: $t) -> $t {
        println!("{} {x:?} {h} {y:?}", a + b + c + d + e + f + g);
        if h == 0 { x } else { y }
    }
    type First = extern "C" fn($t, u32) -> $t;
    let p: First = black_box(first);
    let q = black_box(late as extern "C" fn(u64, u64, u64, u64, u64, u64, u64, $t, u8, $t) -> $t);
    for v in [$($v),+] {
        println!("{:?} {:?}", first(v, 1), p(v, 2));
        println!("{:?} {:?}", q(1, 2, 3, 4, 5, 6, 7, v, 0, v), late(1, 2, 3, 4, 5, 6, 7, v, 9, v));
    }
    assert_eq!(size_of::<$t>(), $n);
})* } }

extern "C" fn swapped(x: (u8, u64), y: (f64, f64), z: [f32; 3]) -> (u32, u64) { println!("{x:?} {y:?} {z:?}"); (x.0 as u32 + 1, x.1 + 1) }
extern "C" fn place(p: (&'static str, u32), f: fn((&'static str, u32))) { f(p); f((p.0, p.1 + 1)) }

fn main() {
    through! {
        (u8, u64), 16: (7, 1 << 40), (255, 3);
        (u32, u32), 8: (1, 2);
        (f64, f64), 16: (0.5, 1.5);
        (f32, u8), 8: (0.5, 9);
        (&'static str, u32), 24: ("place", 12);
        [u8; 3], 3: [1, 2, 3];
        [u16; 8], 16: [1, 2, 3, 4, 5, 6, 7, 8];
        [f32; 4], 16: [0.5, 1.5, 2.5, 3.5];
        [u64; 3], 24: [1, 2, 3];
        Loose, 16: Loose { a: 1, b: 2, c: 3 };
        Whole, 4: Whole([1, 2, 3, 4]);
        Option<u32>, 8: None, Some(5);
        Option<u64>, 16: None, Some(6);
        Option<f64>, 16: None, Some(0.25);
        Option<u8>, 2: None, Some(200);
        Option<&'static str>, 16: None, Some("text");
        Result<u32, u8>, 8: Ok(77), Err(8);
        Data, 8: Data::Unit, Data::One(70000), Data::Pair(1, 2);
        Option<Option<bool>>, 1: None, Some(None), Some(Some(true));
    }
    place(("here", 4), |p| println!("{p:?}"));
    // The last field of a tuple stays last, so these have the bytes of the C structs.
    type Same = extern "C" fn(Two<u8, u64>, Two<f64, f64>, Two<Two<f32, f32>, f32>) -> Two<u32, u64>;
    let same: Same = unsafe { transmute(black_box(swapped as *const ())) };
    println!("{:?}", same(Two { a: 5, b: 1 << 33 }, Two { a: 0.5, b: 1.5 }, Two { a: Two { a: 1.0, b: 2.0 }, b: 3.0 }));
}
