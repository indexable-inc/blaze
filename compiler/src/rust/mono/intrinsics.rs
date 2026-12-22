#![feature(no_core, lang_items, intrinsics, rustc_attrs, const_trait_impl)]
#![allow(internal_features, unnecessary_transmutes)]
#![no_core]
#![no_main]
#[lang = "pointee_sized"] pub trait PointeeSized {}
#[lang = "meta_sized"] pub trait MetaSized: PointeeSized {}
#[lang = "sized"] pub trait Sized: MetaSized {}
#[lang = "copy"] pub trait Copy {}
#[lang = "freeze"] pub unsafe trait Freeze {}
#[lang = "drop"] pub trait Finalize {}
#[lang = "destruct"] pub const trait Destruct {}
#[lang = "tuple_trait"] pub trait Tuple {}
#[lang = "sync"] pub unsafe trait Sync {}
impl Copy for i32 {}
impl Copy for u32 {}
impl Copy for u8 {}
impl Copy for bool {}
impl Copy for usize {}
impl<T: PointeeSized> Copy for *const T {}

#[rustc_intrinsic] pub const fn wrapping_add<T: Copy>(a: T, b: T) -> T;
#[rustc_intrinsic] pub const fn wrapping_mul<T: Copy>(a: T, b: T) -> T;
#[rustc_intrinsic] pub const unsafe fn unchecked_sub<T: Copy>(a: T, b: T) -> T;
#[rustc_intrinsic] pub const unsafe fn unchecked_shl<T: Copy, U: Copy>(a: T, b: U) -> T;
#[rustc_intrinsic] pub const unsafe fn unchecked_shr<T: Copy, U: Copy>(a: T, b: U) -> T;
#[rustc_intrinsic] pub const unsafe fn ptr_offset_from<T>(p: *const T, base: *const T) -> isize;
#[rustc_intrinsic] pub const unsafe fn volatile_load<T>(src: *const T) -> T;
#[rustc_intrinsic] pub const unsafe fn volatile_store<T>(dst: *mut T, val: T);
#[rustc_intrinsic] pub const fn add_with_overflow<T: Copy>(a: T, b: T) -> (T, bool);
#[rustc_intrinsic] pub const fn size_of<T>() -> usize;
#[rustc_intrinsic] pub const fn align_of<T>() -> usize;
#[rustc_intrinsic] pub const unsafe fn read_via_copy<T>(p: *const T) -> T;
#[rustc_intrinsic] pub const unsafe fn write_via_move<T>(p: *mut T, value: T);
#[rustc_intrinsic] pub const unsafe fn transmute<A, B>(a: A) -> B;
#[rustc_intrinsic] pub const fn const_eval_select<A: Tuple, F, G, R>(a: A, c: F, r: G) -> R;
// The library body is the definition.
#[rustc_intrinsic] pub const fn is_val_statically_known<T: Copy>(_arg: T) -> bool { false }

const fn at_compile_time(_a: u32, _b: u32) -> u32 { 1 }
fn at_run_time(a: u32, b: u32) -> u32 { wrapping_add(a, b) }
#[rustc_allow_const_fn_unstable(const_eval_select)]
const fn mode(a: u32, b: u32) -> u32 { const_eval_select((a, b), at_compile_time, at_run_time) }
const EVALUATED: u32 = mode(5, 6);
const WIDTH: usize = size_of::<(u8, u32)>();
const ALIGN: usize = align_of::<(u8, u32)>();

const fn apart(p: *const (u32, u32, u32)) -> isize { unsafe { ptr_offset_from(&raw const (*p).2, &raw const (*p).0) } }
const APART: isize = apart(&(1, 2, 3));
#[repr(align(64))] pub struct Wide(u32);
unsafe impl Sync for Wide {}
static WIDE: Wide = Wide(3);
fn misaligned(p: *const Wide) -> u32 { unsafe { unchecked_shr(unchecked_shl(transmute::<*const Wide, usize>(p), 58u32), 58u32) as u32 } }

pub struct Mixed { a: u8, b: u32, c: [u16; 3], d: bool }
const fn volatile() -> u32 {
    let mut x = 7u32;
    unsafe { volatile_store(&raw mut x, 90); }
    x = wrapping_add(x, 1);
    let mut m = Mixed { a: 1, b: 2, c: [3, 4, 5], d: false };
    unsafe { volatile_store(&raw mut m, Mixed { a: 6, b: x, c: [7, 8, 9], d: true }); }
    let got = unsafe { volatile_load(&raw const m) };
    let mut pair = (3u32, 4u32);
    unsafe { volatile_store(&raw mut pair, (11, 12)); }
    let mut f = 1.5f32;
    unsafe { volatile_store(&raw mut f, 2.5); }
    let bits = unsafe { transmute::<f32, u32>(volatile_load(&raw const f)) };
    let mut unit = ();
    unsafe { volatile_store(&raw mut unit, volatile_load(&raw const unit)); }
    let [_, c1, c2] = got.c;
    let s = wrapping_add(wrapping_add(got.a as u32, got.b), wrapping_add(c1 as u32, wrapping_mul(c2 as u32, 2)));
    let p = unsafe { volatile_load(&raw const pair) };
    let s = wrapping_add(s, wrapping_add(p.0, wrapping_mul(p.1, 3)));
    let s = wrapping_add(s, unsafe { unchecked_shr(bits, 20u32) });
    if got.d { s } else { 0 }
}
const VOLATILE: u32 = volatile();

fn exercise() -> u32 {
    let mut n = wrapping_mul(0x40000001u32, 4);
    let p = &raw mut n;
    unsafe { write_via_move(p, unchecked_sub(read_via_copy(p as *const u32), 1)); }
    let wrapped = add_with_overflow(250u8, 9u8);
    if wrapped.1 {} else { return 101; }
    n = wrapping_add(n, wrapped.0 as u32);
    n = wrapping_add(n, unsafe { transmute::<i32, u32>(0x7ffffff0) });
    n = wrapping_add(n, unsafe { unchecked_shl(1u32, 3u8) });
    n = wrapping_add(n, mode(5, 6));
    n = wrapping_add(n, EVALUATED);
    n = wrapping_add(n, wrapping_add(WIDTH as u32, ALIGN as u32));
    n = wrapping_add(n, wrapping_mul(apart(&(4, 5, 6)) as u32, 16));
    n = wrapping_add(n, wrapping_mul(APART as u32, 3));
    n = wrapping_add(n, wrapping_mul(misaligned(&raw const WIDE), 5));
    n = wrapping_add(n, volatile());
    n = wrapping_add(n, wrapping_mul(VOLATILE, 3));
    if is_val_statically_known(n) { 102 } else { n }
}
#[unsafe(no_mangle)] pub extern "C" fn main() -> i32 { exercise() as i32 }
#[lang = "drop_glue"]
pub(crate) const unsafe fn drop_glue<T: PointeeSized>(_: &mut T) where T: [const] Destruct {}
