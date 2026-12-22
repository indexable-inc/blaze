#![feature(no_core,lang_items)]
#![no_core]
#![no_main]
#[lang="pointee_sized"] pub trait PointeeSized {}
#[lang="meta_sized"] pub trait MetaSized: PointeeSized {}
#[lang="sized"] pub trait Sized: MetaSized {}
unsafe extern "C" { #[link_name="putchar"] fn emit(x:i32)->i32; }
#[unsafe(no_mangle)] pub extern "C" fn main()->i32 {
    unsafe { emit(65) }
}
