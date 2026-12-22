#![feature(no_core,lang_items)]
#![no_core]
#![no_main]
#[lang="pointee_sized"] pub trait PointeeSized {}
#[lang="meta_sized"] pub trait MetaSized: PointeeSized {}
#[lang="sized"] pub trait Sized: MetaSized {}
#[lang="copy"] pub trait Duplicable {}
#[lang="destruct"] pub trait Destroy {}
#[lang="freeze"] pub unsafe trait Frozen {}
// library/core/src/convert/mod.rs, reduced to this function.
pub const fn identity<T>(x: T) -> T {
    x
}
#[unsafe(no_mangle)] pub extern "C" fn main()->i32 { identity(43) }
