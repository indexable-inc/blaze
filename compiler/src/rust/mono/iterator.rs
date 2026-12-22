#![feature(no_core,lang_items,const_trait_impl)]
#![no_core]
#![no_main]
#[lang="pointee_sized"] pub trait PointeeSized {}
#[lang="meta_sized"] pub trait MetaSized: PointeeSized {}
#[lang="sized"] pub trait Sized: MetaSized {}
#[lang="copy"] pub trait Duplicable {}
#[lang="destruct"] pub const trait Destruct {}
#[lang="drop"] pub trait Finalize {}
#[lang="freeze"] pub unsafe trait Frozen {}
// Reduced from alloc/src/io/util.rs.
mod util {
    pub struct Bytes<R> {
        inner: R,
    }
    pub(super) const fn bytes<R>(inner: R) -> Bytes<R> {
        Bytes { inner }
    }
    pub fn value()->i32 { bytes(37i32).inner }
}
#[unsafe(no_mangle)] pub extern "C" fn main()->i32 { util::value() }
#[lang = "drop_glue"]
pub(crate) const unsafe fn drop_glue<T: PointeeSized>(_: &mut T)
where
    T: [const] Destruct,
{
    // Code here does not matter - this is replaced by the
    // real drop glue by the compiler.
}
