#![feature(no_core,lang_items,const_trait_impl)]
#![no_core]
#![no_main]
#[lang="pointee_sized"] pub trait PointeeSized {}
#[lang="meta_sized"] pub trait MetaSized: PointeeSized {}
#[lang="sized"] pub trait Sized: MetaSized {}
#[lang="copy"] pub trait Duplicable {}
#[lang="destruct"] pub const trait Destruct {}
#[lang="freeze"] pub unsafe trait Frozen {}
impl Duplicable for i32 {}
static mut X:i32=37;
unsafe fn exchange(value:i32) -> i32 {
    unsafe {
        let old=X;
        X=value;
        old
    }
}
#[unsafe(no_mangle)] pub extern "C" fn main()->i32 {
    unsafe {
        let old=exchange(17);
        exchange(old);
        X
    }
}
#[lang = "drop_glue"]
pub(crate) const unsafe fn drop_glue<T: PointeeSized>(_: &mut T)
where
    T: [const] Destruct,
{
    // Code here does not matter - this is replaced by the
    // real drop glue by the compiler.
}
