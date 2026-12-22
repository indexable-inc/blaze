#![feature(no_core,lang_items,const_trait_impl)]
#![no_core]
#[lang="pointee_sized"] pub trait PointeeSized {}
#[lang="meta_sized"] pub trait MetaSized: PointeeSized {}
#[lang="sized"] pub trait Sized: MetaSized {}
#[lang="copy"] pub trait Duplicable {}
#[lang="destruct"] pub const trait Destruct {}
#[lang="freeze"] pub unsafe trait Frozen {}
#[lang="start"]
fn begin<T>(entry:fn()->T,_argc:isize,_argv:*const *const u8,_pipe:u8)->isize{
    entry();
    23
}
fn main(){}
#[lang = "drop_glue"]
pub(crate) const unsafe fn drop_glue<T: PointeeSized>(_: &mut T)
where
    T: [const] Destruct,
{
    // Code here does not matter - this is replaced by the
    // real drop glue by the compiler.
}
