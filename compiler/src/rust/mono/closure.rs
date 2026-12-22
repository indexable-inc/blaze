#![feature(no_core,lang_items,unboxed_closures,rustc_attrs)]
#![no_core]
#![no_main]
#[lang="pointee_sized"] pub trait PointeeSized {}
#[lang="meta_sized"] pub trait MetaSized: PointeeSized {}
#[lang="sized"] pub trait Sized: MetaSized {}
#[lang="copy"] pub trait Duplicable {}
#[lang="destruct"] pub trait Destroy {}
#[lang="freeze"] pub unsafe trait Frozen {}
impl Duplicable for i32 {}
#[lang="legacy_receiver"] pub trait LegacyReceiver: PointeeSized {}
impl<T:PointeeSized> LegacyReceiver for &T {}
impl<T:PointeeSized> LegacyReceiver for &mut T {}
#[lang="tuple_trait"] pub trait Tuple {}
// Reduced from core/src/ops/function.rs.
#[lang="fn_once"] #[rustc_paren_sugar]
pub trait FnOnce<Args:Tuple> {
    #[lang="fn_once_output"] type Output;
    extern "rust-call" fn call_once(self, args:Args) -> Self::Output;
}
#[lang="fn_mut"] #[rustc_paren_sugar]
pub trait FnMut<Args:Tuple>:FnOnce<Args> {
    extern "rust-call" fn call_mut(&mut self, args:Args) -> Self::Output;
}
#[lang="fn"] #[rustc_paren_sugar]
pub trait Fn<Args:Tuple>:FnMut<Args> {
    extern "rust-call" fn call(&self, args:Args) -> Self::Output;
}
#[unsafe(no_mangle)] pub extern "C" fn main() -> i32 {
    let x=true;
    let y=37i32;
    let choose=move || if x { y } else { 0 };
    choose()
}
impl Duplicable for bool {}
