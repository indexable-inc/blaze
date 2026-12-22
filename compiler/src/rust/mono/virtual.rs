#![feature(no_core,lang_items)]
#![no_core]
#![no_main]
#[lang="pointee_sized"] pub trait PointeeSized {}
#[lang="meta_sized"] pub trait MetaSized: PointeeSized {}
#[lang="sized"] pub trait Sized: MetaSized {}
#[lang="copy"] pub trait Duplicable {}
#[lang="destruct"] pub trait Destroy {}
#[lang="freeze"] pub unsafe trait Frozen {}
// Reduced from core/src/marker.rs and core/src/ops/unsize.rs.
#[lang = "unsize"]
pub trait Unsize<T: PointeeSized>: PointeeSized {}
#[lang = "coerce_unsized"]
pub trait CoerceUnsized<T: PointeeSized>: Sized {}
impl<'a, 'b: 'a, T: PointeeSized + Unsize<U>, U: PointeeSized> CoerceUnsized<&'a U> for &'b T {}
#[lang = "dispatch_from_dyn"]
pub trait DispatchFromDyn<T>: Sized {}
impl<'a, T: PointeeSized + Unsize<U>, U: PointeeSized> DispatchFromDyn<&'a U> for &'a T {}

trait Get: 'static { fn get(&self) -> i32; }
impl Get for i32 { fn get(&self) -> i32 { 37 } }
fn call(x: &dyn Get) -> i32 { x.get() }
#[unsafe(no_mangle)] pub extern "C" fn main() -> i32 { GET(&3i32); through(<dyn Get>::get, &3i32) }
#[lang="sync"] trait Sync {}
impl Sync for fn(&dyn Get) -> i32 {}
static GET: fn(&dyn Get) -> i32 = <dyn Get>::get;
// The method has code only in the vtable, so the pointer needs a function that asks it there.
fn through(f: fn(&dyn Get) -> i32, x: &dyn Get) -> i32 { call(x); f(x) }
#[lang="legacy_receiver"] pub trait LegacyReceiver: PointeeSized {}
impl<T:PointeeSized> LegacyReceiver for &T {}
