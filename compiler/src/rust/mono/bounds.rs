#![feature(no_core,lang_items)]
#![no_core]
#![no_main]
#[lang="pointee_sized"] pub trait PointeeSized {}
#[lang="meta_sized"] pub trait MetaSized: PointeeSized {}
#[lang="sized"] pub trait Sized: MetaSized {}
#[lang="copy"] pub trait Duplicable {}
#[lang="destruct"] pub trait Destroy {}
#[lang="freeze"] pub unsafe trait Frozen {}
unsafe extern "C" { fn exit(status:i32)->!; }
#[lang="panic_bounds_check"]
fn failed(index:usize, _len:usize)->! { unsafe { exit(index as i32) } }
fn get(i:usize)->i32 { let a:[i32;2]=[12i32,24i32]; a[i] }
#[unsafe(no_mangle)] pub extern "C" fn main() -> i32 { get(9) }
// Reduced from core/src/ops/index.rs and core/src/ops/deref.rs.
#[lang="legacy_receiver"] pub trait LegacyReceiver: PointeeSized {}
impl<T:PointeeSized> LegacyReceiver for &T {}
#[lang="index"]
pub trait Index<Idx: ?Sized> {
    type Output: ?Sized;
    fn index(&self, index: Idx) -> &Self::Output;
}
impl Duplicable for i32 {} impl Duplicable for usize {}
impl Index<usize> for [i32;2] {
    type Output = i32;
    fn index(&self, i:usize) -> &i32 { &self[i] }
}
#[lang="panic_location"] pub struct Site<'a> { file: &'a str, line:u32, column:u32 }
