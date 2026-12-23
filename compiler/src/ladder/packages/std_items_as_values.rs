use std::fmt::{Debug, Display}; use std::marker::PhantomData;
struct Error; impl Error { fn msg<M: Display + Debug + Send + Sync + 'static>(_: M) -> Error { Error } fn root_cause(&self) -> &(dyn std::error::Error + 'static) { loop {} } } struct Chain<'a>(&'a u8); impl<'a> Chain<'a> { fn new(h: &'a (dyn std::error::Error + 'static)) -> Self { loop {} } }
trait T1 { fn t(&self, i: i32) -> i32 { i } } impl<T> T1 for T {}
fn a() -> i32 { let t = || Error::msg::<&str>.t(1); t() }
fn b() -> i32 { let t = || Error::msg::<<str as ToOwned>::Owned>.t(1); t() }
fn c() -> i32 { let t = || Chain::<'static>::new.t(1); t() }
fn d() -> i32 { let t = || Error::root_cause.t(1); t() }
#[derive(PartialOrd, PartialEq, Debug)] enum E<'a, T> { T(&'a T), U }
fn e() -> bool { let t = || E::U::<>>E::U::<u8>; let u = || E::U::<u8>>E::U; t() && u() }
struct Generic<T: ?Sized>(PhantomData<T>); 
impl<T: ?Sized> PartialEq for Generic<T> { fn eq(&self, _: &Self) -> bool { true } }
fn f() -> bool { let g = || Generic::<dyn Debug + Sync>(PhantomData) != Generic(PhantomData); let h = || Generic::<dyn Fn() + Sync>(PhantomData) != Generic(PhantomData); let i = || Generic::<dyn Fn::() + ::std::marker::Sync>(PhantomData) != Generic(PhantomData); g() || h() || i() }
fn main() { println!("{} {} {} {} {} {}", a(), b(), c(), d(), e(), f()); }
