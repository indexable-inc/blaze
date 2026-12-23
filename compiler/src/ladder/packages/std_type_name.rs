use std::any::{type_name, type_name_of_val};
fn n<T: ?Sized>(_: &T) { println!("{}", type_name::<T>()); }
struct Foo<T>(T);
trait Tr { fn m(&self); fn d(&self) { struct InDefault; n(&InDefault); n(&|| {}); } }
impl<T> Foo<T> { fn new() { struct InNew; n(&InNew); n(&|| {}); n(&Self::new); } }
impl Tr for u8 { fn m(&self) { struct InImpl; n(&InImpl); enum E { A } n(&E::A); n(&<u8 as Tr>::m); n(&<u8 as Tr>::d); } }
impl<T: Clone> Tr for Foo<T> { fn m(&self) { struct InImpl; n(&InImpl); n(&|| {}); } }
mod a { pub mod b { impl super::super::Foo<i8> { pub fn far() { struct X; super::super::n(&X); } }
  impl super::super::Tr for i8 { fn m(&self) { struct Y; super::super::n(&Y); super::super::n(&|| {}); } } } }
static S: fn() = { fn inner() { struct InStatic; n(&InStatic); } inner };
const C: fn() = || { struct InConst; n(&InConst); n(&|| {}); };
struct W<const N: usize>;
fn main() {
    struct InMain; n(&InMain);
    { struct InBlock; n(&InBlock); { fn deep() { struct Deep; n(&Deep); } deep(); n(&deep); } }
    Foo::<u8>::new(); 1u8.m(); 1u8.d(); Foo(1u8).m(); Foo::<i8>::far(); 1i8.m(); S(); C();
    let c = || { struct InClosure; n(&InClosure); n(&|| {}); }; c(); n(&c);
    let i = const { struct InInline; let f: fn() = || n(&InInline); f }; i();
    n(&W::<3>); n(&Some(Foo("x"))); n::<dyn Tr>(&1u8); n::<dyn Fn(u8) -> i8 + Send>(&|_| 1); n(&[1u8, 2]); n::<[u8]>(&[1u8]); n(&(1u8,)); n(&()); n(&"x"); n(&(main as fn()));
    n::<dyn Iterator<Item = u8>>(&std::iter::empty::<u8>()); n(&std::iter::empty::<u8>().map(|x| x)); n(&main); n(&Some::<u8>); n(&Foo::<u8>);
    let p: *const u8 = &1; n(&p); n(&&mut 1u8); let e: extern "C" fn(i32) = { extern "C" fn e(_: i32) {} e }; n(&e); let u: unsafe fn() = { unsafe fn u() {} u }; n(&u);
    n(&async {}); let _ = type_name_of_val(&1); n::<str>(""); n::<dyn for<'a> Fn(&'a u8) -> &'a u8>(&|x| x); n(&(|| -> ! { panic!() })); n(&{ struct Arr([u8; { struct Z; 3 }]); Arr([0; 3]) });
    n::<dyn Fn(&u8) + Send + Sync>(&|_| ()); n(&vec![1u8]); n(&String::new); n(&<Vec<u8> as Clone>::clone); n(&u8::max_value); n(&<[u8]>::len); n(&<(u8,) as PartialEq>::eq); n(&W::<{ usize::MAX }>);
}
