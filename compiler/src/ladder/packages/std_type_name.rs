#![feature(adt_const_params, sized_hierarchy, unsized_const_params, extern_types, never_type)]
#![allow(incomplete_features, improper_ctypes)]
use std::any::type_name; use std::marker::{ConstParamTy, PhantomData};
fn n<T: ?Sized>(_: &T) { println!("{}", type_name::<T>()); }
fn t<T: ?Sized>() { println!("{}", type_name::<T>()); }
struct B<const X: bool>; struct C<const X: char>; struct I<const X: i8>; struct U<const X: u128>; struct J<const X: i128>;
#[derive(PartialEq, Eq, ConstParamTy)] enum M { A, Z(u8), N { x: bool, y: (i8, char) } }
#[derive(PartialEq, Eq, ConstParamTy)] struct Un;
struct E<const X: M>; struct Str<const X: &'static str>; struct Ar<const X: [u8; 2]>; struct Q<const X: Un>;
struct D<T = u8, U = Vec<T>>(PhantomData<(T, U)>);
struct L<'a, T>(&'a T);
trait G<A = u8> { type O; const K: usize; fn g<X>(&self) {} fn k() {} }
impl<const N: usize> G for [u8; N] { type O = u8; const K: usize = 1; fn g<X>(&self) { struct P; t::<P>(); t::<Self>(); n(&|| {}); } }
mod other { pub struct Far; pub trait FT {} }
mod imp { use super::*; impl G<()> for other::Far { type O = (); const K: usize = { struct InK; 0 }; fn g<X>(&self) { struct P2; t::<P2>(); } }
  impl other::Far { pub fn q(&self) { struct P3; t::<P3>(); } }
  impl other::FT for Vec<other::Far> {} impl<'a, T: 'static> G<T> for &'a mut other::Far { type O = (); const K: usize = 0; fn g<X>(&self) { struct P4; t::<P4>(); n(&<Self as G<T>>::k); } }
  impl G for (u8, other::Far) { type O = (); const K: usize = 0; fn g<X>(&self) { struct P5; t::<P5>(); } }
  impl G for dyn other::FT { type O = (); const K: usize = 0; fn k() { struct P6; t::<P6>(); } } }
unsafe extern "C" {type Op; fn abs(x: i32) -> i32; }
union Uu { a: u8 }
async fn af(_: u8) { struct InAf; t::<InAf>(); n(&|| {}); }
fn ret() -> impl Fn() -> Box<dyn std::any::Any> { || Box::new({ struct R; t::<R>(); 1 }) }
fn genr<T, const N: usize>() { fn inner<U>() { struct S1<V>(V); t::<S1<U>>(); } inner::<T>(); n(&inner::<T>); t::<[T; N]>(); n(&genr::<T, N>); }
macro_rules! m { () => {{ struct InMac; t::<InMac>(); }} }
trait Super { type S; } trait Sub: Super<S = u8> { type R; } trait Big<A, B = u8> { type X; type Y; }
fn main() {
  t::<B<true>>(); t::<C<'a'>>(); t::<C<'\n'>>(); t::<C<'\''>>(); t::<C<'"'>>(); t::<I<-128>>(); t::<I<127>>(); t::<I<-5>>(); t::<U<{ u128::MAX }>>(); t::<U<340282366920938463463374607431768211450>>(); t::<J<{ -170141183460469231731687303715884105000 }>>();

  t::<D>(); t::<D<i8>>(); t::<D<i8, u8>>(); t::<D<u8, u8>>(); t::<L<'static, u8>>(); t::<L<'static, &'static str>>();
  [1u8; 3].g::<u8>(); G::<()>::g::<u8>(&other::Far); other::Far.q(); G::<u8>::g::<i8>(&&mut other::Far); (1u8, other::Far).g::<()>(); <dyn other::FT as G>::k(); n(&<dyn other::FT as G>::k); n(&<[u8; 3] as G>::g::<i8>); n(&<[u8; 3] as G>::k);
  n(&abs); t::<Uu>(); { use std::future::Future; let f = af(1); n(&f); let mut f = Box::pin(f); let _ = f.as_mut().poll(&mut std::task::Context::from_waker(std::task::Waker::noop())); }
  let r = ret(); n(&r); r(); genr::<u8, 4>(); m!();
  t::<fn(&u8, &mut i8) -> &'static str>(); t::<for<'a> fn(&'a u8) -> &'a u8>(); t::<unsafe extern "C" fn(u8, ...) -> !>(); t::<extern "system" fn()>(); t::<fn(L<'_, u8>)>(); t::<fn(&dyn Fn(&u8))>(); t::<fn(Box<dyn for<'a> Big<&'a u8, X = &'a u8, Y = ()>>)>();
  t::<&(dyn std::fmt::Debug + Send)>(); t::<*mut (dyn Sync + Send + Unpin)>(); t::<dyn Send>(); t::<dyn Sync + Send>(); t::<dyn Sub<S = u8, R = i8>>(); t::<dyn Big<u8, X = (), Y = u8>>(); t::<dyn Big<u8, i8, Y = (), X = u8>>(); t::<dyn FnMut()>(); t::<dyn FnOnce((u8,), u8) -> (u8,)>(); t::<Box<dyn Fn(u8) -> !>>(); t::<dyn std::ops::Deref<Target = str> + Send>();
  t::<!>(); t::<str>(); t::<(u8, i8)>(); t::<[[u8; 2]; 3]>(); t::<*const [u8]>(); t::<&&'static mut str>(); t::<f64>(); t::<char>();
  let a = async || { struct InAc; t::<InAc>(); }; n(&a); let f = a(); n(&f); { use std::future::Future; let mut f = Box::pin(f); let _ = f.as_mut().poll(&mut std::task::Context::from_waker(std::task::Waker::noop())); }
  let c = |x: u8| { let d = move || { fn q() { struct InD; t::<InD>(); } q(); x }; n(&d); d() }; c(1);
  { impl G for Uu { type O = (); const K: usize = 0; fn k() { struct InB; t::<InB>(); } } } n(&<Uu as G>::k); <Uu as G>::k(); { struct Loc; impl Loc { fn z() { struct InL; t::<InL>(); } } Loc::z(); n(&Loc::z); impl G for Loc { type O = (); const K: usize = 0; } n(&Loc::k); }
  n(&M::Z); n(&Some::<u8>); n(&"".chars()); n(&str::len); n(&<*const u8>::cast_mut); n(&<[u8; 3]>::as_slice); n(&f64::sqrt); n(&"a".split(' ')); n(&Vec::<u8>::with_capacity); n(&<u8 as Into<u16>>::into); n(&u16::from as &dyn Fn(u8) -> u16); n(&<String as From<&str>>::from); n(&<Vec<u8> as IntoIterator>::into_iter); n(&std::mem::swap::<u8>); n(&<&[u8] as IntoIterator>::into_iter);
}
