// Probe sources that `zig build ladder -- --probes` gives to our compiler and to rustc.
//# assoc
pub fn f(x: Vec<u8>) { let _ = std::boxed::Box::<u8>::try_new(1); }
//# bound
pub fn f<T: core::marker::Tuple>(_: T) {}
//# const_closure
pub const V: fn() -> String = || String::from("a");
//# const_deref
pub const fn f(g: &String) -> &str { &**g }
//# const_enabled
#![feature(const_trait_impl, const_cmp)] pub const V: bool = Some(1u8) == None;
//# const_eq
pub const V: bool = Some(1u8) == None;
//# const_loop
pub const fn f() { for _ in 0..1 {} }
//# const_panic
pub const fn f(x: u8) -> u8 { assert!(x > 1, "no"); if x == 7 { panic!("seven") } match x { 9 => unreachable!(), _ => x } }
//# const_ptr
pub const fn f(g: fn() -> u8) -> u8 { g() }
//# const_take
pub const fn f(x: &mut Vec<u8>) -> u8 { *core::ptr::NonNull::<u8>::dangling().as_ptr() as u8 }
//# const_unstable
pub const V: usize = core::mem::variant_count::<Option<u8>>();
//# const_value
fn g() -> u8 { 1 } pub const V: fn() -> u8 = g; pub const W: Option<u8> = Some(u8::from_be(1)); pub const X: Vec<u8> = Vec::new();
//# enabled
#![feature(core_intrinsics)] #![allow(internal_features)] pub fn f() -> usize { core::intrinsics::size_of::<u8>() }
//# field
pub fn f(x: core::ops::Range<u8>) -> u8 { x.start }
//# implitem
pub struct S; impl Iterator for S { type Item = u8; fn next(&mut self) -> Option<u8> { None } fn advance_by(&mut self, _: usize) -> Result<(), core::num::NonZeroUsize> { Ok(()) } }
//# macro_arg
pub fn f() { assert!(core::intrinsics::size_of::<u8>() == 1); }
//# macros_
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default, PartialOrd, Ord)] pub struct S(u8); pub fn f(x: u8) -> Vec<String> { assert!(x > 1, "a{}", x); assert_eq!(x, 2); println!("{x}"); debug_assert!(matches!(x, 2)); vec![format!("{}", x)] }
//# method
pub fn f(x: &mut std::slice::Iter<u8>) { let _ = x.advance_by(1); }
//# nonconst_fn
fn g() -> u8 { 1 } pub const V: u8 = g();
//# nonconst
pub const S: String = String::from("a");
//# ok_through
pub unsafe fn f(x: u32) -> f32 { std::intrinsics::transmute(x) }
//# path
pub fn f() -> usize { core::intrinsics::size_of::<u8>() }
//# trait_
pub struct S; impl core::iter::Step for S { fn steps_between(_: &S, _: &S) -> (usize, Option<usize>) { (0, None) } fn forward_checked(s: S, _: usize) -> Option<S> { Some(s) } fn backward_checked(s: S, _: usize) -> Option<S> { Some(s) } }
//# unstable_macro
pub fn f() -> &'static str { std::concat_bytes!(b"a"); "" }
//# use_
pub use core::intrinsics::size_of;
//# prelude_paths
pub fn f(x: Option<u8>) -> Result<String, std::fmt::Error> { let v: Vec<u8> = x.into_iter().collect(); Ok(v.len().to_string()) }
//# derives_generic
#[derive(Clone, Debug, PartialEq, Eq, Hash, Default, PartialOrd, Ord)] pub struct S<T> { pub a: T, pub b: Vec<T> }
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)] pub enum E { A, B(u8), C { x: u16 } }
//# question
pub fn f(x: &str) -> Result<u8, std::num::ParseIntError> { let n: u8 = x.parse()?; Ok(n) }
//# loops
pub fn f() -> u32 { let mut s = 0; for i in 0..10u32 { s += i; } while s > 100 { s -= 1; } s }
//# threads
use std::sync::{Arc, Mutex, atomic::{AtomicUsize, Ordering}};
pub fn f() -> usize { let a = Arc::new(AtomicUsize::new(0)); let m = Mutex::new(1u8); drop(m.lock()); a.fetch_add(1, Ordering::SeqCst) }
//# offset_of
#[repr(C)] pub struct S { a: u8, b: u32 } pub const O: usize = core::mem::offset_of!(S, b);
//# const_mem
pub const A: usize = core::mem::size_of::<u64>() + core::mem::align_of::<u32>();
//# addr_of
pub fn f(x: &u8) -> *const u8 { core::ptr::addr_of!(*x) }
//# unstable_type
pub fn f(_: &std::alloc::Global) {}
//# unstable_alloc_param
pub fn f(x: Vec<u8, std::alloc::System>) -> usize { x.len() }
//# error_generic
use std::error::{Error, Request}; #[derive(Debug)] pub struct E; impl std::fmt::Display for E { fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { f.write_str("e") } }
impl Error for E { fn provide<'a>(&'a self, r: &mut Request<'a>) { r.provide_ref::<E>(self); } }
//# stable_through_unstable
pub use core::unicode::conversions;
//# thread_local_
thread_local! { pub static T: std::cell::Cell<u8> = const { std::cell::Cell::new(1) }; }
//# simd
pub use core::simd::u8x16;
//# strict
pub fn f(p: *const u8) -> usize { p.addr() }
//# write_macros
use std::fmt::Write; pub fn f() -> String { let mut s = String::new(); write!(s, "{:?}", 1u8).unwrap(); writeln!(s, "x").unwrap(); s }
//# todo_
pub fn f(x: u8) -> u8 { match x { 0 => todo!(), 1 => unimplemented!("one"), n => n } }
//# never
pub type N = fn() -> !; pub fn f(x: !) {}
//# box_patterns
pub fn f(x: Box<u8>) -> u8 { let box y = x; y }
//# syntax_gate
pub const trait T { fn f(); }
//# auto_trait
pub auto trait A {}
//# specialization
pub trait T { fn f(); } impl<X> T for X { default fn f() {} }
//# decl_macro
pub macro m() { 1 }
//# repr_simd
#[repr(simd)] pub struct S([u8; 16]);
//# rustc_attr
#[rustc_nonnull_optimization_guaranteed] pub struct S(u8);
//# negative_impl
pub struct S; impl !Send for S {}
//# extern_type
extern "C" { pub type T; }
//# generic_const
pub struct S<const N: usize>([u8; N + 1]) where [u8; N + 1]: Sized;
//# default_field
pub struct S { pub a: u8 = 1 }
//# never_let
pub fn f() { let x: ! = panic!(); }
//# never_generic
pub fn f() -> Result<u8, !> { Ok(1) }
//# coroutine_yield
pub fn f() { let _ = #[coroutine] || { yield 1u8; }; }
//# become_
pub fn f() -> u8 { become f() }
//# yeet
pub fn f() -> Option<u8> { do yeet; }
//# try_block
pub fn f() -> Option<u8> { try { 1u8 } }
//# gen_block
pub fn f() { let _ = gen { yield 1u8; }; }
//# trait_alias
pub trait A = Clone;
//# assoc_default
pub trait T { type A = u8; }
//# inherent_assoc
pub struct S; impl S { pub type A = u8; }
//# type_alias_impl
pub type A = impl Clone; #[define_opaque(A)] pub fn f() -> A { 1u8 }
//# fn_angle
pub fn f<F: Fn<(u8,)>>(x: F) {}
//# const_impl
pub struct S; impl const Default for S { fn default() -> S { S } }
//# const_closure_syntax
pub fn f() { let _ = const || 1u8; }
//# static_closure
pub fn f() { let _ = static || 1u8; }
//# deref_pattern
pub fn f(x: String) { match x { deref!("a") => {} _ => {} } }
//# guard_pattern
pub fn f(x: u8) { match x { (1 if true) | 2 => {} _ => {} } }
//# expr_attr
pub fn f() -> u8 { #[inline] 1u8 }
//# unsafe_field
pub struct S { pub unsafe a: u8 }
//# unsafe_binder
pub fn f(x: unsafe<'a> &'a u8) {}
//# async_bound
pub fn f<F: async Fn()>(x: F) {}
//# async_fn_bound
pub fn f<F: AsyncFn()>(x: F) {}
//# negative_bound
pub fn f<F: !Clone>(x: F) {}
//# c_variadic_def
pub unsafe extern "C" fn f(x: u8, ...) {}
//# abi_vectorcall
pub extern "vectorcall" fn f() {}
//# abi_rust_call
pub extern "rust-call" fn f(x: ()) {}
//# abi_unknown
pub extern "nope" fn f() {}
//# return_notation
pub trait T { fn m() -> impl Sized; } pub fn f<X: T<m(..): Send>>() {}
//# super_let_
pub fn f() { super let x = 1u8; }
//# attr_marker
#[marker] pub trait T {}
//# attr_fundamental
#[fundamental] pub struct S;
//# attr_coverage
#[coverage(off)] pub fn f() {}
//# attr_optimize
#[optimize(size)] pub fn f() {}
//# attr_linkage
#[linkage = "weak"] pub fn f() {}
//# attr_thread_local
#[thread_local] pub static A: u8 = 1;
//# attr_ffi_pure
extern "C" { #[ffi_pure] pub fn f(); }
//# attr_ffi_const
extern "C" { #[ffi_const] pub fn f(); }
//# attr_stable
#[stable(feature = "a", since = "1.0.0")] pub fn f() {}
//# attr_unstable
#[unstable(feature = "a", issue = "none")] pub fn f() {}
//# attr_allow_internal
#[allow_internal_unstable(a)] macro_rules! m { () => {} }
//# attr_allow_internal_unsafe
#[allow_internal_unsafe] macro_rules! m { () => {} }
//# attr_must_not_suspend
#[must_not_suspend] pub struct S;
//# attr_naked
#[unsafe(naked)] pub extern "C" fn f() { core::arch::naked_asm!("ret") }
//# attr_doc_cfg
#[doc(cfg(unix))] pub fn f() {}
//# attr_doc_notable
#[doc(notable_trait)] pub trait T {}
//# attr_no_core
#![no_core]
//# attr_lang
#[lang = "sized"] pub trait S {}
//# attr_may_dangle
pub struct S<T>(T); unsafe impl<#[may_dangle] T> Drop for S<T> { fn drop(&mut self) {} }
//# attr_collapse
#[collapse_debuginfo(yes)] macro_rules! m { () => {} }
//# attr_link_cfg
#[link(name = "a", cfg(unix))] extern "C" {}
//# attr_needs_allocator
#![needs_allocator]
//# attr_do_not_recommend
pub trait T {} #[diagnostic::do_not_recommend] impl T for u8 {}
//# attr_unknown
#[nope] pub fn f() {}
//# attr_unknown_tool
#[nope::x] pub fn f() {}
//# feature_unknown
#![feature(nope_nope)] pub fn f() {}
//# feature_accepted
#![feature(let_chains)] pub fn f() {}
//# feature_syntax_enabled
#![feature(decl_macro, negative_impls, auto_traits, rustc_attrs)] pub macro m() { 1 } pub auto trait A {} pub struct S; impl !A for S {} #[rustc_dummy] pub fn f() {}
//# gated_but_removed
#[cfg(any())] pub auto trait A {} #[cfg(any())] pub macro m() { 1 }
//# cfg_overflow
#[cfg(overflow_checks)] pub fn f() {}
//# cfg_version
#[cfg(version("1.0"))] pub fn f() {}
//# cfg_atomic
#[cfg(target_has_atomic = "64")] pub fn f() {}
//# cfg_atomic_equal
#[cfg(target_has_atomic_equal_alignment = "64")] pub fn f() {}
//# cfg_thread_local
#[cfg(target_thread_local)] pub fn f() {}
//# let_chain
pub fn f(x: Option<u8>) -> u8 { if let Some(a) = x && a > 1 { a } else { 0 } }
//# if_let_guard
pub fn f(x: Option<u8>) -> u8 { match x { a if let Some(b) = a => b, _ => 0 } }
//# const_param_adt
pub struct A; pub struct S<const N: A>;
//# const_param_str
pub struct S<const N: &'static str>;
//# self_type
pub struct P<T>(T); pub struct S; impl S { pub fn f(self: P<S>) {} }
//# impl_in_let
pub fn f() { let x: impl Clone = 1u8; }
//# assoc_const_eq
pub trait T { const A: u8; } pub fn f<X: T<A = 1>>() {}
//# mut_ref_binding
pub fn f(x: (u8, u8)) { let (mut ref a, _) = x; }
//# explicit_auto_impl
pub struct S(*const u8); unsafe impl Send for S {} unsafe impl Sync for S {}
//# extern_impl
pub struct S; impl core::marker::Unpin for S {}
//# impl_fn_trait
pub struct S; impl FnOnce<()> for S { type Output = (); extern "rust-call" fn call_once(self, _: ()) {} }
//# ok_receivers
pub struct S; impl S { pub fn a(self: Box<Self>) {} pub fn b(self: &Self) {} pub fn c(self: std::pin::Pin<&mut Self>) {} pub fn d(self: std::rc::Rc<Self>) {} pub fn e(mut self) {} }
//# ok_const_params
pub struct S<const N: usize, const B: bool, const C: char>; pub struct A<T, const N: usize>([T; N]);
//# ok_attributes
#[inline(always)] #[must_use = "a"] #[doc(hidden)] #[allow(dead_code)] #[cfg_attr(unix, cold)] pub fn f() -> u8 { 1 } #[repr(C, align(8))] #[non_exhaustive] pub struct S; #[repr(transparent)] pub struct T(u8); #[deprecated(note = "x")] pub fn g() {}
//# ok_fn_traits
pub fn f<F>(x: F) -> u8 where F: Fn(u8) -> u8 { x(1) } pub fn g(x: &dyn Fn(u8) -> u8) -> u8 { x(1) } pub fn h() -> impl Fn(u8) -> u8 { |x| x }
//# ok_abi
pub extern "C" fn f() {} pub type F = unsafe extern "system" fn(u8) -> u8;
//# ok_bounds
pub fn f<T: ?Sized + Clone + Send + 'static>(_: &T) {} pub trait T { type A: Clone; const B: u8 = 1; fn g(&self) -> Self::A; }
//# ok_cfg
#[cfg(all(unix, not(windows), target_pointer_width = "64", target_os = "macos"))] pub fn f() -> bool { cfg!(debug_assertions) }
//# cfg_macro_gated
pub fn f() -> bool { cfg!(overflow_checks) }
//# ok_macros
pub fn f(x: u8) { assert!(x > 1, "a {x}"); assert_eq!(x, 2); debug_assert!(x > 0); println!("{x} {}", x); let _ = vec![1u8, 2]; let _ = matches!(x, 1 | 2); }
//# ok_pin_macro
pub fn f() { let x = std::pin::pin!(1u8); let _ = x; }
//# ok_offset_run
pub struct S { a: u8 } pub fn f() -> usize { std::mem::offset_of!(S, a) }
//# ok_async
pub async fn f() -> u8 { 1 }
//# ok_unsafe_extern
unsafe extern "C" { pub safe fn f(); }
//# ok_inline_const
pub fn f() -> u8 { const { 1 + 1 } }
//# ok_backtrace
pub fn f() -> std::backtrace::Backtrace { std::backtrace::Backtrace::capture() }
//# old_backtrace_method
pub fn f(e: &dyn std::error::Error) -> Option<&std::backtrace::Backtrace> { e.backtrace() }
//# fmt_from_fn
pub fn f() -> impl std::fmt::Debug { std::fmt::from_fn(|f| f.write_str("a")) }
//# const_fn_trait_bound
pub const fn f<T: Clone>(_: &T) {}
//# feature_const_trait
#![feature(const_trait_impl)] pub const trait T { fn f() -> u8; } pub struct S; const impl T for S { fn f() -> u8 { 1 } }
//# proc_macro_span
extern crate proc_macro; pub fn f(x: proc_macro::Span) -> proc_macro::Span { x.start() }
//# proc_macro_source
extern crate proc_macro; pub fn f(x: proc_macro::Span) -> Option<String> { x.source_text() }
//# panics_2018_style
pub fn f(x: u8) -> u8 { if x == 1 { panic!("a") } if x == 2 { unreachable!() } if x == 3 { unimplemented!() } assert!(x > 4, "b"); x }
//# const_asserts
pub const fn f(x: usize) { assert!(x > 1); assert!(x > 2, "c"); } const _: () = assert!(core::mem::size_of::<u8>() == 1);
//# feature_of_a_module_file
#![allow(stable_features)] #![feature(alloc_ffi)] pub fn f() {}
//# extern_types
extern "C" { type T; }
//# foreign_static
unsafe extern "C" { pub static S: u8; }
//# foreign_fn
unsafe extern "C" { pub fn f(x: u8) -> u8; } pub fn g() -> u8 { unsafe { f(1) } }
//# item_outside_trait
pub trait T { fn a(); } impl T for u8 { fn a() {} fn b() {} }
//# type_outside_trait
pub trait T {} impl T for u8 { type B = u8; }
//# const_outside_trait
pub trait T {} impl T for u8 { const B: u8 = 1; }
//# feature_of_another_target
#![allow(stable_features)] #![feature(windows_by_handle)] pub fn f() {}
//# capped_lint
#![deny(overflowing_literals)] pub fn wide() -> u8 { 256 }
