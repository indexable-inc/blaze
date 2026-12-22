// rustc --crate-type lib -Zprint-type-sizes --emit=llvm-ir -o /tmp/bl6oracle.ll oracle.rs
#![allow(dead_code)]
#![feature(repr_simd)]
struct A(u8,u64,u16);
#[repr(C)] struct B(u8,u64,u16);
#[repr(packed(2))] struct C(u8,u64,u16);
#[repr(align(32))] struct D(u8,u64,u16);
#[repr(transparent)] struct E((),u64);
#[repr(simd)] struct F([u32;4]);
enum G { X, Y(bool) }
enum H { X, Y(u32) }
#[repr(C)] enum I { X, Y(u32) }
#[repr(u8)] enum J { X, Y(u32) }
struct K(u8, [u8;8], u32);
struct L(u8,bool,u16);
enum M { X, Y(&'static [u8]) }
struct N(u8,bool);
struct O([u8;4],u32,u8);
struct P(bool,u8,u16);
struct Q(u8,u16,bool,u8);
struct R(u8,u8,bool,u8);
struct S(u8,u8,bool,u32);
pub fn sizes() -> usize {
    core::mem::size_of::<(A,B,C,D,E,F,G,H,I,J,K,L,M,N,O,P,Q,R,S)>()
}
