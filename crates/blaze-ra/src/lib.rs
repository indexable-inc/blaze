//! AArch64 machine SSA, verification and register allocation.

#![no_std]
#![forbid(unsafe_code)]
#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]

#[cfg(test)]
extern crate alloc;

pub mod mfunc;
pub mod mra;
pub mod mra_chordal;
pub use mra::mra_fast;

/// Scratch storage paired with the allocator that must release it on every exit.
pub struct ScratchVecGuard<'a, T>(pub blaze_own::cap::Vec<T>, blaze_own::Alloc<'a>);

impl<'a, T> ScratchVecGuard<'a, T> {
    pub fn as_slice(&self) -> &[T] {
        self.0.as_slice()
    }

    pub fn as_mut_slice(&mut self) -> &mut [T] {
        self.0.as_mut_slice()
    }

    pub fn len(&self) -> usize {
        self.0.len()
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub fn allocator(&self) -> blaze_own::Alloc<'a> {
        self.1
    }

    pub fn into_vec(mut self) -> blaze_own::cap::Vec<T> {
        blaze_own::replace_linear(&mut self.0, blaze_own::cap::Vec::new())
    }
}

impl<T> Drop for ScratchVecGuard<'_, T> {
    fn drop(&mut self) {
        with alloc = self.1 { self.0.clear_and_free(); }
    }
}

pub fn guard_scratch<'a, T>(
    #[blaze::consumes] vec: blaze_own::cap::Vec<T>,
    alloc: blaze_own::Alloc<'a>,
) -> ScratchVecGuard<'a, T> {
    ScratchVecGuard(vec, alloc)
}

/// Keeps capability-owned scratch alive until its last use, including error paths.
pub fn scratch_vec<'a, T>(
    #[blaze::consumes] vec: blaze_own::cap::Vec<T>,
) -> ScratchVecGuard<'a, T>
using alloc: blaze_own::Alloc<'a> {
    guard_scratch(vec, alloc)
}

#[cfg(test)]
#[track_caller]
fn must_ok<T, E: core::fmt::Debug>(result: Result<T, E>) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("expected success, got {error:?}"),
    }
}

#[cfg(test)]
#[track_caller]
fn must_err<T: core::fmt::Debug, E>(result: Result<T, E>) -> E {
    match result {
        Err(error) => error,
        Ok(value) => panic!("expected failure, got {value:?}"),
    }
}

#[cfg(test)]
#[track_caller]
fn must_some<T>(value: Option<T>) -> T {
    match value {
        Some(inner) => inner,
        None => panic!("expected Some, got None"),
    }
}
