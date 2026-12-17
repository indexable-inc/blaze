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

impl<T> core::ops::Deref for ScratchVecGuard<'_, T> {
    type Target = blaze_own::cap::Vec<T>;

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl<T> core::ops::DerefMut for ScratchVecGuard<'_, T> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.0
    }
}

impl<'a, T> ScratchVecGuard<'a, T> {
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
