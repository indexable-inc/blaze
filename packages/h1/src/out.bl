//! Where a request's head or a response's body is written: blaze-own's vector, in the caller's
//! allocator.

#![blaze::sans_io]

use core::alloc::Allocator;

use blaze_own::{AllocFailure, Vec};

/// A byte buffer the writer and the parser append to.
pub trait Out {
    /// Room for `more` bytes, or why there is none.
    fn try_reserve_more(&mut self, more: usize) -> Result<(), AllocFailure>;
    /// `bytes` appended, or why they could not be.
    fn try_put(&mut self, bytes: &[u8]) -> Result<(), AllocFailure>;
}

impl<B: Allocator> Out for Vec<u8, B> {
    fn try_reserve_more(&mut self, more: usize) -> Result<(), AllocFailure> {
        self.try_reserve(more)
    }

    fn try_put(&mut self, bytes: &[u8]) -> Result<(), AllocFailure> {
        self.try_extend_from_slice(bytes)
    }
}
