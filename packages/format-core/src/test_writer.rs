//! Shared heap-backed capability buffer for the format and format-core writer tests.

use core::ops::{Deref, DerefMut};

use blaze_own::{cap::Vec, testing::heap};

use crate::{WriteBuffer, WriterIn};

/// These writers always grow and release their buffers on the same test heap.
pub(crate) struct TestHeap;

pub(crate) struct TestBytes(Vec<u8>);

impl WriterIn for TestHeap {
    type Buffer = TestBytes;

    fn buffer(self, capacity: usize) -> TestBytes {
        with alloc = heap().alloc() { TestBytes(Vec::with_capacity(capacity)) }
    }
}

impl Deref for TestBytes {
    type Target = [u8];

    fn deref(&self) -> &[u8] {
        self.as_slice()
    }
}

impl DerefMut for TestBytes {
    fn deref_mut(&mut self) -> &mut [u8] {
        self.as_mut_slice()
    }
}

impl TestBytes {
    pub(crate) fn capacity(&self) -> usize {
        self.0.capacity()
    }

    pub(crate) fn as_slice(&self) -> &[u8] {
        self.0.as_slice()
    }
}

impl Drop for TestBytes {
    fn drop(&mut self) {
        with alloc = heap().alloc() { self.0.clear_and_free() }
    }
}

impl WriteBuffer for TestBytes {
    type In = TestHeap;

    fn len(&self) -> usize {
        self.0.len()
    }

    fn clear(&mut self) {
        self.0.clear();
    }

    fn reserve(&mut self, additional: usize) {
        with alloc = heap().alloc() { self.0.reserve(additional) }
    }

    fn extend_from_slice(&mut self, bytes: &[u8]) {
        with alloc = heap().alloc() { self.0.extend_from_slice(bytes) }
    }

    fn resize(&mut self, len: usize, fill: u8) {
        with alloc = heap().alloc() { self.0.resize(len, fill) }
    }

    fn as_mut_slice(&mut self) -> &mut [u8] {
        self.0.as_mut_slice()
    }
}
