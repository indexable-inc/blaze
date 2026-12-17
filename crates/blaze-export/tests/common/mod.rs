//! Test fixtures and exported bytes share one test heap for allocation and teardown.

use blaze_own::{Alloc, DropWith, LinearGuard, cap::Vec};

extern crate alloc as test_alloc;

pub(crate) type TestResult<T = ()> = Result<T, self::test_alloc::boxed::Box<dyn core::error::Error>>;

pub(crate) type TestGuard<T> = LinearGuard<T, fn(T)>;

pub(crate) type TestBytes = TestGuard<Vec<u8>>;

pub(crate) fn guard_bytes(#[blaze::consumes] bytes: Vec<u8>) -> TestBytes {
    guard(bytes)
}

pub(crate) fn guard<T: DropWith<Alloc<'static>>>(#[blaze::consumes] value: T) -> TestGuard<T> {
    fn release<T: DropWith<Alloc<'static>>>(#[blaze::consumes] value: T) {
        value.drop_with(blaze_own::testing::heap().alloc());
    }
    LinearGuard::new(value, release::<T>)
}
