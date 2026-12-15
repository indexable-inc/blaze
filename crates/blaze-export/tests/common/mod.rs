//! Unit and integration tests use the same test heap for export and teardown.

use blaze_own::{DropWith, LinearGuard, cap::Vec};

pub(crate) type TestBytes = LinearGuard<Vec<u8>, fn(Vec<u8>)>;

pub(crate) fn guard_bytes(#[blaze::consumes] bytes: Vec<u8>) -> TestBytes {
    fn release(#[blaze::consumes] bytes: Vec<u8>) {
        bytes.drop_with(blaze_own::testing::heap().alloc());
    }
    LinearGuard::new(bytes, release)
}
