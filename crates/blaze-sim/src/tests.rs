//! The layers the driver is built on, proved with the driver: the tests of [`crate::tape`],
//! [`crate::text`] and [`crate::search`] run through [`crate::check`](fn@crate::check) and
//! [`crate::control`](fn@crate::control), which are built on those layers. They sit here, above
//! every module, so that no module imports from one built on it.

use blaze_own::{DropWith, LinearGuard, cap, testing::heap};

mod board;
mod broke;
mod limits;
mod observe;
mod search;
mod storage;
mod tape;
mod text;
mod unified;

pub(crate) type ScratchValues = LinearGuard<cap::Vec<u64>, fn(cap::Vec<u64>)>;

pub(crate) fn scratch_values() -> ScratchValues {
    let release: fn(cap::Vec<u64>) = |values| values.drop_with(heap().alloc());
    LinearGuard::new(cap::Vec::new(), release)
}

pub(crate) fn with_replay_values<R>(record: &crate::tape::Record, read: impl FnOnce(&[u64]) -> R) -> R {
    let mut values = scratch_values();
    with alloc = heap().alloc() {
        record.values_cap(&mut values);
    }
    read(values.as_slice())
}
