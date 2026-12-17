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

pub(crate) type ScratchValues = LinearGuard<cap::Vec<u64>, fn(cap::Vec<u64>)>;

pub(crate) fn scratch_values() -> ScratchValues {
    let release: fn(cap::Vec<u64>) = |values| values.drop_with(heap().alloc());
    LinearGuard::new(cap::Vec::new(), release)
}

pub(crate) fn replay_values(record: &crate::tape::Record) -> ScratchValues {
    let mut values = scratch_values();
    with alloc = heap().alloc() {
        record.values_cap(&mut values);
    }
    values
}
