//! Zero-alloc typed linear timer requests (`blaze_core::request::{Sleep, SleepOpts}`).

#![blaze::sans_io]

use core::time::Duration;

pub use blaze_core::request::{Sleep, SleepOpts};

/// Constructs a typed linear [`Sleep`] request lasting `after` on the driver's monotonic or
/// virtual clock.
#[inline]
pub fn sleep(after: Duration) -> Sleep {
    Sleep::new(SleepOpts { after })
}
