//! The checkout journal helper's sans-IO change-watcher core ([`since`]), session and wire
//! codec ([`helper`]), and monotonic timestamp wrapper ([`Nanos`]).
//!
//! Moved out of the deleted `blaze-watch` crate so `blaze-cli` owns the only journal-helper
//! core and wire directly (keeping `blaze-launch-rt/src/viewer.rs` as the one telemetry viewer).

pub(crate) mod helper;
pub(crate) mod since;

/// A time from the driver's clock, in nanoseconds. Only ever an event's field.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub(crate) struct Nanos(pub(crate) u64);

impl Nanos {
    pub(crate) const fn after(self, by: Nanos) -> Nanos {
        Nanos(self.0.saturating_add(by.0))
    }

    pub(crate) const fn secs(secs: u64) -> Nanos {
        Nanos(secs.saturating_mul(1_000_000_000))
    }

    pub(crate) const fn millis(ms: u64) -> Nanos {
        Nanos(ms.saturating_mul(1_000_000))
    }
}

/// Shared simulation helpers for [`since`] and [`helper`] tests.
#[cfg(test)]
pub(crate) fn harness(error: impl core::fmt::Display) -> blaze_sim::Broke {
    let text: blaze_own::String<blaze_own::testing::TestHeap> = blaze_own::format_in!(blaze_own::testing::TestHeap, "{error}");
    blaze_sim::Broke::Harness(std::string::String::from(text.as_str()))
}

/// An oracle's finding when `holds` is false.
#[cfg(test)]
pub(crate) fn oracle<T: AsRef<str>>(holds: bool, why: impl FnOnce() -> T) -> Result<(), blaze_sim::Broke> {
    match holds {
        true => Ok(()),
        false => Err(blaze_sim::Broke::oracle(why())),
    }
}
