//! Phase memory totals and shared decimal gigabyte formatting.

use core::fmt;

/// A stage's phases' memory, summed: the arena's most is the most of any
/// one of its phases; the rest are sums.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct StageMem {
    pub phases: u32,
    pub arena_most: u64,
    pub returned: u64,
    pub live_at_end: u64,
    pub kept_on_heap: i64,
}

impl StageMem {
    pub fn record(&mut self, arena_most: u64, returned: u64, live_at_end: u64, kept_on_heap: i64) {
        self.phases = self.phases.saturating_add(1);
        self.arena_most = self.arena_most.max(arena_most);
        self.returned = self.returned.saturating_add(returned);
        self.live_at_end = self.live_at_end.saturating_add(live_at_end);
        self.kept_on_heap = self.kept_on_heap.saturating_add(kept_on_heap);
    }
}

/// A stage's line, no line's end: the status's and the end profile's one form (engine_status.rs
/// `write_status`). The gigabytes for a person, then every number in bytes for a reader.
pub fn row(stage: impl fmt::Debug, at: &StageMem, into: &mut impl fmt::Write) -> fmt::Result {
    write!(
        into,
        "memory ({stage:?}): arena most {} GB, returned {} GB · kept past the phase on the heap {} GB (floor 0) · in bytes: arena most {}, returned {}, kept past the phase on the heap {}, phases {}, blocks left live {}",
        Gb(at.arena_most),
        Gb(at.returned),
        SignedGb(at.kept_on_heap),
        at.arena_most,
        at.returned,
        at.kept_on_heap,
        at.phases,
        at.live_at_end
    )
}

/// Gigabytes (10^9) to a tenth.
pub struct Gb(pub u64);

impl fmt::Display for Gb {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let tenths = self.0 / 100_000_000;
        write!(f, "{}.{}", tenths / 10, tenths % 10)
    }
}

/// Signed gigabytes to a tenth.
struct SignedGb(i64);

impl fmt::Display for SignedGb {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.0 < 0 {
            f.write_str("-")?;
        }
        Gb(self.0.unsigned_abs()).fmt(f)
    }
}
