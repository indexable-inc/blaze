//! Integer telemetry: [`Nanos<K>`], [`Bytes<K>`], [`Count<K>`], each over `u64`. No `+` or `-`
//! operator: an operator on `u64` wraps silently in a release build, so every sum and difference
//! is a named method that says what happens at the edge (`checked_*` gives `None`,
//! `saturating_*` stops at the edge). No operation mixes kinds: `Nanos<Wall>` and `Nanos<Cpu>`
//! have no sum, and a ratio is of one kind over the same kind.
//!
//! # `blaze_int::time` and this module: the plan for its owner (rule 30)
//!
//! Today `blaze_int::time` has `Nanos(pub u64)` (an instant OR a length of time, untyped),
//! `Deadline(Nanos)` and `trait Clock { fn now(&self) -> Nanos; }`; blaze-text depends on
//! blaze-int and blaze-units depends on blaze-text, so blaze-units cannot be below blaze-int.
//! The one home for time is REPLACE, not wrap, in four steps, each a whole port (rule 24):
//!
//! 1. blaze-int's owner adds `Instant(u64)` beside `Nanos` in `blaze_int::time` (nanoseconds
//!    since a clock's origin), changes `Clock::now` to return `Instant` and `Deadline` to hold
//!    one, with `Instant::since(self, earlier) -> u64` and `Instant::after(self, ns: u64)`.
//!    Every caller that used `Nanos` as an instant moves to `Instant`; what is left of
//!    `blaze_int::time::Nanos` is lengths of time.
//! 2. Every remaining use of `blaze_int::time::Nanos` (a length) moves to
//!    `blaze_units::Nanos<Wall>` (or `<Cpu>` where it is processor time), and
//!    `Instant::since` returns `Nanos<Wall>`. That needs `Instant`, `Clock` and `Deadline` to
//!    move to a crate that may depend on blaze-units: they move to `blaze_units::time` (this
//!    crate), which depends on nothing that depends on blaze-int's time module.
//! 3. `blaze_int::time` is deleted, and a ban on the old path is added (rule 30); blaze-int
//!    keeps only integer conversions, so blaze-text's dependency on it stays acyclic.
//! 4. blaze-sim's `flight::Nanos` (its own virtual-clock time) moves to `Instant` in the same
//!    batch.
//!
//! Until step 2, the two types meet at one place, `Nanos::<Wall>::new(blaze_int_nanos.0)`.

use core::{marker::PhantomData, ops::Div};

use crate::kind::{ByteKind, Counted, TimeKind};

// Include the dimension in the type even if a caller implements several kind traits on K.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct Nanoseconds<K: TimeKind>(PhantomData<K>);

/// A length of time in nanoseconds, of a kind (`Nanos<Wall>` or `Nanos<Cpu>`).
pub type Nanos<K> = Measurement<Nanoseconds<K>>;

impl<K: TimeKind> core::fmt::Debug for Nanos<K> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Nanos").field("ns", &self.value).field("kind", &PhantomData::<K>).finish()
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct ByteTotal<K: ByteKind>(PhantomData<K>);

/// A number of bytes, of a kind (`Bytes<Resident>`, `Bytes<Read>`, ...).
pub type Bytes<K> = Measurement<ByteTotal<K>>;

impl<K: ByteKind> core::fmt::Debug for Bytes<K> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Bytes").field("bytes", &self.value).field("kind", &PhantomData::<K>).finish()
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct Things<K: Counted>(PhantomData<K>);

/// A number of things, the kind naming what (`Count<Cells>`).
pub type Count<K> = Measurement<Things<K>>;

impl<K: Counted> core::fmt::Debug for Count<K> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Count").field("n", &self.value).field("kind", &PhantomData::<K>).finish()
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct Measurement<U> {
    value: u64,
    unit: PhantomData<U>,
}

impl<U> Measurement<U> {
    /// None.
    pub const ZERO: Self = Self::new(0);

    /// A measurement of `n` units.
    pub const fn new(n: u64) -> Self {
        Self { value: n, unit: PhantomData }
    }

    /// The number of units.
    pub const fn get(self) -> u64 {
        self.value
    }

    /// The sum, or `None` past `u64::MAX`.
    pub const fn checked_add(self, o: Self) -> Option<Self> {
        match self.value.checked_add(o.value) {
            Some(v) => Some(Self::new(v)),
            None => None,
        }
    }

    /// The sum, stopping at `u64::MAX`.
    pub const fn saturating_add(self, o: Self) -> Self {
        Self::new(self.value.saturating_add(o.value))
    }

    /// The difference, or `None` below zero.
    pub const fn checked_sub(self, o: Self) -> Option<Self> {
        match self.value.checked_sub(o.value) {
            Some(v) => Some(Self::new(v)),
            None => None,
        }
    }

    /// The difference, stopping at zero.
    pub const fn saturating_sub(self, o: Self) -> Self {
        Self::new(self.value.saturating_sub(o.value))
    }

    /// `k` times this, or `None` past `u64::MAX`.
    pub const fn checked_mul(self, k: u64) -> Option<Self> {
        match self.value.checked_mul(k) {
            Some(v) => Some(Self::new(v)),
            None => None,
        }
    }

    /// `k` times this, stopping at `u64::MAX`.
    pub const fn saturating_mul(self, k: u64) -> Self {
        Self::new(self.value.saturating_mul(k))
    }

    /// This divided by `k`, rounded down, or `None` for `k == 0`.
    pub const fn checked_div(self, k: u64) -> Option<Self> {
        match self.value.checked_div(k) {
            Some(v) => Some(Self::new(v)),
            None => None,
        }
    }
}

impl<U> Div for Measurement<U> {
    type Output = f64;
    /// The ratio of two of one kind, as f64 (`inf` or NaN over zero, as IEEE says).
    fn div(self, o: Self) -> f64 {
        crate::exact::ratio(self.value, o.value)
    }
}
