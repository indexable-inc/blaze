//! The store check: `BLAZE_VERIFY_STORE=<rate>` recomputes that fraction of store hits and
//! compares the bytes.
//!
//! A store hit is a value the build took instead of computing it. Under the check a sampled
//! hit is computed again from its inputs, never from the store or a memo, and the two byte
//! strings must be equal; a difference is a [`Mismatch`] naming the function, the identity
//! it is stored under, the reads its entry recorded and the first byte where they differ.
//! Which hits are sampled is a pure function of the setting's seed and the hit's identity, so
//! one tree and one setting check the same entries every run (rule 25).
//!
//! The kernel implements [`Recompute`] for its compute steps and calls [`check`] on each hit;
//! a caller that recomputes in batches (blaze-codegen's driver) samples with
//! [`Setting::sampled`] and compares with [`compare`].
//!
//! This crate holds the two pieces every check of blaze's shares, so there is one of each:
//! [`Setting::sampled`], the one sampler (what to check when not everything is, a function of
//! the seed and the identity alone), and [`bytes`], the one byte comparison (where two byte
//! strings first differ, by the CPU's SIMD). The invalidation oracle, `blaze-v2-proof`, uses
//! both; it holds what compares two builds' records (`under`, `over`, `apart`).
//!
//! Everything here is on `core`: a setting is read in the allocator its caller names, a
//! refusal borrows what it names from its input, and the CPU's vector paths arrive as a
//! [`bytes::Paths`] the driver made once (nothing reads the machine here).

#![no_std]
#![feature(allocator_api)]
// blaze's lints and its core marker name their tool; inert under rustc.
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]

pub mod bytes;

pub use bytes::Paths;

use core::alloc::Allocator;
use core::fmt;
use core::num::ParseFloatError;
use core::ops::Deref;

use blaze_data::{Cursor, FromValue, ShapeError};
use blaze_ids::{ContentId, Hasher};

/// The variable, read from the request's environment (as `BLAZE_SANDBOX` is).
pub const VAR: &str = "BLAZE_VERIFY_STORE";

const SAMPLE_DOMAIN: &str = "blaze v2 verify store sample 1";

/// How much of the store's hits the build recomputes.
///
/// Written as a bare rate (`0.01`, `1`) or as one JSON object, which refuses unknown fields:
/// `{"rate": 0.01, "seed": 7}`. The seed picks which hits a rate below one samples, so CI can
/// rotate through the store. Unset, or a rate of zero, is off.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Setting {
    /// The fraction of hits recomputed, from 0 (none) to 1 (every one).
    pub rate: f64,
    /// Zero when the object has none.
    pub seed: u64,
}

/// The object form: `rate` required, `seed` optional, any other field refused.
impl<A: core::alloc::Allocator + Clone> FromValue<A> for Setting {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Setting, ShapeError<A>> {
        c.deny_unknown(&["rate", "seed"])?;
        Ok(Setting { rate: c.req("rate")?, seed: c.opt("seed")?.unwrap_or(0) })
    }
}

/// A value of [`VAR`] that is no [`Setting`]: the value, borrowed, and why.
pub enum SettingError<'v, A: Allocator> {
    /// It begins as an object and is no JSON.
    Json { value: &'v str, error: blaze_json::Error },
    /// A JSON object that is no setting: an unknown field, no `rate`, a field of another kind.
    Shape { value: &'v str, error: ShapeError<A> },
    /// A bare value that is no number.
    Rate { value: &'v str, error: ParseFloatError },
    /// A rate that is not from 0 to 1.
    OutOfRange { value: &'v str, rate: f64 },
}

impl<A: Allocator> SettingError<'_, A> {
    /// The value of [`VAR`] refused.
    pub fn value(&self) -> &str {
        match self {
            SettingError::Json { value, .. }
            | SettingError::Shape { value, .. }
            | SettingError::Rate { value, .. }
            | SettingError::OutOfRange { value, .. } => value,
        }
    }
}

impl<A: Allocator> fmt::Display for SettingError<'_, A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{VAR}={:?}: ", self.value())?;
        match self {
            SettingError::Json { error, .. } => write!(f, "{error}")?,
            SettingError::Shape { error, .. } => write!(f, "{error}")?,
            SettingError::Rate { error, .. } => write!(f, "{error}")?,
            SettingError::OutOfRange { rate, .. } => write!(f, "the rate {rate} is not from 0 to 1")?,
        }
        f.write_str("; it takes a rate from 0 to 1 (`0.01`) or `{\"rate\": 0.01, \"seed\": 7}`")
    }
}

impl<A: Allocator> fmt::Debug for SettingError<'_, A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

impl<A: Allocator> core::error::Error for SettingError<'_, A> {}

impl Default for Setting {
    fn default() -> Setting {
        Setting::OFF
    }
}

impl Setting {
    pub const OFF: Setting = Setting { rate: 0.0, seed: 0 };

    /// Every hit, seed 0.
    pub const ALL: Setting = Setting { rate: 1.0, seed: 0 };

    /// The setting `value` spells. An object form is read in `alloc`, and freed before this
    /// returns; what a refusal holds of it is in `alloc` too.
    pub fn parse<A: Allocator + Clone>(value: &str, alloc: A) -> Result<Setting, SettingError<'_, A>> {
        let trimmed = value.trim();
        let setting = if trimmed.starts_with('{') {
            let object = blaze_json::read_in(trimmed.as_bytes(), blaze_json::Limits::DEFAULT, alloc.clone())
                .map_err(|error| SettingError::Json { value, error })?;
            Cursor::root(&object, alloc).get::<Setting>().map_err(|error| SettingError::Shape { value, error })?
        } else {
            let rate = trimmed.parse::<f64>().map_err(|error| SettingError::Rate { value, error })?;
            Setting { rate, seed: 0 }
        };
        if !(0.0..=1.0).contains(&setting.rate) {
            return Err(SettingError::OutOfRange { value, rate: setting.rate });
        }
        Ok(setting)
    }

    /// The setting of a request whose environment is `env` (each variable's name and value):
    /// [`Setting::OFF`] when it names no [`VAR`], the last one when it names it more than once
    /// (as a shell's does).
    pub fn from_env<'v, A: Allocator + Clone>(
        env: &[(&'v str, &'v str)],
        alloc: A,
    ) -> Result<Setting, SettingError<'v, A>> {
        match env.iter().rev().find(|(name, _)| *name == VAR) {
            Some(&(_, value)) => Setting::parse(value, alloc),
            None => Ok(Setting::OFF),
        }
    }

    pub fn is_off(&self) -> bool {
        self.rate <= 0.0
    }

    /// This setting at a rate of at least `rate`, its seed kept: what a build that must be
    /// checked runs with whatever its request asked (blaze-cargo's `serve::dev_toolchain`).
    pub fn at_least(self, rate: f64) -> Setting {
        Setting { rate: self.rate.max(rate), ..self }
    }

    /// Whether the hit stored under `identity` is recomputed: the first eight bytes of
    /// `hash(seed, identity)` below `rate` of their range, so a rate of one takes every hit
    /// and zero none.
    pub fn sampled(&self, identity: &ContentId) -> bool {
        if self.is_off() {
            return false;
        }
        if self.rate >= 1.0 {
            return true;
        }
        let drawn =
            Hasher::new(SAMPLE_DOMAIN).update(&self.seed.to_le_bytes()).id(identity).finish();
        let word = u64::from_le_bytes(drawn.0[..8].try_into().expect("eight bytes"));
        // `rate * 2^64`, below `2^64` as the rate is below one.
        (word as f64) < self.rate * 18_446_744_073_709_551_616.0
    }
}

/// One read a stored entry recorded: what was read and the content hash it had.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RecordedRead<'a> {
    pub what: &'a str,
    pub hash: ContentId,
}

/// A store hit the build took instead of computing it.
#[derive(Clone, Copy, Debug)]
pub struct Hit<'a> {
    /// The function, instance or value's path, as an error names it.
    pub function: &'a str,
    /// What it is stored under: the kernel's identity (the item's code identity, the compute
    /// step's `CodeId` and the target and flags), or a codegen template's store key.
    pub identity: ContentId,
    /// The reads its entry recorded; none for an entry keyed by its whole content, as
    /// codegen's templates are today.
    pub reads: &'a [RecordedRead<'a>],
    /// The bytes the store gave.
    pub stored: &'a [u8],
}

/// What a compute step implements to be checked: the value of `hit` computed again from its
/// inputs, never read from the store or a memo. `Err` is why it could not be computed.
pub trait Recompute {
    /// The value's bytes, in whatever the step holds them in (its frame's vector, a mapping).
    type Bytes: Deref<Target = [u8]>;
    /// Why the step could not compute it: the step's own typed error.
    type Error: fmt::Display;

    fn recompute(&self, hit: &Hit<'_>) -> Result<Self::Bytes, Self::Error>;
}

/// A recomputed value that is not the stored one: what it names borrowed from the [`Hit`].
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Mismatch<'a> {
    pub function: &'a str,
    pub identity: ContentId,
    /// The entry's reads.
    pub reads: &'a [RecordedRead<'a>],
    /// The first byte offset at which they differ: the shorter's length when one is the
    /// other's prefix.
    pub at: usize,
    /// The stored byte at `at`, `None` past its end.
    pub stored: Option<u8>,
    /// The recomputed byte at `at`, `None` past its end.
    pub recomputed: Option<u8>,
    pub stored_len: usize,
    pub recomputed_len: usize,
}

struct Byte(Option<u8>);

impl fmt::Display for Byte {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.0 {
            Some(byte) => write!(f, "{byte:#04x}"),
            None => f.write_str("its end"),
        }
    }
}

impl fmt::Display for Mismatch<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{VAR}: the store's value of `{}` (identity {:x}) is not what computing it again gives: \
             they differ first at byte {} (stored {}, recomputed {}; {} bytes stored, {} recomputed); ",
            self.function,
            self.identity,
            self.at,
            Byte(self.stored),
            Byte(self.recomputed),
            self.stored_len,
            self.recomputed_len,
        )?;
        if self.reads.is_empty() {
            return f.write_str("its entry recorded no reads (it is keyed by its whole content)");
        }
        f.write_str("its entry's reads: ")?;
        for (n, read) in self.reads.iter().enumerate() {
            if n > 0 {
                f.write_str(", ")?;
            }
            write!(f, "{} = {}", read.what, read.hash)?;
        }
        Ok(())
    }
}

impl core::error::Error for Mismatch<'_> {}

/// Why a sampled hit failed its check: `E` is the step's [`Recompute::Error`].
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum VerifyError<'a, E> {
    Mismatch(Mismatch<'a>),
    /// Computing it again failed, where the store had a value.
    Recompute {
        function: &'a str,
        identity: ContentId,
        why: E,
    },
}

impl<E: fmt::Display> fmt::Display for VerifyError<'_, E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            VerifyError::Mismatch(it) => it.fmt(f),
            VerifyError::Recompute { function, identity, why } => write!(
                f,
                "{VAR}: the store has a value of `{function}` (identity {identity:x}), and computing it again failed: {why}"
            ),
        }
    }
}

impl<E: fmt::Display + fmt::Debug> core::error::Error for VerifyError<'_, E> {}

/// `Ok` when `recomputed` is the bytes `hit` holds, else the [`Mismatch`] naming where; compared
/// by the fastest of `paths`.
pub fn compare<'a>(paths: Paths, hit: &Hit<'a>, recomputed: &[u8]) -> Result<(), Mismatch<'a>> {
    let Some(at) = bytes::first_difference(paths, hit.stored, recomputed) else { return Ok(()) };
    Err(Mismatch {
        function: hit.function,
        identity: hit.identity,
        reads: hit.reads,
        at,
        stored: hit.stored.get(at).copied(),
        recomputed: recomputed.get(at).copied(),
        stored_len: hit.stored.len(),
        recomputed_len: recomputed.len(),
    })
}

/// Checks `hit` when `setting` samples it: `Ok(false)` when it does not, `Ok(true)` when
/// `step` computed it again to the same bytes (compared by the fastest of `paths`).
pub fn check<'a, R: Recompute>(
    setting: &Setting,
    paths: Paths,
    hit: &Hit<'a>,
    step: &R,
) -> Result<bool, VerifyError<'a, R::Error>> {
    if !setting.sampled(&hit.identity) {
        return Ok(false);
    }
    let recomputed = step.recompute(hit).map_err(|why| VerifyError::Recompute {
        function: hit.function,
        identity: hit.identity,
        why,
    })?;
    compare(paths, hit, &recomputed).map_err(VerifyError::Mismatch)?;
    Ok(true)
}

#[cfg(test)]
mod tests;
