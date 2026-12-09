//! First-class extensible `PatternDomain<T>` for Blaze's 2040 refinement subtyping, dead-arm
//! detection, and exhaustive `match` checking (`#![no_std]`, `#![forbid(unsafe_code)]`, zero
//! external crates).
//!
//! Any user-defined domain implementing [`PatternDomain<T>`] — subject to the two canonical trait
//! laws (`subset_sound` and `exhaustive_sound`) — plugs straight into [`check_domain_match`] and
//! Blaze's refinement subtyping / exhaustiveness checker with zero wrapper types:
//!
//! - [`IntIntervalDomain`]: exact canonical unions of signed 64-bit integer intervals
//!   (`0..=100`, `..0 | 101..`, `*`).
//! - [`SemverDomain`]: exact semantic version ranges over [`Semver`] (`^1.2.3`, `~1.2`,
//!   `>=1.0.0, <2.0.0`, `<1.0.0`, `*`, unions via `|`), computing exact missing-version witnesses
//!   (e.g. `^1.0.0` + `<1.0.0` → `Some(Semver(2, 0, 0))`) and flagging shadowed arms (`>=1.0.0`
//!   before `^1.2.0`).
//! - [`Ipv4CidrDomain`]: exact IPv4 CIDR prefix algebra over [`crate::cidr::Ipv4Net`] (`10.0.0.0/8`,
//!   `192.168.0.0/16`, `0.0.0.0/0`, unions via `|`) using an allocation-free iterative binary
//!   prefix-trie complement (stack depth ≤ 33, at most `O(32 * K)` visited nodes, `O(32 * K^2)`
//!   total comparisons over `K` covered prefixes).

#![forbid(unsafe_code)]

use core::fmt;
use core::net::Ipv4Addr;

use blaze_own::{Alloc, Vec};

use crate::cidr::{CidrError, Ipv4Net};

/// Maximum disjoint canonical intervals stored inline in an [`IntIntervalPat`] or [`SemverPat`].
pub const MAX_DOMAIN_INTERVALS: usize = 16;

/// Maximum CIDR prefixes stored inline in an [`Ipv4CidrPat`].
pub const MAX_CIDR_PREFIXES: usize = 16;

/// Typed parse failure returned by [`PatternDomain::parse`] (Rule 3: explicit, never silent).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DomainParseError {
    /// Input pattern string was empty or whitespace-only.
    Empty,
    /// Invalid integer literal or integer overflow while parsing a bound.
    InvalidNumber,
    /// Range syntax was malformed (e.g. bad operator, inverted `lo > hi`, missing bound).
    InvalidRange,
    /// SemVer comparator or version triplet was malformed.
    InvalidSemver,
    /// IPv4 CIDR prefix failed strict parsing in [`crate::cidr::Ipv4Net`].
    InvalidCidr(CidrError),
    /// Pattern exceeded the inline fixed capacity of disjunctive branches.
    TooManyBranches { max: usize },
}

impl fmt::Display for DomainParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            DomainParseError::Empty => f.write_str("pattern domain: empty pattern"),
            DomainParseError::InvalidNumber => f.write_str("pattern domain: invalid integer bound"),
            DomainParseError::InvalidRange => f.write_str("pattern domain: invalid range syntax"),
            DomainParseError::InvalidSemver => f.write_str("pattern domain: invalid semver pattern"),
            DomainParseError::InvalidCidr(err) => write!(f, "pattern domain: {err}"),
            DomainParseError::TooManyBranches { max } => {
                write!(f, "pattern domain: exceeded maximum of {max} pattern branches")
            }
        }
    }
}

impl core::error::Error for DomainParseError {}

/// First-class extensible domain pattern trait powering Blaze's refinement subtyping
/// (`T is Domain(A) <: T is Domain(B)`), dead/shadowed arm detection, and exhaustive `match`.
///
/// # Canonical Trait Laws (enforced by `blaze-verify::laws` & `lean/BlazeLir/LawfulTraits.lean`)
/// 1. **`subset_sound`:** `is_subset(a, b) && matches(a, x) ==> matches(b, x)` for all `a, b, x`.
/// 2. **`exhaustive_sound`:**
///    - `missing_witness(u, covered).is_none() && matches(u, x) ==> exists i. matches(covered[i], x)`
///    - `missing_witness(u, covered) == Some(w) ==> matches(u, w) && !exists i. matches(covered[i], w)`
pub trait PatternDomain<T> {
    /// Canonical parsed representation of a pattern in this domain.
    type Pat;

    /// Parses a domain pattern literal string into its canonical [`Self::Pat`].
    fn parse(src: &str) -> Result<Self::Pat, DomainParseError>;

    /// Returns `true` iff concrete value `val` belongs to `pat`.
    fn matches(pat: &Self::Pat, val: &T) -> bool;

    /// Returns `true` iff every value matching `a` is guaranteed to match `b` (`a ⊆ b`).
    fn is_subset(a: &Self::Pat, b: &Self::Pat) -> bool;

    /// Returns `Some(witness)` for a concrete value matching `universe` and matching NO pattern in
    /// `covered`, or `None` iff `covered` exhaustively covers every value in `universe`.
    fn missing_witness(universe: &Self::Pat, covered: &[Self::Pat]) -> Option<T>;

    /// Optional pattern intersection `a ∩ b` used by [`check_domain_match`] to detect arms that
    /// are unreachable inside a narrowed `universe` (default: `None`, checking `arm \ prior`).
    #[inline]
    fn intersect(a: &Self::Pat, b: &Self::Pat) -> Option<Self::Pat> {
        let _ = (a, b);
        None
    }
}

/// Typed planted-bug seam for `blaze-sim` soundness oracle controls (Rule 53).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PatternDomainPlant {
    /// Normal behavior — no planted bug.
    None,
    /// Skips computing the missing-witness exhaustiveness check and falsely reports exhaustive.
    SkipExhaustiveWitnessCheck,
}

/// Exact dead-arm and exhaustiveness report for a `match` over any [`PatternDomain<T>`].
#[derive(Debug)]
pub struct DomainMatchReport<'a, T> {
    /// Zero-based indices of arms that are completely shadowed by earlier arms (or empty).
    pub dead_arms: Vec<usize, Alloc<'a>>,
    /// Exact concrete value in `universe` not matched by any arm, or `None` if exhaustive.
    pub missing_witness: Option<T>,
    /// `true` iff every value in `universe` is matched by at least one arm (`missing_witness.is_none()`).
    pub exhaustive: bool,
}

/// Checks a sequence of `arms` against `universe` for ANY [`PatternDomain<T>`], reporting:
/// - every dead / shadowed arm index (an arm `k` is dead iff `arms[..k]` already covers every
///   value matched by `arms[k]`),
/// - an exact [`DomainMatchReport::missing_witness`] if non-exhaustive, and
/// - whether the match is 100% [`DomainMatchReport::exhaustive`].
pub fn check_domain_match<'a, T, D: PatternDomain<T>>(
    universe: &D::Pat,
    arms: &[D::Pat],
    alloc: Alloc<'a>,
) -> DomainMatchReport<'a, T> {
    check_domain_match_planted::<T, D>(universe, arms, alloc, PatternDomainPlant::None)
}

/// Planted-bug variant of [`check_domain_match`] for `blaze-sim` oracle controls.
pub fn check_domain_match_planted<'a, T, D: PatternDomain<T>>(
    universe: &D::Pat,
    arms: &[D::Pat],
    alloc: Alloc<'a>,
    plant: PatternDomainPlant,
) -> DomainMatchReport<'a, T> {
    let mut dead_arms: Vec<usize, Alloc<'a>> = Vec::new_in(alloc);
    for (idx, arm) in arms.iter().enumerate() {
        // An arm `k` is unreachable/dead iff `(arm ∩ universe)` has no witness outside earlier
        // arms `arms[..k]` (when the domain provides `intersect`; otherwise checks `arm \ arms[..k]`).
        let is_dead = match D::intersect(arm, universe) {
            Some(narrowed) => D::missing_witness(&narrowed, &arms[..idx]).is_none(),
            None => D::missing_witness(arm, &arms[..idx]).is_none(),
        };
        if is_dead {
            dead_arms.push(idx);
        }
    }

    let missing_witness = match plant {
        PatternDomainPlant::None => D::missing_witness(universe, arms),
        PatternDomainPlant::SkipExhaustiveWitnessCheck => None,
    };
    let exhaustive = missing_witness.is_none();

    DomainMatchReport { dead_arms, missing_witness, exhaustive }
}

/// Violation detected when checking [`PatternDomain`] laws against concrete probe values.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PatternDomainLawViolation<T> {
    /// `is_subset(pats[a], pats[b])` was `true`, yet `witness` matched `a` and NOT `b`.
    SubsetUnsound { a_index: usize, b_index: usize, witness: T },
    /// `missing_witness(universe, arms)` was `None`, yet `witness` matched `universe` and no arm.
    ExhaustiveUnsound { witness: T },
    /// `missing_witness(universe, arms)` returned `Some(witness)`, yet `witness` is NOT in
    /// `universe` or IS already matched by an arm.
    InvalidMissingWitness { witness: T },
}

/// Verifies `subset_sound` and `exhaustive_sound` for any [`PatternDomain<T>`] against concrete
/// patterns and probe values.
pub fn verify_pattern_domain_laws<T: Copy, D: PatternDomain<T>>(
    pats: &[D::Pat],
    universe: &D::Pat,
    arms: &[D::Pat],
    samples: &[T],
) -> Result<(), PatternDomainLawViolation<T>> {
    verify_pattern_domain_laws_planted::<T, D>(
        pats,
        universe,
        arms,
        samples,
        PatternDomainPlant::None,
    )
}

/// Planted-bug variant of [`verify_pattern_domain_laws`].
pub fn verify_pattern_domain_laws_planted<T: Copy, D: PatternDomain<T>>(
    pats: &[D::Pat],
    universe: &D::Pat,
    arms: &[D::Pat],
    samples: &[T],
    plant: PatternDomainPlant,
) -> Result<(), PatternDomainLawViolation<T>> {
    for (ai, a) in pats.iter().enumerate() {
        for (bi, b) in pats.iter().enumerate() {
            if D::is_subset(a, b) {
                for &x in samples {
                    if D::matches(a, &x) && !D::matches(b, &x) {
                        return Err(PatternDomainLawViolation::SubsetUnsound {
                            a_index: ai,
                            b_index: bi,
                            witness: x,
                        });
                    }
                }
            }
        }
    }

    let witness_opt = match plant {
        PatternDomainPlant::None => D::missing_witness(universe, arms),
        PatternDomainPlant::SkipExhaustiveWitnessCheck => None,
    };

    match witness_opt {
        None => {
            for &x in samples {
                if D::matches(universe, &x) && !arms.iter().any(|arm| D::matches(arm, &x)) {
                    return Err(PatternDomainLawViolation::ExhaustiveUnsound { witness: x });
                }
            }
        }
        Some(w) => {
            if !D::matches(universe, &w) || arms.iter().any(|arm| D::matches(arm, &w)) {
                return Err(PatternDomainLawViolation::InvalidMissingWitness { witness: w });
            }
        }
    }

    Ok(())
}

// =================================================================================================
// 1. `IntIntervalDomain`: exact signed 64-bit integer interval algebra
// =================================================================================================

/// Inclusive signed 64-bit integer interval `[lo..=hi]` with invariant `lo <= hi`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct IntInterval {
    pub lo: i64,
    pub hi: i64,
}

impl IntInterval {
    /// Full `i64` universe `[i64::MIN..=i64::MAX]`.
    pub const FULL: Self = Self { lo: i64::MIN, hi: i64::MAX };

    /// Constructs an interval if `lo <= hi`.
    #[inline]
    pub const fn new(lo: i64, hi: i64) -> Option<Self> {
        if lo <= hi { Some(Self { lo, hi }) } else { None }
    }

    /// Returns `true` iff `self` contains `val`.
    #[inline]
    pub const fn contains(self, val: i64) -> bool {
        self.lo <= val && val <= self.hi
    }

    /// Returns `true` iff `self` is a subset of `other`.
    #[inline]
    pub const fn is_subset_of(self, other: Self) -> bool {
        other.lo <= self.lo && self.hi <= other.hi
    }
}

/// Canonical sorted, disjoint, non-adjacent union of up to [`MAX_DOMAIN_INTERVALS`] `i64` ranges.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct IntIntervalPat {
    intervals: [IntInterval; MAX_DOMAIN_INTERVALS],
    len: u8,
}

impl IntIntervalPat {
    /// Empty pattern (matches no `i64`).
    pub const EMPTY: Self = Self {
        intervals: [IntInterval { lo: 0, hi: 0 }; MAX_DOMAIN_INTERVALS],
        len: 0,
    };

    /// Full universe pattern `*` (`i64::MIN..=i64::MAX`).
    pub const FULL: Self = {
        let mut intervals = [IntInterval { lo: 0, hi: 0 }; MAX_DOMAIN_INTERVALS];
        intervals[0] = IntInterval::FULL;
        Self { intervals, len: 1 }
    };

    /// Constructs a canonical pattern from a slice of inclusive intervals (sorting & merging
    /// overlapping or adjacent intervals). Refuses any inverted interval (`lo > hi`).
    pub fn from_intervals(raw: &[IntInterval]) -> Result<Self, DomainParseError> {
        let mut buf = [IntInterval { lo: 0, hi: 0 }; MAX_DOMAIN_INTERVALS];
        let mut n = 0usize;
        for &iv in raw {
            if iv.lo > iv.hi {
                return Err(DomainParseError::InvalidRange);
            }
            if n >= MAX_DOMAIN_INTERVALS {
                return Err(DomainParseError::TooManyBranches { max: MAX_DOMAIN_INTERVALS });
            }
            buf[n] = iv;
            n += 1;
        }
        // Insertion sort by `(lo, hi)` (zero alloc, tiny N <= 16).
        for i in 1..n {
            let key = buf[i];
            let mut j = i;
            while j > 0 && buf[j - 1] > key {
                buf[j] = buf[j - 1];
                j -= 1;
            }
            buf[j] = key;
        }
        // Merge overlapping or adjacent intervals without overflow on `i64::MAX`.
        let mut out = [IntInterval { lo: 0, hi: 0 }; MAX_DOMAIN_INTERVALS];
        let mut out_len = 0usize;
        for &iv in &buf[..n] {
            if out_len == 0 {
                out[0] = iv;
                out_len = 1;
                continue;
            }
            let prev = &mut out[out_len - 1];
            let overlaps_or_adjacent =
                iv.lo <= prev.hi || prev.hi.checked_add(1) == Some(iv.lo);
            if overlaps_or_adjacent {
                if iv.hi > prev.hi {
                    prev.hi = iv.hi;
                }
            } else {
                out[out_len] = iv;
                out_len += 1;
            }
        }
        Ok(Self { intervals: out, len: u8::try_from(out_len).unwrap_or(0) })
    }

    /// Canonical sorted disjoint intervals.
    #[inline]
    pub fn as_slice(&self) -> &[IntInterval] {
        &self.intervals[..usize::from(self.len)]
    }

    /// Returns `true` iff this pattern matches no values.
    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }
}

fn parse_i64_strict(raw: &str) -> Result<i64, DomainParseError> {
    let s = raw.trim();
    if s.is_empty() {
        return Err(DomainParseError::InvalidNumber);
    }
    s.parse::<i64>().map_err(|_| DomainParseError::InvalidNumber)
}

fn parse_single_int_interval(branch: &str) -> Result<Option<IntInterval>, DomainParseError> {
    let s = branch.trim();
    if s.is_empty() {
        return Err(DomainParseError::Empty);
    }
    if s == "*" || s == ".." {
        return Ok(Some(IntInterval::FULL));
    }
    if let Some((lhs, rhs)) = s.split_once("..=") {
        let lo = if lhs.trim().is_empty() { i64::MIN } else { parse_i64_strict(lhs)? };
        let hi = parse_i64_strict(rhs)?;
        if lo > hi {
            return Err(DomainParseError::InvalidRange);
        }
        return Ok(Some(IntInterval { lo, hi }));
    }
    if let Some((lhs, rhs)) = s.split_once("..") {
        let lo = if lhs.trim().is_empty() { i64::MIN } else { parse_i64_strict(lhs)? };
        if rhs.trim().is_empty() {
            return Ok(Some(IntInterval { lo, hi: i64::MAX }));
        }
        let end_excl = parse_i64_strict(rhs)?;
        if lo > end_excl {
            return Err(DomainParseError::InvalidRange);
        }
        if lo == end_excl {
            return Ok(None);
        }
        // Safe: `lo < end_excl`, so `end_excl > i64::MIN` and `end_excl - 1` never underflows.
        return Ok(Some(IntInterval { lo, hi: end_excl - 1 }));
    }
    let exact = parse_i64_strict(s)?;
    Ok(Some(IntInterval { lo: exact, hi: exact }))
}

/// First-class [`PatternDomain<i64>`] over unions of closed 64-bit integer intervals.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct IntIntervalDomain;

impl PatternDomain<i64> for IntIntervalDomain {
    type Pat = IntIntervalPat;

    fn parse(src: &str) -> Result<Self::Pat, DomainParseError> {
        let trimmed = src.trim();
        if trimmed.is_empty() {
            return Err(DomainParseError::Empty);
        }
        let mut raw = [IntInterval { lo: 0, hi: 0 }; MAX_DOMAIN_INTERVALS];
        let mut count = 0usize;
        for part in trimmed.split('|') {
            if let Some(iv) = parse_single_int_interval(part)? {
                if count >= MAX_DOMAIN_INTERVALS {
                    return Err(DomainParseError::TooManyBranches { max: MAX_DOMAIN_INTERVALS });
                }
                raw[count] = iv;
                count += 1;
            }
        }
        IntIntervalPat::from_intervals(&raw[..count])
    }

    #[inline]
    fn matches(pat: &Self::Pat, val: &i64) -> bool {
        pat.as_slice().iter().any(|iv| iv.contains(*val))
    }

    fn is_subset(a: &Self::Pat, b: &Self::Pat) -> bool {
        // Because `b` is canonical merged non-adjacent, every interval of `a` must lie inside a
        // single interval of `b`.
        a.as_slice()
            .iter()
            .all(|iv_a| b.as_slice().iter().any(|iv_b| iv_a.is_subset_of(*iv_b)))
    }

    fn missing_witness(universe: &Self::Pat, covered: &[Self::Pat]) -> Option<i64> {
        for &u in universe.as_slice() {
            let mut cur = u.lo;
            loop {
                let mut best_hi: Option<i64> = None;
                for pat in covered {
                    for &c in pat.as_slice() {
                        if c.lo <= cur && cur <= c.hi {
                            best_hi = Some(match best_hi {
                                Some(prev) => prev.max(c.hi),
                                None => c.hi,
                            });
                        }
                    }
                }
                match best_hi {
                    None => return Some(cur),
                    Some(hi) if hi >= u.hi => break,
                    Some(hi) => {
                        // Safe: `hi < u.hi <= i64::MAX`, so `hi + 1` never overflows.
                        cur = hi + 1;
                    }
                }
            }
        }
        None
    }

    fn intersect(a: &Self::Pat, b: &Self::Pat) -> Option<Self::Pat> {
        let mut out = [IntInterval { lo: 0, hi: 0 }; MAX_DOMAIN_INTERVALS];
        let mut n = 0usize;
        for &ia in a.as_slice() {
            for &ib in b.as_slice() {
                let lo = ia.lo.max(ib.lo);
                let hi = ia.hi.min(ib.hi);
                if lo <= hi {
                    if n >= MAX_DOMAIN_INTERVALS {
                        return None;
                    }
                    out[n] = IntInterval { lo, hi };
                    n += 1;
                }
            }
        }
        IntIntervalPat::from_intervals(&out[..n]).ok()
    }
}

// =================================================================================================
// 2. `SemverDomain`: exact semantic version range algebra & missing-version witnesses
// =================================================================================================

/// Concrete `(major, minor, patch)` semantic version value for [`SemverDomain`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Semver {
    pub major: u32,
    pub minor: u32,
    pub patch: u32,
}

/// Maximum 96-bit order-preserving key corresponding to `Semver(u32::MAX, u32::MAX, u32::MAX)`.
const SEMVER_MAX_KEY: u128 = 0xFFFF_FFFF_FFFF_FFFF_FFFF_FFFFu128;

impl Semver {
    pub const MIN: Self = Self { major: 0, minor: 0, patch: 0 };
    pub const MAX: Self = Self { major: u32::MAX, minor: u32::MAX, patch: u32::MAX };

    #[inline]
    pub const fn new(major: u32, minor: u32, patch: u32) -> Self {
        Self { major, minor, patch }
    }

    /// Strict order-preserving bijection onto `0..=SEMVER_MAX_KEY`.
    #[inline]
    pub const fn to_key(self) -> u128 {
        ((self.major as u128) << 64) | ((self.minor as u128) << 32) | (self.patch as u128)
    }

    /// Inverse of [`Semver::to_key`] for any `key <= SEMVER_MAX_KEY`.
    #[inline]
    pub const fn from_key(key: u128) -> Self {
        let major = ((key >> 64) & 0xFFFF_FFFF) as u32;
        let minor = ((key >> 32) & 0xFFFF_FFFF) as u32;
        let patch = (key & 0xFFFF_FFFF) as u32;
        Self { major, minor, patch }
    }
}

impl fmt::Display for Semver {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}.{}.{}", self.major, self.minor, self.patch)
    }
}

/// Closed inclusive range of [`Semver`] keys `[lo..=hi]` (`lo <= hi <= SEMVER_MAX_KEY`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct SemverRange {
    pub lo: u128,
    pub hi: u128,
}

impl SemverRange {
    pub const FULL: Self = Self { lo: 0, hi: SEMVER_MAX_KEY };

    #[inline]
    pub const fn contains(self, v: Semver) -> bool {
        let k = v.to_key();
        self.lo <= k && k <= self.hi
    }

    #[inline]
    pub const fn is_subset_of(self, other: Self) -> bool {
        other.lo <= self.lo && self.hi <= other.hi
    }

    #[inline]
    pub const fn intersect(self, other: Self) -> Option<Self> {
        let lo = if self.lo > other.lo { self.lo } else { other.lo };
        let hi = if self.hi < other.hi { self.hi } else { other.hi };
        if lo <= hi { Some(Self { lo, hi }) } else { None }
    }
}

/// Canonical sorted, disjoint, non-adjacent union of [`SemverRange`]s.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct SemverPat {
    ranges: [SemverRange; MAX_DOMAIN_INTERVALS],
    len: u8,
}

impl SemverPat {
    pub const EMPTY: Self = Self {
        ranges: [SemverRange { lo: 0, hi: 0 }; MAX_DOMAIN_INTERVALS],
        len: 0,
    };

    pub const FULL: Self = {
        let mut ranges = [SemverRange { lo: 0, hi: 0 }; MAX_DOMAIN_INTERVALS];
        ranges[0] = SemverRange::FULL;
        Self { ranges, len: 1 }
    };

    /// Constructs a canonical merged pattern from raw closed ranges. Refuses inverted or
    /// out-of-domain ranges (`lo > hi` or `hi > SEMVER_MAX_KEY`).
    pub fn from_ranges(raw: &[SemverRange]) -> Result<Self, DomainParseError> {
        let mut buf = [SemverRange { lo: 0, hi: 0 }; MAX_DOMAIN_INTERVALS];
        let mut n = 0usize;
        for &r in raw {
            if r.lo > r.hi || r.hi > SEMVER_MAX_KEY {
                return Err(DomainParseError::InvalidSemver);
            }
            if n >= MAX_DOMAIN_INTERVALS {
                return Err(DomainParseError::TooManyBranches { max: MAX_DOMAIN_INTERVALS });
            }
            buf[n] = r;
            n += 1;
        }
        for i in 1..n {
            let key = buf[i];
            let mut j = i;
            while j > 0 && buf[j - 1] > key {
                buf[j] = buf[j - 1];
                j -= 1;
            }
            buf[j] = key;
        }
        let mut out = [SemverRange { lo: 0, hi: 0 }; MAX_DOMAIN_INTERVALS];
        let mut out_len = 0usize;
        for &r in &buf[..n] {
            if out_len == 0 {
                out[0] = r;
                out_len = 1;
                continue;
            }
            let prev = &mut out[out_len - 1];
            if r.lo <= prev.hi || prev.hi.checked_add(1) == Some(r.lo) {
                if r.hi > prev.hi {
                    prev.hi = r.hi;
                }
            } else {
                out[out_len] = r;
                out_len += 1;
            }
        }
        Ok(Self { ranges: out, len: u8::try_from(out_len).unwrap_or(0) })
    }

    #[inline]
    pub fn as_slice(&self) -> &[SemverRange] {
        &self.ranges[..usize::from(self.len)]
    }

    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }
}

#[derive(Clone, Copy)]
struct PartialSemver {
    major: u32,
    minor: Option<u32>,
    patch: Option<u32>,
}

fn parse_u32_semver_part(s: &str) -> Result<u32, DomainParseError> {
    let bytes = s.as_bytes();
    if bytes.is_empty() {
        return Err(DomainParseError::InvalidSemver);
    }
    if bytes.len() > 1 && bytes[0] == b'0' {
        return Err(DomainParseError::InvalidSemver);
    }
    if !bytes.iter().all(|b| b.is_ascii_digit()) {
        return Err(DomainParseError::InvalidSemver);
    }
    s.parse::<u32>().map_err(|_| DomainParseError::InvalidSemver)
}

fn parse_partial_semver(raw: &str) -> Result<PartialSemver, DomainParseError> {
    let s = raw.trim();
    if s.is_empty() {
        return Err(DomainParseError::InvalidSemver);
    }
    let mut parts = s.split('.');
    let major = parse_u32_semver_part(parts.next().ok_or(DomainParseError::InvalidSemver)?)?;
    let minor = match parts.next() {
        Some(p) => Some(parse_u32_semver_part(p)?),
        None => None,
    };
    let patch = match parts.next() {
        Some(p) => Some(parse_u32_semver_part(p)?),
        None => None,
    };
    if parts.next().is_some() {
        return Err(DomainParseError::InvalidSemver);
    }
    Ok(PartialSemver { major, minor, patch })
}

fn parse_semver_comparator(raw: &str) -> Result<Option<SemverRange>, DomainParseError> {
    let s = raw.trim();
    if s.is_empty() {
        return Err(DomainParseError::InvalidSemver);
    }
    if s == "*" {
        return Ok(Some(SemverRange::FULL));
    }
    if let Some(rest) = s.strip_prefix(">=") {
        let p = parse_partial_semver(rest)?;
        let lo = Semver::new(p.major, p.minor.unwrap_or(0), p.patch.unwrap_or(0)).to_key();
        return Ok(Some(SemverRange { lo, hi: SEMVER_MAX_KEY }));
    }
    if let Some(rest) = s.strip_prefix("<=") {
        let p = parse_partial_semver(rest)?;
        let hi = Semver::new(
            p.major,
            p.minor.unwrap_or(u32::MAX),
            p.patch.unwrap_or(u32::MAX),
        )
        .to_key();
        return Ok(Some(SemverRange { lo: 0, hi }));
    }
    if let Some(rest) = s.strip_prefix('>') {
        let p = parse_partial_semver(rest)?;
        let boundary = Semver::new(
            p.major,
            p.minor.unwrap_or(u32::MAX),
            p.patch.unwrap_or(u32::MAX),
        )
        .to_key();
        if boundary >= SEMVER_MAX_KEY {
            return Ok(None);
        }
        return Ok(Some(SemverRange { lo: boundary + 1, hi: SEMVER_MAX_KEY }));
    }
    if let Some(rest) = s.strip_prefix('<') {
        let p = parse_partial_semver(rest)?;
        let boundary = Semver::new(p.major, p.minor.unwrap_or(0), p.patch.unwrap_or(0)).to_key();
        if boundary == 0 {
            return Ok(None);
        }
        return Ok(Some(SemverRange { lo: 0, hi: boundary - 1 }));
    }
    if let Some(rest) = s.strip_prefix("==").or_else(|| s.strip_prefix('=')) {
        let p = parse_partial_semver(rest)?;
        let lo = Semver::new(p.major, p.minor.unwrap_or(0), p.patch.unwrap_or(0)).to_key();
        let hi = Semver::new(
            p.major,
            p.minor.unwrap_or(u32::MAX),
            p.patch.unwrap_or(u32::MAX),
        )
        .to_key();
        return Ok(Some(SemverRange { lo, hi }));
    }
    if let Some(rest) = s.strip_prefix('~') {
        let p = parse_partial_semver(rest)?;
        let lo = Semver::new(p.major, p.minor.unwrap_or(0), p.patch.unwrap_or(0)).to_key();
        let hi = match p.minor {
            Some(minor) => Semver::new(p.major, minor, u32::MAX).to_key(),
            None => Semver::new(p.major, u32::MAX, u32::MAX).to_key(),
        };
        return Ok(Some(SemverRange { lo, hi }));
    }

    // Caret `^M.m.p` or bare Cargo-style version `M.m.p` (standard Cargo caret semantics).
    let rest = s.strip_prefix('^').unwrap_or(s);
    let p = parse_partial_semver(rest)?;
    let lo = Semver::new(p.major, p.minor.unwrap_or(0), p.patch.unwrap_or(0)).to_key();
    let hi = if p.major > 0 {
        Semver::new(p.major, u32::MAX, u32::MAX).to_key()
    } else if let Some(minor) = p.minor {
        if minor > 0 {
            Semver::new(0, minor, u32::MAX).to_key()
        } else if let Some(patch) = p.patch {
            Semver::new(0, 0, patch).to_key()
        } else {
            Semver::new(0, 0, u32::MAX).to_key()
        }
    } else {
        Semver::new(0, u32::MAX, u32::MAX).to_key()
    };
    Ok(Some(SemverRange { lo, hi }))
}

fn parse_semver_conjunction(branch: &str) -> Result<Option<SemverRange>, DomainParseError> {
    let trimmed = branch.trim();
    if trimmed.is_empty() {
        return Err(DomainParseError::Empty);
    }
    let mut acc = Some(SemverRange::FULL);
    for comp in trimmed.split(',') {
        let parsed = parse_semver_comparator(comp)?;
        acc = match (acc, parsed) {
            (Some(a), Some(b)) => a.intersect(b),
            _ => None,
        };
    }
    Ok(acc)
}

/// First-class [`PatternDomain<Semver>`] supporting Cargo caret (`^`), tilde (`~`), comparisons
/// (`>=`, `<=`, `>`, `<`, `=`), comma conjunctions (`>=1.0.0, <2.0.0`), wildcards (`*`), and
/// unions (`|`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SemverDomain;

impl PatternDomain<Semver> for SemverDomain {
    type Pat = SemverPat;

    fn parse(src: &str) -> Result<Self::Pat, DomainParseError> {
        let trimmed = src.trim();
        if trimmed.is_empty() {
            return Err(DomainParseError::Empty);
        }
        let mut raw = [SemverRange { lo: 0, hi: 0 }; MAX_DOMAIN_INTERVALS];
        let mut count = 0usize;
        for chunk in trimmed.split("||") {
            if chunk.trim().is_empty() {
                return Err(DomainParseError::Empty);
            }
            for part in chunk.split('|') {
                if part.trim().is_empty() {
                    return Err(DomainParseError::Empty);
                }
                if let Some(range) = parse_semver_conjunction(part)? {
                    if count >= MAX_DOMAIN_INTERVALS {
                        return Err(DomainParseError::TooManyBranches { max: MAX_DOMAIN_INTERVALS });
                    }
                    raw[count] = range;
                    count += 1;
                }
            }
        }
        SemverPat::from_ranges(&raw[..count])
    }

    #[inline]
    fn matches(pat: &Self::Pat, val: &Semver) -> bool {
        pat.as_slice().iter().any(|r| r.contains(*val))
    }

    fn is_subset(a: &Self::Pat, b: &Self::Pat) -> bool {
        a.as_slice()
            .iter()
            .all(|ra| b.as_slice().iter().any(|rb| ra.is_subset_of(*rb)))
    }

    fn missing_witness(universe: &Self::Pat, covered: &[Self::Pat]) -> Option<Semver> {
        for &u in universe.as_slice() {
            let mut cur = u.lo;
            loop {
                let mut best_hi: Option<u128> = None;
                for pat in covered {
                    for &c in pat.as_slice() {
                        if c.lo <= cur && cur <= c.hi {
                            best_hi = Some(match best_hi {
                                Some(prev) => prev.max(c.hi),
                                None => c.hi,
                            });
                        }
                    }
                }
                match best_hi {
                    None => return Some(Semver::from_key(cur)),
                    Some(hi) if hi >= u.hi => break,
                    Some(hi) => {
                        // Safe: `hi < u.hi <= SEMVER_MAX_KEY < u128::MAX`.
                        cur = hi + 1;
                    }
                }
            }
        }
        None
    }

    fn intersect(a: &Self::Pat, b: &Self::Pat) -> Option<Self::Pat> {
        let mut out = [SemverRange { lo: 0, hi: 0 }; MAX_DOMAIN_INTERVALS];
        let mut n = 0usize;
        for &ra in a.as_slice() {
            for &rb in b.as_slice() {
                if let Some(iv) = ra.intersect(rb) {
                    if n >= MAX_DOMAIN_INTERVALS {
                        return None;
                    }
                    out[n] = iv;
                    n += 1;
                }
            }
        }
        SemverPat::from_ranges(&out[..n]).ok()
    }
}

// =================================================================================================
// 3. `Ipv4CidrDomain`: exact IPv4 CIDR binary prefix-trie algebra & complement witness
// =================================================================================================

/// Full IPv4 universe `0.0.0.0/0`.
const IPV4_ALL: Ipv4Net = match Ipv4Net::new(Ipv4Addr::new(0, 0, 0, 0), 0) {
    Ok(net) => net,
    Err(_) => unreachable!(),
};

/// Union of up to [`MAX_CIDR_PREFIXES`] canonical [`Ipv4Net`] CIDR blocks.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Ipv4CidrPat {
    nets: [Ipv4Net; MAX_CIDR_PREFIXES],
    len: u8,
}

impl Ipv4CidrPat {
    /// Empty IPv4 CIDR set.
    pub const EMPTY: Self = Self {
        nets: [IPV4_ALL; MAX_CIDR_PREFIXES],
        len: 0,
    };

    /// Full IPv4 universe `0.0.0.0/0`.
    pub const UNIVERSE: Self = {
        let mut nets = [IPV4_ALL; MAX_CIDR_PREFIXES];
        nets[0] = IPV4_ALL;
        Self { nets, len: 1 }
    };

    /// Constructs an [`Ipv4CidrPat`] from a slice of [`Ipv4Net`] prefixes, sorted canonically
    /// by `(network, prefix_len)` so missing-witness selection is order-independent.
    pub fn from_nets(raw: &[Ipv4Net]) -> Result<Self, DomainParseError> {
        if raw.len() > MAX_CIDR_PREFIXES {
            return Err(DomainParseError::TooManyBranches { max: MAX_CIDR_PREFIXES });
        }
        let mut nets = [IPV4_ALL; MAX_CIDR_PREFIXES];
        let n = raw.len();
        for (idx, &net) in raw.iter().enumerate() {
            nets[idx] = net;
        }
        for i in 1..n {
            let key = nets[i];
            let mut j = i;
            while j > 0 && nets[j - 1] > key {
                nets[j] = nets[j - 1];
                j -= 1;
            }
            nets[j] = key;
        }
        Ok(Self { nets, len: u8::try_from(n).unwrap_or(0) })
    }

    #[inline]
    pub fn as_slice(&self) -> &[Ipv4Net] {
        &self.nets[..usize::from(self.len)]
    }
}

/// First-class [`PatternDomain<Ipv4Addr>`] over IPv4 CIDR blocks (`10.0.0.0/8`, `192.168.0.0/16`,
/// `0.0.0.0/0`, unions via `|`), backed by an allocation-free iterative binary prefix-trie
/// complement (fixed stack depth 33, zero recursion, at most `O(32 * K)` visited nodes and
/// `O(32 * K^2)` prefix comparisons).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Ipv4CidrDomain;

impl PatternDomain<Ipv4Addr> for Ipv4CidrDomain {
    type Pat = Ipv4CidrPat;

    fn parse(src: &str) -> Result<Self::Pat, DomainParseError> {
        let trimmed = src.trim();
        if trimmed.is_empty() {
            return Err(DomainParseError::Empty);
        }
        let mut nets = [IPV4_ALL; MAX_CIDR_PREFIXES];
        let mut count = 0usize;
        for part in trimmed.split('|') {
            let s = part.trim();
            if s.is_empty() {
                return Err(DomainParseError::Empty);
            }
            let net = Ipv4Net::parse(s).map_err(DomainParseError::InvalidCidr)?;
            if count >= MAX_CIDR_PREFIXES {
                return Err(DomainParseError::TooManyBranches { max: MAX_CIDR_PREFIXES });
            }
            nets[count] = net;
            count += 1;
        }
        Ipv4CidrPat::from_nets(&nets[..count])
    }

    #[inline]
    fn matches(pat: &Self::Pat, val: &Ipv4Addr) -> bool {
        pat.as_slice().iter().any(|net| net.contains_ip(*val))
    }

    #[inline]
    fn is_subset(a: &Self::Pat, b: &Self::Pat) -> bool {
        // Exact even for unions (e.g. `0.0.0.0/0 ⊆ 0.0.0.0/1 | 128.0.0.0/1`).
        Self::missing_witness(a, core::slice::from_ref(b)).is_none()
    }

    fn missing_witness(universe: &Self::Pat, covered: &[Self::Pat]) -> Option<Ipv4Addr> {
        // Binary prefix-trie DFS over each prefix in `universe`. Depth is bounded by 32 bits, so
        // a 33-slot fixed stack is guaranteed never to overflow and allocates 0 bytes.
        for &u_net in universe.as_slice() {
            let mut stack = [IPV4_ALL; 33];
            let mut sp = 1usize;
            stack[0] = u_net;

            while sp > 0 {
                sp -= 1;
                let cur = stack[sp];

                // 1. If ANY covered prefix completely contains `cur`, this subtree is 100% covered.
                let mut fully_covered = false;
                let mut strictly_overlapped = false;
                for pat in covered {
                    for &c in pat.as_slice() {
                        if c.contains_net(cur) {
                            fully_covered = true;
                            break;
                        }
                        if cur.contains_net(c) {
                            strictly_overlapped = true;
                        }
                    }
                    if fully_covered {
                        break;
                    }
                }
                if fully_covered {
                    continue;
                }

                // 2. If NO covered prefix lies strictly inside `cur`, then NO covered prefix
                //    overlaps `cur` at all — `cur.network()` is guaranteed uncovered!
                if !strictly_overlapped {
                    return Some(cur.network());
                }

                // 3. Otherwise split into `(left, right)` children (push right first so left is
                //    explored first, returning the lexicographically smallest missing IPv4!).
                if let Some((left, right)) = cur.subnets() {
                    if sp + 2 <= stack.len() {
                        stack[sp] = right;
                        stack[sp + 1] = left;
                        sp += 2;
                    }
                }
            }
        }
        None
    }

    fn intersect(a: &Self::Pat, b: &Self::Pat) -> Option<Self::Pat> {
        let mut out = [IPV4_ALL; MAX_CIDR_PREFIXES];
        let mut n = 0usize;
        for &na in a.as_slice() {
            for &nb in b.as_slice() {
                let common = if na.contains_net(nb) {
                    Some(nb)
                } else if nb.contains_net(na) {
                    Some(na)
                } else {
                    None
                };
                if let Some(net) = common {
                    if n >= MAX_CIDR_PREFIXES {
                        return None;
                    }
                    out[n] = net;
                    n += 1;
                }
            }
        }
        Ipv4CidrPat::from_nets(&out[..n]).ok()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_sim::{Config, broke, check};

    #[test]
    fn semver_domain_exact_missing_witness_exhaustiveness_and_dead_arms() {
        let alloc = blaze_own::testing::heap().alloc();
        let universe = SemverDomain::parse("*").unwrap();
        let caret_1 = SemverDomain::parse("^1.0.0").unwrap();
        let lt_1 = SemverDomain::parse("<1.0.0").unwrap();
        let ge_2 = SemverDomain::parse(">=2.0.0").unwrap();

        // 1. `^1.0.0` + `<1.0.0` without `>=2.0.0` -> exact witness `Semver(2, 0, 0)`!
        let report_missing =
            check_domain_match::<Semver, SemverDomain>(&universe, &[caret_1, lt_1], alloc);
        assert!(!report_missing.exhaustive);
        assert_eq!(report_missing.missing_witness, Some(Semver::new(2, 0, 0)));
        assert!(report_missing.dead_arms.is_empty());

        // 2. Adding `>=2.0.0` -> 100% exhaustive with NO missing witness!
        let report_full =
            check_domain_match::<Semver, SemverDomain>(&universe, &[caret_1, lt_1, ge_2], alloc);
        assert!(report_full.exhaustive);
        assert_eq!(report_full.missing_witness, None);
        assert!(report_full.dead_arms.is_empty());

        // 3. Putting `>=1.0.0` before `^1.2.0` -> flags arm 1 (`^1.2.0`) as dead/shadowed!
        let ge_1 = SemverDomain::parse(">=1.0.0").unwrap();
        let caret_1_2 = SemverDomain::parse("^1.2.0").unwrap();
        assert!(SemverDomain::is_subset(&caret_1_2, &ge_1));
        assert!(!SemverDomain::is_subset(&ge_1, &caret_1_2));
        let report_shadow =
            check_domain_match::<Semver, SemverDomain>(&universe, &[ge_1, caret_1_2], alloc);
        assert_eq!(report_shadow.dead_arms.as_slice(), &[1]);
        assert_eq!(report_shadow.missing_witness, Some(Semver::new(0, 0, 0)));

        // 4. Tilde & conjunction checks (`~1.2`, `>=1.0.0, <2.0.0`).
        let tilde = SemverDomain::parse("~1.2").unwrap();
        let conj = SemverDomain::parse(">=1.0.0, <2.0.0").unwrap();
        assert!(SemverDomain::matches(&tilde, &Semver::new(1, 2, 0)));
        assert!(SemverDomain::matches(&tilde, &Semver::new(1, 2, 99)));
        assert!(!SemverDomain::matches(&tilde, &Semver::new(1, 3, 0)));
        assert!(SemverDomain::is_subset(&tilde, &conj));
        assert!(SemverDomain::is_subset(&conj, &caret_1));
        assert!(SemverDomain::is_subset(&caret_1, &conj));
    }

    #[test]
    fn ipv4_cidr_domain_exact_exhaustiveness_missing_witness_and_shadowing() {
        let alloc = blaze_own::testing::heap().alloc();
        let all = Ipv4CidrDomain::parse("0.0.0.0/0").unwrap();
        let lo_half = Ipv4CidrDomain::parse("0.0.0.0/1").unwrap();
        let hi_half = Ipv4CidrDomain::parse("128.0.0.0/1").unwrap();

        // 1. `0.0.0.0/1` + `128.0.0.0/1` -> 100% exhaustive with NO `_`!
        let full = check_domain_match::<Ipv4Addr, Ipv4CidrDomain>(&all, &[lo_half, hi_half], alloc);
        assert!(full.exhaustive);
        assert_eq!(full.missing_witness, None);
        assert!(full.dead_arms.is_empty());

        // 2. Omitting `128.0.0.0/1` -> exact missing witness `128.0.0.0`!
        let partial = check_domain_match::<Ipv4Addr, Ipv4CidrDomain>(&all, &[lo_half], alloc);
        assert!(!partial.exhaustive);
        assert_eq!(partial.missing_witness, Some(Ipv4Addr::new(128, 0, 0, 0)));

        // 3. `10.0.0.0/8` before `10.42.0.0/16` -> flags arm 1 as dead/shadowed!
        let net10 = Ipv4CidrDomain::parse("10.0.0.0/8").unwrap();
        let net10_42 = Ipv4CidrDomain::parse("10.42.0.0/16").unwrap();
        assert!(Ipv4CidrDomain::is_subset(&net10_42, &net10));
        assert!(!Ipv4CidrDomain::is_subset(&net10, &net10_42));
        let shadowed =
            check_domain_match::<Ipv4Addr, Ipv4CidrDomain>(&net10, &[net10, net10_42], alloc);
        assert!(shadowed.exhaustive);
        assert_eq!(shadowed.dead_arms.as_slice(), &[1]);
    }

    #[test]
    fn int_interval_domain_exact_algebra_and_edge_bounds() {
        let alloc = blaze_own::testing::heap().alloc();
        let full = IntIntervalDomain::parse("*").unwrap();
        let neg = IntIntervalDomain::parse("..0").unwrap();
        let mid = IntIntervalDomain::parse("0..=100").unwrap();
        let hi = IntIntervalDomain::parse("101..").unwrap();

        let ok = check_domain_match::<i64, IntIntervalDomain>(&full, &[neg, mid, hi], alloc);
        assert!(ok.exhaustive);
        assert_eq!(ok.missing_witness, None);
        assert!(ok.dead_arms.is_empty());

        let missing = check_domain_match::<i64, IntIntervalDomain>(&full, &[neg, hi], alloc);
        assert!(!missing.exhaustive);
        assert_eq!(missing.missing_witness, Some(0));

        // Edge bounds `i64::MIN` and `i64::MAX` handled with zero overflow!
        let min_only = IntIntervalDomain::parse("-9223372036854775808").unwrap();
        let rest = IntIntervalDomain::parse("-9223372036854775807..=9223372036854775807").unwrap();
        assert_eq!(IntIntervalDomain::missing_witness(&full, &[min_only, rest]), None);
    }

    #[test]
    fn sim_property_tests_verify_all_three_domains_and_planted_bug_control() {
        // 1. IntIntervalDomain property check across 128 randomized cases.
        check(Config::cases(128), |tape| {
            let lo0 = i64::from(tape.int_in(-20..=20i32, "lo0"));
            let hi0 = i64::from(tape.int_in(-20..=20i32, "hi0")).max(lo0);
            let lo1 = i64::from(tape.int_in(-20..=20i32, "lo1"));
            let hi1 = i64::from(tape.int_in(-20..=20i32, "hi1")).max(lo1);
            let u_lo = i64::from(tape.int_in(-20..=20i32, "u_lo"));
            let u_hi = i64::from(tape.int_in(-20..=20i32, "u_hi")).max(u_lo);

            let p0 = IntIntervalPat::from_intervals(&[IntInterval { lo: lo0, hi: hi0 }]).unwrap();
            let p1 = IntIntervalPat::from_intervals(&[IntInterval { lo: lo1, hi: hi1 }]).unwrap();
            let u = IntIntervalPat::from_intervals(&[IntInterval { lo: u_lo, hi: u_hi }]).unwrap();
            let samples: [i64; 11] = [-20, -10, -5, -1, 0, 1, 5, 10, 20, lo0, u_lo];

            verify_pattern_domain_laws::<i64, IntIntervalDomain>(&[p0, p1, u], &u, &[p0, p1], &samples)
                .map_err(|_| broke!(oracle: "IntIntervalDomain law violation"))
        });

        // 2. Ipv4CidrDomain property check across 128 randomized cases.
        check(Config::cases(128), |tape| {
            let p0_pref = u8::try_from(tape.int_in(0..=8i32, "p0_pref")).unwrap_or(0);
            let p1_pref = u8::try_from(tape.int_in(0..=8i32, "p1_pref")).unwrap_or(0);
            let a0 = u8::try_from(tape.int_in(0..=255i32, "a0")).unwrap_or(0);
            let a1 = u8::try_from(tape.int_in(0..=255i32, "a1")).unwrap_or(0);

            let n0 = Ipv4Net::new(Ipv4Addr::new(a0, 0, 0, 0), p0_pref).unwrap();
            let n1 = Ipv4Net::new(Ipv4Addr::new(a1, 0, 0, 0), p1_pref).unwrap();
            let pat0 = Ipv4CidrPat::from_nets(&[n0]).unwrap();
            let pat1 = Ipv4CidrPat::from_nets(&[n1]).unwrap();
            let u = Ipv4CidrPat::UNIVERSE;
            let samples = [
                Ipv4Addr::new(0, 0, 0, 0),
                Ipv4Addr::new(64, 0, 0, 1),
                Ipv4Addr::new(128, 0, 0, 0),
                Ipv4Addr::new(192, 168, 1, 1),
                Ipv4Addr::new(255, 255, 255, 255),
                n0.network(),
                n1.network(),
            ];

            verify_pattern_domain_laws::<Ipv4Addr, Ipv4CidrDomain>(
                &[pat0, pat1, u],
                &u,
                &[pat0, pat1],
                &samples,
            )
            .map_err(|_| broke!(oracle: "Ipv4CidrDomain law violation"))
        });

        // 3. Planted-bug control: `SkipExhaustiveWitnessCheck` MUST be caught by the oracle!
        let u = SemverDomain::parse("*").unwrap();
        let c1 = SemverDomain::parse("^1.0.0").unwrap();
        let lt1 = SemverDomain::parse("<1.0.0").unwrap();
        let samples = [Semver::new(0, 1, 0), Semver::new(1, 0, 0), Semver::new(2, 0, 0)];

        let clean = verify_pattern_domain_laws_planted::<Semver, SemverDomain>(
            &[u, c1, lt1],
            &u,
            &[c1, lt1],
            &samples,
            PatternDomainPlant::None,
        );
        assert!(clean.is_ok(), "clean SemverDomain must pass law oracle");

        let planted = verify_pattern_domain_laws_planted::<Semver, SemverDomain>(
            &[u, c1, lt1],
            &u,
            &[c1, lt1],
            &samples,
            PatternDomainPlant::SkipExhaustiveWitnessCheck,
        );
        assert_eq!(
            planted,
            Err(PatternDomainLawViolation::ExhaustiveUnsound {
                witness: Semver::new(2, 0, 0)
            }),
            "planted SkipExhaustiveWitnessCheck MUST be caught with witness Semver(2, 0, 0)"
        );
    }
}
