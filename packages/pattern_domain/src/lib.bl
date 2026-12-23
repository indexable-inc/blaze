//! Pattern parsing, subset checks and missing witnesses for three bounded domains.
//!
//! - [`IntIntervalDomain`]: exact canonical unions of signed 64-bit integer intervals
//!   (`0..=100`, `..0 | 101..`, `*`).
//! - [`SemverDomain`]: exact semantic version ranges over [`Semver`] (`^1.2.3`, `~1.2`,
//!   `>=1.0.0, <2.0.0`, `<1.0.0`, `*`, unions via `|`), computing exact missing-version witnesses
//!   (e.g. `^1.0.0` + `<1.0.0` → `Some(Semver(2, 0, 0))`).
//! - [`Ipv4CidrDomain`]: exact IPv4 CIDR prefix algebra over [`blaze_cidr::Ipv4Net`] (`10.0.0.0/8`,
//!   `192.168.0.0/16`, `0.0.0.0/0`, unions via `|`) using an allocation-free iterative binary
//!   prefix-trie complement (stack depth ≤ 33, at most `O(32 * K)` visited nodes, `O(32 * K^2)`
//!   total comparisons over `K` covered prefixes).

#![cfg_attr(not(test), no_std)]
#![warn(blaze::default_policy)]
#![cfg_attr(blaze, feature(blaze_comptime, blaze_const_exprs, blaze_verify, lang_items))]
#![feature(allocator_ext, custom_inner_attributes, register_tool)]
#![register_tool(blaze)]

#![forbid(unsafe_code)]

use core::fmt;
use core::net::Ipv4Addr;

use blaze_cidr::{CidrError, Ipv4Net};
use blaze_int::Cast;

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
    /// IPv4 CIDR prefix failed strict parsing in [`blaze_cidr::Ipv4Net`].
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
/// # Canonical Trait Laws (enforced by `blaze-verify::laws` & `packages/proofs/BlazeLir/LawfulTraits.lean`)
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
}

// =================================================================================================
// 1. `IntIntervalDomain`: exact signed 64-bit integer interval algebra
// =================================================================================================

// Keep arithmetic at each domain's native width and unused slots zeroed for Eq and Hash.
trait ClosedRange: Copy + Ord {
    type Key: Copy + Ord + From<u8> + core::ops::Add<Output = Self::Key>;

    fn bounds(self) -> (Self::Key, Self::Key);
    fn set_hi(&mut self, hi: Self::Key);
    fn validate(self) -> Result<(), DomainParseError>;
}

impl ClosedRange for IntInterval {
    type Key = i64;

    fn bounds(self) -> (i64, i64) {
        (self.lo, self.hi)
    }

    fn set_hi(&mut self, hi: i64) {
        self.hi = hi;
    }

    fn validate(self) -> Result<(), DomainParseError> {
        if self.lo > self.hi { Err(DomainParseError::InvalidRange) } else { Ok(()) }
    }
}

impl ClosedRange for SemverRange {
    type Key = u128;

    fn bounds(self) -> (u128, u128) {
        (self.lo, self.hi)
    }

    fn set_hi(&mut self, hi: u128) {
        self.hi = hi;
    }

    fn validate(self) -> Result<(), DomainParseError> {
        if self.lo > self.hi || self.hi > SEMVER_MAX_KEY {
            return Err(DomainParseError::InvalidSemver);
        }
        Ok(())
    }
}

fn canonical<R: ClosedRange>(
    raw: &[R],
    out: &mut [R; MAX_DOMAIN_INTERVALS],
) -> Result<u8, DomainParseError> {
    let mut buf = *out;
    for (i, &range) in raw.iter().enumerate() {
        range.validate()?;
        let slot = buf.get_mut(i)
            .ok_or(DomainParseError::TooManyBranches { max: MAX_DOMAIN_INTERVALS })?;
        *slot = range;
    }
    let ranges = &mut buf[..raw.len()];
    ranges.sort_unstable();
    let mut len = 0u8;
    for &range in ranges.iter() {
        let n = usize::from(len);
        if let Some(prev) = out[..n].last_mut() {
            let (lo, hi) = range.bounds();
            let (_, end) = prev.bounds();
            // Only add one when end < lo, so even a maximal endpoint is safe.
            if lo <= end || lo == end + R::Key::from(1u8) {
                prev.set_hi(end.max(hi));
                continue;
            }
        }
        out[n] = range;
        len += 1;
    }
    Ok(len)
}

fn first_gap<'a, P, R: ClosedRange + 'a>(
    universe: &[R],
    covered: &'a [P],
    ranges: impl Fn(&'a P) -> &'a [R],
) -> Option<R::Key> {
    for interval in universe {
        let (mut cur, end) = interval.bounds();
        loop {
            let best_hi = covered.iter()
                .flat_map(&ranges)
                .filter_map(|range| {
                    let (lo, hi) = range.bounds();
                    (lo <= cur && cur <= hi).then_some(hi)
                })
                .max();
            match best_hi {
                None => return Some(cur),
                Some(hi) if hi >= end => break,
                // hi < end, so adding one cannot overflow.
                Some(hi) => cur = hi + R::Key::from(1u8),
            }
        }
    }
    None
}

/// Inclusive signed 64-bit integer interval `[lo..=hi]` with invariant `lo <= hi`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct IntInterval {
    pub lo: i64,
    pub hi: i64,
}

impl IntInterval {
    /// Full `i64` universe `[i64::MIN..=i64::MAX]`.
    pub const FULL: Self = Self { lo: i64::MIN, hi: i64::MAX };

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

    /// Constructs a canonical pattern from a slice of inclusive intervals (sorting & merging
    /// overlapping or adjacent intervals). Refuses any inverted interval (`lo > hi`).
    pub fn from_intervals(raw: &[IntInterval]) -> Result<Self, DomainParseError> {
        let mut out = Self::EMPTY;
        out.len = canonical(raw, &mut out.intervals)?;
        Ok(out)
    }

    /// Canonical sorted disjoint intervals.
    #[inline]
    pub fn as_slice(&self) -> &[IntInterval] {
        &self.intervals[..usize::from(self.len)]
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
        first_gap(universe.as_slice(), covered, IntIntervalPat::as_slice)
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
    #[inline]
    pub const fn new(major: u32, minor: u32, patch: u32) -> Self {
        Self { major, minor, patch }
    }

    /// Strict order-preserving bijection onto `0..=SEMVER_MAX_KEY`.
    #[inline]
    pub const fn to_key(self) -> u128 {
        (Cast::<u32, u128>::widen(self.major) << 64)
            | (Cast::<u32, u128>::widen(self.minor) << 32)
            | Cast::<u32, u128>::widen(self.patch)
    }

    /// Inverse of [`Semver::to_key`] for any `key <= SEMVER_MAX_KEY`.
    #[inline]
    pub const fn from_key(key: u128) -> Self {
        let major = Cast::<u128, u32>::truncate(key >> 64);
        let minor = Cast::<u128, u32>::truncate(key >> 32);
        let patch = Cast::<u128, u32>::truncate(key);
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

    /// Constructs a canonical merged pattern from raw closed ranges. Refuses inverted or
    /// out-of-domain ranges (`lo > hi` or `hi > SEMVER_MAX_KEY`).
    pub fn from_ranges(raw: &[SemverRange]) -> Result<Self, DomainParseError> {
        let mut out = Self::EMPTY;
        out.len = canonical(raw, &mut out.ranges)?;
        Ok(out)
    }

    #[inline]
    pub fn as_slice(&self) -> &[SemverRange] {
        &self.ranges[..usize::from(self.len)]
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
            (None, _) | (Some(_), None) => None,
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
        first_gap(universe.as_slice(), covered, SemverPat::as_slice).map(Semver::from_key)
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
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn semver_domain_subset_and_missing_witness() {
        let universe = SemverDomain::parse("*").unwrap();
        let caret_1 = SemverDomain::parse("^1.0.0").unwrap();
        let lt_1 = SemverDomain::parse("<1.0.0").unwrap();
        let ge_2 = SemverDomain::parse(">=2.0.0").unwrap();

        assert_eq!(
            SemverDomain::missing_witness(&universe, &[caret_1, lt_1]),
            Some(Semver::new(2, 0, 0))
        );
        assert_eq!(SemverDomain::missing_witness(&universe, &[caret_1, lt_1, ge_2]), None);

        let ge_1 = SemverDomain::parse(">=1.0.0").unwrap();
        let caret_1_2 = SemverDomain::parse("^1.2.0").unwrap();
        assert!(SemverDomain::is_subset(&caret_1_2, &ge_1));
        assert!(!SemverDomain::is_subset(&ge_1, &caret_1_2));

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
    fn ipv4_cidr_domain_subset_and_missing_witness() {
        let all = Ipv4CidrDomain::parse("0.0.0.0/0").unwrap();
        let lo_half = Ipv4CidrDomain::parse("0.0.0.0/1").unwrap();
        let hi_half = Ipv4CidrDomain::parse("128.0.0.0/1").unwrap();

        assert_eq!(Ipv4CidrDomain::missing_witness(&all, &[lo_half, hi_half]), None);
        assert_eq!(
            Ipv4CidrDomain::missing_witness(&all, &[lo_half]),
            Some(Ipv4Addr::new(128, 0, 0, 0))
        );

        let net10 = Ipv4CidrDomain::parse("10.0.0.0/8").unwrap();
        let net10_42 = Ipv4CidrDomain::parse("10.42.0.0/16").unwrap();
        assert!(Ipv4CidrDomain::is_subset(&net10_42, &net10));
        assert!(!Ipv4CidrDomain::is_subset(&net10, &net10_42));
    }

    #[test]
    fn int_interval_domain_exact_algebra_and_edge_bounds() {
        let full = IntIntervalDomain::parse("*").unwrap();
        let neg = IntIntervalDomain::parse("..0").unwrap();
        let mid = IntIntervalDomain::parse("0..=100").unwrap();
        let hi = IntIntervalDomain::parse("101..").unwrap();

        assert_eq!(IntIntervalDomain::missing_witness(&full, &[neg, mid, hi]), None);
        assert_eq!(IntIntervalDomain::missing_witness(&full, &[neg, hi]), Some(0));

        // Edge bounds `i64::MIN` and `i64::MAX` handled with zero overflow!
        let min_only = IntIntervalDomain::parse("-9223372036854775808").unwrap();
        let rest = IntIntervalDomain::parse("-9223372036854775807..=9223372036854775807").unwrap();
        assert_eq!(IntIntervalDomain::missing_witness(&full, &[min_only, rest]), None);
    }
}

#[cfg(test)]
mod pat_ty;
