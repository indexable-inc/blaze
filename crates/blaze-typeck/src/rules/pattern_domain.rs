//! Compiler-wired `PatternDomain<T>` refinement subtyping (`T is Domain("...")`), dead-arm
//! detection, exhaustive `match` witness checking, and ZIR trait-law/proof obligation checking
//! (`blaze-typeck::rules::pattern_domain`).
//!
//! Strictly gated on Blaze editions (`!ext.is_none()`): plain Rust crates (`edition = "2015"`..
//! `"2024"`, `Extensions::NONE`) are 100% unaffected.
//!
//! Pure `#![no_std]`, `#![blaze::sans_io]`, `#![forbid(unsafe_code)]`, explicit `Alloc<'a>`,
//! zero external crates, bounded work (Rule 18).

#![blaze::sans_io]
#![forbid(unsafe_code)]

use core::fmt;
use core::net::Ipv4Addr;

use blaze_own::{Alloc, TextHead, Vec};
use blaze_zir::{
    ItemIdx, ZirProofKind, ZirView, extract_impl_proofs, extract_trait_laws,
};
use edition::Extensions;

/// Maximum disjoint intervals / prefixes per compiled domain pattern literal (Rule 18).
const MAX_BRANCHES: usize = 16;
const SEMVER_MAX_KEY: u128 = 0xFFFF_FFFF_FFFF_FFFF_FFFF_FFFFu128;

/// Built-in compiler-recognized domain families (`T is Domain("...")`).
///
/// Any user-defined domain implementing [`TypeckPatternDomain<T>`] plugs into the exact same
/// subtyping and match-exhaustiveness engine via [`PatternDomainCheck::check_generic_subtype`]
/// and [`PatternDomainCheck::check_generic_match`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum BuiltinDomainKind {
    /// `IntIntervalDomain` over `i64` (`0..=100`, `..0 | 101..`, `*`).
    IntInterval,
    /// `SemverDomain` over `Semver(major, minor, patch)` (`^1.0.0`, `~1.2`, `>=1.0.0, <2.0.0`, `*`).
    Semver,
    /// `Ipv4CidrDomain` over `Ipv4Addr` (`10.0.0.0/8`, `192.168.0.0/16`, `0.0.0.0/0`).
    Ipv4Cidr,
}

impl BuiltinDomainKind {
    /// Resolves a domain type name written in `T is <Domain>("...")`.
    pub fn from_domain_name(name: &str) -> Option<Self> {
        match name.trim() {
            "IntIntervalDomain" | "IntInterval" => Some(Self::IntInterval),
            "SemverDomain" | "Semver" => Some(Self::Semver),
            "Ipv4CidrDomain" | "Ipv4Cidr" => Some(Self::Ipv4Cidr),
            _ => None,
        }
    }
}

/// Extensible compile-time domain interface mirroring `bstd::pattern_domain::PatternDomain<T>`.
pub trait TypeckPatternDomain<T> {
    type Pat;

    fn parse(src: &str) -> Result<Self::Pat, DomainSyntaxError>;
    fn matches(pat: &Self::Pat, val: &T) -> bool;
    fn is_subset(a: &Self::Pat, b: &Self::Pat) -> bool;
    fn missing_witness(universe: &Self::Pat, covered: &[Self::Pat]) -> Option<T>;
}

/// Syntax error parsing a `Domain("...")` refinement or match-arm pattern literal.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum DomainSyntaxError {
    Empty,
    InvalidNumber,
    InvalidRange,
    InvalidSemver,
    InvalidIpv4Cidr,
    TooManyBranches { max: usize },
}

/// Typed failure returned by [`PatternDomainCheck`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum DomainCheckError {
    /// Pattern domains and lawful traits require a Blaze edition (`!ext.is_none()`).
    RequiresBlazeEdition,
    /// Subtype check compared two incompatible domain kinds (e.g. `Semver` vs `Ipv4Cidr`).
    DomainMismatch { expected: BuiltinDomainKind, found: BuiltinDomainKind },
    /// Pattern literal syntax was invalid.
    Syntax(DomainSyntaxError),
    /// An `impl` block declared more than one `proof` item for the same trait `law`.
    DuplicateProof { law_name: TextHead<64> },
}

impl From<DomainSyntaxError> for DomainCheckError {
    #[inline]
    fn from(err: DomainSyntaxError) -> Self {
        Self::Syntax(err)
    }
}

/// A refined domain type `T is Domain("pattern")`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct RefinedDomainTy<'a> {
    pub domain: BuiltinDomainKind,
    pub pattern: &'a str,
}

impl<'a> RefinedDomainTy<'a> {
    #[inline]
    pub const fn new(domain: BuiltinDomainKind, pattern: &'a str) -> Self {
        Self { domain, pattern }
    }
}

/// Concrete counterexample / missing-arm witness emitted by [`PatternDomainCheck`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum DomainWitness {
    Int(i64),
    Semver { major: u32, minor: u32, patch: u32 },
    Ipv4(Ipv4Addr),
}

impl fmt::Display for DomainWitness {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            DomainWitness::Int(v) => write!(f, "{v}"),
            DomainWitness::Semver { major, minor, patch } => write!(f, "{major}.{minor}.{patch}"),
            DomainWitness::Ipv4(ip) => write!(f, "{ip}"),
        }
    }
}

/// Verdict of checking refinement subtyping `T is Domain(sub) <: T is Domain(sup)`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum DomainSubtypeVerdict {
    /// Proven `sub ⊆ sup` (zero runtime check required!).
    Subtype,
    /// Refuted with an exact concrete witness in `sub \ sup`.
    NotSubtype { witness: DomainWitness },
}

/// Planted-bug seam for `blaze-typeck` pattern-domain oracle controls (Rule 53).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TypeckDomainPlant {
    None,
    /// Skips computing the missing witness and falsely marks the match exhaustive.
    SkipExhaustiveWitnessCheck,
}

/// Exact dead-arm and exhaustiveness result for a `match` over a domain-refined scrutinee.
#[derive(Debug)]
pub struct DomainMatchCheckReport<'a> {
    /// Zero-based indices of shadowed / unreachable arms.
    pub dead_arms: Vec<usize, Alloc<'a>>,
    /// Exact uncovered value in the scrutinee universe, or `None` if 100% exhaustive.
    pub missing_witness: Option<DomainWitness>,
    /// `true` iff `missing_witness.is_none()`.
    pub exhaustive: bool,
}

/// Generic match report for any extensible user-defined [`TypeckPatternDomain<T>`].
#[derive(Debug)]
pub struct GenericDomainMatchReport<'a, T> {
    pub dead_arms: Vec<usize, Alloc<'a>>,
    pub missing_witness: Option<T>,
    pub exhaustive: bool,
}

/// How an `impl` discharged one trait `law` extracted from ZIR.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum LawDischargeKind {
    LeanTheorem(TextHead<128>),
    Auto,
    Expr,
}

/// One discharged trait law entry in [`TraitLawCheckReport`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct DischargedLaw {
    pub law_name: TextHead<64>,
    pub kind: LawDischargeKind,
}

/// Result of checking every `law` of a ZIR `trait` against the erased `proof` items of an `impl`.
#[derive(Debug)]
pub struct TraitLawCheckReport<'a> {
    pub discharged: Vec<DischargedLaw, Alloc<'a>>,
    pub missing_laws: Vec<TextHead<64>, Alloc<'a>>,
    pub all_discharged: bool,
}

/// Compiler entry point for `PatternDomain<T>` refinement subtyping, exhaustive `match` checking,
/// and ZIR trait-law proof discharge checking.
pub struct PatternDomainCheck;

impl PatternDomainCheck {
    /// Returns `true` iff `PatternDomain` refinements and lawful traits are active for `ext`.
    #[inline]
    pub const fn enabled(ext: Extensions) -> bool {
        !ext.is_none()
    }

    /// Checks refinement subtyping `T is Domain(sub) <: T is Domain(sup)` (`is_subset`).
    ///
    /// Returns [`DomainSubtypeVerdict::Subtype`] iff every value matching `sub` also matches `sup`,
    /// or [`DomainSubtypeVerdict::NotSubtype`] with an exact witness in `sub \ sup`.
    pub fn check_subtype(
        sub: &RefinedDomainTy<'_>,
        sup: &RefinedDomainTy<'_>,
        ext: Extensions,
    ) -> Result<DomainSubtypeVerdict, DomainCheckError> {
        if !Self::enabled(ext) {
            return Err(DomainCheckError::RequiresBlazeEdition);
        }
        if sub.domain != sup.domain {
            return Err(DomainCheckError::DomainMismatch {
                expected: sup.domain,
                found: sub.domain,
            });
        }
        match sub.domain {
            BuiltinDomainKind::IntInterval => {
                let a = parse_int_pat(sub.pattern)?;
                let b = parse_int_pat(sup.pattern)?;
                match int_missing_witness(&a, &[b]) {
                    None => Ok(DomainSubtypeVerdict::Subtype),
                    Some(v) => Ok(DomainSubtypeVerdict::NotSubtype {
                        witness: DomainWitness::Int(v),
                    }),
                }
            }
            BuiltinDomainKind::Semver => {
                let a = parse_semver_pat(sub.pattern)?;
                let b = parse_semver_pat(sup.pattern)?;
                match semver_missing_witness(&a, &[b]) {
                    None => Ok(DomainSubtypeVerdict::Subtype),
                    Some((major, minor, patch)) => Ok(DomainSubtypeVerdict::NotSubtype {
                        witness: DomainWitness::Semver { major, minor, patch },
                    }),
                }
            }
            BuiltinDomainKind::Ipv4Cidr => {
                let a = parse_cidr_pat(sub.pattern)?;
                let b = parse_cidr_pat(sup.pattern)?;
                match cidr_missing_witness(&a, &[b]) {
                    None => Ok(DomainSubtypeVerdict::Subtype),
                    Some(ip) => Ok(DomainSubtypeVerdict::NotSubtype {
                        witness: DomainWitness::Ipv4(ip),
                    }),
                }
            }
        }
    }

    /// Checks a `match` expression's `arm_patterns` over a `universe` refined by a built-in
    /// [`BuiltinDomainKind`], returning exact shadowed `dead_arms` and `missing_witness`.
    pub fn check_match_arms<'a>(
        universe: &RefinedDomainTy<'_>,
        arm_patterns: &[&str],
        ext: Extensions,
        alloc: Alloc<'a>,
    ) -> Result<DomainMatchCheckReport<'a>, DomainCheckError> {
        Self::check_match_arms_planted(universe, arm_patterns, ext, alloc, TypeckDomainPlant::None)
    }

    /// Planted-bug variant of [`Self::check_match_arms`] for `blaze-sim` soundness oracle controls.
    pub fn check_match_arms_planted<'a>(
        universe: &RefinedDomainTy<'_>,
        arm_patterns: &[&str],
        ext: Extensions,
        alloc: Alloc<'a>,
        plant: TypeckDomainPlant,
    ) -> Result<DomainMatchCheckReport<'a>, DomainCheckError> {
        if !Self::enabled(ext) {
            return Err(DomainCheckError::RequiresBlazeEdition);
        }
        let mut dead_arms: Vec<usize, Alloc<'a>> = Vec::new_in(alloc);
        let missing_witness = match universe.domain {
            BuiltinDomainKind::IntInterval => {
                let u = parse_int_pat(universe.pattern)?;
                let mut arms: Vec<IntPat, Alloc<'a>> = Vec::with_capacity_in(arm_patterns.len(), alloc);
                for &src in arm_patterns {
                    arms.push(parse_int_pat(src)?);
                }
                for (i, arm) in arms.iter().enumerate() {
                    let narrowed = int_intersect(arm, &u);
                    if int_missing_witness(&narrowed, &arms[..i]).is_none() {
                        dead_arms.push(i);
                    }
                }
                match plant {
                    TypeckDomainPlant::None => int_missing_witness(&u, &arms).map(DomainWitness::Int),
                    TypeckDomainPlant::SkipExhaustiveWitnessCheck => None,
                }
            }
            BuiltinDomainKind::Semver => {
                let u = parse_semver_pat(universe.pattern)?;
                let mut arms: Vec<SemPat, Alloc<'a>> = Vec::with_capacity_in(arm_patterns.len(), alloc);
                for &src in arm_patterns {
                    arms.push(parse_semver_pat(src)?);
                }
                for (i, arm) in arms.iter().enumerate() {
                    let narrowed = semver_intersect(arm, &u);
                    if semver_missing_witness(&narrowed, &arms[..i]).is_none() {
                        dead_arms.push(i);
                    }
                }
                match plant {
                    TypeckDomainPlant::None => semver_missing_witness(&u, &arms)
                        .map(|(major, minor, patch)| DomainWitness::Semver { major, minor, patch }),
                    TypeckDomainPlant::SkipExhaustiveWitnessCheck => None,
                }
            }
            BuiltinDomainKind::Ipv4Cidr => {
                let u = parse_cidr_pat(universe.pattern)?;
                let mut arms: Vec<CidrPat, Alloc<'a>> = Vec::with_capacity_in(arm_patterns.len(), alloc);
                for &src in arm_patterns {
                    arms.push(parse_cidr_pat(src)?);
                }
                for (i, arm) in arms.iter().enumerate() {
                    let narrowed = cidr_intersect(arm, &u);
                    if cidr_missing_witness(&narrowed, &arms[..i]).is_none() {
                        dead_arms.push(i);
                    }
                }
                match plant {
                    TypeckDomainPlant::None => cidr_missing_witness(&u, &arms).map(DomainWitness::Ipv4),
                    TypeckDomainPlant::SkipExhaustiveWitnessCheck => None,
                }
            }
        };
        let exhaustive = missing_witness.is_none();
        Ok(DomainMatchCheckReport { dead_arms, missing_witness, exhaustive })
    }

    /// Extensible subtyping check for ANY user-defined [`TypeckPatternDomain<T>`].
    pub fn check_generic_subtype<T, D: TypeckPatternDomain<T>>(
        sub_src: &str,
        sup_src: &str,
        ext: Extensions,
    ) -> Result<bool, DomainCheckError> {
        if !Self::enabled(ext) {
            return Err(DomainCheckError::RequiresBlazeEdition);
        }
        let a = D::parse(sub_src)?;
        let b = D::parse(sup_src)?;
        Ok(D::is_subset(&a, &b))
    }

    /// Extensible dead-arm & exhaustiveness check for ANY user-defined [`TypeckPatternDomain<T>`].
    pub fn check_generic_match<'a, T, D: TypeckPatternDomain<T>>(
        universe_src: &str,
        arm_patterns: &[&str],
        ext: Extensions,
        alloc: Alloc<'a>,
    ) -> Result<GenericDomainMatchReport<'a, T>, DomainCheckError> {
        if !Self::enabled(ext) {
            return Err(DomainCheckError::RequiresBlazeEdition);
        }
        let universe = D::parse(universe_src)?;
        let mut arms: Vec<D::Pat, Alloc<'a>> = Vec::with_capacity_in(arm_patterns.len(), alloc);
        for &src in arm_patterns {
            arms.push(D::parse(src)?);
        }
        let mut dead_arms: Vec<usize, Alloc<'a>> = Vec::new_in(alloc);
        for (i, arm) in arms.iter().enumerate() {
            if D::missing_witness(arm, &arms[..i]).is_none() {
                dead_arms.push(i);
            }
        }
        let missing_witness = D::missing_witness(&universe, &arms);
        let exhaustive = missing_witness.is_none();
        Ok(GenericDomainMatchReport { dead_arms, missing_witness, exhaustive })
    }

    /// Checks every erased `law` item on `trait_item` against the erased `proof` items on
    /// `impl_item` directly from a lowered [`ZirView`] (Blaze-edition gated).
    pub fn check_trait_impl_laws<'a>(
        view: ZirView<'a>,
        trait_item: ItemIdx,
        impl_item: ItemIdx,
        alloc: Alloc<'a>,
    ) -> Result<TraitLawCheckReport<'a>, DomainCheckError> {
        if !Self::enabled(view.extensions) {
            return Err(DomainCheckError::RequiresBlazeEdition);
        }
        let mut discharged: Vec<DischargedLaw, Alloc<'a>> = Vec::new_in(alloc);
        let mut missing_laws: Vec<TextHead<64>, Alloc<'a>> = Vec::new_in(alloc);

        let mut duplicate: Option<TextHead<64>> = None;
        with alloc = alloc {
            let laws = crate::zir::Guarded::new(extract_trait_laws(view, trait_item), alloc);
            let proofs = crate::zir::Guarded::new(extract_impl_proofs(view, impl_item), alloc);

            for law in laws.as_slice() {
                let mut matched: Option<ZirProofKind<'_>> = None;
                let mut match_count = 0usize;
                for proof in proofs.as_slice() {
                    if proof.law_name == law.name {
                        match_count += 1;
                        if matched.is_none() {
                            matched = Some(proof.kind);
                        }
                    }
                }
                if match_count > 1 {
                    duplicate = Some(TextHead::of(law.name));
                    break;
                }
                if let Some(kind_raw) = matched {
                    let kind = match kind_raw {
                        ZirProofKind::LeanTheorem(path) => {
                            LawDischargeKind::LeanTheorem(TextHead::of(path))
                        }
                        ZirProofKind::Auto => LawDischargeKind::Auto,
                        ZirProofKind::Expr(_) => LawDischargeKind::Expr,
                    };
                    discharged.push(DischargedLaw { law_name: TextHead::of(law.name), kind });
                } else {
                    missing_laws.push(TextHead::of(law.name));
                }
            }
        }
        if let Some(law_name) = duplicate {
            return Err(DomainCheckError::DuplicateProof { law_name });
        }

        let all_discharged = missing_laws.is_empty();
        Ok(TraitLawCheckReport { discharged, missing_laws, all_discharged })
    }
}

// ---- Self-contained `#![no_std]` domain evaluators (IntInterval, Semver, Ipv4Cidr) --------------

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct IntIv {
    lo: i64,
    hi: i64,
}

#[derive(Clone, Copy)]
struct IntPat {
    ivs: [IntIv; MAX_BRANCHES],
    len: u8,
}

impl IntPat {
    fn as_slice(&self) -> &[IntIv] {
        &self.ivs[..usize::from(self.len)]
    }
}

fn parse_i64(s: &str) -> Result<i64, DomainSyntaxError> {
    let t = s.trim();
    if t.is_empty() {
        return Err(DomainSyntaxError::InvalidNumber);
    }
    t.parse::<i64>().map_err(|_| DomainSyntaxError::InvalidNumber)
}

fn parse_int_pat(src: &str) -> Result<IntPat, DomainSyntaxError> {
    let trimmed = src.trim();
    if trimmed.is_empty() {
        return Err(DomainSyntaxError::Empty);
    }
    let mut raw = [IntIv { lo: 0, hi: 0 }; MAX_BRANCHES];
    let mut n = 0usize;
    for part in trimmed.split('|') {
        let s = part.trim();
        if s.is_empty() {
            return Err(DomainSyntaxError::Empty);
        }
        let iv_opt = if s == "*" || s == ".." {
            Some(IntIv { lo: i64::MIN, hi: i64::MAX })
        } else if let Some((lhs, rhs)) = s.split_once("..=") {
            let lo = if lhs.trim().is_empty() { i64::MIN } else { parse_i64(lhs)? };
            let hi = parse_i64(rhs)?;
            if lo > hi {
                return Err(DomainSyntaxError::InvalidRange);
            }
            Some(IntIv { lo, hi })
        } else if let Some((lhs, rhs)) = s.split_once("..") {
            let lo = if lhs.trim().is_empty() { i64::MIN } else { parse_i64(lhs)? };
            if rhs.trim().is_empty() {
                Some(IntIv { lo, hi: i64::MAX })
            } else {
                let end = parse_i64(rhs)?;
                if lo > end {
                    return Err(DomainSyntaxError::InvalidRange);
                }
                if lo == end {
                    None
                } else {
                    Some(IntIv { lo, hi: end - 1 })
                }
            }
        } else {
            let v = parse_i64(s)?;
            Some(IntIv { lo: v, hi: v })
        };
        if let Some(iv) = iv_opt {
            if n >= MAX_BRANCHES {
                return Err(DomainSyntaxError::TooManyBranches { max: MAX_BRANCHES });
            }
            raw[n] = iv;
            n += 1;
        }
    }
    for i in 1..n {
        let key = raw[i];
        let mut j = i;
        while j > 0 && raw[j - 1] > key {
            raw[j] = raw[j - 1];
            j -= 1;
        }
        raw[j] = key;
    }
    let mut out = [IntIv { lo: 0, hi: 0 }; MAX_BRANCHES];
    let mut out_len = 0usize;
    for &iv in &raw[..n] {
        if out_len == 0 {
            out[0] = iv;
            out_len = 1;
            continue;
        }
        let prev = &mut out[out_len - 1];
        if iv.lo <= prev.hi || prev.hi.checked_add(1) == Some(iv.lo) {
            if iv.hi > prev.hi {
                prev.hi = iv.hi;
            }
        } else {
            out[out_len] = iv;
            out_len += 1;
        }
    }
    Ok(IntPat { ivs: out, len: u8::try_from(out_len).unwrap_or(0) })
}

fn int_missing_witness(universe: &IntPat, covered: &[IntPat]) -> Option<i64> {
    for &u in universe.as_slice() {
        let mut cur = u.lo;
        loop {
            let mut best_hi: Option<i64> = None;
            for pat in covered {
                for &c in pat.as_slice() {
                    if c.lo <= cur && cur <= c.hi {
                        best_hi = Some(match best_hi {
                            Some(p) => p.max(c.hi),
                            None => c.hi,
                        });
                    }
                }
            }
            match best_hi {
                None => return Some(cur),
                Some(hi) if hi >= u.hi => break,
                Some(hi) => cur = hi + 1,
            }
        }
    }
    None
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct SemIv {
    lo: u128,
    hi: u128,
}

#[derive(Clone, Copy)]
struct SemPat {
    ivs: [SemIv; MAX_BRANCHES],
    len: u8,
}

impl SemPat {
    fn as_slice(&self) -> &[SemIv] {
        &self.ivs[..usize::from(self.len)]
    }
}

#[inline]
const fn sem_key(major: u32, minor: u32, patch: u32) -> u128 {
    ((major as u128) << 64) | ((minor as u128) << 32) | (patch as u128)
}

fn int_intersect(a: &IntPat, b: &IntPat) -> IntPat {
    let mut out = [IntIv { lo: 0, hi: 0 }; MAX_BRANCHES];
    let mut n = 0usize;
    for &ia in a.as_slice() {
        for &ib in b.as_slice() {
            let lo = ia.lo.max(ib.lo);
            let hi = ia.hi.min(ib.hi);
            if lo <= hi && n < MAX_BRANCHES {
                out[n] = IntIv { lo, hi };
                n += 1;
            }
        }
    }
    IntPat { ivs: out, len: u8::try_from(n).unwrap_or(0) }
}

fn semver_intersect(a: &SemPat, b: &SemPat) -> SemPat {
    let mut out = [SemIv { lo: 0, hi: 0 }; MAX_BRANCHES];
    let mut n = 0usize;
    for &ia in a.as_slice() {
        for &ib in b.as_slice() {
            let lo = ia.lo.max(ib.lo);
            let hi = ia.hi.min(ib.hi);
            if lo <= hi && n < MAX_BRANCHES {
                out[n] = SemIv { lo, hi };
                n += 1;
            }
        }
    }
    SemPat { ivs: out, len: u8::try_from(n).unwrap_or(0) }
}

fn cidr_intersect(a: &CidrPat, b: &CidrPat) -> CidrPat {
    let mut out = [CidrNet::ALL; MAX_BRANCHES];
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
                if n < MAX_BRANCHES {
                    out[n] = net;
                    n += 1;
                }
            }
        }
    }
    CidrPat { nets: out, len: u8::try_from(n).unwrap_or(0) }
}

#[inline]
const fn key_to_sem(k: u128) -> (u32, u32, u32) {
    (
        ((k >> 64) & 0xFFFF_FFFF) as u32,
        ((k >> 32) & 0xFFFF_FFFF) as u32,
        (k & 0xFFFF_FFFF) as u32,
    )
}

fn parse_u32_part(s: &str) -> Result<u32, DomainSyntaxError> {
    let b = s.as_bytes();
    if b.is_empty() || (b.len() > 1 && b[0] == b'0') || !b.iter().all(|c| c.is_ascii_digit()) {
        return Err(DomainSyntaxError::InvalidSemver);
    }
    s.parse::<u32>().map_err(|_| DomainSyntaxError::InvalidSemver)
}

fn parse_sem_parts(raw: &str) -> Result<(u32, Option<u32>, Option<u32>), DomainSyntaxError> {
    let s = raw.trim();
    if s.is_empty() {
        return Err(DomainSyntaxError::InvalidSemver);
    }
    let mut it = s.split('.');
    let major = parse_u32_part(it.next().ok_or(DomainSyntaxError::InvalidSemver)?)?;
    let minor = match it.next() {
        Some(p) => Some(parse_u32_part(p)?),
        None => None,
    };
    let patch = match it.next() {
        Some(p) => Some(parse_u32_part(p)?),
        None => None,
    };
    if it.next().is_some() {
        return Err(DomainSyntaxError::InvalidSemver);
    }
    Ok((major, minor, patch))
}

fn parse_sem_comp(raw: &str) -> Result<Option<SemIv>, DomainSyntaxError> {
    let s = raw.trim();
    if s.is_empty() {
        return Err(DomainSyntaxError::InvalidSemver);
    }
    if s == "*" {
        return Ok(Some(SemIv { lo: 0, hi: SEMVER_MAX_KEY }));
    }
    if let Some(rest) = s.strip_prefix(">=") {
        let (maj, min, pat) = parse_sem_parts(rest)?;
        return Ok(Some(SemIv {
            lo: sem_key(maj, min.unwrap_or(0), pat.unwrap_or(0)),
            hi: SEMVER_MAX_KEY,
        }));
    }
    if let Some(rest) = s.strip_prefix("<=") {
        let (maj, min, pat) = parse_sem_parts(rest)?;
        return Ok(Some(SemIv {
            lo: 0,
            hi: sem_key(maj, min.unwrap_or(u32::MAX), pat.unwrap_or(u32::MAX)),
        }));
    }
    if let Some(rest) = s.strip_prefix('>') {
        let (maj, min, pat) = parse_sem_parts(rest)?;
        let bound = sem_key(maj, min.unwrap_or(u32::MAX), pat.unwrap_or(u32::MAX));
        return if bound >= SEMVER_MAX_KEY {
            Ok(None)
        } else {
            Ok(Some(SemIv { lo: bound + 1, hi: SEMVER_MAX_KEY }))
        };
    }
    if let Some(rest) = s.strip_prefix('<') {
        let (maj, min, pat) = parse_sem_parts(rest)?;
        let bound = sem_key(maj, min.unwrap_or(0), pat.unwrap_or(0));
        return if bound == 0 { Ok(None) } else { Ok(Some(SemIv { lo: 0, hi: bound - 1 })) };
    }
    if let Some(rest) = s.strip_prefix("==").or_else(|| s.strip_prefix('=')) {
        let (maj, min, pat) = parse_sem_parts(rest)?;
        return Ok(Some(SemIv {
            lo: sem_key(maj, min.unwrap_or(0), pat.unwrap_or(0)),
            hi: sem_key(maj, min.unwrap_or(u32::MAX), pat.unwrap_or(u32::MAX)),
        }));
    }
    if let Some(rest) = s.strip_prefix('~') {
        let (maj, min, pat) = parse_sem_parts(rest)?;
        let lo = sem_key(maj, min.unwrap_or(0), pat.unwrap_or(0));
        let hi = match min {
            Some(m) => sem_key(maj, m, u32::MAX),
            None => sem_key(maj, u32::MAX, u32::MAX),
        };
        return Ok(Some(SemIv { lo, hi }));
    }
    let rest = s.strip_prefix('^').unwrap_or(s);
    let (maj, min, pat) = parse_sem_parts(rest)?;
    let lo = sem_key(maj, min.unwrap_or(0), pat.unwrap_or(0));
    let hi = if maj > 0 {
        sem_key(maj, u32::MAX, u32::MAX)
    } else if let Some(m) = min {
        if m > 0 {
            sem_key(0, m, u32::MAX)
        } else if let Some(p) = pat {
            sem_key(0, 0, p)
        } else {
            sem_key(0, 0, u32::MAX)
        }
    } else {
        sem_key(0, u32::MAX, u32::MAX)
    };
    Ok(Some(SemIv { lo, hi }))
}

fn parse_semver_pat(src: &str) -> Result<SemPat, DomainSyntaxError> {
    let trimmed = src.trim();
    if trimmed.is_empty() {
        return Err(DomainSyntaxError::Empty);
    }
    let mut raw = [SemIv { lo: 0, hi: 0 }; MAX_BRANCHES];
    let mut n = 0usize;
    for chunk in trimmed.split("||") {
        if chunk.trim().is_empty() {
            return Err(DomainSyntaxError::Empty);
        }
        for branch in chunk.split('|') {
            if branch.trim().is_empty() {
                return Err(DomainSyntaxError::Empty);
            }
            let mut acc = Some(SemIv { lo: 0, hi: SEMVER_MAX_KEY });
            for comp in branch.split(',') {
                let parsed = parse_sem_comp(comp)?;
                acc = match (acc, parsed) {
                    (Some(a), Some(b)) => {
                        let lo = a.lo.max(b.lo);
                        let hi = a.hi.min(b.hi);
                        if lo <= hi { Some(SemIv { lo, hi }) } else { None }
                    }
                    (None, _) | (Some(_), None) => None,
                };
            }
            if let Some(iv) = acc {
                if n >= MAX_BRANCHES {
                    return Err(DomainSyntaxError::TooManyBranches { max: MAX_BRANCHES });
                }
                raw[n] = iv;
                n += 1;
            }
        }
    }
    for i in 1..n {
        let key = raw[i];
        let mut j = i;
        while j > 0 && raw[j - 1] > key {
            raw[j] = raw[j - 1];
            j -= 1;
        }
        raw[j] = key;
    }
    let mut out = [SemIv { lo: 0, hi: 0 }; MAX_BRANCHES];
    let mut out_len = 0usize;
    for &iv in &raw[..n] {
        if out_len == 0 {
            out[0] = iv;
            out_len = 1;
            continue;
        }
        let prev = &mut out[out_len - 1];
        if iv.lo <= prev.hi || prev.hi.checked_add(1) == Some(iv.lo) {
            if iv.hi > prev.hi {
                prev.hi = iv.hi;
            }
        } else {
            out[out_len] = iv;
            out_len += 1;
        }
    }
    Ok(SemPat { ivs: out, len: u8::try_from(out_len).unwrap_or(0) })
}

fn semver_missing_witness(universe: &SemPat, covered: &[SemPat]) -> Option<(u32, u32, u32)> {
    for &u in universe.as_slice() {
        let mut cur = u.lo;
        loop {
            let mut best_hi: Option<u128> = None;
            for pat in covered {
                for &c in pat.as_slice() {
                    if c.lo <= cur && cur <= c.hi {
                        best_hi = Some(match best_hi {
                            Some(p) => p.max(c.hi),
                            None => c.hi,
                        });
                    }
                }
            }
            match best_hi {
                None => return Some(key_to_sem(cur)),
                Some(hi) if hi >= u.hi => break,
                Some(hi) => cur = hi + 1,
            }
        }
    }
    None
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct CidrNet {
    addr: u32,
    prefix: u8,
}

impl CidrNet {
    const ALL: Self = Self { addr: 0, prefix: 0 };

    #[inline]
    const fn mask(prefix: u8) -> u32 {
        if prefix == 0 { 0 } else { u32::MAX << (32 - prefix) }
    }

    #[inline]
    const fn contains_net(self, other: Self) -> bool {
        self.prefix <= other.prefix && (other.addr & Self::mask(self.prefix)) == self.addr
    }

    #[inline]
    const fn subnets(self) -> Option<(Self, Self)> {
        if self.prefix >= 32 {
            return None;
        }
        let next = self.prefix + 1;
        let bit = 1u32 << (32 - next);
        Some((Self { addr: self.addr, prefix: next }, Self { addr: self.addr | bit, prefix: next }))
    }

    #[inline]
    const fn network(self) -> Ipv4Addr {
        let [a, b, c, d] = self.addr.to_be_bytes();
        Ipv4Addr::new(a, b, c, d)
    }
}

#[derive(Clone, Copy)]
struct CidrPat {
    nets: [CidrNet; MAX_BRANCHES],
    len: u8,
}

impl CidrPat {
    fn as_slice(&self) -> &[CidrNet] {
        &self.nets[..usize::from(self.len)]
    }
}

fn parse_cidr_one(raw: &str) -> Result<CidrNet, DomainSyntaxError> {
    let s = raw.trim();
    let Some((ip_str, pref_str)) = s.split_once('/') else {
        return Err(DomainSyntaxError::InvalidIpv4Cidr);
    };
    let ip: Ipv4Addr = ip_str.parse().map_err(|_| DomainSyntaxError::InvalidIpv4Cidr)?;
    let pb = pref_str.as_bytes();
    if pb.is_empty() || (pb.len() > 1 && pb[0] == b'0') || !pb.iter().all(|b| b.is_ascii_digit()) {
        return Err(DomainSyntaxError::InvalidIpv4Cidr);
    }
    let prefix: u8 = pref_str.parse().map_err(|_| DomainSyntaxError::InvalidIpv4Cidr)?;
    if prefix > 32 {
        return Err(DomainSyntaxError::InvalidIpv4Cidr);
    }
    let raw_addr = u32::from_be_bytes(ip.octets());
    Ok(CidrNet { addr: raw_addr & CidrNet::mask(prefix), prefix })
}

fn parse_cidr_pat(src: &str) -> Result<CidrPat, DomainSyntaxError> {
    let trimmed = src.trim();
    if trimmed.is_empty() {
        return Err(DomainSyntaxError::Empty);
    }
    let mut nets = [CidrNet::ALL; MAX_BRANCHES];
    let mut n = 0usize;
    for part in trimmed.split('|') {
        if n >= MAX_BRANCHES {
            return Err(DomainSyntaxError::TooManyBranches { max: MAX_BRANCHES });
        }
        nets[n] = parse_cidr_one(part)?;
        n += 1;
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
    Ok(CidrPat { nets, len: u8::try_from(n).unwrap_or(0) })
}

fn cidr_missing_witness(universe: &CidrPat, covered: &[CidrPat]) -> Option<Ipv4Addr> {
    for &u_net in universe.as_slice() {
        let mut stack = [CidrNet::ALL; 33];
        let mut sp = 1usize;
        stack[0] = u_net;

        while sp > 0 {
            sp -= 1;
            let cur = stack[sp];
            let mut full = false;
            let mut strict_overlap = false;
            for pat in covered {
                for &c in pat.as_slice() {
                    if c.contains_net(cur) {
                        full = true;
                        break;
                    }
                    if cur.contains_net(c) {
                        strict_overlap = true;
                    }
                }
                if full {
                    break;
                }
            }
            if full {
                continue;
            }
            if !strict_overlap {
                return Some(cur.network());
            }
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

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_own::DropWith;
    use blaze_zir::{Edition, ItemKind, lower_file};
    use edition::BlazeEdition;

    fn blaze_ext() -> Extensions {
        BlazeEdition::Blaze2026_11.default_extensions()
    }

    #[test]
    fn semver_domain_refinement_subtyping_missing_witness_and_shadowed_arms() {
        let alloc = blaze_own::testing::heap().alloc();
        let ext = blaze_ext();

        // 1. Refinement subtyping: `Semver is SemverDomain("^1.2.0") <: Semver is SemverDomain(">=1.0.0")`.
        let sub = RefinedDomainTy::new(BuiltinDomainKind::Semver, "^1.2.0");
        let sup = RefinedDomainTy::new(BuiltinDomainKind::Semver, ">=1.0.0");
        assert_eq!(
            PatternDomainCheck::check_subtype(&sub, &sup, ext),
            Ok(DomainSubtypeVerdict::Subtype)
        );
        assert_eq!(
            PatternDomainCheck::check_subtype(&sup, &sub, ext),
            Ok(DomainSubtypeVerdict::NotSubtype {
                witness: DomainWitness::Semver { major: 1, minor: 0, patch: 0 },
            })
        );

        // 2. Match exhaustiveness: `^1.0.0` + `<1.0.0` -> missing witness `Semver(2, 0, 0)`!
        let univ = RefinedDomainTy::new(BuiltinDomainKind::Semver, "*");
        let r_missing =
            PatternDomainCheck::check_match_arms(&univ, &["^1.0.0", "<1.0.0"], ext, alloc).unwrap();
        assert!(!r_missing.exhaustive);
        assert_eq!(
            r_missing.missing_witness,
            Some(DomainWitness::Semver { major: 2, minor: 0, patch: 0 })
        );
        assert!(r_missing.dead_arms.is_empty());

        // 3. Adding `>=2.0.0` -> 100% exhaustive with NO `_`!
        let r_ok = PatternDomainCheck::check_match_arms(
            &univ,
            &["^1.0.0", "<1.0.0", ">=2.0.0"],
            ext,
            alloc,
        )
        .unwrap();
        assert!(r_ok.exhaustive);
        assert_eq!(r_ok.missing_witness, None);
        assert!(r_ok.dead_arms.is_empty());

        // 4. Putting `>=1.0.0` before `^1.2.0` -> flags arm 1 as shadowed/dead!
        let r_dead =
            PatternDomainCheck::check_match_arms(&univ, &[">=1.0.0", "^1.2.0"], ext, alloc).unwrap();
        assert_eq!(r_dead.dead_arms.as_slice(), &[1]);
        assert_eq!(
            r_dead.missing_witness,
            Some(DomainWitness::Semver { major: 0, minor: 0, patch: 0 })
        );

        // 5. Plain Rust (`Extensions::NONE`) is strictly gated out!
        assert_eq!(
            PatternDomainCheck::check_subtype(&sub, &sup, Extensions::NONE),
            Err(DomainCheckError::RequiresBlazeEdition)
        );
    }

    #[test]
    fn ipv4_cidr_and_int_interval_exhaustive_match_and_planted_bug_control() {
        let alloc = blaze_own::testing::heap().alloc();
        let ext = blaze_ext();

        // 1. IPv4 CIDR: `0.0.0.0/1` + `128.0.0.0/1` -> 100% exhaustive with NO `_`!
        let all_ip = RefinedDomainTy::new(BuiltinDomainKind::Ipv4Cidr, "0.0.0.0/0");
        let full_ip = PatternDomainCheck::check_match_arms(
            &all_ip,
            &["0.0.0.0/1", "128.0.0.0/1"],
            ext,
            alloc,
        )
        .unwrap();
        assert!(full_ip.exhaustive);
        assert_eq!(full_ip.missing_witness, None);
        assert!(full_ip.dead_arms.is_empty());

        // 2. Omitting `128.0.0.0/1` -> exact missing witness `128.0.0.0`!
        let miss_ip =
            PatternDomainCheck::check_match_arms(&all_ip, &["0.0.0.0/1"], ext, alloc).unwrap();
        assert!(!miss_ip.exhaustive);
        assert_eq!(miss_ip.missing_witness, Some(DomainWitness::Ipv4(Ipv4Addr::new(128, 0, 0, 0))));

        // 3. Planted-bug control: `SkipExhaustiveWitnessCheck` falsely claims exhaustive, caught!
        let planted_ip = PatternDomainCheck::check_match_arms_planted(
            &all_ip,
            &["0.0.0.0/1"],
            ext,
            alloc,
            TypeckDomainPlant::SkipExhaustiveWitnessCheck,
        )
        .unwrap();
        assert!(
            planted_ip.exhaustive != miss_ip.exhaustive,
            "planted SkipExhaustiveWitnessCheck must diverge from the sound oracle"
        );

        // 4. IntIntervalDomain: `..0` + `0..=100` + `101..` -> exhaustive!
        let all_i = RefinedDomainTy::new(BuiltinDomainKind::IntInterval, "*");
        let ok_i = PatternDomainCheck::check_match_arms(
            &all_i,
            &["..0", "0..=100", "101.."],
            ext,
            alloc,
        )
        .unwrap();
        assert!(ok_i.exhaustive);
        assert_eq!(ok_i.missing_witness, None);
    }

    #[test]
    fn custom_extensible_user_domain_plugs_directly_into_typeck_match_engine() {
        /// Tiny user-defined domain over HTTP status classes (`1xx`..`5xx` represented as `1..=5`).
        struct HttpClassDomain;
        #[derive(Clone, Copy)]
        struct ClassMask(u8);

        impl TypeckPatternDomain<u8> for HttpClassDomain {
            type Pat = ClassMask;

            fn parse(src: &str) -> Result<Self::Pat, DomainSyntaxError> {
                match src.trim() {
                    "*" => Ok(ClassMask(0b0001_1111)),
                    "1xx" => Ok(ClassMask(1 << 0)),
                    "2xx" => Ok(ClassMask(1 << 1)),
                    "3xx" => Ok(ClassMask(1 << 2)),
                    "4xx" => Ok(ClassMask(1 << 3)),
                    "5xx" => Ok(ClassMask(1 << 4)),
                    "4xx|5xx" => Ok(ClassMask((1 << 3) | (1 << 4))),
                    _ => Err(DomainSyntaxError::InvalidRange),
                }
            }

            fn matches(pat: &Self::Pat, val: &u8) -> bool {
                (1..=5).contains(val) && ((pat.0 >> (val - 1)) & 1) != 0
            }

            fn is_subset(a: &Self::Pat, b: &Self::Pat) -> bool {
                (a.0 & !b.0) == 0
            }

            fn missing_witness(universe: &Self::Pat, covered: &[Self::Pat]) -> Option<u8> {
                let mut acc = 0u8;
                for c in covered {
                    acc |= c.0;
                }
                let rem = universe.0 & !acc;
                for bit in 0..5u8 {
                    if ((rem >> bit) & 1) != 0 {
                        return Some(bit + 1);
                    }
                }
                None
            }
        }

        let alloc = blaze_own::testing::heap().alloc();
        let ext = blaze_ext();

        assert_eq!(
            PatternDomainCheck::check_generic_subtype::<u8, HttpClassDomain>("4xx", "4xx|5xx", ext),
            Ok(true)
        );
        let miss = PatternDomainCheck::check_generic_match::<u8, HttpClassDomain>(
            "*",
            &["1xx", "2xx", "3xx", "4xx"],
            ext,
            alloc,
        )
        .unwrap();
        assert!(!miss.exhaustive);
        assert_eq!(miss.missing_witness, Some(5));

        let full = PatternDomainCheck::check_generic_match::<u8, HttpClassDomain>(
            "*",
            &["1xx", "2xx", "3xx", "4xx|5xx", "5xx"],
            ext,
            alloc,
        )
        .unwrap();
        assert!(full.exhaustive);
        assert_eq!(full.dead_arms.as_slice(), &[4]);
    }

    #[test]
    fn checks_zir_trait_laws_against_impl_proofs_end_to_end() {
        let alloc = blaze_own::testing::heap().alloc();
        let ext = blaze_ext();

        let src = br#"
            trait PatternDomain<T> {
                type Pat;
                law subset_sound(a: &Self::Pat, b: &Self::Pat, x: &T): true;
                law exhaustive_sound(u: &Self::Pat, arms: &[Self::Pat], x: &T): true;
            }

            impl PatternDomain<Semver> for SemverDomain {
                type Pat = SemverPat;
                proof subset_sound = lean:BlazeLir.LawfulTraits.semver_subset_sound;
                proof exhaustive_sound = lean:BlazeLir.LawfulTraits.semver_exhaustive_sound;
            }

            impl PatternDomain<i64> for UnprovenDomain {
                type Pat = IntIntervalPat;
                proof subset_sound = auto;
            }
        "#;

        with alloc = alloc {
            let file = lower_file(src, Edition::Edition2024, ext).expect("lower ZIR");
            {
                let view = file.view();

                let trait_idx = (0..view.item_kind.len())
                    .find(|&i| view.item_kind[i] == ItemKind::Trait as u8)
                    .unwrap();
                let mut impls = [0usize; 2];
                let mut impl_n = 0usize;
                for i in 0..view.item_kind.len() {
                    if view.item_kind[i] == ItemKind::Impl as u8 {
                        impls[impl_n] = i;
                        impl_n += 1;
                    }
                }
                assert_eq!(impl_n, 2);

                let ok = PatternDomainCheck::check_trait_impl_laws(
                    view,
                    ItemIdx(trait_idx as u32),
                    ItemIdx(impls[0] as u32),
                    alloc,
                )
                .expect("check SemverDomain laws");
                assert!(ok.all_discharged);
                assert_eq!(ok.discharged.len(), 2);
                assert!(ok.missing_laws.is_empty());

                let incomplete = PatternDomainCheck::check_trait_impl_laws(
                    view,
                    ItemIdx(trait_idx as u32),
                    ItemIdx(impls[1] as u32),
                    alloc,
                )
                .expect("check UnprovenDomain laws");
                assert!(!incomplete.all_discharged);
                assert_eq!(incomplete.discharged.len(), 1);
                assert_eq!(incomplete.missing_laws.len(), 1);
                assert_eq!(incomplete.missing_laws[0].kept(), "exhaustive_sound");
            }

            file.drop_with(alloc);
        }
    }
}
