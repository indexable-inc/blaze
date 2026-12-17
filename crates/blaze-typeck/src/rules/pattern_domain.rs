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

use blaze_air::checked_arith::TargetPtrBits;
use blaze_own::{Alloc, DropWith, LinearGuard, TextHead, cap::Vec};
use blaze_ty::{PtrBytes, TargetLayout, pat_ty::{IdxIntTy, IntInterval}};
use crate::machine::Machine;
use crate::ty::{Ty, TyView, TypeCtx};
use crate::world::World;
use blaze_zir::{
    FnMode, ItemIdx, ItemKind, SyntaxKind, ZirProofKind, ZirView, extract_impl_proofs, extract_trait_laws,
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
            _name => None,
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
    NumberOutOfRange { negative: bool },
    SemverPartOverflow,
    InvalidIpv4Address(TextHead<64>),
    InvalidIpv4Prefix,
    Ipv4PrefixOverflow,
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
    /// The explicit allocator could not grow the coverage or report tables.
    AllocFailed,
    Allocation(crate::AllocationCause),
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

/// Counterexamples for integer aliases preserve the full range of both i128 and u128.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum WideDomainWitness {
    Signed(i128),
    Unsigned(u128),
    Base(DomainWitness),
}

impl fmt::Display for WideDomainWitness {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Signed(v) => write!(f, "{v}"),
            Self::Unsigned(v) => write!(f, "{v}"),
            Self::Base(witness) => write!(f, "{witness}"),
        }
    }
}

/// Alias subtyping is separate from the exhaustive built-in domain API.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum WideDomainSubtypeVerdict {
    Subtype,
    NotSubtype { witness: WideDomainWitness },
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
#[blaze::linear]
pub struct DomainMatchCheckReport {
    /// Zero-based indices of shadowed / unreachable arms.
    pub dead_arms: Vec<usize>,
    /// Exact uncovered value in the scrutinee universe, or `None` if 100% exhaustive.
    pub missing_witness: Option<DomainWitness>,
    /// `true` iff `missing_witness.is_none()`.
    pub exhaustive: bool,
}

/// Generic match report for any extensible user-defined [`TypeckPatternDomain<T>`].
#[derive(Debug)]
#[blaze::linear]
pub struct GenericDomainMatchReport<T> {
    pub dead_arms: Vec<usize>,
    pub missing_witness: Option<T>,
    pub exhaustive: bool,
}

impl DropWith<Alloc<'_>> for DomainMatchCheckReport {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.dead_arms.drop_with(alloc);
    }
}

impl<T> DropWith<Alloc<'_>> for GenericDomainMatchReport<T> {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.dead_arms.drop_with(alloc);
    }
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

/// Result of matching trait law declarations to erased impl witnesses.
#[derive(Debug)]
#[blaze::linear]
pub struct TraitLawCheckReport {
    pub discharged: Vec<DischargedLaw>,
    pub missing_laws: Vec<TextHead<64>>,
    pub all_discharged: bool,
}

/// Compiler entry point for `PatternDomain<T>` refinement subtyping, exhaustive `match` checking,
/// and ZIR trait-law proof discharge checking.
pub struct PatternDomainCheck;

pub(crate) fn target_layouts(bits: Option<TargetPtrBits>) -> &'static [TargetLayout] {
    const SMALL: TargetLayout = TargetLayout::new(PtrBytes::B4);
    const LARGE: TargetLayout = TargetLayout::new(PtrBytes::B8);
    match bits {
        Some(TargetPtrBits::Bits32) => &[SMALL],
        Some(TargetPtrBits::Bits64) => &[LARGE],
        None => &[SMALL, LARGE],
    }
}

fn fits(layout: TargetLayout, domain: IntInterval, dst: IdxIntTy) -> bool {
    match dst {
        IdxIntTy::Int(i) => layout.domain_fits_int(domain.lo, domain.hi, i),
        IdxIntTy::Uint(u) => layout.domain_fits_uint(domain.lo, domain.hi, u),
    }
}

fn can_widen_int_domain(
    layout: TargetLayout, src: IdxIntTy, domain: Option<IntInterval>, dst: IdxIntTy,
) -> bool {
    if let Some(interval) = domain {
        return fits(layout, interval, src) && fits(layout, interval, dst);
    }
    match src {
        IdxIntTy::Int(i) => {
            let (lo, hi) = layout.int_ty_bounds(i);
            fits(layout, IntInterval { lo, hi }, dst)
        }
        IdxIntTy::Uint(u) => {
            let max = layout.uint_ty_max(u);
            match dst {
                IdxIntTy::Int(i) => i128::try_from(max).is_ok_and(|hi| layout.domain_fits_int(0, hi, i)),
                IdxIntTy::Uint(v) => layout.domain_fits_uint_u128(0, max, v),
            }
        }
    }
}

/// The ordered union of all integer domains. Negative values precede every
/// unsigned value, and even u128::MAX has an exact representation.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Endpoint {
    Negative(i128),
    Nonnegative(u128),
}

impl Default for Endpoint {
    fn default() -> Self { Self::Nonnegative(0) }
}

impl Endpoint {
    fn signed(n: i128) -> Self {
        if n < 0 { Self::Negative(n) } else { Self::Nonnegative(n.unsigned_abs()) }
    }

    fn negated(magnitude: u128) -> Option<Self> {
        if magnitude == i128::MIN.unsigned_abs() {
            return Some(Self::Negative(i128::MIN));
        }
        Some(Self::signed(i128::try_from(magnitude).ok()?.checked_neg()?))
    }

    fn bits(self) -> u128 {
        match self {
            Self::Negative(n) => u128::from_ne_bytes(n.to_ne_bytes()),
            Self::Nonnegative(n) => n,
        }
    }

    fn witness(self) -> WideDomainWitness {
        let base = |v| WideDomainWitness::Base(DomainWitness::Int(v));
        match self {
            Self::Negative(n) => i64::try_from(n).map_or(WideDomainWitness::Signed(n), base),
            Self::Nonnegative(n) => i64::try_from(n).map_or(WideDomainWitness::Unsigned(n), base),
        }
    }

    fn bounds(layout: TargetLayout, kind: IdxIntTy) -> Interval<Self> {
        match kind {
            IdxIntTy::Int(i) => {
                let (lo, hi) = layout.int_ty_bounds(i);
                Interval { lo: Self::signed(lo), hi: Self::signed(hi) }
            }
            IdxIntTy::Uint(u) => Interval {
                lo: Self::Nonnegative(0), hi: Self::Nonnegative(layout.uint_ty_max(u)),
            },
        }
    }

    fn decode(layout: TargetLayout, kind: IdxIntTy, bits: u128) -> Option<Self> {
        match kind {
            IdxIntTy::Int(i) => {
                let shift = u128::BITS - layout.int_ty_bits(i);
                let raw = i128::from_ne_bytes(bits.to_ne_bytes());
                let value = (raw << shift) >> shift;
                // Accept canonical target bits or a sign-extended portable endpoint.
                (bits <= u128::MAX >> shift || raw == value).then_some(Self::signed(value))
            }
            IdxIntTy::Uint(u) => (bits <= layout.uint_ty_max(u)).then_some(Self::Nonnegative(bits)),
        }
    }
}

impl Interval<Endpoint> {
    fn contains(self, n: Endpoint) -> bool { self.lo <= n && n <= self.hi }

    /// Canonical bit runs can cross the signed or unsigned numeric boundary.
    /// Split at that boundary before comparing runs from different bases.
    fn covered_by(self, bounds: Self, mut covers: impl FnMut(Self) -> bool) -> bool {
        if self.lo <= self.hi {
            covers(self)
        } else {
            covers(Self { lo: self.lo, hi: bounds.hi }) && covers(Self { lo: bounds.lo, hi: self.hi })
        }
    }
}

impl<W: World, C: TypeCtx> Machine<'_, '_, '_, '_, W, C> {
    fn refinement_run(
        &self, layout: TargetLayout, kind: IdxIntTy, list: crate::TyList, i: u32,
    ) -> Option<Interval<Endpoint>> {
        let end = |index| {
            let TyView::ConstValue { bits, .. } = self.ty.view(self.ty.list_get(list, index)) else { return None };
            Endpoint::decode(layout, kind, bits)
        };
        Some(Interval { lo: end(i)?, hi: end(i.checked_add(1)?)? })
    }

    fn valid_run_count(&self, list: crate::TyList) -> bool {
        let n = self.ty.list_len(list);
        n > 0 && n % 2 == 0 && usize::try_from(n / 2).is_ok_and(|v| v <= crate::MAX_PATTERN_RANGES)
    }

    /// Keep the termination measure unsigned. Only refinement membership
    /// interprets unary minus, including the asymmetric signed minimum.
    fn refinement_literal(&self, expr: crate::ExprId) -> Result<Option<Endpoint>, crate::Stop> {
        let expr = self.unparen(expr)?;
        if let crate::Expr::Unary { op: crate::UnOp::Neg, operand } = self.body.expr(expr)? {
            return Ok(self.measure_literal(operand)?.and_then(Endpoint::negated));
        }
        Ok(self.measure_literal(expr)?.map(Endpoint::Nonnegative))
    }

    pub(super) fn refinement_accepts(
        &mut self, a: Ty, base: Ty, ranges: crate::TyList, cause: crate::Cause,
    ) -> Result<bool, crate::Stop> {
        let Some(kind) = self.idx_int_ty_of(base) else { return Ok(false) };
        if !self.valid_run_count(ranges) { return Ok(false) }
        let source = if let TyView::Pat(_, list) = self.view(a) {
            let Some(src) = self.idx_int_ty_of(a) else { return Ok(false) };
            Some((src, list))
        } else { None };
        let layouts = target_layouts(self.target_ptr_bits);
        let covered = |layout, part: Interval<Endpoint>| {
            let dst = Endpoint::bounds(layout, kind);
            if !dst.contains(part.lo) || !dst.contains(part.hi) { return false }
            let mut found = false;
            for i in (0..self.ty.list_len(ranges)).step_by(2) {
                let Some(run) = self.refinement_run(layout, kind, ranges, i) else { return false };
                found |= if run.lo <= run.hi {
                    run.lo <= part.lo && part.hi <= run.hi
                } else {
                    // The full signed bit run 0..=MAX decodes to 0..=-1.
                    run.lo <= part.lo || part.hi <= run.hi
                        || (run.lo == Endpoint::Nonnegative(0) && run.hi == Endpoint::Negative(-1))
                };
            }
            found
        };
        if let Some((src, list)) = source {
            return Ok(self.valid_run_count(list) && layouts.iter().all(|&layout| {
                let bounds = Endpoint::bounds(layout, src);
                (0..self.ty.list_len(list)).step_by(2).all(|i| {
                    self.refinement_run(layout, src, list, i)
                        .is_some_and(|run| run.covered_by(bounds, |part| covered(layout, part)))
                })
            }));
        }
        let crate::Cause::Expr(e) = cause else { return Ok(false) };
        let Some(n) = self.refinement_literal(e)? else { return Ok(false) };
        let accepted = layouts.iter().all(|&layout| covered(layout, Interval { lo: n, hi: n }));
        Ok(accepted && self.unify(a, base)?)
    }

    pub(super) fn integer_widens(&mut self, a: Ty, b: Ty) -> bool {
        let edition = self.body.package_edition();
        if !edition.allows_pattern_widening() || !matches!(self.view(b), TyView::Int(_) | TyView::Uint(_)) {
            return false;
        }
        let Some(src) = self.idx_int_ty_of(a) else { return false };
        let Some(dst) = self.idx_int_ty_of(b) else { return false };
        let TyView::Pat(_, list) = self.view(a) else {
            return PatternDomainCheck::check_int_widening(src, None, dst, self.target_ptr_bits, edition);
        };
        self.valid_run_count(list) && target_layouts(self.target_ptr_bits).iter().all(|&layout| {
            let bounds = Endpoint::bounds(layout, src);
            let dest = Endpoint::bounds(layout, dst);
            (0..self.ty.list_len(list)).step_by(2).all(|i| {
                self.refinement_run(layout, src, list, i).is_some_and(|run| {
                    run.covered_by(bounds, |part| dest.contains(part.lo) && dest.contains(part.hi))
                })
            })
        })
    }
}

/// A lowered integer `where` predicate intersected with its declared base.
pub struct RefinementAlias {
    base: IdxIntTy,
    predicate: Parsed<Endpoint>,
    target: Option<TargetPtrBits>,
}

impl RefinementAlias {
    /// Emit the canonical pattern representation consumed by body checking.
    pub fn lower(&self, types: &mut crate::PortableTys<'_>) -> Result<crate::PTy, crate::CheckError> {
        use crate::{IntTy, PNode, UintTy};
        let node = match self.base {
            IdxIntTy::Int(i) => PNode::Int(match i {
                blaze_ty::IntTy::I8 => IntTy::I8,
                blaze_ty::IntTy::I16 => IntTy::I16,
                blaze_ty::IntTy::I32 => IntTy::I32,
                blaze_ty::IntTy::I64 => IntTy::I64,
                blaze_ty::IntTy::I128 => IntTy::I128,
                blaze_ty::IntTy::Isize => IntTy::Isize,
            }),
            IdxIntTy::Uint(u) => PNode::Uint(match u {
                blaze_ty::UintTy::U8 => UintTy::U8,
                blaze_ty::UintTy::U16 => UintTy::U16,
                blaze_ty::UintTy::U32 => UintTy::U32,
                blaze_ty::UintTy::U64 => UintTy::U64,
                blaze_ty::UintTy::U128 => UintTy::U128,
                blaze_ty::UintTy::Usize => UintTy::Usize,
            }),
        };
        let base = types.intern(node)?;
        let limit = crate::CheckError::Limit(crate::Limit::PatternRanges);
        // A portable isize has no single truncation width. Keep the full
        // two's-complement sign extension so both decoders see the same value.
        let width = match (self.target, self.base) {
            (None, IdxIntTy::Int(blaze_ty::IntTy::Isize)) => i128::BITS,
            (_, IdxIntTy::Int(i)) => target_layouts(self.target).first().ok_or(limit)?.int_ty_bits(i),
            (_, IdxIntTy::Uint(u)) => target_layouts(self.target).last().ok_or(limit)?.uint_ty_bits(u),
        };
        let mut pairs = [(0, 0); MAX_BRANCHES];
        let pairs = pairs.get_mut(..self.predicate.len).ok_or(limit)?;
        for (pair, range) in pairs.iter_mut().zip(self.predicate.data.iter()) {
            *pair = (range.lo.bits(), range.hi.bits());
        }
        types.pattern(base, base, width, pairs)
    }

    pub fn contains(&self, value: i128) -> bool {
        self.predicate.intervals().is_ok_and(|rs| rs.iter().any(|r| r.contains(Endpoint::signed(value))))
    }

    /// A conjunction of two unary constraints represents exactly one interval.
    /// Refuse disjunctions instead of proving membership in their convex hull.
    #[cfg(feature = "contracts")]
    pub fn verify_membership(
        &self, var: blaze_formal::octagon::VarId, expr: crate::ExprId, var_count: u16,
        facts: &[blaze_formal::octagon::OctConstraint], alloc: Alloc<'_>,
    ) -> Result<blaze_formal::ProofDigest, super::contracts::ContractViolation> {
        use blaze_formal::octagon::OctConstraint;
        let Ok([range]) = self.predicate.intervals() else {
            return Err(super::contracts::ContractViolation::UnsupportedClause { expr });
        };
        use WideDomainWitness::Base;
        let (Base(DomainWitness::Int(lo)), Base(DomainWitness::Int(hi))) =
            (range.lo.witness(), range.hi.witness())
        else {
            return Err(super::contracts::ContractViolation::UnsupportedClause { expr });
        };
        super::contracts::verify_call_precondition(var_count, facts, &[
            (expr, OctConstraint::Lower { var, bound: lo }),
            (expr, OctConstraint::Upper { var, bound: hi }),
        ], alloc)
    }
}

impl PatternDomainCheck {
    /// A portable alias must describe the same IntInterval values on both targets.
    pub fn check_refinement_alias_predicate(
        base: IdxIntTy, predicate: RefinedDomainTy<'_>, target: Option<TargetPtrBits>,
        edition: edition::PackageEdition,
    ) -> Result<RefinementAlias, DomainCheckError> {
        if !edition.allows_pattern_widening() {
            return Err(DomainCheckError::RequiresBlazeEdition);
        }
        if predicate.domain != BuiltinDomainKind::IntInterval {
            return Err(DomainCheckError::DomainMismatch {
                expected: BuiltinDomainKind::IntInterval, found: predicate.domain,
            });
        }
        let parsed = parse_integer_ranges(
            predicate.pattern, Endpoint::Negative(i128::MIN), Endpoint::Nonnegative(u128::MAX),
            |s| {
                let t = s.trim();
                if t.starts_with('-') {
                    t.parse::<i128>().map(Endpoint::signed)
                } else {
                    t.parse::<u128>().map(Endpoint::Nonnegative)
                }.map_err(|error| number_error(t, error))
            },
            |end| match end {
                Endpoint::Negative(n) => n.checked_sub(1).map(Endpoint::Negative),
                Endpoint::Nonnegative(0) => Some(Endpoint::Negative(-1)),
                Endpoint::Nonnegative(n) => n.checked_sub(1).map(Endpoint::Nonnegative),
            },
        )?;
        let mut ranges = Parsed::new();
        let (&first, rest) = target_layouts(target).split_first().ok_or(DomainSyntaxError::InvalidRange)?;
        for &range in parsed.intervals()? {
            let clip = |layout| {
                let Interval { lo, hi } = Endpoint::bounds(layout, base);
                let interval = Interval { lo: lo.max(range.lo), hi: hi.min(range.hi) };
                (interval.lo <= interval.hi).then_some(interval)
            };
            let clipped = clip(first);
            if rest.iter().any(|&layout| clip(layout) != clipped) {
                return Err(DomainSyntaxError::InvalidRange.into());
            }
            if let Some(interval) = clipped {
                ranges.push(interval)?;
            }
        }
        if ranges.len == 0 {
            return Err(DomainSyntaxError::InvalidRange.into());
        }
        Ok(RefinementAlias { base, predicate: ranges, target })
    }

    /// No destination predicate means a plain integer base.
    pub fn check_refinement_subtyping(
        sub: &RefinementAlias, base: IdxIntTy, sup: Option<&RefinementAlias>,
    ) -> Result<WideDomainSubtypeVerdict, DomainCheckError> {
        let ranges = sub.predicate.intervals()?;
        for r in ranges {
            for &layout in target_layouts(sub.target) {
                let bounds = Endpoint::bounds(layout, base);
                for value in [r.lo, r.hi] {
                    if !bounds.contains(value) {
                        return Ok(WideDomainSubtypeVerdict::NotSubtype { witness: value.witness() });
                    }
                }
            }
        }
        if let Some(alias) = sup {
            if alias.base != base || alias.target != sub.target {
                return Err(DomainSyntaxError::InvalidRange.into());
            }
            let covered = alias.predicate.intervals()?;
            for &range in ranges {
                if let Some(n) = gap_by(range, covered, |x| match x {
                    Endpoint::Negative(n) => Endpoint::signed(n + 1),
                    Endpoint::Nonnegative(n) => Endpoint::Nonnegative(n + 1),
                }) {
                    return Ok(WideDomainSubtypeVerdict::NotSubtype { witness: n.witness() });
                }
            }
        }
        Ok(WideDomainSubtypeVerdict::Subtype)
    }

    /// With no refinement, prove inclusion of the entire source domain.
    pub fn check_int_widening(
        src: IdxIntTy, domain: Option<IntInterval>, dst: IdxIntTy,
        target: Option<TargetPtrBits>, edition: edition::PackageEdition,
    ) -> bool {
        edition.allows_pattern_widening() && target_layouts(target).iter()
            .all(|&layout| can_widen_int_domain(layout, src, domain, dst))
    }
}

impl DropWith<Alloc<'_>> for TraitLawCheckReport {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.discharged.drop_with(alloc);
        self.missing_laws.drop_with(alloc);
    }
}

#[derive(Clone, Copy)]
struct ProofMethod<'a> {
    name: &'a str,
    item: usize,
    has_ensures: bool,
}

/// Compare the written parameters (including their types), result and clauses.
/// An omitted impl postcondition inherits the trait's. An explicit restatement
/// must agree token for token. ZIR has no type substitutions at this stage.
fn compatible_proof(view: ZirView<'_>, law: ProofMethod<'_>, witness: ProofMethod<'_>) -> bool {
    let signature = |item: usize| {
        view.item_sig_range.get(item).into_iter().flat_map(|range| range.as_range())
            .filter(|&i| view.tags.get(i) == Some(&blaze_zir::ZirTag::Token.byte()))
            .map(|i| (view.data.get(i).copied(), view.token_text(i)))
            .skip_while(|&(kind, _)| kind != Some(u64::from(u16::from(SyntaxKind::FN_KW))))
    };
    let mut required = signature(law.item);
    for token in signature(witness.item) {
        if required.next() != Some(token) {
            return false;
        }
    }
    match required.next() {
        Some((_, ";")) => required.next().is_none(),
        Some((kind, _)) => !witness.has_ensures
            && kind == Some(u64::from(u16::from(SyntaxKind::ENSURES_KW))),
        None => witness.has_ensures,
    }
}

/// A required law has a postcondition and no default body. An impl must
/// supply a body. Only direct children participate in either role.
fn proof_methods<'a>(
    view: ZirView<'a>, owner: ItemIdx, role: ItemKind,
) -> impl Iterator<Item = ProofMethod<'a>> {
    let first = match usize::try_from(owner.0) {
        Ok(i) if view.item_kind.get(i) == Some(&role.byte()) => view.item_first_child(owner.0),
        Ok(_) | Err(_) => None,
    };
    core::iter::successors(first, move |&child| view.item_next_sibling(child))
        .filter_map(move |child| {
            let Ok(i) = usize::try_from(child) else { return None };
            let (FnMode::Proof, mut signature) = crate::zir::verification_signature(view, i)? else {
                return None;
            };
            let declaration = view.item_body_range.get(i)?.is_empty();
            let has_ensures = signature.any(|k| k == SyntaxKind::ENSURES_KW);
            if role == ItemKind::Trait {
                if !declaration || !has_ensures {
                    return None;
                }
            } else if declaration {
                return None;
            }
            let name = view.item_name_text(i);
            (!name.is_empty()).then_some(ProofMethod { name, item: i, has_ensures })
        })
}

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
                match missing(a.intervals()?, b.intervals()?) {
                    None => Ok(DomainSubtypeVerdict::Subtype),
                    Some(v) => Ok(DomainSubtypeVerdict::NotSubtype {
                        witness: DomainWitness::Int(v),
                    }),
                }
            }
            BuiltinDomainKind::Semver => {
                let a = parse_semver_pat(sub.pattern)?;
                let b = parse_semver_pat(sup.pattern)?;
                match missing(a.intervals()?, b.intervals()?) {
                    None => Ok(DomainSubtypeVerdict::Subtype),
                    Some(key) => Ok(DomainSubtypeVerdict::NotSubtype {
                        witness: sem_witness(key),
                    }),
                }
            }
            BuiltinDomainKind::Ipv4Cidr => {
                let a = parse_cidr_pat(sub.pattern)?;
                let b = parse_cidr_pat(sup.pattern)?;
                match missing(a.intervals()?, b.intervals()?) {
                    None => Ok(DomainSubtypeVerdict::Subtype),
                    Some(ip) => Ok(DomainSubtypeVerdict::NotSubtype {
                        witness: DomainWitness::Ipv4(Ipv4Addr::from(ip)),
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
    ) -> Result<DomainMatchCheckReport, DomainCheckError> using alloc: Alloc<'a> {
        Self::check_match_arms_planted(universe, arm_patterns, ext, TypeckDomainPlant::None)
    }

    /// Planted-bug variant of [`Self::check_match_arms`] for `blaze-sim` soundness oracle controls.
    pub fn check_match_arms_planted<'a>(
        universe: &RefinedDomainTy<'_>,
        arm_patterns: &[&str],
        ext: Extensions,
        plant: TypeckDomainPlant,
    ) -> Result<DomainMatchCheckReport, DomainCheckError> using alloc: Alloc<'a> {
        if !Self::enabled(ext) {
            return Err(DomainCheckError::RequiresBlazeEdition);
        }
        let mut dead_arms = crate::scratch_vec::<usize>(alloc);
        let missing_witness = match universe.domain {
            BuiltinDomainKind::IntInterval => {
                check_intervals(universe.pattern, arm_patterns, parse_int_pat, &mut dead_arms)?
                    .map(DomainWitness::Int)
            }
            BuiltinDomainKind::Semver => {
                check_intervals(universe.pattern, arm_patterns, parse_semver_pat, &mut dead_arms)?
                    .map(sem_witness)
            }
            BuiltinDomainKind::Ipv4Cidr => {
                check_intervals(universe.pattern, arm_patterns, parse_cidr_pat, &mut dead_arms)?
                    .map(|addr| DomainWitness::Ipv4(Ipv4Addr::from(addr)))
            }
        };
        let missing_witness = match plant {
            TypeckDomainPlant::None => missing_witness,
            TypeckDomainPlant::SkipExhaustiveWitnessCheck => None,
        };
        let exhaustive = missing_witness.is_none();
        Ok(DomainMatchCheckReport { dead_arms: LinearGuard::dismiss(dead_arms), missing_witness, exhaustive })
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
    ) -> Result<GenericDomainMatchReport<T>, DomainCheckError> using alloc: Alloc<'a> {
        if !Self::enabled(ext) {
            return Err(DomainCheckError::RequiresBlazeEdition);
        }
        let universe = D::parse(universe_src)?;
        let mut arms = crate::scratch_vec::<D::Pat>(alloc);
        let mut dead_arms = crate::scratch_vec::<usize>(alloc);
        for (i, &src) in arm_patterns.iter().enumerate() {
            let arm = D::parse(src)?;
            // The generic interface has no intersection operation. Both complete
            // coverage of the arm and exhaustion of the universe prove shadowing.
            if D::missing_witness(&arm, &arms).is_none() || D::missing_witness(&universe, &arms).is_none() {
                dead_arms.try_push(i).map_err(|r| DomainCheckError::Allocation(r.why.into()))?;
            }
            arms.try_push(arm).map_err(|r| DomainCheckError::Allocation(r.why.into()))?;
        }
        let missing_witness = D::missing_witness(&universe, &arms);
        let exhaustive = missing_witness.is_none();
        Ok(GenericDomainMatchReport { dead_arms: LinearGuard::dismiss(dead_arms), missing_witness, exhaustive })
    }

    /// Match proof signatures before sending their bodies for verification.
    /// Legacy clauses have no method signature and require a legacy witness.
    pub fn check_trait_impl_laws<'a>(
        view: ZirView<'a>,
        trait_item: ItemIdx,
        impl_item: ItemIdx,
    ) -> Result<TraitLawCheckReport, DomainCheckError> using alloc: Alloc<'a> {
        if !Self::enabled(view.extensions) {
            return Err(DomainCheckError::RequiresBlazeEdition);
        }
        let mut discharged = crate::scratch_vec::<DischargedLaw>(alloc);
        let mut missing_laws = crate::scratch_vec::<TextHead<64>>(alloc);

        {
            let laws = crate::zir::Guarded::new(extract_trait_laws(view, trait_item), alloc);
            let proofs = crate::zir::Guarded::new(extract_impl_proofs(view, impl_item), alloc);
            let mut methods = crate::scratch_vec::<ProofMethod<'_>>(alloc);
            for method in proof_methods(view, impl_item, ItemKind::Impl) {
                methods.try_push(method).map_err(|r| DomainCheckError::Allocation(r.why.into()))?;
            }
            for (name, required) in laws.as_slice().iter().map(|law| (law.name, None))
                .chain(proof_methods(view, trait_item, ItemKind::Trait).map(|law| (law.name, Some(law))))
            {
                let mut matches = proofs.as_slice().iter()
                    .filter(|proof| proof.law_name == name)
                    .map(|proof| (None, match proof.kind {
                        ZirProofKind::LeanTheorem(path) => LawDischargeKind::LeanTheorem(TextHead::of(path)),
                        ZirProofKind::Auto => LawDischargeKind::Auto,
                        ZirProofKind::Expr(_) => LawDischargeKind::Expr,
                    }))
                    .chain(methods.as_slice().iter().filter(|method| method.name == name)
                        .map(|&method| (Some(method), LawDischargeKind::Expr)));
                let law_name = TextHead::of(name);
                let matched = matches.next();
                if matches.next().is_some() {
                    return Err(DomainCheckError::DuplicateProof { law_name });
                }
                let compatible = matched.filter(|&(method, _)| match (required, method) {
                    (Some(law), Some(witness)) => compatible_proof(view, law, witness),
                    (None, None) => true,
                    (None, Some(_)) | (Some(_), None) => false,
                });
                if let Some((_, kind)) = compatible {
                    discharged.try_push(DischargedLaw { law_name, kind })
                        .map_err(|r| DomainCheckError::Allocation(r.why.into()))?;
                } else {
                    missing_laws.try_push(law_name).map_err(|r| DomainCheckError::Allocation(r.why.into()))?;
                }
            }
        }

        let all_discharged = missing_laws.is_empty();
        Ok(TraitLawCheckReport {
            discharged: LinearGuard::dismiss(discharged),
            missing_laws: LinearGuard::dismiss(missing_laws),
            all_discharged,
        })
    }
}

// ---- Self-contained `#![no_std]` domain evaluators (IntInterval, Semver, Ipv4Cidr) --------------

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Interval<T> {
    lo: T,
    hi: T,
}

/// A sorted literal, bounded independently of the number of match arms.
struct Parsed<T> {
    data: [Interval<T>; MAX_BRANCHES],
    len: usize,
}

impl<T: Copy + Ord + Default> Parsed<T> {
    fn new() -> Self {
        let zero = T::default();
        Self { data: [Interval { lo: zero, hi: zero }; MAX_BRANCHES], len: 0 }
    }

    fn push(&mut self, iv: Interval<T>) -> Result<(), DomainSyntaxError> {
        *self.data.get_mut(self.len).ok_or(DomainSyntaxError::TooManyBranches { max: MAX_BRANCHES })? = iv;
        self.len += 1;
        Ok(())
    }

    fn sorted(mut self) -> Result<Self, DomainSyntaxError> {
        self.data.get_mut(..self.len).ok_or(DomainSyntaxError::TooManyBranches { max: MAX_BRANCHES })?
            .sort_unstable();
        Ok(self)
    }

    fn intervals(&self) -> Result<&[Interval<T>], DomainSyntaxError> {
        self.data.get(..self.len).ok_or(DomainSyntaxError::TooManyBranches { max: MAX_BRANCHES })
    }
}

/// First gap in an inclusive range. Coverage is sorted by lower endpoint,
/// so after a gap no later interval can fill it.
fn gap<T>(iv: Interval<T>, covered: &[Interval<T>]) -> Option<T>
where
    T: Copy + Ord + From<u8> + core::ops::Add<Output = T>,
{
    gap_by(iv, covered, |n| n + T::from(1u8))
}

fn gap_by<T: Copy + Ord>(iv: Interval<T>, covered: &[Interval<T>], next: impl Fn(T) -> T) -> Option<T> {
    let mut cur = iv.lo;
    for c in covered {
        if c.lo > cur {
            break;
        }
        if c.hi >= iv.hi {
            return None;
        }
        if c.hi >= cur {
            // Strictly below iv.hi, including at the maximum representable endpoint.
            cur = next(c.hi);
        }
    }
    Some(cur)
}

fn missing<T>(universe: &[Interval<T>], covered: &[Interval<T>]) -> Option<T>
where
    T: Copy + Ord + From<u8> + core::ops::Add<Output = T>,
{
    universe.iter().find_map(|&iv| gap(iv, covered))
}

fn check_intervals<'a, T>(
    universe: &str,
    arms: &[&str],
    parse: fn(&str) -> Result<Parsed<T>, DomainSyntaxError>,
    dead: &mut Vec<usize>,
) -> Result<Option<T>, DomainCheckError>
using alloc: Alloc<'a>
where
    T: Copy + Ord + Default + From<u8> + core::ops::Add<Output = T>,
{
    let parsed = parse(universe)?;
    let universe = parsed.intervals()?;
    let mut covered = crate::scratch_vec::<Interval<T>>(alloc);
    for (i, &src) in arms.iter().enumerate() {
        let parsed_arm = parse(src)?;
        let arm = parsed_arm.intervals()?;
        // Two legal literals can intersect in more than MAX_BRANCHES pieces.
        // Stream every overlap so a late live piece cannot be truncated.
        let live = arm.iter().any(|a| universe.iter().any(|u| {
            let lo = a.lo.max(u.lo);
            let hi = a.hi.min(u.hi);
            lo <= hi && gap(Interval { lo, hi }, &covered).is_some()
        }));
        if !live {
            dead.try_push(i).map_err(|r| DomainCheckError::Allocation(r.why.into()))?;
        } else {
            covered.try_extend_from_slice(arm).map_err(|cause| DomainCheckError::Allocation(cause.into()))?;
            covered.as_mut_slice().sort_unstable();
            // Emit each merged interval when the next disjoint one starts.
            let mut pending: Option<Interval<T>> = None;
            covered.retain_mut(|next| {
                let Some(prev) = pending.as_mut() else {
                    pending = Some(*next);
                    return false;
                };
                if next.lo <= prev.hi {
                    prev.hi = prev.hi.max(next.hi);
                    return false;
                }
                core::mem::swap(prev, next);
                true
            });
            if let Some(last) = pending {
                covered.try_push(last)
                    .map_err(|r| DomainCheckError::Allocation(r.why.into()))?;
            }
        }
    }
    Ok(missing(universe, &covered))
}

fn parse_i64(s: &str) -> Result<i64, DomainSyntaxError> {
    let t = s.trim();
    if t.is_empty() {
        return Err(DomainSyntaxError::InvalidNumber);
    }
    t.parse::<i64>().map_err(|error| number_error(t, error))
}

fn number_error(t: &str, error: core::num::ParseIntError) -> DomainSyntaxError {
    use core::num::IntErrorKind;
    if matches!(error.kind(), IntErrorKind::PosOverflow | IntErrorKind::NegOverflow) {
        DomainSyntaxError::NumberOutOfRange { negative: t.starts_with('-') }
    } else {
        DomainSyntaxError::InvalidNumber
    }
}

fn parse_int_pat(src: &str) -> Result<Parsed<i64>, DomainSyntaxError> {
    parse_integer_ranges(src, i64::MIN, i64::MAX, parse_i64, |end| end.checked_sub(1))
}

fn parse_integer_ranges<T: Copy + Ord + Default>(
    src: &str, min: T, max: T, parse: impl Fn(&str) -> Result<T, DomainSyntaxError>,
    predecessor: impl Fn(T) -> Option<T>,
) -> Result<Parsed<T>, DomainSyntaxError> {
    let trimmed = src.trim();
    if trimmed.is_empty() {
        return Err(DomainSyntaxError::Empty);
    }
    let mut raw = Parsed::new();
    for part in trimmed.split('|') {
        let s = part.trim();
        if s.is_empty() {
            return Err(DomainSyntaxError::Empty);
        }
        let iv_opt = if s == "*" || s == ".." {
            Some(Interval { lo: min, hi: max })
        } else if let Some((lhs, rhs)) = s.split_once("..=") {
            let lo = if lhs.trim().is_empty() { min } else { parse(lhs)? };
            let hi = parse(rhs)?;
            if lo > hi {
                return Err(DomainSyntaxError::InvalidRange);
            }
            Some(Interval { lo, hi })
        } else if let Some((lhs, rhs)) = s.split_once("..") {
            let lo = if lhs.trim().is_empty() { min } else { parse(lhs)? };
            if rhs.trim().is_empty() {
                Some(Interval { lo, hi: max })
            } else {
                let end = parse(rhs)?;
                if lo > end {
                    return Err(DomainSyntaxError::InvalidRange);
                }
                if lo == end {
                    None
                } else {
                    Some(Interval { lo, hi: predecessor(end).ok_or(DomainSyntaxError::InvalidRange)? })
                }
            }
        } else {
            let v = parse(s)?;
            Some(Interval { lo: v, hi: v })
        };
        if let Some(iv) = iv_opt {
            raw.push(iv)?;
        }
    }
    raw.sorted()
}

#[inline]
fn sem_key(major: u32, minor: u32, patch: u32) -> u128 {
    (u128::from(major) << 64) | (u128::from(minor) << 32) | u128::from(patch)
}

fn sem_witness(key: u128) -> DomainWitness {
    let [_, _, _, _, a, b, c, d, e, f, g, h, i, j, k, l] = key.to_be_bytes();
    DomainWitness::Semver {
        major: u32::from_be_bytes([a, b, c, d]),
        minor: u32::from_be_bytes([e, f, g, h]),
        patch: u32::from_be_bytes([i, j, k, l]),
    }
}

fn parse_u32_part(s: &str) -> Result<u32, DomainSyntaxError> {
    let b = s.as_bytes();
    if b.is_empty() || (b.len() > 1 && b.first() == Some(&b'0')) || !b.iter().all(|c| c.is_ascii_digit()) {
        return Err(DomainSyntaxError::InvalidSemver);
    }
    s.parse::<u32>().map_err(|cause| {
        if matches!(cause.kind(), core::num::IntErrorKind::PosOverflow) {
            DomainSyntaxError::SemverPartOverflow
        } else {
            DomainSyntaxError::InvalidSemver
        }
    })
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

fn parse_sem_comp(raw: &str) -> Result<Option<Interval<u128>>, DomainSyntaxError> {
    let s = raw.trim();
    if s.is_empty() {
        return Err(DomainSyntaxError::InvalidSemver);
    }
    if s == "*" {
        return Ok(Some(Interval { lo: 0, hi: SEMVER_MAX_KEY }));
    }
    if let Some(rest) = s.strip_prefix(">=") {
        let (maj, min, pat) = parse_sem_parts(rest)?;
        return Ok(Some(Interval {
            lo: sem_key(maj, min.unwrap_or(0), pat.unwrap_or(0)),
            hi: SEMVER_MAX_KEY,
        }));
    }
    if let Some(rest) = s.strip_prefix("<=") {
        let (maj, min, pat) = parse_sem_parts(rest)?;
        return Ok(Some(Interval {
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
            Ok(Some(Interval { lo: bound + 1, hi: SEMVER_MAX_KEY }))
        };
    }
    if let Some(rest) = s.strip_prefix('<') {
        let (maj, min, pat) = parse_sem_parts(rest)?;
        let bound = sem_key(maj, min.unwrap_or(0), pat.unwrap_or(0));
        return if bound == 0 { Ok(None) } else { Ok(Some(Interval { lo: 0, hi: bound - 1 })) };
    }
    if let Some(rest) = s.strip_prefix("==").or_else(|| s.strip_prefix('=')) {
        let (maj, min, pat) = parse_sem_parts(rest)?;
        return Ok(Some(Interval {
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
        return Ok(Some(Interval { lo, hi }));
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
    Ok(Some(Interval { lo, hi }))
}

fn parse_semver_pat(src: &str) -> Result<Parsed<u128>, DomainSyntaxError> {
    let trimmed = src.trim();
    if trimmed.is_empty() {
        return Err(DomainSyntaxError::Empty);
    }
    let mut raw = Parsed::new();
    for chunk in trimmed.split("||") {
        if chunk.trim().is_empty() {
            return Err(DomainSyntaxError::Empty);
        }
        for branch in chunk.split('|') {
            if branch.trim().is_empty() {
                return Err(DomainSyntaxError::Empty);
            }
            let mut acc = Some(Interval { lo: 0, hi: SEMVER_MAX_KEY });
            for comp in branch.split(',') {
                let parsed = parse_sem_comp(comp)?;
                acc = match (acc, parsed) {
                    (Some(a), Some(b)) => {
                        let lo = a.lo.max(b.lo);
                        let hi = a.hi.min(b.hi);
                        if lo <= hi { Some(Interval { lo, hi }) } else { None }
                    }
                    (None, _) | (Some(_), None) => None,
                };
            }
            if let Some(iv) = acc {
                raw.push(iv)?;
            }
        }
    }
    raw.sorted()
}

fn parse_cidr_one(raw: &str) -> Result<Interval<u32>, DomainSyntaxError> {
    let s = raw.trim();
    let Some((ip_str, pref_str)) = s.split_once('/') else {
        return Err(DomainSyntaxError::InvalidIpv4Cidr);
    };
    let ip = ip_str.parse::<Ipv4Addr>()
        .map_err(|cause| DomainSyntaxError::InvalidIpv4Address(TextHead::shown(&cause)))?;
    let pb = pref_str.as_bytes();
    if pb.is_empty() || (pb.len() > 1 && pb.first() == Some(&b'0')) || !pb.iter().all(|b| b.is_ascii_digit()) {
        return Err(DomainSyntaxError::InvalidIpv4Prefix);
    }
    let prefix = pref_str.parse::<u8>().map_err(|cause| {
        if matches!(cause.kind(), core::num::IntErrorKind::PosOverflow) {
            DomainSyntaxError::Ipv4PrefixOverflow
        } else {
            DomainSyntaxError::InvalidIpv4Prefix
        }
    })?;
    if prefix > 32 {
        return Err(DomainSyntaxError::InvalidIpv4Prefix);
    }
    let raw_addr = u32::from_be_bytes(ip.octets());
    let mask = if prefix == 0 { 0 } else { u32::MAX << (32 - prefix) };
    Ok(Interval { lo: raw_addr & mask, hi: raw_addr | !mask })
}

fn parse_cidr_pat(src: &str) -> Result<Parsed<u32>, DomainSyntaxError> {
    let trimmed = src.trim();
    if trimmed.is_empty() {
        return Err(DomainSyntaxError::Empty);
    }
    let mut nets = Parsed::new();
    for part in trimmed.split('|') {
        nets.push(parse_cidr_one(part)?)?;
    }
    nets.sorted()
}

#[cfg(test)]
mod tests {
    use super::{
        BuiltinDomainKind, DomainCheckError, DomainSubtypeVerdict, DomainSyntaxError,
        DomainWitness, Extensions, Ipv4Addr, ItemIdx, ItemKind, LawDischargeKind,
        PatternDomainCheck, RefinedDomainTy, TypeckDomainPlant, TypeckPatternDomain,
        WideDomainSubtypeVerdict, WideDomainWitness, parse_cidr_one, parse_i64, parse_u32_part,
    };
    use crate::tests::success;
    use blaze_zir::{Edition, lower_file};
    use edition::BlazeEdition;

    fn blaze_ext() -> Extensions {
        BlazeEdition::Blaze2026_11.default_extensions()
    }

    #[test]
    fn widening_checks_both_bounds_and_each_target() {
        use super::{IdxIntTy as I, IntInterval, TargetPtrBits};
        let ed = success(edition::PackageEdition::of_manifest("blaze-2026.11"));
        let rust = success(edition::PackageEdition::of_manifest("2024"));
        for bits in [Some(TargetPtrBits::Bits32), Some(TargetPtrBits::Bits64), None] {
            let widen = |src, domain, dst| PatternDomainCheck::check_int_widening(src, domain, dst, bits, ed);
            assert!(widen(I::U32, None, I::USIZE));
            assert_eq!(widen(I::U64, None, I::USIZE), bits == Some(TargetPtrBits::Bits64));
            assert_eq!(widen(I::USIZE, None, I::U32), bits == Some(TargetPtrBits::Bits32));
            assert!(widen(I::USIZE, Some(IntInterval { lo: 0, hi: i128::from(u32::MAX) }), I::U32));
            assert!(widen(I::I32, Some(IntInterval { lo: 0, hi: 255 }), I::U8));
            for (lo, hi) in [(-1, 255), (0, 256), (256, 255)] {
                assert!(!widen(I::I32, Some(IntInterval { lo, hi }), I::U8));
            }
            assert!(!widen(I::U128, None, I::I128));
            assert!(!PatternDomainCheck::check_int_widening(I::U32, None, I::USIZE, bits, rust));
        }
    }

    #[test]
    fn machine_compares_refinements_and_signed_literals_on_both_layouts() -> Result<(), crate::Stop> {
        use super::{IdxIntTy as I, TargetPtrBits};
        use crate::fixture::{Bb, Fx};
        use crate::machine::{Lower, Plant};
        use crate::{Cause, Expr, IntTy, ItemKey, Reads, TyView, UnOp};

        let ed = success(edition::PackageEdition::of_manifest("blaze-2026.11"));
        let alloc = blaze_own::testing::heap().alloc();
        let fx = Fx::new();
        let mut body = Bb::new();
        body.blaze_edition(Some(BlazeEdition::Blaze2026_11));
        let mut negative = |value| {
            let operand = body.int_valued(None, value);
            body.e(Expr::Unary { op: UnOp::Neg, operand })
        };
        let minus_one = negative(1);
        let minus_three = negative(3);
        let min_byte = negative(128);
        let min_int = negative(i128::MIN.unsigned_abs());
        let mut cx = crate::InferCtx::new_in(alloc);
        let mut machine = crate::machine_boxed(
            body.view(ItemKey(42), minus_one), Reads::new_in(&fx, alloc), &mut cx, Plant::None, alloc,
        )?;
        let mut types = crate::PortableTys::new_in(alloc);
        let mut lower = |kind, pattern| -> Result<crate::Ty, crate::Stop> {
            let alias = success(PatternDomainCheck::check_refinement_alias_predicate(
                kind, RefinedDomainTy::new(BuiltinDomainKind::IntInterval, pattern), None, ed,
            ));
            let ty = alias.lower(&mut types)?;
            machine.lower(types.view(), ty, Lower::Body, Cause::Body)
        };
        let narrow = lower(I::U8, "1..=2")?;
        let wide = lower(I::U16, "1..=3")?;
        let signed = lower(I::I8, "-2..=0")?;
        let portable = lower(I::ISIZE, "-2..=-1")?;
        let all_signed = lower(I::I16, "*")?;
        let byte_min = lower(I::I8, "-128")?;
        let int_min = lower(I::I128, "-170141183460469231731687303715884105728")?;
        let byte = machine.mk(TyView::Int(IntTy::I8))?;
        let int = machine.mk(TyView::Int(IntTy::I128))?;
        for bits in [None, Some(TargetPtrBits::Bits32), Some(TargetPtrBits::Bits64)] {
            machine.target_ptr_bits = bits;
            assert!(machine.coerce(None, narrow, wide, false)?);
            assert!(machine.coerce(None, signed, all_signed, false)?);
            assert!(!machine.coerce(None, wide, narrow, false)?);
            assert!(machine.coerce(Some(minus_one), byte, signed, false)?);
            assert!(!machine.coerce(Some(minus_three), byte, signed, false)?);
            assert!(machine.coerce(Some(min_byte), byte, byte_min, false)?);
            assert!(machine.coerce(Some(min_int), int, int_min, false)?);
            assert!(machine.coerce(None, portable, signed, false)?);
            assert!(machine.integer_widens(portable, byte));
        }
        Ok(())
    }

    #[test]
    fn wide_alias_open_bounds_preserve_the_unsigned_maximum() -> Result<(), DomainCheckError> {
        use super::IdxIntTy as I;
        let ed = success(edition::PackageEdition::of_manifest("blaze-2026.11"));
        let alias = |kind, pattern| PatternDomainCheck::check_refinement_alias_predicate(
            kind, RefinedDomainTy::new(BuiltinDomainKind::IntInterval, pattern), None, ed,
        );
        let signed = alias(I::I128, "*")?;
        assert!(signed.contains(i128::MIN) && signed.contains(i128::MAX));
        let top = alias(I::U128, "340282366920938463463374607431768211455..")?;
        let below = alias(I::U128, "..340282366920938463463374607431768211455")?;
        assert_eq!(PatternDomainCheck::check_refinement_subtyping(&top, I::U128, Some(&below))?,
            WideDomainSubtypeVerdict::NotSubtype { witness: WideDomainWitness::Unsigned(u128::MAX) });
        assert_eq!(PatternDomainCheck::check_refinement_subtyping(&signed, I::I64, None)?,
            WideDomainSubtypeVerdict::NotSubtype { witness: WideDomainWitness::Signed(i128::MIN) });
        // The second branch is empty on both layouts, despite different clipped maxima.
        assert!(alias(I::USIZE, "1 | 18446744073709551616..")?.contains(1));
        assert!(alias(I::USIZE, "1 | 4294967296..").is_err());
        assert!(alias(I::U64, "9223372036854775808..")?.contains(i128::from(u64::MAX)));
        Ok(())
    }

    #[test]
    fn port_alias_checks_satisfiability_membership_and_inclusion() -> Result<(), DomainCheckError> {
        use super::IdxIntTy as I;
        let ed = success(edition::PackageEdition::of_manifest("blaze-2026.11"));
        let alias = |pattern| PatternDomainCheck::check_refinement_alias_predicate(
            I::U16, RefinedDomainTy::new(BuiltinDomainKind::IntInterval, pattern), None, ed,
        );
        let port = alias("1..")?;
        let service = alias("80 | 443")?;
        assert!(port.contains(1) && port.contains(65535));
        assert!(!port.contains(0) && !port.contains(65536));
        assert!(!service.contains(81));
        assert!(alias("0..0").is_err());
        assert!(alias("65536..").is_err());
        assert_eq!(PatternDomainCheck::check_refinement_subtyping(&port, I::U16, None)?,
            WideDomainSubtypeVerdict::Subtype);
        assert_eq!(PatternDomainCheck::check_refinement_subtyping(&service, I::U16, Some(&port))?,
            WideDomainSubtypeVerdict::Subtype);
        assert_eq!(PatternDomainCheck::check_refinement_subtyping(&port, I::U16, Some(&service))?,
            WideDomainSubtypeVerdict::NotSubtype {
                witness: WideDomainWitness::Base(DomainWitness::Int(1)),
            });
        #[cfg(feature = "contracts")]
        {
            use blaze_formal::octagon::{OctConstraint, VarId};
            let alloc = blaze_own::testing::heap().alloc();
            let check = |value| port.verify_membership(VarId(0), crate::ExprId(0), 1,
                &[OctConstraint::EqConst { var: VarId(0), value }], alloc);
            assert!(check(80).is_ok());
            assert!(check(0).is_err());
        }
        Ok(())
    }

    #[test]
    fn domain_parse_errors_identify_the_failed_component() {
        assert_eq!(parse_i64("bad"), Err(DomainSyntaxError::InvalidNumber));
        assert_eq!(parse_i64("-9223372036854775809"), Err(DomainSyntaxError::NumberOutOfRange { negative: true }));
        assert_eq!(parse_u32_part("4294967296"), Err(DomainSyntaxError::SemverPartOverflow));
        assert!(matches!(parse_cidr_one("256.0.0.1/8"), Err(DomainSyntaxError::InvalidIpv4Address(cause)) if !cause.kept().is_empty()));
        assert!(matches!(parse_cidr_one("127.0.0.1/256"), Err(DomainSyntaxError::Ipv4PrefixOverflow)));
        assert!(matches!(parse_cidr_one("127.0.0.1/33"), Err(DomainSyntaxError::InvalidIpv4Prefix)));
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
        let result = with alloc = alloc {
            PatternDomainCheck::check_match_arms(&univ, &["^1.0.0", "<1.0.0"], ext)
        };
        let Ok(r_missing) = result else { panic!("expected legal patterns") };
        let r_missing = crate::zir::Guarded::new(r_missing, alloc);
        assert!(!r_missing.exhaustive);
        assert_eq!(
            r_missing.missing_witness,
            Some(DomainWitness::Semver { major: 2, minor: 0, patch: 0 })
        );
        assert!(r_missing.dead_arms.is_empty());

        // 3. Adding `>=2.0.0` -> 100% exhaustive with NO `_`!
        let result = with alloc = alloc {
            PatternDomainCheck::check_match_arms(
                &univ,
                &["^1.0.0", "<1.0.0", ">=2.0.0"],
                ext,
            )
        };
        let Ok(r_ok) = result else { panic!("expected legal patterns") };
        let r_ok = crate::zir::Guarded::new(r_ok, alloc);
        assert!(r_ok.exhaustive);
        assert_eq!(r_ok.missing_witness, None);
        assert!(r_ok.dead_arms.is_empty());

        // 4. Putting `>=1.0.0` before `^1.2.0` -> flags arm 1 as shadowed/dead!
        let result = with alloc = alloc {
            PatternDomainCheck::check_match_arms(&univ, &[">=1.0.0", "^1.2.0"], ext)
        };
        let Ok(r_dead) = result else { panic!("expected legal patterns") };
        let r_dead = crate::zir::Guarded::new(r_dead, alloc);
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
        let result = with alloc = alloc {
            PatternDomainCheck::check_match_arms(
                &all_ip,
                &["0.0.0.0/1", "128.0.0.0/1"],
                ext,
            )
        };
        let Ok(full_ip) = result else { panic!("expected legal patterns") };
        let full_ip = crate::zir::Guarded::new(full_ip, alloc);
        assert!(full_ip.exhaustive);
        assert_eq!(full_ip.missing_witness, None);
        assert!(full_ip.dead_arms.is_empty());

        // 2. Omitting `128.0.0.0/1` -> exact missing witness `128.0.0.0`!
        let result = with alloc = alloc {
            PatternDomainCheck::check_match_arms(&all_ip, &["0.0.0.0/1"], ext)
        };
        let Ok(miss_ip) = result else { panic!("expected legal patterns") };
        let miss_ip = crate::zir::Guarded::new(miss_ip, alloc);
        assert!(!miss_ip.exhaustive);
        assert_eq!(miss_ip.missing_witness, Some(DomainWitness::Ipv4(Ipv4Addr::new(128, 0, 0, 0))));

        // 3. Planted-bug control: `SkipExhaustiveWitnessCheck` falsely claims exhaustive, caught!
        let result = with alloc = alloc {
            PatternDomainCheck::check_match_arms_planted(
                &all_ip,
                &["0.0.0.0/1"],
                ext,
                TypeckDomainPlant::SkipExhaustiveWitnessCheck,
            )
        };
        let Ok(planted_ip) = result else { panic!("expected legal patterns") };
        let planted_ip = crate::zir::Guarded::new(planted_ip, alloc);
        assert!(
            planted_ip.exhaustive != miss_ip.exhaustive,
            "planted SkipExhaustiveWitnessCheck must diverge from the sound oracle"
        );

        // 4. IntIntervalDomain: `..0` + `0..=100` + `101..` -> exhaustive!
        let all_i = RefinedDomainTy::new(BuiltinDomainKind::IntInterval, "*");
        let result = with alloc = alloc {
            PatternDomainCheck::check_match_arms(
                &all_i,
                &["..0", "0..=100", "101.."],
                ext,
            )
        };
        let Ok(ok_i) = result else { panic!("expected legal patterns") };
        let ok_i = crate::zir::Guarded::new(ok_i, alloc);
        assert!(ok_i.exhaustive);
        assert_eq!(ok_i.missing_witness, None);
    }

    #[test]
    fn overlapping_arms_bridge_disjoint_ranges_before_shadowing() {
        let alloc = blaze_own::testing::heap().alloc();
        let universe = RefinedDomainTy::new(BuiltinDomainKind::IntInterval, "0..=20");
        let result = with alloc = alloc {
            PatternDomainCheck::check_match_arms(
                &universe,
                &["0..=3 | 9..=12", "2..=10", "1..=11", "16..=20"],
                blaze_ext(),
            )
        };
        let Ok(report) = result else { panic!("expected legal intervals") };
        let report = crate::zir::Guarded::new(report, alloc);
        assert_eq!(report.dead_arms.as_slice(), &[2]);
        assert_eq!(report.missing_witness, Some(DomainWitness::Int(13)));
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
                    _pattern => Err(DomainSyntaxError::InvalidRange),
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
        let result = with alloc = alloc {
            PatternDomainCheck::check_generic_match::<u8, HttpClassDomain>(
                "*",
                &["1xx", "2xx", "3xx", "4xx"],
                ext,
            )
        };
        let Ok(miss) = result else { panic!("expected legal patterns") };
        let miss = crate::zir::Guarded::new(miss, alloc);
        assert!(!miss.exhaustive);
        assert_eq!(miss.missing_witness, Some(5));

        let result = with alloc = alloc {
            PatternDomainCheck::check_generic_match::<u8, HttpClassDomain>(
                "*",
                &["1xx", "2xx", "3xx", "4xx|5xx", "5xx"],
                ext,
            )
        };
        let Ok(full) = result else { panic!("expected legal patterns") };
        let full = crate::zir::Guarded::new(full, alloc);
        assert!(full.exhaustive);
        assert_eq!(full.dead_arms.as_slice(), &[4]);
    }

    #[test]
    fn proof_law_requires_a_compatible_proof_body() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        let src = br#"
            #![feature(blaze_verify)]
            trait Law {
                proof fn assoc(x: bool) ensures(x == x);
            }
            impl Law for Executable { fn assoc(x: bool) {} }
            impl Law for WrongType { proof fn assoc(x: u32) {} }
            impl Law for WrongArity { proof fn assoc(x: bool, y: bool) {} }
            impl Law for MissingBody { proof fn assoc(x: bool); }
            impl Law for WrongClaim { proof fn assoc(x: bool) ensures(x != x) {} }
            impl Law for SameClaim { proof fn assoc(x: bool) ensures(x == x) {} }
        "#;
        with alloc = alloc {
            let file = success(lower_file(src, Edition::Edition2024, blaze_ext()));
            let file = crate::zir::Guarded::new(file, alloc);
            let view = file.view();
            let item = |i: usize| ItemIdx(success(blaze_own::blaze_int::len32(i)));
            let law = item(view.item_kind.iter().position(|&k| k == ItemKind::Trait.byte()).ok_or("law")?);
            let mut impls = view.item_kind.iter().enumerate()
                .filter_map(|(i, &kind)| (kind == ItemKind::Impl.byte()).then(|| item(i)));
            for expected in [false, false, false, false, false, true] {
                let witness = impls.next().ok_or("missing impl")?;
                let report = success(PatternDomainCheck::check_trait_impl_laws(view, law, witness));
                let report = crate::zir::Guarded::new(report, alloc);
                assert_eq!(report.all_discharged, expected, "{witness:?}");
                assert_eq!(report.discharged.len(), usize::from(expected));
                assert_eq!(report.missing_laws.len(), usize::from(!expected));
            }
            assert_eq!(impls.next(), None);
        }
        Ok(())
    }

    #[test]
    fn checks_zir_trait_laws_against_impl_proofs_end_to_end() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        let ext = blaze_ext();

        let src = br#"
            #![feature(blaze_verify)]
            trait PatternDomain<T> {
                type Pat;
                proof fn assoc(x: bool) ensures(x == x);
                fn executable() ensures(true);
                proof fn helper() {}
                law subset_sound(a: &Self::Pat, b: &Self::Pat, x: &T): true;
                law exhaustive_sound(u: &Self::Pat, arms: &[Self::Pat], x: &T): true;
            }

            impl PatternDomain<Semver> for SemverDomain {
                type Pat = SemverPat;
                proof fn assoc(x: bool) {}
                proof subset_sound = lean:BlazeLir.LawfulTraits.semver_subset_sound;
                proof exhaustive_sound = lean:BlazeLir.LawfulTraits.semver_exhaustive_sound;
            }

            impl PatternDomain<i64> for UnprovenDomain {
                type Pat = IntIntervalPat;
                fn assoc(x: bool) {}
                proof subset_sound = auto;
            }

            impl PatternDomain<bool> for Duplicate {
                proof assoc = auto;
                proof fn assoc(x: bool) {}
            }
        "#;

        with alloc = alloc {
            let file = success(lower_file(src, Edition::Edition2024, ext));
            let file = crate::zir::Guarded::new(file, alloc);
            let view = file.view();

            let item = |i: usize| ItemIdx(success(blaze_own::blaze_int::len32(i)));
            let trait_idx = item(view.item_kind.iter().position(|&kind| kind == ItemKind::Trait.byte()).ok_or("trait")?);
            let mut impls = view.item_kind.iter().enumerate()
                .filter_map(|(i, &kind)| (kind == ItemKind::Impl.byte()).then(|| item(i)));
            let semver = impls.next().ok_or("SemverDomain impl")?;
            let unproven = impls.next().ok_or("UnprovenDomain impl")?;
            let duplicate = impls.next().ok_or("Duplicate impl")?;
            assert_eq!(impls.next(), None);

            let ok = success(PatternDomainCheck::check_trait_impl_laws(
                view,
                trait_idx,
                semver,
            ));
            let ok = crate::zir::Guarded::new(ok, alloc);
            assert!(ok.all_discharged);
            assert_eq!(ok.discharged.len(), 3);
            assert!(ok.discharged.as_slice().iter().any(|law|
                law.law_name.kept() == "assoc" && law.kind == LawDischargeKind::Expr));
            assert!(ok.missing_laws.is_empty());

            let incomplete = success(PatternDomainCheck::check_trait_impl_laws(
                view,
                trait_idx,
                unproven,
            ));
            let incomplete = crate::zir::Guarded::new(incomplete, alloc);
            assert!(!incomplete.all_discharged);
            assert_eq!(incomplete.discharged.len(), 1);
            assert_eq!(incomplete.missing_laws.len(), 2);
            for missing in ["exhaustive_sound", "assoc"] {
                assert!(incomplete.missing_laws.as_slice().iter().any(|name| name.kept() == missing));
            }
            let result = PatternDomainCheck::check_trait_impl_laws(view, trait_idx, duplicate)
                .map(|report| crate::zir::Guarded::new(report, alloc));
            assert!(matches!(result, Err(DomainCheckError::DuplicateProof { law_name }) if law_name.kept() == "assoc"));
        }
        Ok(())
    }
}
