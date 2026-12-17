//! What an item's `blaze::` effect attributes declare (effect-check.md, "Rows and marks"), read
//! one attribute at a time while its head is lowered, and the five bytes the head record keeps.
//!
//! - `#[blaze::expect(w, ..)]` is exact: [`Declared::Exact`] of the listed words
//!   (`expect()` is the empty row).
//! - `#[blaze::pure]`, `#[blaze::noalloc]`, `#[blaze::nopanic]` and `#[blaze::nonblocking]` are
//!   bounds, intersected: [`Declared::Bound`] ([`Declared::from_marks`]).
//! - Anything else of that shape is a [`MarkError`], kept on the head and refused by the check
//!   with the item's name: never read as "unmarked" (rule 3).
//!
//! The same reader serves a type parameter's `#[blaze::pure] F` / `#[blaze::expect(..)] F`
//! once the lowered form keeps a parameter's attributes (effect-check.md, "Not built").
#![blaze::sans_io]

#[cfg(feature = "cap")]
use core::alloc::Allocator;
use core::fmt;

#[cfg(feature = "cap")]
use blaze_cap::{CapError, CapSet, CapabilityPolicy, ResourceLimits};
#[cfg(feature = "cap")]
use blaze_own::{BrandedAlloc, LinearGuard};
use blaze_ty::effect_ty::EffectSet;

use crate::check::Declared;

/// Interpretation of an item's marks at the declaration and checking boundaries.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum EffectEdition {
    LegacyRust,
    Blaze2026_11,
}

impl EffectEdition {
    pub const fn unmarked_default(self) -> EffectSet {
        match self {
            Self::LegacyRust => EffectSet::HOST_ALL,
            Self::Blaze2026_11 => EffectSet::EDITION_2026_11_DEFAULT,
        }
    }

    pub const fn is_pure_by_default(self) -> bool {
        self.unmarked_default().is_pure()
    }

    pub const fn forbids_capability_effects(self) -> bool {
        matches!(self, Self::Blaze2026_11)
    }

    pub const fn default_declared(self) -> Declared {
        Declared::Bound(self.unmarked_default())
    }
}

/// An effect attribute the reader could not take.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum MarkError {
    /// `#[blaze::expect]` or `#[blaze::expect = ..]`: the row is a parenthesized list.
    ExpectNeedsList,
    /// A word in `expect(..)` or `/ {..}` that is none of `panic`, `alloc`, `block`, `diverge`,
    /// `state`, `suspend`, `device`, `convergent`, `fs`, `net` (`pure` is a bound, not a word:
    /// write `pure fn` or `#[blaze::pure]`).
    UnknownWord,
    /// A word listed twice in one `expect(..)` or `/ {..}`.
    RepeatedWord,
    /// Two `expect(..)` on one item.
    ExpectTwice,
    /// `#[blaze::pure(..)]` (or `noalloc`, `nopanic`, `nonblocking` with arguments or a value):
    /// a bound mark is a bare path.
    MarkWithArgs,
    /// `expect(..)` and a bound on one item: the exact row already says everything the bound
    /// does, or contradicts it.
    ExactWithBound,
    /// A device declaration allows or trusts a host-only effect.
    DeviceHostEffect,
    /// `pure fn` combined with a non-empty effect row `/ {..}` or polymorphic row `/ e0`.
    PureWithEffects,
    /// A capability was written in an intrinsic effect row.
    CapabilityEffectInRow,
}

impl MarkError {
    const ALL: [MarkError; 9] = [
        MarkError::ExpectNeedsList,
        MarkError::UnknownWord,
        MarkError::RepeatedWord,
        MarkError::ExpectTwice,
        MarkError::MarkWithArgs,
        MarkError::ExactWithBound,
        MarkError::DeviceHostEffect,
        MarkError::PureWithEffects,
        MarkError::CapabilityEffectInRow,
    ];

    /// Its byte in the head record (`1..=9`).
    pub const fn code(self) -> u8 {
        match self {
            MarkError::ExpectNeedsList => 1,
            MarkError::UnknownWord => 2,
            MarkError::RepeatedWord => 3,
            MarkError::ExpectTwice => 4,
            MarkError::MarkWithArgs => 5,
            MarkError::ExactWithBound => 6,
            MarkError::DeviceHostEffect => 7,
            MarkError::PureWithEffects => 8,
            MarkError::CapabilityEffectInRow => 9,
        }
    }

    fn of_code(code: u8) -> Option<MarkError> {
        MarkError::ALL.iter().copied().find(|e| e.code() == code)
    }
}

impl fmt::Display for MarkError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            MarkError::ExpectNeedsList => "`#[blaze::expect]` requires a parenthesized list of effect words",
            MarkError::UnknownWord => "unknown effect in `/ {..}`. Intrinsic effects are `panic`, `block`, `diverge`, `state`, `suspend`, `device` and `convergent`",
            MarkError::RepeatedWord => "each word in `/ {..}` may appear only once",
            MarkError::ExpectTwice => "an item may have only one exact effect row",
            MarkError::MarkWithArgs => "`#[blaze::pure]`, `noalloc`, `nopanic` and `nonblocking` take no arguments other than `(trusted = \"<reason>\")`",
            MarkError::ExactWithBound => "keep either the exact effect row or the effect bound",
            MarkError::DeviceHostEffect => "`/ {device}` forbids host-only effects (`block`, `suspend` and legacy `alloc`, `fs`, `net`)",
            MarkError::PureWithEffects => "`pure fn` requires the empty effect row `/ {}`",
            MarkError::CapabilityEffectInRow => "`alloc`, `fs` and `net` are capabilities. Write `using alloc`, `using fs` or `using net` and keep only intrinsic effects in the row, e.g. `/ {diverge, suspend}`",
        })
    }
}

/// What an item declares of its effects, as its head keeps it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ItemRow {
    /// No effect attribute. The edition determines the default.
    Unmarked,
    Declared(Declared),
    /// Bound mark(s) where a non-empty subset `trusted` of the forbidden words (`!bound`) carries
    /// `trusted = "<reason>"`: the item promises `bound` to callers, while `trusted` words are
    /// exempted from body checking (and masked from its settled summary).
    Trusted { bound: EffectSet, trusted: EffectSet },
    /// An attribute written wrong: the check refuses the item by name.
    Malformed(MarkError),
}

impl ItemRow {
    /// Resolve persisted and freshly read rows identically. Legacy unmarked bodies are unchecked.
    pub fn effective_for_edition(self, edition: EffectEdition) -> Result<Option<Declared>, MarkError> {
        let (declared, trusted) = match self {
            Self::Malformed(error) => return Err(error),
            Self::Unmarked => return Ok(edition.is_pure_by_default().then_some(edition.default_declared())),
            Self::Declared(declared) => (declared, EffectSet::PURE),
            Self::Trusted { bound, trusted } => (Declared::Bound(bound), trusted),
        };
        let (Declared::Exact(row) | Declared::Bound(row)) = declared;
        if !row.union(trusted).device_violations().is_pure() {
            return Err(MarkError::DeviceHostEffect);
        }
        if edition.forbids_capability_effects() && row.has_legacy_capability_bits() {
            return Err(MarkError::CapabilityEffectInRow);
        }
        Ok(Some(declared))
    }

    /// The head record's five bytes `[tag, row_lo, row_hi, trusted_lo, trusted_hi]`:
    /// - `tag == 0`: unmarked (`[0, 0, 0, 0, 0]`)
    /// - `tag == 1`: exact row (`[1, row_lo, row_hi, 0, 0]`)
    /// - `tag == 2`: bound row (`[2, row_lo, row_hi, 0, 0]`)
    /// - `tag == 3`: malformed (`[3, err.code(), 0, 0, 0]`)
    /// - `tag == 4`: trusted bound (`[4, bound_lo, bound_hi, trusted_lo, trusted_hi]`)
    ///
    /// Five bytes hold every 10-bit [`EffectSet`] pattern cleanly without overflow.
    pub const fn to_bytes(self) -> [u8; 5] {
        match self {
            ItemRow::Unmarked => [0, 0, 0, 0, 0],
            ItemRow::Declared(Declared::Exact(row)) => {
                let [r0, r1] = row.bits().to_le_bytes();
                [1, r0, r1, 0, 0]
            }
            ItemRow::Declared(Declared::Bound(row)) => {
                let [r0, r1] = row.bits().to_le_bytes();
                [2, r0, r1, 0, 0]
            }
            ItemRow::Malformed(e) => [3, e.code(), 0, 0, 0],
            ItemRow::Trusted { bound, trusted } => {
                let [b0, b1] = bound.bits().to_le_bytes();
                let [t0, t1] = trusted.bits().to_le_bytes();
                [4, b0, b1, t0, t1]
            }
        }
    }

    /// The inverse of [`ItemRow::to_bytes`]; `None` for five bytes it never writes.
    pub fn from_bytes(bytes: [u8; 5]) -> Option<ItemRow> {
        let [tag, r0, r1, t0, t1] = bytes;
        let row_bits = u16::from_le_bytes([r0, r1]);
        let trusted_bits = u16::from_le_bytes([t0, t1]);
        let row = || {
            (EffectSet::from_bits(row_bits).bits() == row_bits)
                .then_some(EffectSet::from_bits(row_bits))
        };
        match tag {
            0 if row_bits == 0 && trusted_bits == 0 => Some(ItemRow::Unmarked),
            1 if trusted_bits == 0 => row().map(|r| ItemRow::Declared(Declared::Exact(r))),
            2 if trusted_bits == 0 => row().map(|r| ItemRow::Declared(Declared::Bound(r))),
            3 if r1 == 0 && trusted_bits == 0 => MarkError::of_code(r0).map(ItemRow::Malformed),
            4 => {
                let trusted = EffectSet::from_bits(trusted_bits);
                if trusted.bits() != trusted_bits || trusted.is_pure() {
                    return None;
                }
                let bound = row()?;
                if !bound.intersection(trusted).is_pure() {
                    return None;
                }
                Some(ItemRow::Trusted { bound, trusted })
            }
            _ => None,
        }
    }
}

/// How an attribute's arguments were written, as the lowered form tells it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Args<'t> {
    /// `#[blaze::x]`.
    None,
    /// `#[blaze::x(tokens)]`: the text inside and including the parentheses.
    Tokens(&'t str),
    /// `#[blaze::x = ..]` or another form.
    Other,
}

/// The effect attributes and signature effect clauses of one item, read in written order.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct MarksReader {
    edition: EffectEdition,
    pure: bool,
    noalloc: bool,
    nopanic: bool,
    nonblocking: bool,
    sig_pure: bool,
    sig_has_effects: bool,
    sig_row: Option<EffectSet>,
    trusted: EffectSet,
    exact: Option<EffectSet>,
    error: Option<MarkError>,
}

const _: () = assert!(core::mem::size_of::<MarksReader>() <= 18);

impl Default for MarksReader {
    fn default() -> Self {
        MarksReader::new()
    }
}

impl MarksReader {
    pub const fn new() -> MarksReader {
        Self::for_edition(EffectEdition::LegacyRust)
    }

    pub const fn for_edition(edition: EffectEdition) -> MarksReader {
        MarksReader {
            edition,
            pure: false,
            noalloc: false,
            nopanic: false,
            nonblocking: false,
            sig_pure: false,
            sig_has_effects: false,
            sig_row: None,
            trusted: EffectSet::PURE,
            exact: None,
            error: None,
        }
    }

    /// Records the 2040 `pure fn` signature qualifier (`sig::PURE`), asserting the empty effect
    /// row `∅` (`EffectSet::PURE`: zero `Fs`, `Net`, `Alloc`, `Panic`, `Block`, `Diverge`,
    /// `State`, `Suspend`).
    pub fn read_sig_pure(&mut self) {
        self.sig_pure = true;
        if self.sig_has_effects {
            self.fail(MarkError::PureWithEffects);
        }
    }

    /// Records a lowered signature row (`head::EFFECT_ROW`).
    pub fn read_sig_effect_row(&mut self, concrete: EffectSet, has_row_var: bool) {
        self.read_slash_effect_row(concrete, has_row_var);
    }

    /// Check each clause before intersection or deferral of an open row can hide a capability.
    pub fn read_slash_effect_row(&mut self, concrete: EffectSet, has_row_var: bool) {
        if self.edition.forbids_capability_effects() && concrete.has_legacy_capability_bits() {
            self.fail(MarkError::CapabilityEffectInRow);
            return;
        }
        if !concrete.device_violations().is_pure() {
            self.fail(MarkError::DeviceHostEffect);
            return;
        }
        // Intersecting concrete bounds loses evidence of a nonempty or open clause.
        // Keep that evidence even when the pure qualifier is read last.
        self.sig_has_effects |= has_row_var || !concrete.is_pure();
        if self.sig_pure && self.sig_has_effects {
            self.fail(MarkError::PureWithEffects);
            return;
        }
        // Open and closed bounds intersect in either order. Legacy Rust defers
        // open clauses, but still needs the evidence above for pure conflicts.
        let bound = if has_row_var {
            if self.edition == EffectEdition::LegacyRust {
                return;
            }
            if concrete.contains(EffectSet::DEVICE) {
                EffectSet::INTRINSIC_MASK.difference(EffectSet::DEVICE_FORBIDDEN)
            } else {
                EffectSet::INTRINSIC_HOST_ALL.union(concrete)
            }
        } else {
            concrete
        };
        self.sig_row = Some(self.sig_row.map_or(bound, |prev| prev.intersection(bound)));
    }

    /// Records a named error discovered while decoding a signature effect row (`/ {..}`).
    pub fn read_sig_error(&mut self, err: MarkError) {
        self.fail(err);
    }

    /// Reads one attribute whose path is `path` as written (`blaze::pure`, spaces around `::`
    /// allowed). Whether it was an effect mark (a path that is not one is left to its own
    /// reader, and changes nothing here).
    pub fn read(&mut self, path: &str, args: Args<'_>) -> bool {
        let Some(name) = blaze_name(path) else { return false };
        let (flag, forbids) = match name {
            "pure" => (&mut self.pure, EffectSet::HOST_ALL.difference(EffectSet::PURE_BOUND)),
            "noalloc" => (&mut self.noalloc, EffectSet::ALLOC),
            "nopanic" => (&mut self.nopanic, EffectSet::PANIC),
            "nonblocking" => (&mut self.nonblocking, EffectSet::BLOCK),
            "expect" => {
                let row = match args {
                    Args::Tokens(text) => expect_list(text),
                    Args::None | Args::Other => Err(MarkError::ExpectNeedsList),
                };
                match (row, self.exact) {
                    (Err(e), _) => self.fail(e),
                    (Ok(_), Some(_)) => self.fail(MarkError::ExpectTwice),
                    (Ok(r), None) => self.exact = Some(r),
                }
                return true;
            }
            _ => return false,
        };
        // A bound mark written twice is the same bound: intersection is idempotent.
        *flag = true;
        match args {
            Args::None => {}
            Args::Tokens(text) if is_trusted_arg(text) => {
                self.trusted = self.trusted.union(forbids);
            }
            Args::Tokens(_) | Args::Other => self.fail(MarkError::MarkWithArgs),
        }
        true
    }

    fn fail(&mut self, e: MarkError) {
        // Stable record codes determine precedence across reader visitation orders.
        if self.error.map_or(true, |prior| e.code() < prior.code()) {
            self.error = Some(e);
        }
    }

    /// What the attributes and signature effect clauses read declare.
    pub fn finish(self) -> ItemRow {
        if let Some(e) = self.error {
            return ItemRow::Malformed(e);
        }
        let attr_bound = Declared::from_marks(self.pure, self.noalloc, self.nopanic, self.nonblocking);
        // Legacy negative marks start from HOST_ALL. Its implicit capabilities were
        // never written by the user, so project only these generated bounds.
        let attr_bound = attr_bound.map(|mark| match mark {
            Declared::Bound(row) if self.edition.forbids_capability_effects() => {
                Declared::Bound(row.intrinsic_only())
            }
            Declared::Bound(_) | Declared::Exact(_) => mark,
        });
        let sig_bound = if self.sig_pure {
            Some(EffectSet::PURE)
        } else {
            self.sig_row
        };
        let combined_bound = match (attr_bound, sig_bound) {
            // Negative marks restrict host words only. Keep explicit device and convergent words.
            (Some(Declared::Bound(a)), Some(s)) => {
                Some(Declared::Bound(s.difference(EffectSet::HOST_ALL.difference(a))))
            }
            (Some(b), None) => Some(b),
            (None, Some(s)) => Some(Declared::Bound(s)),
            (Some(Declared::Exact(a)), Some(s)) => Some(Declared::Bound(a.intersection(s))),
            (None, None) => None,
        };
        match (self.exact, combined_bound) {
            (Some(_), Some(_)) => ItemRow::Malformed(MarkError::ExactWithBound),
            (Some(row), None) if self.edition.forbids_capability_effects() && row.has_legacy_capability_bits() => {
                ItemRow::Malformed(MarkError::CapabilityEffectInRow)
            }
            (Some(row), None) => ItemRow::Declared(Declared::Exact(row)),
            (None, Some(Declared::Bound(bound))) if !self.trusted.is_pure() => {
                let trusted = self.trusted.difference(bound);
                if bound.contains(EffectSet::DEVICE) && !trusted.intersection(EffectSet::DEVICE_FORBIDDEN).is_pure() {
                    return ItemRow::Malformed(MarkError::DeviceHostEffect);
                }
                ItemRow::Trusted { bound, trusted }
            }
            (None, Some(b)) => ItemRow::Declared(b),
            (None, None) => ItemRow::Unmarked,
        }
    }
}

/// Zero-allocation summary of how an [`EffectSet`] maps onto computational and capability domains
/// (`{Alloc, Fs, Net, Panic, Block, Diverge, State, Suspend}`).
#[cfg(feature = "cap")]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct EffectCapSummary {
    /// True iff the effect row is empty (`∅` / `pure fn`).
    pub is_pure: bool,
    pub needs_alloc: bool,
    pub needs_fs: bool,
    pub needs_net: bool,
    pub may_panic: bool,
    pub may_block: bool,
    pub may_diverge: bool,
    pub uses_state: bool,
    pub may_suspend: bool,
}

#[cfg(feature = "cap")]
impl EffectCapSummary {
    /// Classifies an [`EffectSet`] into its exact computational and capability flags.
    #[inline]
    pub const fn of(effects: EffectSet) -> Self {
        Self {
            is_pure: effects.is_pure(),
            needs_alloc: effects.contains(EffectSet::ALLOC),
            needs_fs: effects.contains(EffectSet::FS),
            needs_net: effects.contains(EffectSet::NET),
            may_panic: effects.contains(EffectSet::PANIC),
            may_block: effects.contains(EffectSet::BLOCK),
            may_diverge: effects.contains(EffectSet::DIVERGE),
            uses_state: effects.contains(EffectSet::STATE),
            may_suspend: effects.contains(EffectSet::SUSPEND),
        }
    }
}

/// Combine explicit `using` domains with an intrinsic effect budget. Only divergence
/// changes the fuel ceiling. Legacy row entry points retain their implicit permissions.
#[cfg(feature = "cap")]
pub struct EffectCapBridge;

#[cfg(feature = "cap")]
impl EffectCapBridge {
    /// Classifies `effects` into an [`EffectCapSummary`].
    #[inline]
    pub const fn summary(effects: EffectSet) -> EffectCapSummary {
        EffectCapSummary::of(effects)
    }

    /// Decode legacy rows, including inferred clock and RNG access during attenuation.
    pub const fn legacy_caps_from_effects(effects: EffectSet) -> CapSet {
        let s = Self::summary(effects);
        let mut caps = CapSet::NONE;
        if s.needs_alloc {
            caps = caps.union(CapSet::ALLOC);
        }
        if s.needs_fs {
            caps = caps.union(CapSet::FS);
        }
        if s.needs_net {
            caps = caps.union(CapSet::NET);
        }
        if s.may_block || s.may_suspend {
            caps = caps.union(CapSet::CLOCK);
        }
        if s.uses_state {
            caps = caps.union(CapSet::RNG);
        }
        caps
    }

    /// Set resource ceilings independently of concrete allow rules.
    pub const fn limits_for_caps_and_effects(
        caps: CapSet,
        intrinsic_effects: EffectSet,
    ) -> ResourceLimits {
        let mut limits = CapabilityPolicy::limits_for_caps(caps);
        if intrinsic_effects.contains(EffectSet::DIVERGE) {
            limits.max_fuel = ResourceLimits::workspace_dev_default().max_fuel;
        }
        limits
    }

    /// Synthesize a standalone policy. Path and host rules still require explicit grants.
    pub const fn policy_for_caps_and_effects<'id>(
        caps: CapSet,
        intrinsic_effects: EffectSet,
    ) -> CapabilityPolicy<'id> {
        let mut policy = CapabilityPolicy::for_caps(caps);
        policy.limits = Self::limits_for_caps_and_effects(caps, intrinsic_effects);
        policy
    }

    /// Inherit only requested domains, bounding even divergent code by the parent budget.
    pub fn attenuate_for_caps_and_effects<'id, A: Allocator>(
        caps: CapSet,
        intrinsic_effects: EffectSet,
        parent: &CapabilityPolicy<'id>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<CapabilityPolicy<'id>, CapError> {
        let mut out = parent.attenuate_to_caps(caps, alloc)?;
        out.limits = Self::limits_for_caps_and_effects(caps, intrinsic_effects).attenuate(parent.limits);
        Ok(out)
    }

    /// Return all missing `using` domains.
    pub fn check_policy_permits_caps(
        caps: CapSet,
        policy: &CapabilityPolicy<'_>,
    ) -> Result<(), CapSet> {
        policy.permits_caps(caps)
    }

    /// Resource ceilings for a legacy effect row.
    pub const fn limits_for_row(effects: EffectSet) -> ResourceLimits {
        Self::limits_for_caps_and_effects(Self::legacy_caps_from_effects(effects), effects)
    }

    /// Legacy FS and network rows also enabled standard streams.
    const fn legacy_policy_caps(effects: EffectSet) -> CapSet {
        let caps = Self::legacy_caps_from_effects(effects);
        if caps.contains(CapSet::FS) || caps.contains(CapSet::NET) {
            caps.union(CapSet::STDIO)
        } else {
            caps
        }
    }

    /// Standalone legacy policies never enabled RNG, even for stateful code.
    pub const fn policy_for_row<'id>(effects: EffectSet) -> CapabilityPolicy<'id> {
        let caps = Self::legacy_policy_caps(effects).difference(CapSet::RNG);
        Self::policy_for_caps_and_effects(caps, effects)
    }

    /// Attenuate a legacy policy, preserving explicit denies for every nonempty row.
    pub fn attenuate_policy<'id, A: Allocator>(
        effects: EffectSet,
        parent: &CapabilityPolicy<'id>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<CapabilityPolicy<'id>, CapError> {
        let caps = Self::legacy_policy_caps(effects);
        let out = Self::attenuate_for_caps_and_effects(caps, effects, parent, alloc)?;
        if caps.is_empty() && !effects.is_pure() {
            let mut guarded = LinearGuard::new(out, |p: CapabilityPolicy<'id>| p.free(alloc));
            guarded.copy_denies_from(parent, alloc)?;
            return Ok(LinearGuard::dismiss(guarded));
        }
        Ok(out)
    }

    /// Encode only the three domains representable in legacy solver rows.
    /// Other capabilities stay in the explicit `using` set.
    pub const fn legacy_effects_from_caps(caps: CapSet) -> EffectSet {
        let mut row = EffectSet::PURE;
        if caps.contains(CapSet::ALLOC) {
            row = row.union(EffectSet::ALLOC);
        }
        if caps.contains(CapSet::FS) {
            row = row.union(EffectSet::FS);
        }
        if caps.contains(CapSet::NET) {
            row = row.union(EffectSet::NET);
        }
        row
    }

    /// Legacy permission checks report only missing allocation, filesystem and network bits.
    pub fn check_policy_permits(
        effects: EffectSet,
        policy: &CapabilityPolicy<'_>,
    ) -> Result<(), EffectSet> {
        let required = Self::legacy_caps_from_effects(effects.capability_bits());
        policy.permits_caps(required).map_err(Self::legacy_effects_from_caps)
    }
}

/// Checks whether a parenthesized token list has the exact form `(trusted = "<non-empty reason>")`
/// (with optional whitespace and optional trailing comma).
fn is_trusted_arg(text: &str) -> bool {
    let Some(inner) = text.trim().strip_prefix('(').and_then(|s| s.strip_suffix(')')) else {
        return false;
    };
    let inner = inner.trim();
    let inner = inner.strip_suffix(',').map_or(inner, str::trim);
    let Some((key, val)) = inner.split_once('=') else {
        return false;
    };
    key.trim() == "trusted" && is_valid_trusted_reason_literal(val.trim())
}

/// Validate one complete Rust string token. Check every escape even after finding
/// non-whitespace, without allocating a decoded copy of the reason.
pub fn is_valid_trusted_reason_literal(raw: &str) -> bool {
    let Some((prefix, rest)) = raw.split_once('"') else { return false };
    let hashes = if prefix.is_empty() {
        None
    } else {
        let Some(hashes) = prefix.strip_prefix('r') else { return false };
        if hashes.len() > 255 || !hashes.bytes().all(|b| b == b'#') {
            return false;
        }
        Some(hashes)
    };
    let mut chars = rest.chars();
    let mut has_non_ws = false;
    while let Some(c) = chars.next() {
        let decoded = match c {
            '"' => {
                let delimiter = hashes.unwrap_or("");
                if chars.as_str().starts_with(delimiter) {
                    return has_non_ws && chars.as_str() == delimiter;
                }
                '"'
            }
            '\r' => {
                if chars.next() != Some('\n') {
                    return false;
                }
                '\n'
            }
            '\\' if hashes.is_none() => {
                let Some(escape) = chars.next() else { return false };
                if matches!(escape, '\n' | '\r') {
                    if escape == '\r' && chars.next() != Some('\n') {
                        return false;
                    }
                    chars = chars.as_str().trim_start_matches([' ', '\t']).chars();
                    continue;
                }
                let Some(value) = reason_escape(escape, &mut chars) else { return false };
                value
            }
            other => other,
        };
        has_non_ws |= !decoded.is_whitespace();
    }
    false
}

fn reason_escape(escape: char, chars: &mut core::str::Chars<'_>) -> Option<char> {
    match escape {
        '"' | '\'' | '\\' => Some(escape),
        'n' => Some('\n'),
        'r' => Some('\r'),
        't' => Some('\t'),
        '0' => Some('\0'),
        'x' => {
            let high = chars.next()?.to_digit(16)?;
            let low = chars.next()?.to_digit(16)?;
            char::from_u32((high << 4) | low).filter(char::is_ascii)
        }
        'u' => {
            if chars.next()? != '{' {
                return None;
            }
            let mut value = chars.next()?.to_digit(16)?;
            let mut digits = 1;
            for c in chars {
                match c {
                    '}' => return char::from_u32(value),
                    '_' => {}
                    digit if digits < 6 => {
                        value = (value << 4) | digit.to_digit(16)?;
                        digits += 1;
                    }
                    _ => return None,
                }
            }
            None
        }
        _ => None,
    }
}

/// The segment after `blaze::` of an attribute path as written, `None` for any other path.
fn blaze_name(path: &str) -> Option<&str> {
    let (tool, rest) = path.split_once("::")?;
    (tool.trim() == "blaze").then(|| rest.trim())
}

/// `(w, w, ..)`, a trailing comma allowed, to its row.
fn expect_list(text: &str) -> Result<EffectSet, MarkError> {
    let inner = text.trim().strip_prefix('(').and_then(|s| s.strip_suffix(')')).ok_or(MarkError::ExpectNeedsList)?;
    let mut row = EffectSet::PURE;
    let mut repeated = false;
    let mut words = inner.split(',').map(str::trim).peekable();
    while let Some(word) = words.next() {
        if word.is_empty() {
            // `expect()` and one trailing comma; an empty word between two commas is not a word.
            if words.peek().is_none() {
                break;
            }
            return Err(MarkError::UnknownWord);
        }
        let one = EffectSet::from_word(word).ok_or(MarkError::UnknownWord)?;
        repeated |= row.contains(one);
        row = row.union(one);
    }
    if repeated {
        return Err(MarkError::RepeatedWord);
    }
    if !row.device_violations().is_pure() {
        return Err(MarkError::DeviceHostEffect);
    }
    Ok(row)
}

#[cfg(test)]
mod tests {
    use super::{
        Args, Declared, EffectEdition, EffectSet, ItemRow, MarkError, MarksReader, expect_list,
        is_valid_trusted_reason_literal,
    };
    #[cfg(feature = "cap")]
    use super::{BrandedAlloc, CapSet, CapabilityPolicy, EffectCapBridge, ResourceLimits};

    #[test]
    fn edition_resolves_defaults_and_rechecks_stored_rows() {
        let legacy = EffectEdition::LegacyRust;
        let blaze = EffectEdition::Blaze2026_11;
        assert_eq!(legacy.unmarked_default(), EffectSet::HOST_ALL);
        assert!(!legacy.is_pure_by_default());
        assert_eq!(ItemRow::Unmarked.effective_for_edition(legacy), Ok(None));
        assert!(blaze.is_pure_by_default());
        assert_eq!(ItemRow::Unmarked.effective_for_edition(blaze), Ok(Some(Declared::Bound(EffectSet::PURE))));
        let error = MarkError::CapabilityEffectInRow;
        let malformed = ItemRow::Malformed(error);
        assert_eq!(malformed.to_bytes(), [3, 9, 0, 0, 0]);
        assert_eq!(ItemRow::from_bytes(malformed.to_bytes()), Some(malformed));
        assert_eq!(ItemRow::from_bytes([3, 10, 0, 0, 0]), None);
        for edition in [legacy, blaze] {
            assert_eq!(malformed.effective_for_edition(edition), Err(error));
            let trusted = ItemRow::Trusted { bound: EffectSet::STATE, trusted: EffectSet::FS };
            assert_eq!(trusted.effective_for_edition(edition), Ok(Some(Declared::Bound(EffectSet::STATE))));
        }
        for cap in [EffectSet::ALLOC, EffectSet::FS, EffectSet::NET] {
            for declared in [Declared::Bound(cap), Declared::Exact(cap)] {
                let item = ItemRow::Declared(declared);
                assert_eq!(item.effective_for_edition(blaze), Err(error));
                assert_eq!(item.effective_for_edition(legacy), Ok(Some(declared)));
            }
            let trusted = ItemRow::Trusted { bound: cap, trusted: EffectSet::STATE };
            assert_eq!(trusted.effective_for_edition(blaze), Err(error));
            assert_eq!(trusted.effective_for_edition(legacy), Ok(Some(Declared::Bound(cap))));
        }
    }

    #[test]
    fn device_bounds_reject_trusted_host_effects() {
        for edition in [EffectEdition::LegacyRust, EffectEdition::Blaze2026_11] {
            let mut reader = MarksReader::for_edition(edition);
            reader.read_sig_effect_row(EffectSet::DEVICE, false);
            assert!(reader.read("blaze::nonblocking", Args::Tokens(r#"(trusted = "prechecked")"#)));
            assert_eq!(reader.finish(), ItemRow::Malformed(MarkError::DeviceHostEffect));
            for trusted in [EffectSet::BLOCK, EffectSet::ALLOC, EffectSet::SUSPEND, EffectSet::FS, EffectSet::NET] {
                let item = ItemRow::Trusted { bound: EffectSet::DEVICE, trusted };
                assert_eq!(item.effective_for_edition(edition), Err(MarkError::DeviceHostEffect));
            }
        }
    }

    #[test]
    fn open_rows_allow_intrinsic_instantiations_in_their_domain() {
        use crate::{EditionCheckError, Judged, check_item_for_edition};

        let edition = EffectEdition::Blaze2026_11;
        let body = |row| Judged::<u32> { row, witness: [None; crate::EFFECT_BITS] };
        let device = EffectSet::DEVICE.union(EffectSet::CONVERGENT)
            .union(EffectSet::STATE).union(EffectSet::PANIC).union(EffectSet::DIVERGE);
        for (base, allowed) in [
            (EffectSet::PURE, EffectSet::INTRINSIC_HOST_ALL),
            (EffectSet::STATE, EffectSet::INTRINSIC_HOST_ALL),
            (EffectSet::DEVICE, device),
        ] {
            let mut reader = MarksReader::for_edition(edition);
            reader.read_sig_effect_row(base, true);
            let item = reader.finish();
            assert_eq!(item, ItemRow::Declared(Declared::Bound(allowed)));
            assert_eq!(item.effective_for_edition(edition), Ok(Some(Declared::Bound(allowed))));
            assert_eq!(check_item_for_edition(&body(allowed), item, edition), Ok(()));
            for cap in [EffectSet::ALLOC, EffectSet::FS, EffectSet::NET] {
                let error = if base.contains(EffectSet::DEVICE) {
                    EditionCheckError::HostInDevice { forbidden: cap, word: cap, witness: None }
                } else {
                    EditionCheckError::MissingUsingCaps { caps: cap, word: cap, witness: None }
                };
                assert_eq!(check_item_for_edition(&body(cap), item, edition), Err(error));
                let mut invalid = MarksReader::for_edition(edition);
                invalid.read_slash_effect_row(base.union(cap), true);
                assert_eq!(invalid.finish(), ItemRow::Malformed(MarkError::CapabilityEffectInRow));
            }
            let mut legacy = MarksReader::new();
            legacy.read_sig_effect_row(base, true);
            assert_eq!(legacy.finish(), ItemRow::Unmarked);
        }
    }

    #[test]
    fn open_host_and_device_rows_intersect_in_either_order() {
        let shared = EffectSet::PANIC.union(EffectSet::DIVERGE).union(EffectSet::STATE);
        for (first, second) in [(EffectSet::PURE, EffectSet::DEVICE), (EffectSet::DEVICE, EffectSet::PURE)] {
            let mut reader = MarksReader::for_edition(EffectEdition::Blaze2026_11);
            reader.read_sig_effect_row(first, true);
            reader.read_sig_effect_row(second, true);
            assert_eq!(reader.finish(), ItemRow::Declared(Declared::Bound(shared)));
        }
    }

    #[test]
    fn open_rows_intersect_with_closed_rows_and_marks() {
        let mut reader = MarksReader::for_edition(EffectEdition::Blaze2026_11);
        reader.read_sig_effect_row(EffectSet::DEVICE, true);
        reader.read_sig_effect_row(EffectSet::PURE, true);
        reader.read_sig_effect_row(EffectSet::PANIC.union(EffectSet::STATE).union(EffectSet::BLOCK), false);
        assert!(reader.read("blaze::nopanic", Args::None));
        assert_eq!(reader.finish(), ItemRow::Declared(Declared::Bound(EffectSet::STATE)));
    }

    #[test]
    fn slash_rows_separate_capabilities_before_intersection() {
        let edition = EffectEdition::Blaze2026_11;
        let malformed = ItemRow::Malformed(MarkError::CapabilityEffectInRow);
        for cap in [EffectSet::ALLOC, EffectSet::FS, EffectSet::NET] {
            for open in [false, true] {
                let mut reader = MarksReader::for_edition(edition);
                reader.read_slash_effect_row(EffectSet::PURE, false);
                reader.read_slash_effect_row(cap, open);
                assert_eq!(reader.finish(), malformed);
                let mut sig = MarksReader::for_edition(edition);
                sig.read_sig_effect_row(cap.union(EffectSet::DEVICE), open);
                assert_eq!(sig.finish(), malformed);
            }
            let mut legacy = MarksReader::new();
            legacy.read_slash_effect_row(cap, false);
            assert_eq!(legacy.finish(), ItemRow::Declared(Declared::Bound(cap)));
        }
        for row in [EffectSet::PURE, EffectSet::DIVERGE.union(EffectSet::SUSPEND)] {
            let mut reader = MarksReader::for_edition(edition);
            reader.read_slash_effect_row(row, false);
            assert_eq!(reader.finish(), ItemRow::Declared(Declared::Bound(row)));
        }
        let mut exact = MarksReader::for_edition(edition);
        assert!(exact.read("blaze::expect", Args::Tokens("(fs)")));
        assert_eq!(exact.finish(), malformed);
        let mut bound = MarksReader::for_edition(edition);
        assert!(bound.read("blaze::nopanic", Args::None));
        let allowed = EffectSet::INTRINSIC_HOST_ALL.difference(EffectSet::PANIC);
        assert_eq!(bound.finish(), ItemRow::Declared(Declared::Bound(allowed)));
    }

    fn row_of(attrs: &[(&str, Args<'_>)]) -> ItemRow {
        let mut r = MarksReader::new();
        for &(path, args) in attrs {
            r.read(path, args);
        }
        r.finish()
    }

    /// Each form to its row; each row survives the head record's five bytes. Flipped by
    /// `Declared::from_marks`'s `PURE_BOUND` start (the `pure` row) and by `expect_list`'s
    /// `union` (the exact row).
    #[test]
    fn each_form_reads_to_its_row_and_round_trips() {
        let pure = row_of(&[("blaze::pure", Args::None)]);
        assert_eq!(pure, ItemRow::Declared(Declared::Bound(EffectSet::PURE_BOUND)));
        let exact = row_of(&[("blaze :: expect", Args::Tokens("(alloc, panic,)"))]);
        assert_eq!(exact, ItemRow::Declared(Declared::Exact(EffectSet::ALLOC.union(EffectSet::PANIC))));
        let empty = row_of(&[("blaze::expect", Args::Tokens("()"))]);
        assert_eq!(empty, ItemRow::Declared(Declared::Exact(EffectSet::PURE)));
        // Bounds intersect: `pure` and `noalloc` leave `panic, diverge`.
        let both = row_of(&[("blaze::pure", Args::None), ("blaze::noalloc", Args::None)]);
        assert_eq!(both, ItemRow::Declared(Declared::Bound(EffectSet::PANIC.union(EffectSet::DIVERGE))));
        // Another tool's or a plain attribute is not read.
        assert_eq!(row_of(&[("inline", Args::None), ("clippy::pure", Args::None)]), ItemRow::Unmarked);
        for row in [ItemRow::Unmarked, pure, exact, empty, both, ItemRow::Malformed(MarkError::ExactWithBound)] {
            assert_eq!(ItemRow::from_bytes(row.to_bytes()), Some(row));
        }
        // Bytes no row writes are refused, never read as unmarked.
        assert_eq!(ItemRow::from_bytes([0, 1, 0, 0, 0]), None);
        assert_eq!(ItemRow::from_bytes([0, 0, 0, 1, 0]), None);
        assert_eq!(ItemRow::from_bytes([1, 0, 0, 1, 0]), None);
        assert_eq!(ItemRow::from_bytes([2, 0, 0, 1, 0]), None);
        assert_eq!(ItemRow::from_bytes([3, 0, 0, 0, 0]), None);
        assert_eq!(ItemRow::from_bytes([3, 1, 1, 0, 0]), None);
        assert_eq!(ItemRow::from_bytes([3, 1, 0, 1, 0]), None);
        assert_eq!(ItemRow::from_bytes([4, 0, 0, 0, 0]), None);
        assert_eq!(ItemRow::from_bytes([5, 0, 0, 0, 0]), None);
        // Out-of-range effect bits (>= bit 10) are rejected.
        assert_eq!(ItemRow::from_bytes([1, 0, 0x04, 0, 0]), None);
        assert_eq!(ItemRow::from_bytes([2, 0, 0x80, 0, 0]), None);
    }

    /// Exhaustive 1024-bitpattern round-trip across every `[u8; 5]` `ItemRow` form: `Exact`,
    /// `Bound`, `Malformed`, and disjoint `Trusted` pairs across all 10 effect bits (including
    /// `FS` and `NET`).
    #[test]
    fn exhaustive_1024_bitpattern_item_row_round_trip() {
        let all_bits = EffectSet::ALL_HOST_AND_DEVICE.bits();
        assert_eq!(ItemRow::from_bytes(ItemRow::Unmarked.to_bytes()), Some(ItemRow::Unmarked));
        for bits in 0u16..=all_bits {
            let set = EffectSet::from_bits(bits);
            let exact = ItemRow::Declared(Declared::Exact(set));
            assert_eq!(ItemRow::from_bytes(exact.to_bytes()), Some(exact), "exact {bits:#012b}");
            let bound = ItemRow::Declared(Declared::Bound(set));
            assert_eq!(ItemRow::from_bytes(bound.to_bytes()), Some(bound), "bound {bits:#012b}");
            if bits != 0 {
                // Disjoint complement within the 10-bit domain: bound = !bits & all, trusted = bits.
                let comp = EffectSet::from_bits((!bits) & all_bits);
                let trusted = ItemRow::Trusted { bound: comp, trusted: set };
                assert_eq!(ItemRow::from_bytes(trusted.to_bytes()), Some(trusted), "trusted {bits:#012b}");
                // Overlapping bound & trusted must be rejected.
                let [b0, b1] = bits.to_le_bytes();
                assert_eq!(ItemRow::from_bytes([4, b0, b1, b0, b1]), None, "overlap {bits:#012b}");
            }
        }
        for err in MarkError::ALL {
            let m = ItemRow::Malformed(err);
            assert_eq!(ItemRow::from_bytes(m.to_bytes()), Some(m));
        }
    }

    /// `device` and `convergent` parse in `#[blaze::expect(..)]`; combining `device` with host
    /// `alloc`, `block`, `suspend`, `fs`, or `net` is refused as `MarkError::DeviceHostEffect`.
    #[test]
    fn device_and_convergent_marks_parse_and_forbid_host_effects() {
        assert_eq!(
            row_of(&[("blaze::expect", Args::Tokens("(device)"))]),
            ItemRow::Declared(Declared::Exact(EffectSet::DEVICE))
        );
        assert_eq!(
            row_of(&[("blaze::expect", Args::Tokens("(device, convergent, state)"))]),
            ItemRow::Declared(Declared::Exact(EffectSet::DEVICE.union(EffectSet::CONVERGENT).union(EffectSet::STATE)))
        );
        assert_eq!(
            row_of(&[("blaze::expect", Args::Tokens("(convergent)"))]),
            ItemRow::Declared(Declared::Exact(EffectSet::CONVERGENT))
        );
        assert_eq!(
            row_of(&[("blaze::expect", Args::Tokens("(fs, net)"))]),
            ItemRow::Declared(Declared::Exact(EffectSet::FS.union(EffectSet::NET)))
        );
        for bad in [
            "(device, alloc)",
            "(device, block)",
            "(device, suspend)",
            "(device, fs)",
            "(device, net)",
            "(device, panic, alloc)",
        ] {
            assert_eq!(
                row_of(&[("blaze::expect", Args::Tokens(bad))]),
                ItemRow::Malformed(MarkError::DeviceHostEffect),
                "bad device expect: {bad}"
            );
        }
    }

    /// Each wrong form is its own error, the first one named.
    #[test]
    fn wrong_forms_are_errors_not_unmarked() {
        let cases: [(&[(&str, Args<'_>)], MarkError); 7] = [
            (&[("blaze::expect", Args::None)], MarkError::ExpectNeedsList),
            (&[("blaze::expect", Args::Other)], MarkError::ExpectNeedsList),
            (&[("blaze::expect", Args::Tokens("(mutate)"))], MarkError::UnknownWord),
            (&[("blaze::expect", Args::Tokens("(pure)"))], MarkError::UnknownWord),
            (&[("blaze::expect", Args::Tokens("(alloc, alloc)"))], MarkError::RepeatedWord),
            (&[("blaze::pure", Args::Tokens("(x)"))], MarkError::MarkWithArgs),
            (&[("blaze::expect", Args::Tokens("(alloc)")), ("blaze::pure", Args::None)], MarkError::ExactWithBound),
        ];
        for (attrs, want) in cases {
            assert_eq!(row_of(attrs), ItemRow::Malformed(want), "{attrs:?}");
        }
        let twice = row_of(&[("blaze::expect", Args::Tokens("()")), ("blaze::expect", Args::Tokens("(panic)"))]);
        assert_eq!(twice, ItemRow::Malformed(MarkError::ExpectTwice));
    }

    /// `(trusted = "<non-empty reason>")` on bound marks round-trips through five bytes; empty or
    /// malformed arguments are still refused.
    #[test]
    fn trusted_bound_marks_parse_and_round_trip() {
        let trusted_pure = row_of(&[("blaze::pure", Args::Tokens("(\n    trusted = \"memoized SIMD dispatch\"\n)"))]);
        assert_eq!(
            trusted_pure,
            ItemRow::Trusted {
                bound: EffectSet::PURE_BOUND,
                trusted: EffectSet::HOST_ALL.difference(EffectSet::PURE_BOUND),
            }
        );
        assert_eq!(ItemRow::from_bytes(trusted_pure.to_bytes()), Some(trusted_pure));

        let mixed = row_of(&[
            ("blaze::noalloc", Args::None),
            ("blaze::nopanic", Args::Tokens("(trusted = \"prechecked non-null\")")),
        ]);
        assert_eq!(
            mixed,
            ItemRow::Trusted {
                bound: EffectSet::HOST_ALL.difference(EffectSet::ALLOC).difference(EffectSet::PANIC),
                trusted: EffectSet::PANIC,
            }
        );
        assert_eq!(ItemRow::from_bytes(mixed.to_bytes()), Some(mixed));

        for bad in ["()", "(trusted = \"\")", "(trusted = \"   \")", "(trusted = 1)", "(trusted = \"ok\", extra = \"no\")"] {
            assert_eq!(
                row_of(&[("blaze::pure", Args::Tokens(bad))]),
                ItemRow::Malformed(MarkError::MarkWithArgs),
                "bad trusted arg: {bad}"
            );
        }
        // Invalid trusted encodings (trusted bit overlaps allowed bound, or unknown tag) are refused.
        let [h0, h1] = EffectSet::HOST_ALL.bits().to_le_bytes();
        let [p0, p1] = EffectSet::PANIC.bits().to_le_bytes();
        assert_eq!(ItemRow::from_bytes([4, h0, h1, p0, p1]), None);
        assert_eq!(ItemRow::from_bytes([5, 0, 0, 0, 0]), None);
    }

    #[test]
    fn trusted_reasons_require_one_complete_nonblank_literal() {
        for good in [
            "\"checked\"",
            r#""\"\'\\\n\r\t\0""#,
            r#""\x00\x7f""#,
            r#""\u{10ffff}""#,
            "\"\\\n  \tchecked\"",
            "r\"\\n\"",
            "r#\"quoted \"reason\"\"#",
            "r##\"one \"# inside\"##",
        ] {
            assert!(is_valid_trusted_reason_literal(good), "{good:?}");
        }
        for bad in [
            "\"\"",
            "\"\u{00a0}\u{3000}\"",
            "r#\"\u{2003}\"#",
            r#""\n""#,
            r#""\t""#,
            r#""\r\x20\u{00A0}""#,
            r#""\u{2003}""#,
            "\"\\\n  \t\"",
            r#""\q""#,
            r#""ok\q""#,
            r#""\x80""#,
            r#""\x0""#,
            r#""\u{}""#,
            r#""\u{0000041}""#,
            r#""\u{d800}""#,
            r#""\u{110000}""#,
            "\"unfinished",
            "\"unfinished\\\"",
            "\"first\" \"second\"",
            "r##\"reason\"#",
            "r#\"reason\"##",
            "r#\"first\"# \"second\"#",
            "b\"reason\"",
        ] {
            assert!(!is_valid_trusted_reason_literal(bad), "{bad:?}");
        }
        let checked = Args::Tokens("(trusted = \"checked\")");
        let raw = Args::Tokens("(trusted = r#\"checked\"#,)");
        assert_eq!(row_of(&[("blaze::pure", raw)]), row_of(&[("blaze::pure", checked)]));
        assert_eq!(
            row_of(&[("blaze::pure", Args::Tokens(r#"(trusted = "\n")"#))]),
            ItemRow::Malformed(MarkError::MarkWithArgs)
        );
    }

    #[test]
    fn competing_errors_have_stable_precedence() {
        for reverse in [false, true] {
            let mut reader = MarksReader::new();
            if reverse {
                reader.read("blaze::pure", Args::Other);
            }
            reader.read_sig_pure();
            reader.read_sig_effect_row(EffectSet::FS, false);
            if !reverse {
                reader.read("blaze::pure", Args::Other);
            }
            assert_eq!(reader.finish(), ItemRow::Malformed(MarkError::MarkWithArgs));
        }
        for words in ["(alloc, alloc, bogus)", "(bogus, alloc, alloc)"] {
            assert_eq!(expect_list(words), Err(MarkError::UnknownWord));
        }
    }

    /// Wave 1 `pure fn` (`sig::PURE`) and `! {Alloc, Fs, Net, Panic}` (`head::EFFECT_ROW`) lower
    /// through `MarksReader` into exact `ItemRow` declarations and reject contradictory `pure fn ! {Fs}`.
    #[test]
    fn sig_pure_and_effect_row_lower_cleanly() {
        let mut pure_reader = MarksReader::new();
        pure_reader.read_sig_pure();
        assert_eq!(pure_reader.finish(), ItemRow::Declared(Declared::Bound(EffectSet::PURE)));

        let mut pure_empty = MarksReader::new();
        pure_empty.read_sig_pure();
        pure_empty.read_sig_effect_row(EffectSet::PURE, false);
        assert_eq!(pure_empty.finish(), ItemRow::Declared(Declared::Bound(EffectSet::PURE)));

        let mut pure_conflict = MarksReader::new();
        pure_conflict.read_sig_pure();
        pure_conflict.read_sig_effect_row(EffectSet::FS, false);
        assert_eq!(pure_conflict.finish(), ItemRow::Malformed(MarkError::PureWithEffects));

        let mut pure_poly_conflict = MarksReader::new();
        pure_poly_conflict.read_sig_pure();
        pure_poly_conflict.read_sig_effect_row(EffectSet::PURE, true);
        assert_eq!(pure_poly_conflict.finish(), ItemRow::Malformed(MarkError::PureWithEffects));

        let mut fs_net = MarksReader::new();
        fs_net.read_sig_effect_row(EffectSet::FS.union(EffectSet::NET), false);
        assert_eq!(
            fs_net.finish(),
            ItemRow::Declared(Declared::Bound(EffectSet::FS.union(EffectSet::NET)))
        );
    }

    #[cfg(feature = "cap")]
    #[test]
    fn legacy_rows_preserve_only_representable_capabilities() {
        for (_, bit) in EffectSet::WORDS {
            let caps = EffectCapBridge::legacy_caps_from_effects(bit);
            assert_eq!(EffectCapBridge::legacy_effects_from_caps(caps), bit.capability_bits());
        }
        let caps = CapSet::ALLOC.union(CapSet::FS).union(CapSet::NET).union(CapSet::STDIO);
        assert_eq!(EffectCapBridge::legacy_effects_from_caps(caps), EffectSet::CAPABILITY_MASK);
    }

    #[cfg(feature = "cap")]
    #[test]
    fn explicit_caps_are_independent_of_intrinsic_effects() {
        let heap = blaze_own::testing::heap();
        BrandedAlloc::scope(heap.alloc(), |alloc| {
            let dev = ResourceLimits::workspace_dev_default();
            let pure = ResourceLimits::pure_dependency();
            let row = EffectSet::BLOCK.union(EffectSet::STATE).union(EffectSet::SUSPEND);
            let policy = EffectCapBridge::policy_for_caps_and_effects(CapSet::FS, row);
            assert!(!policy.allow_stdio && !policy.allow_monotonic_clock && !policy.allow_deterministic_rng);
            assert_eq!(policy.limits.max_open_fds, dev.max_open_fds);
            assert_eq!(policy.limits.max_fuel, pure.max_fuel);
            assert_eq!(policy.limits.max_memory_bytes, pure.max_memory_bytes);
            let required = CapSet::CLOCK.union(CapSet::FS);
            assert!(EffectCapBridge::check_policy_permits_caps(required, &policy) == Err(required));
            policy.free(alloc);

            let caps = CapSet::STDIO.union(CapSet::CLOCK).union(CapSet::ALLOC);
            let parent = EffectCapBridge::policy_for_caps_and_effects(caps, EffectSet::DIVERGE);
            assert!(EffectCapBridge::check_policy_permits_caps(caps, &parent).is_ok());
            assert!(parent.limits == dev);
            let requested = CapSet::CLOCK.union(CapSet::RNG);
            let Ok(child) = EffectCapBridge::attenuate_for_caps_and_effects(
                requested, row, &parent, alloc,
            ) else {
                panic!("attenuating explicit clock and RNG");
            };
            assert!(child.limits == pure);
            assert!(child.allow_monotonic_clock && !child.allow_stdio && !child.allow_deterministic_rng);
            assert!(EffectCapBridge::check_policy_permits_caps(requested, &child) == Err(CapSet::RNG));
            child.free(alloc);
            parent.free(alloc);

            let parent = CapabilityPolicy::remote_run_default();
            let Ok(divergent) = EffectCapBridge::attenuate_for_caps_and_effects(
                CapSet::NONE, EffectSet::DIVERGE, &parent, alloc,
            ) else {
                panic!("attenuating divergent code");
            };
            assert_eq!(divergent.limits.max_fuel, parent.limits.max_fuel);
            assert_eq!(divergent.limits.max_open_fds, 0);
            assert_eq!(divergent.limits.max_memory_bytes, pure.max_memory_bytes);
            divergent.free(alloc);
            parent.free(alloc);
        });
    }

    /// `EffectCapBridge` maps `∅` / `pure fn` directly to `CapabilityPolicy::pure_dependency()`
    /// and attenuates parent FS/Net/Alloc/Diverge/Block/Suspend policies monotonically.
    #[cfg(feature = "cap")]
    #[test]
    fn effect_cap_bridge_maps_pure_and_attenuates_fs_net_policies() {
        use blaze_cap::{FixedHost, FsAccess, FsRule, HostPattern, NetKind, NetRule, PortRange};

        let heap = blaze_own::testing::heap();
        BrandedAlloc::scope(heap.alloc(), |alloc| {
            // 1. Empty effect row (`∅` / `pure fn`) -> exact `CapabilityPolicy::pure_dependency()`.
            let pure_pol = EffectCapBridge::policy_for_row(EffectSet::PURE);
            assert!(pure_pol.is_pure_dependency());
            assert!(pure_pol.limits == ResourceLimits::pure_dependency());
            assert_eq!(pure_pol.limits.max_open_fds, 0);
            assert_eq!(EffectCapBridge::check_policy_permits(EffectSet::PURE, &pure_pol), Ok(()));
            assert_eq!(
                EffectCapBridge::check_policy_permits(EffectSet::FS, &pure_pol),
                Err(EffectSet::FS)
            );
            assert_eq!(
                EffectCapBridge::check_policy_permits(EffectSet::FS.union(EffectSet::NET), &pure_pol),
                Err(EffectSet::FS.union(EffectSet::NET))
            );
            pure_pol.free(alloc);

            // 2. Build a parent policy with both FS and Net allow rules + explicit deny rules.
            let mut parent = CapabilityPolicy::remote_run_default();
            let Ok(fs_allow_rule) = FsRule::new(FsAccess::Read, "/workspace/data") else {
                panic!("valid fs allow rule");
            };
            assert!(parent.allow_fs(fs_allow_rule, alloc).is_ok());
            let Ok(fs_deny_rule) = FsRule::new(FsAccess::ReadWrite, "/workspace/data/secret") else {
                panic!("valid fs deny rule");
            };
            assert!(parent.deny_fs(fs_deny_rule, alloc).is_ok());
            let Ok(host) = FixedHost::from_host("api.example.com") else {
                panic!("valid host");
            };
            let net_rule = NetRule::new(NetKind::Connect, HostPattern::ExactHost(host), PortRange::single(443));
            assert!(parent.allow_net(net_rule, alloc).is_ok());

            // Pure attenuation strips BOTH FS and Net rules and returns pure_dependency().
            let Ok(att_pure) = EffectCapBridge::attenuate_policy(EffectSet::PURE, &parent, alloc) else {
                panic!("attenuate pure failed");
            };
            assert!(att_pure.is_pure_dependency());
            assert!(att_pure.fs_allow.is_empty());
            assert!(att_pure.net_allow.is_empty());
            att_pure.free(alloc);

            let legacy = EffectCapBridge::policy_for_row(EffectSet::FS.union(EffectSet::STATE));
            assert!(legacy.allow_stdio && !legacy.allow_deterministic_rng);
            legacy.free(alloc);
            let Ok(panic_only) = EffectCapBridge::attenuate_policy(EffectSet::PANIC, &parent, alloc) else {
                panic!("attenuating panic-only legacy row");
            };
            assert_eq!(panic_only.fs_deny.len(), 1);
            assert!(panic_only.fs_allow.is_empty() && !panic_only.allow_stdio);
            panic_only.free(alloc);

            // Legacy FS keeps FS allow + denies, strips Net allow.
            let Ok(att_fs) = EffectCapBridge::attenuate_policy(EffectSet::FS, &parent, alloc) else {
                panic!("attenuate fs failed");
            };
            assert_eq!(att_fs.fs_allow.len(), 1);
            assert_eq!(att_fs.fs_deny.len(), 1);
            assert!(att_fs.net_allow.is_empty());
            assert_eq!(EffectCapBridge::check_policy_permits(EffectSet::FS, &att_fs), Ok(()));
            assert_eq!(EffectCapBridge::check_policy_permits(EffectSet::NET, &att_fs), Err(EffectSet::NET));
            att_fs.free(alloc);

            // Legacy Net keeps Net allow + denies, strips FS allow.
            let Ok(att_net) = EffectCapBridge::attenuate_policy(EffectSet::NET, &parent, alloc) else {
                panic!("attenuate net failed");
            };
            assert!(att_net.fs_allow.is_empty());
            assert_eq!(att_net.fs_deny.len(), 1);
            assert_eq!(att_net.net_allow.len(), 1);
            assert_eq!(EffectCapBridge::check_policy_permits(EffectSet::NET, &att_net), Ok(()));
            assert_eq!(EffectCapBridge::check_policy_permits(EffectSet::FS, &att_net), Err(EffectSet::FS));
            att_net.free(alloc);

            // Legacy compute-only rows grant zero FS/Net fds.
            let compute = EffectSet::ALLOC
                .union(EffectSet::DIVERGE)
                .union(EffectSet::BLOCK)
                .union(EffectSet::SUSPEND)
                .union(EffectSet::STATE);
            let Ok(att_compute) = EffectCapBridge::attenuate_policy(compute, &parent, alloc) else {
                panic!("attenuate compute failed");
            };
            assert!(att_compute.fs_allow.is_empty());
            assert!(att_compute.net_allow.is_empty());
            assert_eq!(att_compute.limits.max_open_fds, 0);
            assert!(att_compute.allow_monotonic_clock);
            assert!(att_compute.allow_deterministic_rng);
            att_compute.free(alloc);

            parent.free(alloc);
        });
    }
}
