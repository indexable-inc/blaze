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
use blaze_cap::{CapError, CapabilityPolicy, ResourceLimits};
#[cfg(feature = "cap")]
use blaze_own::BrandedAlloc;
use blaze_ty::effect_ty::EffectSet;

use crate::check::Declared;

/// An effect attribute the reader could not take.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum MarkError {
    /// `#[blaze::expect]` or `#[blaze::expect = ..]`: the row is a parenthesized list.
    ExpectNeedsList,
    /// A word in `expect(..)` or `! {..}` that is none of `panic`, `alloc`, `block`, `diverge`,
    /// `state`, `suspend`, `device`, `convergent`, `fs`, `net` (`pure` is a bound, not a word:
    /// write `pure fn` or `#[blaze::pure]`).
    UnknownWord,
    /// A word listed twice in one `expect(..)` or `! {..}`.
    RepeatedWord,
    /// Two `expect(..)` on one item.
    ExpectTwice,
    /// `#[blaze::pure(..)]` (or `noalloc`, `nopanic`, `nonblocking` with arguments or a value):
    /// a bound mark is a bare path.
    MarkWithArgs,
    /// `expect(..)` and a bound on one item: the exact row already says everything the bound
    /// does, or contradicts it.
    ExactWithBound,
    /// `#[blaze::expect(device, ..)]` also lists a host-only effect (`alloc`, `block`, `suspend`,
    /// `fs`, `net`).
    DeviceHostEffect,
    /// `pure fn` combined with a non-empty effect row `! {..}` or polymorphic row `! E`.
    PureWithEffects,
}

impl MarkError {
    const ALL: [MarkError; 8] = [
        MarkError::ExpectNeedsList,
        MarkError::UnknownWord,
        MarkError::RepeatedWord,
        MarkError::ExpectTwice,
        MarkError::MarkWithArgs,
        MarkError::ExactWithBound,
        MarkError::DeviceHostEffect,
        MarkError::PureWithEffects,
    ];

    /// Its byte in the head record (`1..=8`).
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
        }
    }

    fn of_code(code: u8) -> Option<MarkError> {
        MarkError::ALL.iter().copied().find(|e| e.code() == code)
    }
}

impl fmt::Display for MarkError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            MarkError::ExpectNeedsList => "`#[blaze::expect]` takes a parenthesized list of effect words: `#[blaze::expect(alloc, panic)]`",
            MarkError::UnknownWord => "`#[blaze::expect(..)]` / `! {..}` names a word that is none of `panic`, `alloc`, `block`, `diverge`, `state`, `suspend`, `device`, `convergent`, `fs`, `net`",
            MarkError::RepeatedWord => "`#[blaze::expect(..)]` / `! {..}` lists one word twice",
            MarkError::ExpectTwice => "two `#[blaze::expect(..)]` on one item",
            MarkError::MarkWithArgs => "`#[blaze::pure]`, `noalloc`, `nopanic` and `nonblocking` take no arguments other than `(trusted = \"<reason>\")`",
            MarkError::ExactWithBound => "`#[blaze::expect(..)]` beside `pure`, `noalloc`, `nopanic` or `nonblocking`: the exact row says it all; keep one",
            MarkError::DeviceHostEffect => "`#[blaze::expect(device, ..)]` forbids host-only effects (`alloc`, `block`, `suspend`, `fs`, `net`)",
            MarkError::PureWithEffects => "`pure fn` forbids a non-empty or polymorphic effect row `! {..}`",
        })
    }
}

/// What an item declares of its effects, as its head keeps it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ItemRow {
    /// No effect attribute: the check asks nothing of it.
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

impl Default for MarksReader {
    fn default() -> Self {
        MarksReader::new()
    }
}

impl MarksReader {
    pub const fn new() -> MarksReader {
        MarksReader {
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

    /// Records a 2040 `! {Alloc, Fs, Net, Panic}` / `! {}` / `! E` signature effect row
    /// (`head::EFFECT_ROW`).
    pub fn read_sig_effect_row(&mut self, concrete: EffectSet, has_row_var: bool) {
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
        if !has_row_var {
            self.sig_row = Some(match self.sig_row {
                Some(prev) => prev.intersection(concrete),
                None => concrete,
            });
        }
    }

    /// Records a named error discovered while decoding a signature effect row (`! {..}`).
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
        if self.error.is_none_or(|prior| e.code() < prior.code()) {
            self.error = Some(e);
        }
    }

    /// What the attributes and signature effect clauses read declare.
    pub fn finish(self) -> ItemRow {
        if let Some(e) = self.error {
            return ItemRow::Malformed(e);
        }
        let attr_bound = Declared::from_marks(self.pure, self.noalloc, self.nopanic, self.nonblocking);
        let sig_bound = if self.sig_pure {
            Some(EffectSet::PURE)
        } else {
            self.sig_row
        };
        let combined_bound = match (attr_bound, sig_bound) {
            (Some(Declared::Bound(a)), Some(s)) => Some(Declared::Bound(a.intersection(s))),
            (Some(b), None) => Some(b),
            (None, Some(s)) => Some(Declared::Bound(s)),
            (Some(Declared::Exact(a)), Some(s)) => Some(Declared::Bound(a.intersection(s))),
            (None, None) => None,
        };
        match (self.exact, combined_bound) {
            (Some(_), Some(_)) => ItemRow::Malformed(MarkError::ExactWithBound),
            (Some(row), None) => ItemRow::Declared(Declared::Exact(row)),
            (None, Some(Declared::Bound(b))) if !self.trusted.is_pure() => {
                ItemRow::Trusted { bound: b, trusted: self.trusted.difference(b) }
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

/// Bridge between unified compiler [`EffectSet`] rows (`{Alloc, Fs, Net, Panic, Block, Diverge,
/// State, Suspend}`) and `blaze-cap`'s [`CapabilityPolicy`].
///
/// Enforces that an empty effect row (`∅` / `pure fn`) maps directly to
/// [`CapabilityPolicy::pure_dependency()`] (zero filesystem, zero network, zero stdio/clock/RNG,
/// `max_open_fds = 0`), while non-empty rows monotonically attenuate a parent policy to only the
/// capability domains declared in the effect row.
#[cfg(feature = "cap")]
pub struct EffectCapBridge;

#[cfg(feature = "cap")]
impl EffectCapBridge {
    /// Classifies `effects` into an [`EffectCapSummary`].
    #[inline]
    pub const fn summary(effects: EffectSet) -> EffectCapSummary {
        EffectCapSummary::of(effects)
    }

    /// Computes the quantitative [`ResourceLimits`] associated with an [`EffectSet`] without
    /// constructing a linear [`CapabilityPolicy`].
    #[inline]
    pub const fn limits_for_row(effects: EffectSet) -> ResourceLimits {
        if effects.is_pure() {
            return ResourceLimits::pure_dependency();
        }
        let s = EffectCapSummary::of(effects);
        let pure_limits = ResourceLimits::pure_dependency();
        let dev_limits = ResourceLimits::workspace_dev_default();
        ResourceLimits {
            max_memory_bytes: if s.needs_alloc {
                dev_limits.max_memory_bytes
            } else {
                pure_limits.max_memory_bytes
            },
            max_fuel: if s.may_diverge {
                dev_limits.max_fuel
            } else {
                pure_limits.max_fuel
            },
            max_open_fds: if s.needs_fs || s.needs_net {
                dev_limits.max_open_fds
            } else {
                0
            },
        }
    }

    /// Synthesizes a standalone [`CapabilityPolicy`] directly from an [`EffectSet`].
    ///
    /// - Empty row (`EffectSet::PURE` / `pure fn`) maps directly to
    ///   [`CapabilityPolicy::pure_dependency()`].
    /// - Capability effects (`FS`, `NET`) enable `max_open_fds` and `allow_stdio` while keeping
    ///   `allow_all = false` and `enforce_builtin_denies = true` (explicit path/host rules must
    ///   still be supplied or inherited via [`Self::attenuate_policy`]).
    /// - `ALLOC` raises memory headroom from the pure 64 MiB budget to the dev ceiling;
    ///   `DIVERGE` raises fuel headroom; `BLOCK | SUSPEND` enables monotonic clock reads.
    pub const fn policy_for_row<'id>(effects: EffectSet) -> CapabilityPolicy<'id> {
        let mut policy = CapabilityPolicy::pure_dependency();
        if effects.is_pure() {
            return policy;
        }
        let s = EffectCapSummary::of(effects);
        policy.allow_stdio = s.needs_fs || s.needs_net;
        policy.allow_monotonic_clock = s.may_block || s.may_suspend;
        policy.limits = Self::limits_for_row(effects);
        policy
    }

    /// Monotonically attenuates `parent` down to the exact capability domains permitted by
    /// `effects`:
    /// - `EffectSet::PURE` (`∅` / `pure fn`) grants no capabilities and caps the parent's
    ///   limits at the pure budget without allocating.
    /// - `fs_allow` rules are inherited from `parent` iff `effects.contains(EffectSet::FS)`.
    /// - `net_allow` rules are inherited from `parent` iff `effects.contains(EffectSet::NET)`.
    /// - Nonempty rows preserve explicit deny rules. Pure rows deny all access already.
    /// - Resource limits are component-wise attenuated against `parent.limits`.
    pub fn attenuate_policy<'id, A: Allocator>(
        effects: EffectSet,
        parent: &CapabilityPolicy<'id>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<CapabilityPolicy<'id>, CapError> {
        let mut out = CapabilityPolicy::pure_dependency();
        out.limits = Self::limits_for_row(effects).attenuate(parent.limits);
        if effects.is_pure() {
            return Ok(out);
        }
        let s = EffectCapSummary::of(effects);
        out.allow_stdio = parent.allow_stdio && (s.needs_fs || s.needs_net);
        out.allow_monotonic_clock = parent.allow_monotonic_clock && (s.may_block || s.may_suspend);
        out.allow_deterministic_rng = parent.allow_deterministic_rng && s.uses_state;

        let copy_res = (|| -> Result<(), CapError> {
            if s.needs_fs {
                out.fs_allow.try_extend_from_slice(alloc, parent.fs_allow.as_slice())?;
            }
            out.fs_deny.try_extend_from_slice(alloc, parent.fs_deny.as_slice())?;
            if s.needs_net {
                out.net_allow.try_extend_from_slice(alloc, parent.net_allow.as_slice())?;
            }
            out.net_deny.try_extend_from_slice(alloc, parent.net_deny.as_slice())?;
            out.env_deny.try_extend_from_slice(alloc, parent.env_deny.as_slice())?;
            out.proc_deny.try_extend_from_slice(alloc, parent.proc_deny.as_slice())?;
            Ok(())
        })();
        match copy_res {
            Ok(()) => Ok(out),
            Err(err) => {
                out.free(alloc);
                Err(err)
            }
        }
    }

    /// Checks whether `policy` permits every capability-effect domain required by `effects`,
    /// returning `Err(denied)` naming the exact unsatisfied effect bits (`FS`, `NET`, `ALLOC`).
    pub fn check_policy_permits(
        effects: EffectSet,
        policy: &CapabilityPolicy<'_>,
    ) -> Result<(), EffectSet> {
        let mut missing = EffectSet::PURE;
        if effects.contains(EffectSet::FS) && !policy.allow_all && policy.fs_allow.is_empty() {
            missing = missing.union(EffectSet::FS);
        }
        if effects.contains(EffectSet::NET) && !policy.allow_all && policy.net_allow.is_empty() {
            missing = missing.union(EffectSet::NET);
        }
        if effects.contains(EffectSet::ALLOC) && policy.limits.max_memory_bytes == 0 {
            missing = missing.union(EffectSet::ALLOC);
        }
        if missing.is_pure() { Ok(()) } else { Err(missing) }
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
    key.trim() == "trusted" && is_nonempty_quoted_str(val.trim())
}

/// Whether `s` is a single well-formed double-quoted string literal with at least one
/// non-whitespace character (matching `front2/fn_attrs.rs`).
fn is_nonempty_quoted_str(s: &str) -> bool {
    let bytes = s.as_bytes();
    if bytes.len() < 2 || bytes[0] != b'"' {
        return false;
    }
    let mut i = 1usize;
    let mut has_non_ws = false;
    while i < bytes.len() {
        match bytes[i] {
            b'\\' => {
                i += 1;
                if i >= bytes.len() {
                    return false;
                }
                has_non_ws = true;
                i += 1;
            }
            b'"' => return i + 1 == bytes.len() && has_non_ws,
            b => {
                if !b.is_ascii_whitespace() {
                    has_non_ws = true;
                }
                i += 1;
            }
        }
    }
    false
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
    use super::*;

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

    /// `EffectCapBridge` maps `∅` / `pure fn` directly to `CapabilityPolicy::pure_dependency()`
    /// and attenuates parent FS/Net/Alloc/Diverge/Block/Suspend policies monotonically.
    #[cfg(feature = "cap")]
    #[test]
    fn effect_cap_bridge_maps_pure_and_attenuates_fs_net_policies() {
        use blaze_cap::{FixedHost, FsAccess, FsRule, HostPattern, NetKind, NetRule, PortRange};

        let heap = blaze_own::testing::heap();
        blaze_own::with_brand(|brand| {
            let alloc = BrandedAlloc::new(heap.alloc(), brand);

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
            pure_pol.free(&alloc);

            // 2. Build a parent policy with both FS and Net allow rules + explicit deny rules.
            let mut parent = CapabilityPolicy::remote_run_default();
            let Ok(fs_allow_rule) = FsRule::new(FsAccess::Read, "/workspace/data") else {
                panic!("valid fs allow rule");
            };
            assert!(parent.allow_fs(fs_allow_rule, &alloc).is_ok());
            let Ok(fs_deny_rule) = FsRule::new(FsAccess::ReadWrite, "/workspace/data/secret") else {
                panic!("valid fs deny rule");
            };
            assert!(parent.deny_fs(fs_deny_rule, &alloc).is_ok());
            let Ok(host) = FixedHost::from_host("api.example.com") else {
                panic!("valid host");
            };
            let net_rule = NetRule::new(NetKind::Connect, HostPattern::ExactHost(host), PortRange::single(443));
            assert!(parent.allow_net(net_rule, &alloc).is_ok());

            // Pure attenuation strips BOTH FS and Net rules and returns pure_dependency().
            let Ok(att_pure) = EffectCapBridge::attenuate_policy(EffectSet::PURE, &parent, &alloc) else {
                panic!("attenuate pure failed");
            };
            assert!(att_pure.is_pure_dependency());
            assert!(att_pure.fs_allow.is_empty());
            assert!(att_pure.net_allow.is_empty());
            att_pure.free(&alloc);

            // `! {Fs}` keeps FS allow + denies, strips Net allow.
            let Ok(att_fs) = EffectCapBridge::attenuate_policy(EffectSet::FS, &parent, &alloc) else {
                panic!("attenuate fs failed");
            };
            assert_eq!(att_fs.fs_allow.len(), 1);
            assert_eq!(att_fs.fs_deny.len(), 1);
            assert!(att_fs.net_allow.is_empty());
            assert_eq!(EffectCapBridge::check_policy_permits(EffectSet::FS, &att_fs), Ok(()));
            assert_eq!(EffectCapBridge::check_policy_permits(EffectSet::NET, &att_fs), Err(EffectSet::NET));
            att_fs.free(&alloc);

            // `! {Net}` keeps Net allow + denies, strips FS allow.
            let Ok(att_net) = EffectCapBridge::attenuate_policy(EffectSet::NET, &parent, &alloc) else {
                panic!("attenuate net failed");
            };
            assert!(att_net.fs_allow.is_empty());
            assert_eq!(att_net.fs_deny.len(), 1);
            assert_eq!(att_net.net_allow.len(), 1);
            assert_eq!(EffectCapBridge::check_policy_permits(EffectSet::NET, &att_net), Ok(()));
            assert_eq!(EffectCapBridge::check_policy_permits(EffectSet::FS, &att_net), Err(EffectSet::FS));
            att_net.free(&alloc);

            // `! {Alloc, Diverge, Block, Suspend, State}` grants zero FS/Net fds.
            let compute = EffectSet::ALLOC
                .union(EffectSet::DIVERGE)
                .union(EffectSet::BLOCK)
                .union(EffectSet::SUSPEND)
                .union(EffectSet::STATE);
            let Ok(att_compute) = EffectCapBridge::attenuate_policy(compute, &parent, &alloc) else {
                panic!("attenuate compute failed");
            };
            assert!(att_compute.fs_allow.is_empty());
            assert!(att_compute.net_allow.is_empty());
            assert_eq!(att_compute.limits.max_open_fds, 0);
            assert!(att_compute.allow_monotonic_clock);
            assert!(att_compute.allow_deterministic_rng);
            att_compute.free(&alloc);

            parent.free(&alloc);
        });
    }
}
