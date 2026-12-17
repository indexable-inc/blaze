//! First-Class Function-Type Effects & Effect Polymorphism (`blaze-ty::effect_ty`).
//!
//! Promotes Blaze's positive effect lists (`/ {panic, block, diverge}`,
//! `docs/plan/design/effects.md`) from item-only attributes into the function type system so
//! `fn()` pointers, closures, and `dyn Fn` trait objects carry exact effect sets and support
//! higher-order effect polymorphism without degrading to "may do anything".
//!
//! - [`EffectSet`]: seven intrinsic effects and three legacy capability bits
//!   packed into bits `11..21` of [`crate::FnHeader`] with zero size or ABI overhead
//!   (`FnHeader::RUST` stays `0`). `state` is the fifth word (docs/plan/design/effect-check.md):
//!   the function reads or writes mutable state it was not handed exclusively, decided on the body
//!   by one primitive (a shared pointer made mutable: what `UnsafeCell::get` is), a mutable or
//!   interior-mutable `static`, a thread-local, or a pointer made from an integer. A memo's
//!   compute must not have it. `suspend` is the sixth (D234): the function may suspend to a
//!   lexical effect handler / sans-IO driver. `device` (bit 6) marks GPU device execution, which
//!   forbids host `alloc`/`block`/`suspend`. `convergent` (bit 7) marks operations requiring
//!   uniform control flow at call sites (barriers, subgroup ops, fragment derivatives, implicit-LOD
//!   texture sampling) and propagates up the call graph.
//! - **Effect subtyping**: `e1 ⊆ e2` lets a pure `fn() / {}` coerce to `fn() / {suspend}`
//!   and rejects a suspending callback where `/ {}` is required.
//! - **Effect polymorphism**: [`EffectRow`] and multi-variable [`EffectRowSet`] model
//!   `/ {state | e1 | e2}` on higher-order functions and trait methods
//!   (`fn map<F: Fn(A) -> B / e>(f: F) / e`), removing `sync`/`async` function coloring
//!   across `bstd`.
//! - **Tail-resumptive specialization**: [`LoweringMode`] elides coroutine state-machine overhead
//!   (`PlainFn`) whenever an instantiated effect set omits `SUSPEND`, lowering to
//!   `MachineCoroutine` only when `SUSPEND` is present.

use core::cmp::Ordering;
use core::fmt;

use blaze_int::Cast;

use crate::tys::FnHeader;

/// 10-bit exact effect set for Blaze functions, fn pointers, and `dyn Fn` trait objects.
///
/// The packed representation retains legacy capability bits 1, 8 and 9. New signatures
/// declare capabilities via `using` and only carry intrinsic effects in the `/` row.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default, Debug)]
pub struct EffectSet(u16);

const _: () = assert!(core::mem::size_of::<EffectSet>() <= 2);

/// How many effect words there are: the bits of an [`EffectSet`], in [`EffectSet::WORDS`] order.
pub const EFFECT_BITS: usize = 10;

/// Number of intrinsic effects in a Blaze 2026.11 row.
pub const INTRINSIC_EFFECT_BITS: usize = 7;

impl EffectSet {
    /// Empty row (`/ {}`). Capability requirements are tracked separately.
    pub const PURE: EffectSet = EffectSet(0);
    /// May panic or abort (`panic`).
    pub const PANIC: EffectSet = EffectSet(1 << 0);
    /// Legacy compatibility bit for allocator access, superseded by `using alloc`.
    pub const ALLOC: EffectSet = EffectSet(1 << 1);
    /// May block the current thread (`block`).
    pub const BLOCK: EffectSet = EffectSet(1 << 2);
    /// May not return: unbounded loop or recursion (`diverge`).
    pub const DIVERGE: EffectSet = EffectSet(1 << 3);
    /// May read or write mutable state it was not handed exclusively (`state`): memory behind a
    /// shared reference made mutable (`Cell`, `RefCell`, atomics, locks: every one is
    /// `UnsafeCell`), a `static mut` or interior-mutable `static`, a thread-local, or memory at
    /// an address made from an integer. Writing through a `&mut` parameter, or through memory
    /// the function owns, is not it: the signature says so.
    pub const STATE: EffectSet = EffectSet(1 << 4);
    /// May suspend to a lexical algebraic effect handler / sans-IO driver (`suspend`).
    pub const SUSPEND: EffectSet = EffectSet(1 << 5);
    /// Executes on a GPU device (`device`): forbids host `alloc`, `block`, `suspend`, `fs`, `net`,
    /// host thread-locals/`static mut`, and unwinding.
    pub const DEVICE: EffectSet = EffectSet(1 << 6);
    /// Requires uniform control flow at every call site (`convergent`): workgroup barriers,
    /// subgroup ops, fragment derivatives, implicit-LOD texture sampling. Propagates up the call
    /// graph (`callee ⊆ caller`).
    pub const CONVERGENT: EffectSet = EffectSet(1 << 7);
    /// Legacy compatibility bit for filesystem access, superseded by `using fs`.
    pub const FS: EffectSet = EffectSet(1 << 8);
    /// Legacy compatibility bit for network access, superseded by `using net`.
    pub const NET: EffectSet = EffectSet(1 << 9);
    /// Number of entries in [`Self::INTRINSIC_WORDS`].
    pub const INTRINSIC_EFFECT_BITS: usize = INTRINSIC_EFFECT_BITS;
    /// Host effects expressible in an intrinsic row.
    pub const INTRINSIC_HOST_ALL: EffectSet =
        EffectSet(Self::PANIC.0 | Self::BLOCK.0 | Self::DIVERGE.0 | Self::STATE.0 | Self::SUSPEND.0);
    /// All intrinsic host and GPU effects.
    pub const INTRINSIC_MASK: EffectSet =
        EffectSet(Self::INTRINSIC_HOST_ALL.0 | Self::DEVICE.0 | Self::CONVERGENT.0);
    /// CTFE forbids every intrinsic effect. Capabilities are checked separately.
    pub const CTFE_FORBIDDEN: EffectSet = Self::INTRINSIC_MASK;
    /// All capability bits in the legacy packed representation.
    pub const CAPABILITY_MASK: EffectSet = EffectSet(Self::ALLOC.0 | Self::FS.0 | Self::NET.0);
    /// Implicit row for an unmarked Blaze 2026.11 function.
    pub const EDITION_2026_11_DEFAULT: EffectSet = Self::PURE;
    /// Unmarked host Rust `fn()` default: every host effect (`panic | alloc | block | diverge |
    /// state | suspend | fs | net`), excluding `device` and `convergent` so unmarked host code
    /// cannot accidentally claim GPU device execution or require convergent call sites.
    pub const HOST_ALL: EffectSet = EffectSet(0b11_0011_1111);
    /// Host-only effects forbidden inside `device` execution (`alloc | block | suspend | fs | net`).
    pub const DEVICE_FORBIDDEN: EffectSet =
        EffectSet(Self::ALLOC.0 | Self::BLOCK.0 | Self::SUSPEND.0 | Self::FS.0 | Self::NET.0);
    /// Host-domain effects permitted on a GPU/compute device in strict no-panic mode (`/ {}`).
    pub const DEVICE_STRICT: EffectSet = EffectSet::PURE;
    /// Host-domain effects permitted on a GPU/compute device in trap-on-panic mode
    /// (`/ {panic}`).
    pub const DEVICE_TRAPPING: EffectSet = EffectSet::PANIC;
    /// All 10 effect bits (`0x03ff`), spanning both host effects ([`Self::HOST_ALL`]) and GPU
    /// device effects (`DEVICE | CONVERGENT`).
    ///
    /// Strictly for bitmask-domain invariants and property tests covering every bit of the packed
    /// 10-bit set. Host semantics must always use [`Self::HOST_ALL`] so `DEVICE | CONVERGENT` is
    /// never silently injected into host code.
    pub const ALL_HOST_AND_DEVICE: EffectSet = EffectSet(0x03ff);
    /// What legacy `#[blaze::pure]` allows (on a fn item, in a `Fn*` bound, a fn pointer or a
    /// `dyn Fn` type): `panic`, `alloc` and `diverge`, never `state`, `block`, `suspend`, `fs`,
    /// or `net` (D227). Strict `pure fn` (`sig::PURE` / `/ {}`) requires [`EffectSet::PURE`] (`∅`).
    pub const PURE_BOUND: EffectSet = EffectSet(0b00_0000_1011);

    /// Each packed word with its bit in legacy bit order.
    pub const WORDS: [(&'static str, EffectSet); EFFECT_BITS] = [
        ("panic", Self::PANIC),
        ("alloc", Self::ALLOC),
        ("block", Self::BLOCK),
        ("diverge", Self::DIVERGE),
        ("state", Self::STATE),
        ("suspend", Self::SUSPEND),
        ("device", Self::DEVICE),
        ("convergent", Self::CONVERGENT),
        ("fs", Self::FS),
        ("net", Self::NET),
    ];

    /// Intrinsic words in canonical bit order, skipping legacy capabilities.
    pub const INTRINSIC_WORDS: [(&'static str, EffectSet); INTRINSIC_EFFECT_BITS] = [
        Self::WORDS[0], Self::WORDS[2], Self::WORDS[3], Self::WORDS[4],
        Self::WORDS[5], Self::WORDS[6], Self::WORDS[7],
    ];

    /// Project a packed row onto the intrinsic effect domain.
    pub const fn intrinsic_only(self) -> EffectSet {
        self.intersection(Self::INTRINSIC_MASK)
    }

    /// Exact intrinsic effects to report in a CTFE refusal.
    #[inline]
    pub const fn ctfe_blocking_effects(self) -> EffectSet {
        self.intersection(Self::CTFE_FORBIDDEN)
    }

    /// Whether the intrinsic row permits CTFE, independent of capabilities.
    #[inline]
    pub const fn is_ctfe_eligible(self) -> bool {
        self.ctfe_blocking_effects().is_pure()
    }

    /// Extract the legacy capability obligations from a packed row.
    pub const fn capability_bits(self) -> EffectSet {
        self.intersection(Self::CAPABILITY_MASK)
    }

    /// Whether the intrinsic row is empty, independent of capabilities.
    pub const fn is_pure_intrinsic(self) -> bool {
        self.intrinsic_only().is_pure()
    }

    /// Whether a packed row includes any legacy capability obligations.
    pub const fn has_legacy_capability_bits(self) -> bool {
        !self.capability_bits().is_pure()
    }

    /// Parse only intrinsic names, in lowercase or PascalCase.
    pub fn from_intrinsic_word(word: &str) -> Option<EffectSet> {
        Self::from_row_word(word).filter(|bit| !bit.has_legacy_capability_bits())
    }

    /// Constructs an [`EffectSet`] from its 10 bits.
    #[inline]
    pub const fn from_bits(bits: u16) -> EffectSet {
        EffectSet(bits & Self::ALL_HOST_AND_DEVICE.0)
    }

    /// Raw 10-bit mask (`0..=1023`).
    #[inline]
    pub const fn bits(self) -> u16 {
        self.0
    }

    /// The one-word set of bit `index` (`0..EFFECT_BITS`, [`Self::WORDS`] order); `None` past it.
    #[inline]
    pub const fn bit(index: usize) -> Option<EffectSet> {
        if index < EFFECT_BITS { Some(Self::WORDS[index].1) } else { None }
    }

    /// The lowest word of this set, as its [`Self::WORDS`] index; `None` for the empty set.
    #[inline]
    pub const fn first(self) -> Option<usize> {
        if self.0 == 0 { None } else { Some(Cast::<u32, usize>::widen(self.0.trailing_zeros())) }
    }

    /// Parses one Blaze effect keyword (`"panic"`, `"alloc"`, `"block"`, `"diverge"`, `"state"`,
    /// `"suspend"`, `"device"`, `"convergent"`, `"fs"`, `"net"`).
    pub fn from_word(word: &str) -> Option<EffectSet> {
        Self::WORDS.iter().find(|(w, _)| *w == word).map(|(_, set)| *set)
    }

    /// Parses one legacy row entry in either PascalCase (`Alloc`, `Fs`, `Net`, `Panic`) or
    /// lowercase (`alloc`, `fs`, `net`, `panic`) spelling.
    pub fn from_row_word(word: &str) -> Option<EffectSet> {
        match word {
            "panic" | "Panic" => Some(Self::PANIC),
            "alloc" | "Alloc" => Some(Self::ALLOC),
            "block" | "Block" => Some(Self::BLOCK),
            "diverge" | "Diverge" => Some(Self::DIVERGE),
            "state" | "State" => Some(Self::STATE),
            "suspend" | "Suspend" => Some(Self::SUSPEND),
            "device" | "Device" => Some(Self::DEVICE),
            "convergent" | "Convergent" => Some(Self::CONVERGENT),
            "fs" | "Fs" => Some(Self::FS),
            "net" | "Net" => Some(Self::NET),
            _ => None,
        }
    }

    /// Returns `true` iff this set has no effects (`/ {}`).
    #[inline]
    pub const fn is_pure(self) -> bool {
        self.0 == 0
    }

    /// Returns `true` iff every bit of `flag` is present in `self`.
    #[inline]
    pub const fn contains(self, flag: EffectSet) -> bool {
        (self.0 & flag.0) == flag.0
    }

    /// Returns the host-only effects (`alloc | block | suspend`) forbidden when `DEVICE` is set,
    /// or [`EffectSet::PURE`] when `DEVICE` is not set or no forbidden bits are present.
    #[inline]
    pub const fn device_violations(self) -> EffectSet {
        if self.contains(Self::DEVICE) { self.intersection(Self::DEVICE_FORBIDDEN) } else { Self::PURE }
    }

    /// Returns `true` iff `self` contains no effects forbidden for GPU/compute device execution
    /// under `mode` (see [`check_device_eligible`]).
    #[inline]
    pub const fn is_device_eligible(self, mode: DeviceMode) -> bool {
        matches!(check_device_eligible(self, mode), Ok(_))
    }

    /// Set union (`self ∪ other`).
    #[inline]
    pub const fn union(self, other: EffectSet) -> EffectSet {
        EffectSet(self.0 | other.0)
    }

    /// Set intersection (`self ∩ other`).
    #[inline]
    pub const fn intersection(self, other: EffectSet) -> EffectSet {
        EffectSet(self.0 & other.0)
    }

    /// Set difference (`self \ other`): bits in `self` not in `other`.
    #[inline]
    pub const fn difference(self, other: EffectSet) -> EffectSet {
        EffectSet(self.0 & !other.0)
    }

    /// Effect subtyping (`self ⊆ allowed`): a function with `self` may be called or coerced where
    /// `allowed` is permitted.
    #[inline]
    pub const fn is_subset_of(self, allowed: EffectSet) -> bool {
        (self.0 & !allowed.0) == 0
    }

    fn emit_words(self, mut emit: impl FnMut(&str)) {
        let mut first = true;
        for (word, one) in Self::WORDS {
            if self.contains(one) {
                if !first {
                    emit(", ");
                }
                emit(word);
                first = false;
            }
        }
    }

    /// Emit a canonical slash row in [`Self::WORDS`] order without allocating.
    pub fn emit_canonical(self, mut emit: impl FnMut(&str)) {
        emit("/ {");
        self.emit_words(&mut emit);
        emit("}");
    }

    /// Write a canonical slash row, including `/ {}` for the empty set.
    pub fn write_canonical(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.write_row(&[], f)
    }

    fn write_row(self, vars: &[EffectVar], f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let [EffectVar(id)] = vars && self.is_pure() {
            return write!(f, "/ e{id}");
        }
        f.write_str("/ {")?;
        let mut result = Ok(());
        self.emit_words(|s| result = result.and_then(|()| f.write_str(s)));
        result?;
        for (index, EffectVar(id)) in vars.iter().enumerate() {
            if index != 0 || !self.is_pure() {
                f.write_str(" | ")?;
            }
            write!(f, "e{id}")?;
        }
        f.write_str("}")
    }
}

impl fmt::Display for EffectSet {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.write_canonical(f)
    }
}

/// Polymorphic effect variable (`e`) on a higher-order function or trait signature.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct EffectVar(pub u32);

/// An effect row on a function signature or callback bound: either a concrete [`EffectSet`] or a
/// polymorphic row `base | var` (`fn map<F: Fn(A) -> B / e0>(f: F) / {state | e0}`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum EffectRow {
    /// Fixed concrete effect set (`/ {state}`).
    Concrete(EffectSet),
    /// Polymorphic row: fixed `base` effects plus caller-supplied effect variable `var`.
    Poly { base: EffectSet, var: EffectVar },
}

impl fmt::Display for EffectRow {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::Concrete(set) => set.write_canonical(f),
            Self::Poly { base, var } => base.write_row(&[var], f),
        }
    }
}

impl EffectRow {
    /// Pure concrete row (`/ {}`).
    pub const PURE: EffectRow = EffectRow::Concrete(EffectSet::PURE);

    /// Fixed concrete row.
    #[inline]
    pub const fn concrete(set: EffectSet) -> Self {
        Self::Concrete(set)
    }

    /// Polymorphic row `base | var`.
    #[inline]
    pub const fn poly(base: EffectSet, var: EffectVar) -> Self {
        Self::Poly { base, var }
    }

    /// Fixed base effects always present regardless of variable instantiation.
    #[inline]
    pub const fn base(self) -> EffectSet {
        match self {
            Self::Concrete(s) | Self::Poly { base: s, .. } => s,
        }
    }

    /// Instantiates `var` with `arg` to produce a concrete [`EffectSet`].
    #[inline]
    pub const fn instantiate(self, target: EffectVar, arg: EffectSet) -> Self {
        match self {
            Self::Concrete(s) => Self::Concrete(s),
            Self::Poly { base, var } if var.0 == target.0 => Self::Concrete(base.union(arg)),
            other @ Self::Poly { .. } => other,
        }
    }

    /// Resolves this row to a concrete [`EffectSet`] given a binding for any effect variable.
    #[inline]
    pub fn resolve(self, lookup: impl FnOnce(EffectVar) -> EffectSet) -> EffectSet {
        match self {
            Self::Concrete(s) => s,
            Self::Poly { base, var } => base.union(lookup(var)),
        }
    }

    /// Checks whether `self` is guaranteed to be a sub-effect of `allowed` for all instantiations
    /// of any free effect variables.
    #[inline]
    pub const fn is_subrow_of(self, allowed: EffectRow) -> bool {
        match (self, allowed) {
            (Self::Concrete(a), Self::Concrete(b)) => a.is_subset_of(b),
            (Self::Concrete(a), Self::Poly { base, .. }) => a.is_subset_of(base),
            (Self::Poly { base: a, var: va }, Self::Poly { base: b, var: vb }) => {
                b.bits() == EffectSet::ALL_HOST_AND_DEVICE.bits()
                    || (va.0 == vb.0 && a.is_subset_of(b))
            }
            (Self::Poly { .. }, Self::Concrete(b)) => b.bits() == EffectSet::ALL_HOST_AND_DEVICE.bits(),
        }
    }

    /// Determines the lowering mode if already fixed by `self`:
    /// - `Some(LoweringMode::MachineCoroutine)` when `SUSPEND` is already in `base` (monotone:
    ///   instantiation can only add effects, never remove `SUSPEND`),
    /// - `Some(LoweringMode::PlainFn)` when concrete without `SUSPEND`,
    /// - `None` when still polymorphic over an uninstantiated variable without `SUSPEND` in `base`.
    #[inline]
    pub const fn lowering_mode(&self) -> Option<LoweringMode> {
        match *self {
            Self::Concrete(set) => Some(LoweringMode::for_effects(set)),
            Self::Poly { base, .. } => {
                if base.contains(EffectSet::SUSPEND) {
                    Some(LoweringMode::MachineCoroutine)
                } else {
                    None
                }
            }
        }
    }

    /// Instantiation can only add effects, so a blocking base rules out CTFE immediately.
    #[inline]
    pub const fn is_ctfe_eligible(self) -> Option<bool> {
        match self {
            Self::Concrete(set) => Some(set.is_ctfe_eligible()),
            Self::Poly { base, .. } => {
                if base.is_ctfe_eligible() {
                    None
                } else {
                    Some(false)
                }
            }
        }
    }

    /// Determines GPU/compute device eligibility if already fixed by `self`:
    /// - `Some(true)` when concrete and eligible under `mode`,
    /// - `Some(false)` when concrete and ineligible, OR when polymorphic with an ineligible `base`
    ///   (monotone: instantiating `var` can only add effects, never remove a forbidden base effect),
    /// - `None` when still polymorphic over an uninstantiated variable whose `base` is eligible.
    #[inline]
    pub const fn is_device_eligible(self, mode: DeviceMode) -> Option<bool> {
        match self {
            Self::Concrete(set) => Some(set.is_device_eligible(mode)),
            Self::Poly { base, .. } => {
                if base.is_device_eligible(mode) {
                    None
                } else {
                    Some(false)
                }
            }
        }
    }
}

/// Capture mode on the callable itself, encoded in the same order as ZIR.
/// An outer reference such as `&fn` leaves this mode unchanged.
#[repr(u8)]
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum CallableCapture {
    None = 0,
    Ref = 1,
    RefMut = 2,
    Move = 3,
}

impl CallableCapture {
    /// A shared borrow can use an exclusive borrow's permission. Ownership
    /// is separate, and a captureless function needs no environment at all.
    pub const fn compatible_with(self, expected: Self) -> bool {
        match self {
            Self::None => true,
            Self::Ref => matches!(expected, Self::Ref | Self::RefMut),
            Self::RefMut => matches!(expected, Self::RefMut),
            Self::Move => matches!(expected, Self::Move),
        }
    }
}

/// Capture and effect requirements for a callable with a given signature.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub struct CallableSpec {
    pub capture: CallableCapture,
    pub effects: EffectRow,
}

impl CallableSpec {
    /// Both the environment and the effect budget must admit this callable.
    pub const fn compatible_with(self, expected: Self) -> bool {
        self.capture.compatible_with(expected.capture) && self.effects.is_subrow_of(expected.effects)
    }
}

/// Monomorphization lowering strategy chosen from an instantiated effect set.
///
/// Higher-order functions whose instantiated effect set omits [`EffectSet::SUSPEND`] compile to a
/// plain direct function (`PlainFn`) with zero coroutine state-enum overhead; only instantiations
/// carrying `SUSPEND` lower to a resumable `blaze-machine` coroutine.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum LoweringMode {
    /// Direct non-suspending function: zero coroutine state-machine overhead.
    PlainFn,
    /// Resumable coroutine lowered through `blaze-machine` because execution may `suspend`.
    MachineCoroutine,
}

impl LoweringMode {
    /// Selects [`LoweringMode::PlainFn`] when `!set.contains(EffectSet::SUSPEND)` and
    /// [`LoweringMode::MachineCoroutine`] when `set.contains(EffectSet::SUSPEND)`.
    #[inline]
    pub const fn for_effects(set: EffectSet) -> Self {
        if set.contains(EffectSet::SUSPEND) {
            Self::MachineCoroutine
        } else {
            Self::PlainFn
        }
    }
}

/// Maximum distinct effect variables tracked inline in an [`EffectRowSet`] (zero heap allocation).
pub const MAX_ROW_VARS: usize = 4;
const _: () = assert!(MAX_ROW_VARS <= Cast::<u8, usize>::widen(u8::MAX));

/// Multi-variable polymorphic effect row (`base | e1 | e2 | ...`) stored inline with zero heap
/// allocation (`#![no_std]`).
///
/// Active variables occupy `vars[..var_count]` in strictly ascending [`EffectVar`] order, with
/// unused trailing slots zeroed (`EffectVar(0)`), so equality and hashing are canonical and
/// independent of union or instantiation order.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct EffectRowSet {
    vars: [EffectVar; MAX_ROW_VARS],
    var_count: u8,
    base: EffectSet,
}

impl fmt::Display for EffectRowSet {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.base.write_row(self.vars(), f)
    }
}

impl EffectRowSet {
    /// Pure concrete row set (`/ {}`).
    pub const PURE: EffectRowSet = Self::concrete(EffectSet::PURE);

    /// Fixed concrete row set with no polymorphic effect variables.
    #[inline]
    pub const fn concrete(base: EffectSet) -> Self {
        Self { vars: [EffectVar(0); MAX_ROW_VARS], var_count: 0, base }
    }

    /// Lifts a single-variable [`EffectRow`] into an [`EffectRowSet`].
    #[inline]
    pub const fn from_row(row: EffectRow) -> Self {
        match row {
            EffectRow::Concrete(base) => Self::concrete(base),
            EffectRow::Poly { base, var } => Self::poly(base, var),
        }
    }

    /// Single-variable polymorphic row set `base | var`.
    #[inline]
    pub const fn poly(base: EffectSet, var: EffectVar) -> Self {
        let mut vars = [EffectVar(0); MAX_ROW_VARS];
        vars[0] = var;
        Self { vars, var_count: 1, base }
    }

    /// Fixed base effects always present regardless of variable instantiation.
    #[inline]
    pub const fn base(self) -> EffectSet {
        self.base
    }

    /// Active unbound effect variables in canonical ascending order.
    #[inline]
    pub fn vars(&self) -> &[EffectVar] {
        &self.vars[..self.var_count()]
    }

    /// Number of active unbound effect variables.
    #[inline]
    pub fn var_count(self) -> usize {
        usize::from(self.var_count)
    }

    /// Combines two polymorphic effect rows (`self ∪ other`), deduplicating shared [`EffectVar`]s.
    ///
    /// Returns [`EffectPolyError::TooManyEffectVars`] if the union would hold more than
    /// [`MAX_ROW_VARS`] distinct unbound effect variables.
    pub fn union(self, other: EffectRowSet) -> Result<EffectRowSet, EffectPolyError> {
        let a = self.vars();
        let b = other.vars();
        let mut out = [EffectVar(0); MAX_ROW_VARS];
        let mut var_count = 0u8;
        let mut i = 0usize;
        let mut j = 0usize;

        while i < a.len() || j < b.len() {
            let next = match (a.get(i), b.get(j)) {
                (Some(&va), Some(&vb)) => match va.cmp(&vb) {
                    Ordering::Less => {
                        i += 1;
                        va
                    }
                    Ordering::Greater => {
                        j += 1;
                        vb
                    }
                    Ordering::Equal => {
                        i += 1;
                        j += 1;
                        va
                    }
                },
                (Some(&va), None) => {
                    i += 1;
                    va
                }
                (None, Some(&vb)) => {
                    j += 1;
                    vb
                }
                (None, None) => break,
            };
            let Some(slot) = out.get_mut(usize::from(var_count)) else {
                return Err(EffectPolyError::TooManyEffectVars { max: MAX_ROW_VARS });
            };
            *slot = next;
            var_count += 1;
        }

        Ok(Self { vars: out, var_count, base: self.base.union(other.base) })
    }

    /// Instantiates a single effect variable `var` with concrete effects `arg`.
    #[inline]
    pub fn instantiate_one(self, var: EffectVar, arg: EffectSet) -> EffectRowSet {
        self.instantiate_all(|v| if v == var { Some(arg) } else { None })
    }

    /// Instantiates every effect variable for which `lookup` returns `Some(arg)`, merging its
    /// concrete effects into `base` and preserving any remaining unbound variables.
    pub fn instantiate_all(self, lookup: impl Fn(EffectVar) -> Option<EffectSet>) -> EffectRowSet {
        let mut base = self.base;
        let mut out = [EffectVar(0); MAX_ROW_VARS];
        let mut var_count = 0u8;
        for &v in self.vars() {
            if let Some(arg) = lookup(v) {
                base = base.union(arg);
            } else if let Some(slot) = out.get_mut(usize::from(var_count)) {
                *slot = v;
                var_count += 1;
            }
        }
        Self { vars: out, var_count, base }
    }

    /// Returns the concrete [`EffectSet`] iff no unbound effect variables remain (`var_count == 0`).
    #[inline]
    pub const fn as_concrete(self) -> Option<EffectSet> {
        if self.var_count == 0 {
            Some(self.base)
        } else {
            None
        }
    }

    /// Returns `true` if `SUSPEND` is already in `base` or an unbound effect variable may later be
    /// instantiated with `SUSPEND`.
    #[inline]
    pub const fn may_suspend(self) -> bool {
        self.base.contains(EffectSet::SUSPEND) || self.var_count > 0
    }

    /// Determines the lowering mode if already fixed by `self`:
    /// - `Some(LoweringMode::MachineCoroutine)` when `SUSPEND` is already in `base`,
    /// - `Some(LoweringMode::PlainFn)` when concrete (`var_count == 0`) without `SUSPEND`,
    /// - `None` when still polymorphic over an uninstantiated variable without `SUSPEND` in `base`.
    #[inline]
    pub const fn lowering_mode(&self) -> Option<LoweringMode> {
        if self.base.contains(EffectSet::SUSPEND) {
            Some(LoweringMode::MachineCoroutine)
        } else if self.var_count == 0 {
            Some(LoweringMode::PlainFn)
        } else {
            None
        }
    }
}

impl From<EffectRow> for EffectRowSet {
    #[inline]
    fn from(row: EffectRow) -> Self {
        Self::from_row(row)
    }
}

impl From<EffectSet> for EffectRowSet {
    #[inline]
    fn from(set: EffectSet) -> Self {
        Self::concrete(set)
    }
}

/// Errors produced by effect-polymorphic call specialization, multi-variable row unions, and
/// `dyn Fn` object-safety checking.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum EffectPolyError {
    /// Instantiated call or callback requires effects outside the caller's allowed `/` set.
    EffectExceedsAllowed { required: EffectSet, allowed: EffectSet },
    /// Suspending callbacks (`/ {suspend}`) cannot be erased behind unboxed `dyn Fn`; they
    /// must be statically monomorphized so `blaze-machine` can build their state machine.
    SuspendBehindDyn { callback_effects: EffectSet },
    /// A polymorphic effect variable remained unbound when specializing a call site.
    UnboundEffectVar(EffectVar),
    /// Combining polymorphic rows exceeded the inline capacity [`MAX_ROW_VARS`].
    TooManyEffectVars { max: usize },
}

impl fmt::Display for EffectPolyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            EffectPolyError::EffectExceedsAllowed { required, allowed } => {
                write!(f, "effect row {required} exceeds caller allowance {allowed}")
            }
            EffectPolyError::SuspendBehindDyn { callback_effects } => {
                write!(
                    f,
                    "cannot coerce suspending callback '{callback_effects}' to `dyn Fn`: `suspend` requires static monomorphization"
                )
            }
            EffectPolyError::UnboundEffectVar(EffectVar(id)) => {
                write!(f, "unbound polymorphic row `/ e{id}` at call site")
            }
            EffectPolyError::TooManyEffectVars { max } => {
                write!(f, "polymorphic effect row exceeds inline capacity of {max} distinct effect variables")
            }
        }
    }
}

/// Object-safety and effect-subtyping check for coercing a closure or function with `callback`
/// effects into a `dyn Fn(...) / {allowed}` trait object.
///
/// Suspending callbacks (`EffectSet::SUSPEND`) cannot be erased behind unboxed `dyn Fn` because
/// coroutine lowering requires static monomorphization; they are refused with
/// [`EffectPolyError::SuspendBehindDyn`]. Non-suspending callbacks must satisfy
/// `callback ⊆ allowed`.
pub const fn check_dyn_fn_effects(callback: EffectSet, allowed: EffectSet) -> Result<(), EffectPolyError> {
    if callback.contains(EffectSet::SUSPEND) {
        return Err(EffectPolyError::SuspendBehindDyn { callback_effects: callback });
    }
    if !callback.is_subset_of(allowed) {
        return Err(EffectPolyError::EffectExceedsAllowed { required: callback, allowed });
    }
    Ok(())
}

/// Instantiates a polymorphic callee's [`EffectRowSet`] at a call site using `bindings`, verifies
/// that no unbound effect variables remain and that `instantiated ⊆ caller_allowed`, and returns
/// the concrete instantiated [`EffectSet`] together with its specialized [`LoweringMode`].
pub fn specialize_call(
    sig_row: EffectRowSet,
    bindings: &[(EffectVar, EffectSet)],
    caller_allowed: EffectSet,
) -> Result<(EffectSet, LoweringMode), EffectPolyError> {
    let resolved = sig_row.instantiate_all(|var| {
        let mut combined: Option<EffectSet> = None;
        for &(bound_var, eff) in bindings {
            if bound_var == var {
                combined = Some(combined.map_or(eff, |acc| acc.union(eff)));
            }
        }
        combined
    });

    if let Some(&unbound) = resolved.vars().first() {
        return Err(EffectPolyError::UnboundEffectVar(unbound));
    }

    let instantiated = resolved.base();
    if !instantiated.is_subset_of(caller_allowed) {
        return Err(EffectPolyError::EffectExceedsAllowed { required: instantiated, allowed: caller_allowed });
    }

    Ok((instantiated, LoweringMode::for_effects(instantiated)))
}

/// Instantiates and checks a single-callback higher-order call (`EffectRow`) with `callback_effects`
/// against `caller_allowed`, returning the concrete [`EffectSet`] and specialized [`LoweringMode`].
pub fn check_higher_order_call(
    sig_row: EffectRow,
    callback_effects: EffectSet,
    caller_allowed: EffectSet,
) -> Result<(EffectSet, LoweringMode), EffectPolyError> {
    match sig_row {
        EffectRow::Concrete(base) => {
            // A fixed signature cannot grow to accommodate the invoked callback.
            if !callback_effects.is_subset_of(base) {
                return Err(EffectPolyError::EffectExceedsAllowed {
                    required: callback_effects,
                    allowed: base,
                });
            }
            specialize_call(EffectRowSet::concrete(base), &[], caller_allowed)
        }
        EffectRow::Poly { base, var } => {
            specialize_call(EffectRowSet::poly(base, var), &[(var, callback_effects)], caller_allowed)
        }
    }
}

/// Errors produced by exact effect checking and function-pointer / `dyn Fn` effect subtyping.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum EffectError {
    /// Body or callee performs effects missing from the declared `/` list.
    UndeclaredEffects { missing: EffectSet },
    /// Declared `/` list names effects the body is proved not to perform (stale mark).
    UnfulfilledEffects { extra: EffectSet },
    /// Coercing a `fn(...)` pointer or `dyn Fn` would drop required effect guarantees.
    FnPtrEffectMismatch { expected: EffectSet, found: EffectSet },
    /// Function pointer ABI, safety, or C-variadic flag disagrees.
    FnHeaderIncompatible,
}

impl fmt::Display for EffectError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            EffectError::UndeclaredEffects { missing } => {
                write!(f, "add {missing} or handle the undeclared effects")
            }
            EffectError::UnfulfilledEffects { extra } => {
                write!(f, "remove {extra} from the declared effects")
            }
            EffectError::FnPtrEffectMismatch { expected, found } => {
                write!(f, "function type effect mismatch: expected subset of '{expected}', found '{found}'")
            }
            EffectError::FnHeaderIncompatible => {
                write!(f, "incompatible function pointer header (ABI, safety, or variadics)")
            }
        }
    }
}

/// Enforces Blaze's exact positive-list rule on a function's own `/` declaration:
/// every actual effect must be declared, and every declared effect must actually occur.
pub const fn check_exact_effects(declared: EffectSet, actual: EffectSet) -> Result<(), EffectError> {
    let missing = actual.difference(declared);
    if !missing.is_pure() {
        return Err(EffectError::UndeclaredEffects { missing });
    }
    let extra = declared.difference(actual);
    if !extra.is_pure() {
        return Err(EffectError::UnfulfilledEffects { extra });
    }
    Ok(())
}

/// Checks whether a function pointer with header `src` can coerce to a function pointer with header
/// `dst`: ABI/variadics/bound_vars must match, safe may coerce to unsafe, and `src`'s effects must
/// be a subset of `dst`'s allowed effects (`fn() / {} <: fn() / {block}`).
pub const fn fn_ptr_coerces(src: FnHeader, dst: FnHeader) -> Result<(), EffectError> {
    if src.abi() != dst.abi()
        || src.c_variadic() != dst.c_variadic()
        || src.bound_vars() != dst.bound_vars()
        || (src.is_unsafe() && !dst.is_unsafe())
    {
        return Err(EffectError::FnHeaderIncompatible);
    }
    let src_eff = src.effective_effects();
    let dst_eff = dst.effective_effects();
    if !src_eff.is_subset_of(dst_eff) {
        return Err(EffectError::FnPtrEffectMismatch { expected: dst_eff, found: src_eff });
    }
    Ok(())
}

/// GPU/compute device execution mode governing which effects are permitted inside a device kernel
/// or device-callable function.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(u8)]
pub enum DeviceMode {
    /// Strict no-panic device execution: only [`EffectSet::DEVICE_STRICT`] (`PURE`) plus GPU
    /// domain markers (`DEVICE`, `CONVERGENT`) are permitted.
    StrictNoPanic = 0,
    /// Trapping device execution: panics lower to a device trap/abort
    /// ([`EffectSet::DEVICE_TRAPPING`], i.e. `PANIC`, plus `DEVICE` and `CONVERGENT`); host
    /// allocation, blocking, divergence, shared mutable host state, and suspension remain
    /// forbidden.
    TrapOnPanic = 1,
}

impl DeviceMode {
    /// Host-domain effect budget permitted by this device mode (`DEVICE_STRICT` or
    /// `DEVICE_TRAPPING`).
    #[inline]
    pub const fn allowed_effects(self) -> EffectSet {
        match self {
            Self::StrictNoPanic => EffectSet::DEVICE_STRICT,
            Self::TrapOnPanic => EffectSet::DEVICE_TRAPPING,
        }
    }

    /// Canonical display label for diagnostics.
    #[inline]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::StrictNoPanic => "strict-no-panic",
            Self::TrapOnPanic => "trap-on-panic",
        }
    }
}

impl fmt::Display for DeviceMode {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Reason why an [`EffectSet`] cannot be lowered for GPU/compute device execution under a given
/// [`DeviceMode`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct DeviceIneligibleReason {
    /// The device execution mode that rejected the function.
    pub mode: DeviceMode,
    /// Non-empty set of effects present in the function that are forbidden in `mode`.
    pub forbidden: EffectSet,
}

impl DeviceIneligibleReason {
    /// The device mode that was checked.
    #[inline]
    pub const fn mode(self) -> DeviceMode {
        self.mode
    }

    /// The non-empty subset of forbidden effects.
    #[inline]
    pub const fn forbidden(self) -> EffectSet {
        self.forbidden
    }

    /// Returns `true` iff the only violation was `PANIC` in [`DeviceMode::StrictNoPanic`] (i.e.
    /// the function would be eligible under [`DeviceMode::TrapOnPanic`]).
    #[inline]
    pub const fn is_panic_only_in_strict(self) -> bool {
        matches!(self.mode, DeviceMode::StrictNoPanic)
            && self.forbidden.bits() == EffectSet::PANIC.bits()
    }
}

impl fmt::Display for DeviceIneligibleReason {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_panic_only_in_strict() {
            write!(
                f,
                "effect '{}' is ineligible for {} device execution (panic forbidden in strict mode)",
                self.forbidden, self.mode
            )
        } else {
            write!(
                f,
                "effects '{}' are ineligible for {} device execution",
                self.forbidden, self.mode
            )
        }
    }
}

/// Proof token witnessing that a function's [`EffectSet`] has passed [`check_device_eligible`] for
/// a specific [`DeviceMode`] (`verify-once`, Rule 74).
///
/// The `mode` field is private so downstream device lowering passes can rely on a `DeviceProof`
/// without re-checking effect eligibility.
#[must_use]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct DeviceProof {
    mode: DeviceMode,
}

impl DeviceProof {
    /// The [`DeviceMode`] for which device eligibility was proved.
    #[inline]
    pub const fn mode(self) -> DeviceMode {
        self.mode
    }
}

/// Verifies that `effects` is eligible for GPU/compute device execution under `mode`, returning a
/// [`DeviceProof`] token on success or [`DeviceIneligibleReason`] naming every forbidden effect.
///
/// Permits `mode.allowed_effects()` (`PURE` for [`DeviceMode::StrictNoPanic`], `PANIC` for
/// [`DeviceMode::TrapOnPanic`]) together with GPU domain markers ([`EffectSet::DEVICE`] and
/// [`EffectSet::CONVERGENT`]). Forbids `ALLOC`, `BLOCK`, `DIVERGE`, `STATE`, `SUSPEND`, and (in
/// strict mode) `PANIC`.
#[inline]
pub const fn check_device_eligible(
    effects: EffectSet,
    mode: DeviceMode,
) -> Result<DeviceProof, DeviceIneligibleReason> {
    let allowed = mode.allowed_effects().union(EffectSet::DEVICE).union(EffectSet::CONVERGENT);
    let forbidden = effects.difference(allowed);
    if forbidden.is_pure() {
        Ok(DeviceProof { mode })
    } else {
        Err(DeviceIneligibleReason { mode, forbidden })
    }
}

/// Number of capability classes in the [`CapClassId`] hierarchy.
pub const CAP_CLASS_COUNT: usize = 11;

/// Tree-structured capability classifier node (Scala 3 Capless / OOPSLA '25 & '26).
///
/// Forms a finite rooted tree with decidable O(1) ancestor ([`Self::is_sub_class`]) and
/// disjointness ([`Self::is_disjoint`]) queries:
///
/// ```text
/// Root
/// ├── Io
/// │   ├── IoFs
/// │   └── IoNet
/// ├── Alloc
/// ├── NonPortable
/// │   ├── LocalRegion
/// │   └── ThreadLocal
/// ├── Control
/// ├── Clock
/// └── Rng
/// ```
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum CapClassId {
    /// Top universal capability class (subsumes every capability).
    Root = 0,
    /// Host/OS I/O capability domain.
    Io = 1,
    /// Filesystem I/O capability (`IoFs <: Io`).
    IoFs = 2,
    /// Network I/O capability (`IoNet <: Io`).
    IoNet = 3,
    /// Global/portable allocator capability (e.g. `Heap` / shared allocator).
    Alloc = 4,
    /// Lexical stack/frame bump-region capability (`LocalRegion <: NonPortable`).
    LocalRegion = 5,
    /// Thread-local state capability (`ThreadLocal <: NonPortable`).
    ThreadLocal = 6,
    /// Non-portable capability pinned to its originating thread/actor.
    NonPortable = 7,
    /// Lexical control / suspension capability (`.do` / algebraic handler).
    Control = 8,
    /// Wall/monotonic clock capability.
    Clock = 9,
    /// Entropy / random-number generator capability.
    Rng = 10,
}

impl CapClassId {
    /// All capability classes in discriminant order.
    pub const ALL: [CapClassId; CAP_CLASS_COUNT] = [
        Self::Root,
        Self::Io,
        Self::IoFs,
        Self::IoNet,
        Self::Alloc,
        Self::LocalRegion,
        Self::ThreadLocal,
        Self::NonPortable,
        Self::Control,
        Self::Clock,
        Self::Rng,
    ];

    /// Immediate parent in the capability classifier tree (`None` only for [`Self::Root`]).
    #[inline]
    pub const fn parent(self) -> Option<Self> {
        match self {
            Self::Root => None,
            Self::Io
            | Self::Alloc
            | Self::NonPortable
            | Self::Control
            | Self::Clock
            | Self::Rng => Some(Self::Root),
            Self::IoFs | Self::IoNet => Some(Self::Io),
            Self::LocalRegion | Self::ThreadLocal => Some(Self::NonPortable),
        }
    }

    /// Single-bit mask identifying this class within a 16-bit classifier mask.
    #[inline]
    pub const fn bit(self) -> u16 {
        match self {
            Self::Root => 1,
            Self::Io => 1 << 1,
            Self::IoFs => 1 << 2,
            Self::IoNet => 1 << 3,
            Self::Alloc => 1 << 4,
            Self::LocalRegion => 1 << 5,
            Self::ThreadLocal => 1 << 6,
            Self::NonPortable => 1 << 7,
            Self::Control => 1 << 8,
            Self::Clock => 1 << 9,
            Self::Rng => 1 << 10,
        }
    }

    /// Returns `true` iff `self` is equal to `ancestor` or strictly nested below `ancestor` in
    /// the capability classifier tree (`self <: ancestor`).
    #[inline]
    pub const fn is_sub_class(self, ancestor: Self) -> bool {
        let target = ancestor.bit();
        let mut cur = Some(self);
        while let Some(node) = cur {
            if node.bit() == target {
                return true;
            }
            cur = node.parent();
        }
        false
    }

    /// Returns `true` iff the subtrees of `self` and `other` have empty intersection (neither is
    /// an ancestor of the other).
    #[inline]
    pub const fn is_disjoint(self, other: Self) -> bool {
        !(self.is_sub_class(other) || other.is_sub_class(self))
    }

    /// Canonical display label for diagnostics.
    #[inline]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Root => "Root",
            Self::Io => "Io",
            Self::IoFs => "IoFs",
            Self::IoNet => "IoNet",
            Self::Alloc => "Alloc",
            Self::LocalRegion => "LocalRegion",
            Self::ThreadLocal => "ThreadLocal",
            Self::NonPortable => "NonPortable",
            Self::Control => "Control",
            Self::Clock => "Clock",
            Self::Rng => "Rng",
        }
    }
}

impl fmt::Display for CapClassId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Composable capability-classifier filter expression (`only[C]` / `except[C]`, union, intersect;
/// Scala 3 OOPSLA '25/'26).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum CapFilter {
    /// Admits every capability class.
    All,
    /// Admits only capabilities proven to lie within `class` (`cap.is_sub_class(class)`).
    Only(CapClassId),
    /// Admits only capabilities provably disjoint from `class` (`cap.is_disjoint(class)`).
    Except(CapClassId),
    /// Admits capabilities accepted by either classifier (`lhs ∪ rhs`).
    Union(CapClassifier, CapClassifier),
    /// Admits capabilities accepted by both classifiers (`lhs ∩ rhs`).
    Intersect(CapClassifier, CapClassifier),
}

impl CapFilter {
    /// Evaluates whether `self` admits capability class `cap`.
    #[inline]
    pub const fn admits(self, cap: CapClassId) -> bool {
        match self {
            Self::All => true,
            Self::Only(class) => cap.is_sub_class(class),
            Self::Except(class) => cap.is_disjoint(class),
            Self::Union(lhs, rhs) => lhs.admits(cap) || rhs.admits(cap),
            Self::Intersect(lhs, rhs) => lhs.admits(cap) && rhs.admits(cap),
        }
    }

    /// Compiles this filter expression into a canonical O(1) [`CapClassifier`].
    #[inline]
    pub const fn compile(self) -> CapClassifier {
        CapClassifier::from_filter(self)
    }
}

/// Canonical O(1) capability classifier compiled from [`CapFilter`] (`only[C]`, `except[C]`,
/// union, intersection) with zero heap allocation.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct CapClassifier {
    admitted: u16,
}

impl CapClassifier {
    const ALL_MASK: u16 = (1u16 << CAP_CLASS_COUNT) - 1;

    /// Admits every capability class (`CapFilter::All`).
    pub const ALL: Self = Self { admitted: Self::ALL_MASK };

    /// Admits no capability classes (`NoCapability` firewall, e.g. `fork()` boundary).
    pub const NONE: Self = Self { admitted: 0 };

    /// Capabilities permitted to cross `actors.spawn`:
    /// `except(LocalRegion) ∩ except(ThreadLocal) ∩ except(NonPortable)`.
    pub const ACTOR_SPAWN_SAFE: Self = Self::ALL
        .except(CapClassId::LocalRegion)
        .except(CapClassId::ThreadLocal)
        .except(CapClassId::NonPortable);

    /// Capabilities permitted inside pure sans-IO cores:
    /// `except(Io) ∩ except(Clock) ∩ except(Rng)`.
    pub const SANS_IO_PURE: Self = Self::ALL
        .except(CapClassId::Io)
        .except(CapClassId::Clock)
        .except(CapClassId::Rng);

    /// Compiles any [`CapFilter`] expression into its exact bitmask [`CapClassifier`].
    #[inline]
    pub const fn from_filter(filter: CapFilter) -> Self {
        let mut admitted: u16 = 0;
        let mut i = 0usize;
        while i < CAP_CLASS_COUNT {
            let class = CapClassId::ALL[i];
            if filter.admits(class) {
                admitted |= class.bit();
            }
            i += 1;
        }
        Self { admitted }
    }

    /// Returns `true` iff capability class `cap` is admitted by this classifier.
    #[inline]
    pub const fn admits(self, cap: CapClassId) -> bool {
        (self.admitted & cap.bit()) != 0
    }

    /// Refines `self` by intersecting with `only[class]`.
    #[inline]
    pub const fn only(self, class: CapClassId) -> Self {
        self.intersect(Self::from_filter(CapFilter::Only(class)))
    }

    /// Refines `self` by intersecting with `except[class]`.
    #[inline]
    pub const fn except(self, class: CapClassId) -> Self {
        self.intersect(Self::from_filter(CapFilter::Except(class)))
    }

    /// Classifier union (`self ∪ other`): admits any capability accepted by either classifier.
    #[inline]
    pub const fn union(self, other: Self) -> Self {
        Self { admitted: (self.admitted | other.admitted) & Self::ALL_MASK }
    }

    /// Classifier intersection (`self ∩ other`): admits only capabilities accepted by both.
    #[inline]
    pub const fn intersect(self, other: Self) -> Self {
        Self { admitted: self.admitted & other.admitted }
    }

    /// Raw admitted bitmask over [`CapClassId::ALL`].
    #[inline]
    pub const fn admitted_mask(self) -> u16 {
        self.admitted
    }

    /// Returns `true` iff this classifier admits zero capability classes.
    #[inline]
    pub const fn is_empty(self) -> bool {
        self.admitted == 0
    }

    /// Classifier subsumption (`self ⊆ other`).
    #[inline]
    pub const fn is_subset_of(self, other: Self) -> bool {
        (self.admitted & !other.admitted) == 0
    }
}

impl fmt::Display for CapClassifier {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("caps{")?;
        let mut first = true;
        for class in CapClassId::ALL {
            if self.admits(class) {
                if !first {
                    f.write_str(", ")?;
                }
                f.write_str(class.as_str())?;
                first = false;
            }
        }
        f.write_str("}")
    }
}

/// Maximum distinct reach-capability witnesses stored inline in an [`RcapSet`] (Rule 18).
pub const MAX_RCAPS: usize = 16;
const _: () = assert!(MAX_RCAPS <= Cast::<u8, usize>::widen(u8::MAX));

/// Capless Reach Capability (`x*`; Scala 3 OOPSLA '25/'26) witnessing a directly or existentially
/// captured capability reachable inside a generic container (`Vec<Box<dyn Fn>>`, iterators, or
/// closure environments) without explicit existential capture syntax.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct ReachCap {
    /// Identifier of the container, binding, or parameter through which this capability is
    /// reached (`0` for a direct capture).
    pub container_id: u32,
    /// Tree-structured capability class of the captured capability.
    pub class: CapClassId,
    /// `true` when witnessed existentially through a container/iterator (`x*`), `false` for a
    /// direct capture.
    pub existential: bool,
}

impl ReachCap {
    /// Constructs a [`ReachCap`] with all fields explicit.
    #[inline]
    pub const fn new(container_id: u32, class: CapClassId, existential: bool) -> Self {
        Self { container_id, class, existential }
    }

    /// Constructs a direct (non-existential) capability witness.
    #[inline]
    pub const fn direct(class: CapClassId) -> Self {
        Self { container_id: 0, class, existential: false }
    }

    /// Constructs an existential reach capability (`container_id*`) witnessing `class` captured
    /// inside a generic container or iterator.
    #[inline]
    pub const fn through_container(container_id: u32, class: CapClassId) -> Self {
        Self { container_id, class, existential: true }
    }
}

impl fmt::Display for ReachCap {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.existential {
            write!(f, "c{}*:{}", self.container_id, self.class)
        } else {
            write!(f, "{}", self.class)
        }
    }
}

/// Error produced by [`rcap_filter_check`] or [`RcapSet`] operations.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum CapClassifierError {
    /// A directly captured or existentially reachable capability violated `classifier`.
    DisallowedCapability {
        cap: ReachCap,
        classifier: CapClassifier,
    },
    /// Inserting into an [`RcapSet`] exceeded its inline capacity [`MAX_RCAPS`].
    TooManyReachCaps {
        max: usize,
    },
}

impl fmt::Display for CapClassifierError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::DisallowedCapability { cap, classifier } => {
                write!(f, "capability '{cap}' is not admitted by classifier '{classifier}'")
            }
            Self::TooManyReachCaps { max } => {
                write!(f, "reach capability set exceeded inline capacity of {max} entries")
            }
        }
    }
}

/// Canonical, zero-allocation inline set of Capless reach capabilities (`RcapSet`).
///
/// Entries in `caps[..len]` are kept sorted and deduplicated in ascending [`ReachCap`] order so
/// equality and hashing are canonical and order-independent.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct RcapSet {
    caps: [ReachCap; MAX_RCAPS],
    len: u8,
    class_mask: u16,
}

impl RcapSet {
    const SENTINEL: ReachCap = ReachCap::direct(CapClassId::Root);

    /// Empty reach-capability set (pure value capturing zero capabilities).
    pub const EMPTY: Self = Self {
        caps: [Self::SENTINEL; MAX_RCAPS],
        len: 0,
        class_mask: 0,
    };

    /// Singleton reach-capability set holding `cap`.
    #[inline]
    pub const fn single(cap: ReachCap) -> Self {
        let mut caps = [Self::SENTINEL; MAX_RCAPS];
        caps[0] = cap;
        Self { caps, len: 1, class_mask: cap.class.bit() }
    }

    /// Number of distinct [`ReachCap`] entries in this set.
    #[inline]
    pub const fn len(&self) -> usize {
        Cast::<u8, usize>::widen(self.len)
    }

    /// Returns `true` iff this set captures zero capabilities.
    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Bitmask of all [`CapClassId`]s present in this set.
    #[inline]
    pub const fn class_mask(&self) -> u16 {
        self.class_mask
    }

    /// Canonical sorted slice of [`ReachCap`] witnesses.
    #[inline]
    pub fn as_slice(&self) -> &[ReachCap] {
        &self.caps[..self.len()]
    }

    /// Returns `true` iff any witness in this set has class `class`.
    #[inline]
    pub const fn contains_class(&self, class: CapClassId) -> bool {
        (self.class_mask & class.bit()) != 0
    }

    /// Inserts `cap` maintaining canonical sorted, deduplicated order.
    pub fn insert(&mut self, cap: ReachCap) -> Result<(), CapClassifierError> {
        let cur_len = self.len();
        let active = self.as_slice();
        match active.binary_search(&cap) {
            Ok(_) => Ok(()),
            Err(pos) => {
                let Some(slots) = self.caps.get_mut(pos..=cur_len) else {
                    return Err(CapClassifierError::TooManyReachCaps { max: MAX_RCAPS });
                };
                let mut carried = cap;
                for slot in slots {
                    core::mem::swap(slot, &mut carried);
                }
                self.len += 1;
                self.class_mask |= cap.class.bit();
                Ok(())
            }
        }
    }

    /// Computes the canonical union (`self ∪ other`).
    pub fn union(&self, other: &Self) -> Result<Self, CapClassifierError> {
        let mut out = *self;
        for &cap in other.as_slice() {
            out.insert(cap)?;
        }
        Ok(out)
    }

    /// Lifts every captured capability in `self` into an existential reach capability
    /// (`container_id*`) witnessed through generic container `container_id` (e.g. placing a
    /// closure into `Vec<Box<dyn Fn>>` or wrapping an iterator).
    pub fn lift_through_container(&self, container_id: u32) -> Result<Self, CapClassifierError> {
        let mut out = Self::EMPTY;
        for &cap in self.as_slice() {
            out.insert(ReachCap::through_container(container_id, cap.class))?;
        }
        Ok(out)
    }

    /// Projects computational/capability bits of an [`EffectSet`] into an [`RcapSet`].
    pub const fn from_effects(effects: EffectSet) -> Self {
        let mut caps = [Self::SENTINEL; MAX_RCAPS];
        let mut len: u8 = 0;
        let mut class_mask: u16 = 0;
        // Insert in ascending `CapClassId` discriminant order
        // so the resulting `RcapSet` is immediately canonical with zero sorting needed.
        if effects.contains(EffectSet::FS) {
            caps[Cast::<u8, usize>::widen(len)] = ReachCap::direct(CapClassId::IoFs);
            len += 1;
            class_mask |= CapClassId::IoFs.bit();
        }
        if effects.contains(EffectSet::NET) {
            caps[Cast::<u8, usize>::widen(len)] = ReachCap::direct(CapClassId::IoNet);
            len += 1;
            class_mask |= CapClassId::IoNet.bit();
        }
        if effects.contains(EffectSet::ALLOC) {
            caps[Cast::<u8, usize>::widen(len)] = ReachCap::direct(CapClassId::Alloc);
            len += 1;
            class_mask |= CapClassId::Alloc.bit();
        }
        // STATE includes thread-local access. The effect alone cannot prove portability.
        if effects.contains(EffectSet::STATE) {
            caps[Cast::<u8, usize>::widen(len)] = ReachCap::direct(CapClassId::NonPortable);
            len += 1;
            class_mask |= CapClassId::NonPortable.bit();
        }
        if effects.contains(EffectSet::SUSPEND) {
            caps[Cast::<u8, usize>::widen(len)] = ReachCap::direct(CapClassId::Control);
            len += 1;
            class_mask |= CapClassId::Control.bit();
        }
        Self { caps, len, class_mask }
    }
}

impl Default for RcapSet {
    #[inline]
    fn default() -> Self {
        Self::EMPTY
    }
}

/// Verifies that every directly or existentially reachable capability in `rcaps` is admitted by
/// `classifier`, returning the first offending [`ReachCap`] in canonical order on failure.
#[inline]
pub const fn rcap_filter_check(
    rcaps: &RcapSet,
    classifier: &CapClassifier,
) -> Result<(), CapClassifierError> {
    let n = Cast::<u8, usize>::widen(rcaps.len);
    let mut i = 0usize;
    while i < n {
        let cap = rcaps.caps[i];
        if !classifier.admits(cap.class) {
            return Err(CapClassifierError::DisallowedCapability {
                cap,
                classifier: *classifier,
            });
        }
        i += 1;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use blaze_own::testing::heap;

    use super::{
        CallableCapture, CallableSpec, CapClassId, CapClassifier, CapClassifierError, CapFilter, DeviceMode,
        EffectError, EffectPolyError, EffectRow, EffectRowSet, EffectSet, EffectVar, FnHeader, LoweringMode,
        RcapSet, ReachCap,
        check_device_eligible, check_exact_effects, check_higher_order_call, fmt, fn_ptr_coerces, rcap_filter_check,
    };
    use crate::cx::TyCx;
    use crate::ids::{Ty, UintTy};
    use crate::print::{DefaultNames, Out, print};

    struct StrOut(blaze_own::FixedString<128>);
    impl Out for StrOut {
        fn str(&mut self, s: &str) {
            assert!(self.0.try_push_str(s).is_ok(), "printed function exceeds buffer");
        }
    }

    #[test]
    fn callable_capture_permissions() {
        use super::CallableCapture::{Move, None, Ref, RefMut};
        for (actual, allowed) in [
            (None, [true, true, true, true]),
            (Ref, [false, true, true, false]),
            (RefMut, [false, false, true, false]),
            (Move, [false, false, false, true]),
        ] {
            assert_eq!([None, Ref, RefMut, Move].map(|expected| actual.compatible_with(expected)), allowed);
        }
    }

    #[test]
    fn callable_checks_both_capture_and_effect_budget() {
        let expected = CallableSpec {
            capture: CallableCapture::RefMut,
            effects: EffectRow::poly(EffectSet::STATE, EffectVar(1)),
        };
        let actual = CallableSpec {
            capture: CallableCapture::Ref,
            effects: EffectRow::poly(EffectSet::PURE, EffectVar(1)),
        };
        assert!(actual.compatible_with(expected));
        let owned = CallableSpec { capture: CallableCapture::Move, ..actual };
        assert!(!owned.compatible_with(expected));
        let independent = CallableSpec { effects: EffectRow::poly(EffectSet::PURE, EffectVar(2)), ..actual };
        assert!(!independent.compatible_with(expected));
        let suspending = CallableSpec { effects: EffectRow::concrete(EffectSet::SUSPEND), ..actual };
        assert!(!suspending.compatible_with(expected));
    }

    #[test]
    fn fixed_callback_row_cannot_erase_effects_or_suspend() {
        for effect in [EffectSet::NET, EffectSet::SUSPEND] {
            assert_eq!(
                check_higher_order_call(EffectRow::PURE, effect, EffectSet::HOST_ALL),
                Err(EffectPolyError::EffectExceedsAllowed { required: effect, allowed: EffectSet::PURE })
            );
        }
        assert_eq!(
            check_higher_order_call(
                EffectRow::concrete(EffectSet::SUSPEND),
                EffectSet::SUSPEND,
                EffectSet::HOST_ALL,
            ),
            Ok((EffectSet::SUSPEND, LoweringMode::MachineCoroutine))
        );
    }

    #[test]
    fn top_base_covers_independent_row_variables() {
        let row = EffectRow::poly(EffectSet::PURE, EffectVar(1));
        assert!(row.is_subrow_of(EffectRow::poly(EffectSet::ALL_HOST_AND_DEVICE, EffectVar(2))));
        assert!(!row.is_subrow_of(EffectRow::poly(EffectSet::HOST_ALL, EffectVar(2))));
    }

    #[test]
    fn state_may_reach_thread_local_storage() {
        let caps = RcapSet::from_effects(EffectSet::ALLOC.union(EffectSet::STATE).union(EffectSet::SUSPEND));
        assert_eq!(
            rcap_filter_check(&caps, &CapClassifier::ACTOR_SPAWN_SAFE),
            Err(CapClassifierError::DisallowedCapability {
                cap: ReachCap::direct(CapClassId::NonPortable),
                classifier: CapClassifier::ACTOR_SPAWN_SAFE,
            })
        );
    }

    #[test]
    fn fn_header_packs_effects_without_changing_rust_default() {
        // Ordinary unmarked Rust fn header stays bit-identical (`0`) and defaults to HOST_ALL.
        assert_eq!(FnHeader::RUST.0, 0);
        assert_eq!(FnHeader::RUST.declared_effects(), None);
        assert_eq!(FnHeader::RUST.effective_effects(), EffectSet::HOST_ALL);

        // Explicit pure `/ {}` sets the declaration bit without disturbing ABI/bound_vars.
        let h = FnHeader::new(3, true, false, 2).with_effects(EffectSet::PURE);
        assert_eq!(h.abi(), 3);
        assert!(h.is_unsafe());
        assert!(!h.c_variadic());
        assert_eq!(h.bound_vars(), 2);
        assert_eq!(h.declared_effects(), Some(EffectSet::PURE));
        assert_eq!(h.effective_effects(), EffectSet::PURE);

        let alloc_panic = EffectSet::ALLOC.union(EffectSet::PANIC);
        let h2 = FnHeader::RUST.with_effects(alloc_panic);
        assert_eq!(h2.declared_effects(), Some(alloc_panic));
        assert_eq!(h2.effective_effects(), alloc_panic);
    }

    #[test]
    fn fn_ptr_effect_subtyping_and_exact_check() {
        let pure_fn = FnHeader::RUST.with_effects(EffectSet::PURE);
        let alloc_fn = FnHeader::RUST.with_effects(EffectSet::ALLOC);
        let all_fn = FnHeader::RUST; // unmarked host Rust `fn()`
        let dev_fn = FnHeader::RUST.with_effects(EffectSet::DEVICE);
        let conv_fn = FnHeader::RUST.with_effects(EffectSet::DEVICE.union(EffectSet::CONVERGENT));

        // Pure coerces to alloc and to unmarked host Rust `fn()`.
        assert!(fn_ptr_coerces(pure_fn, alloc_fn).is_ok());
        assert!(fn_ptr_coerces(pure_fn, all_fn).is_ok());
        assert!(fn_ptr_coerces(alloc_fn, all_fn).is_ok());
        // Device coerces to device+convergent, never to unmarked host `fn()`.
        assert!(fn_ptr_coerces(dev_fn, conv_fn).is_ok());
        assert_eq!(
            fn_ptr_coerces(dev_fn, all_fn),
            Err(EffectError::FnPtrEffectMismatch { expected: EffectSet::HOST_ALL, found: EffectSet::DEVICE })
        );
        assert_eq!(
            fn_ptr_coerces(conv_fn, dev_fn),
            Err(EffectError::FnPtrEffectMismatch {
                expected: EffectSet::DEVICE,
                found: EffectSet::DEVICE.union(EffectSet::CONVERGENT),
            })
        );

        // Allocating or unmarked `fn()` cannot coerce to pure `fn() / {}`.
        assert_eq!(
            fn_ptr_coerces(alloc_fn, pure_fn),
            Err(EffectError::FnPtrEffectMismatch { expected: EffectSet::PURE, found: EffectSet::ALLOC })
        );
        assert_eq!(
            fn_ptr_coerces(all_fn, alloc_fn),
            Err(EffectError::FnPtrEffectMismatch { expected: EffectSet::ALLOC, found: EffectSet::HOST_ALL })
        );

        // Exact positive-list checking: under-declaring and stale over-declaring both fail.
        assert!(check_exact_effects(EffectSet::ALLOC, EffectSet::ALLOC).is_ok());
        assert_eq!(
            check_exact_effects(EffectSet::PURE, EffectSet::PANIC),
            Err(EffectError::UndeclaredEffects { missing: EffectSet::PANIC })
        );
        assert_eq!(
            check_exact_effects(EffectSet::PANIC.union(EffectSet::ALLOC), EffectSet::ALLOC),
            Err(EffectError::UnfulfilledEffects { extra: EffectSet::PANIC })
        );
    }

    #[test]
    fn intrinsic_and_legacy_bits_partition_every_packed_row() {
        assert_eq!(EffectSet::EDITION_2026_11_DEFAULT, EffectSet::PURE);
        assert_eq!(EffectSet::INTRINSIC_HOST_ALL, EffectSet::HOST_ALL.intrinsic_only());
        assert_eq!(EffectSet::CAPABILITY_MASK, EffectSet::ALLOC.union(EffectSet::FS).union(EffectSet::NET));
        assert_eq!(EffectSet::INTRINSIC_EFFECT_BITS, 7);
        let mut mask = EffectSet::PURE;
        for ((name, bit), pascal) in EffectSet::INTRINSIC_WORDS.into_iter().zip([
            "Panic", "Block", "Diverge", "State", "Suspend", "Device", "Convergent",
        ]) {
            assert_eq!(EffectSet::from_intrinsic_word(name), Some(bit));
            assert_eq!(EffectSet::from_intrinsic_word(pascal), Some(bit));
            mask = mask.union(bit);
        }
        assert_eq!(mask, EffectSet::INTRINSIC_MASK);
        for name in ["alloc", "Alloc", "fs", "Fs", "net", "Net", "STATE", "pure", ""] {
            assert_eq!(EffectSet::from_intrinsic_word(name), None);
        }
        for bits in 0..=EffectSet::ALL_HOST_AND_DEVICE.bits() {
            let row = EffectSet::from_bits(bits);
            let intrinsic = row.intrinsic_only();
            let caps = row.capability_bits();
            assert_eq!(intrinsic.union(caps), row);
            assert!(intrinsic.intersection(caps).is_pure());
            assert_eq!(row.is_pure_intrinsic(), row == caps);
            assert_eq!(row.has_legacy_capability_bits(), row != intrinsic);
            let blocking = row.ctfe_blocking_effects();
            assert_eq!(blocking, intrinsic);
            assert_eq!(row.is_ctfe_eligible(), row == caps);
        }
    }

    #[test]
    fn ctfe_blocks_only_intrinsic_effects() {
        for set in [EffectSet::PURE, EffectSet::ALLOC, EffectSet::FS, EffectSet::NET, EffectSet::CAPABILITY_MASK] {
            assert!(set.intrinsic_only().is_pure());
            assert!(set.is_ctfe_eligible());
            assert_eq!(set.ctfe_blocking_effects(), EffectSet::PURE);
        }
        for (_, bit) in EffectSet::INTRINSIC_WORDS {
            assert!(!bit.is_ctfe_eligible());
            assert_eq!(bit.ctfe_blocking_effects(), bit);
        }
        let pair = EffectSet::STATE.union(EffectSet::PANIC);
        for (set, blocking) in [
            (pair.union(EffectSet::ALLOC), pair),
            (EffectSet::HOST_ALL, EffectSet::INTRINSIC_HOST_ALL),
            (EffectSet::ALL_HOST_AND_DEVICE, EffectSet::INTRINSIC_MASK),
        ] {
            assert!(!set.is_ctfe_eligible());
            assert_eq!(set.ctfe_blocking_effects(), blocking);
        }
    }

    #[test]
    fn ctfe_row_eligibility_is_monotone_under_instantiation() {
        assert_eq!(EffectRow::PURE.is_ctfe_eligible(), Some(true));
        assert_eq!(EffectRow::concrete(EffectSet::STATE).is_ctfe_eligible(), Some(false));
        let var = EffectVar(0);
        let open = EffectRow::poly(EffectSet::PURE, var);
        assert_eq!(open.is_ctfe_eligible(), None);
        assert_eq!(open.instantiate(var, EffectSet::PURE).is_ctfe_eligible(), Some(true));
        assert_eq!(open.instantiate(var, EffectSet::PANIC).is_ctfe_eligible(), Some(false));
        let blocked = EffectRow::poly(EffectSet::BLOCK, var);
        assert_eq!(blocked.is_ctfe_eligible(), Some(false));
        assert_eq!(blocked.instantiate(var, EffectSet::PURE).is_ctfe_eligible(), Some(false));
    }

    #[test]
    fn slash_rows_render_sorted_variables_and_concrete_words() {
        fn renders(row: impl fmt::Display, expected: &str) {
            let mut text = blaze_own::FixedString::<128>::new();
            assert_eq!(fmt::Write::write_fmt(&mut text, format_args!("{row}")), Ok(()));
            assert_eq!(text.as_str(), expected);
        }
        let base = EffectSet::SUSPEND.union(EffectSet::DIVERGE);
        for (row, expected) in [
            (EffectRow::PURE, "/ {}"),
            (EffectRow::concrete(base), "/ {diverge, suspend}"),
            (EffectRow::poly(EffectSet::PURE, EffectVar(0)), "/ e0"),
            (EffectRow::poly(base, EffectVar(13)), "/ {diverge, suspend | e13}"),
        ] {
            renders(row, expected);
            renders(EffectRowSet::from_row(row), expected);
        }
        let a = EffectRowSet::poly(EffectSet::PURE, EffectVar(13));
        let b = EffectRowSet::poly(EffectSet::PURE, EffectVar(2));
        let Ok(both) = a.union(b) else { panic!("two variables fit inline") };
        renders(both, "/ {e2 | e13}");
        let Ok(full) = both.union(EffectRowSet::concrete(base)) else { panic!("base adds no variables") };
        renders(full, "/ {diverge, suspend | e2 | e13}");
        renders(EffectError::UnfulfilledEffects { extra: base }, "remove / {diverge, suspend} from the declared effects");
        renders(
            EffectPolyError::EffectExceedsAllowed { required: base, allowed: EffectSet::PURE },
            "effect row / {diverge, suspend} exceeds caller allowance / {}",
        );
    }

    #[test]
    fn labels_follow_the_word_table() {
        // Every one of the 1024 sets prints its words in `WORDS` order, and each word parses back
        // to its bit: `Display`/`write_canonical`, `emit_canonical`, and `WORDS` cannot drift apart.
        for bits in 0u16..=EffectSet::ALL_HOST_AND_DEVICE.bits() {
            let set = EffectSet::from_bits(bits);
            let mut want: blaze_own::FixedString<128> = blaze_own::FixedString::new();
            assert!(want.try_push_str("/ {").is_ok());
            let mut first = true;
            for (word, one) in EffectSet::WORDS {
                if set.contains(one) {
                    if !first {
                        assert!(want.try_push_str(", ").is_ok());
                    }
                    assert!(want.try_push_str(word).is_ok());
                    first = false;
                }
            }
            assert!(want.try_push('}').is_ok());
            let mut via_emit: blaze_own::FixedString<128> = blaze_own::FixedString::new();
            set.emit_canonical(|s| assert!(via_emit.try_push_str(s).is_ok()));
            assert_eq!(via_emit.as_str(), want.as_str(), "emit_canonical bits {bits:#012b}");
            let mut via_fmt: blaze_own::FixedString<128> = blaze_own::FixedString::new();
            assert!(core::fmt::Write::write_fmt(&mut via_fmt, format_args!("{set}")).is_ok());
            assert_eq!(via_fmt.as_str(), want.as_str(), "Display bits {bits:#012b}");
        }
        for (word, one) in EffectSet::WORDS {
            assert_eq!(EffectSet::from_word(word), Some(one));
            assert_eq!(EffectSet::from_row_word(word), Some(one));
        }
        for (pascal, one) in [
            ("Panic", EffectSet::PANIC),
            ("Alloc", EffectSet::ALLOC),
            ("Block", EffectSet::BLOCK),
            ("Diverge", EffectSet::DIVERGE),
            ("State", EffectSet::STATE),
            ("Suspend", EffectSet::SUSPEND),
            ("Device", EffectSet::DEVICE),
            ("Convergent", EffectSet::CONVERGENT),
            ("Fs", EffectSet::FS),
            ("Net", EffectSet::NET),
        ] {
            assert_eq!(EffectSet::from_row_word(pascal), Some(one));
        }
        assert_eq!(EffectSet::from_word("mutate"), None);
        assert_eq!(EffectSet::from_row_word("Mutate"), None);
        // `pure` is every host word but `state`, `block` (D227), `suspend` (D234), `fs`, and `net`.
        assert_eq!(
            EffectSet::PURE_BOUND
                .union(EffectSet::STATE)
                .union(EffectSet::BLOCK)
                .union(EffectSet::SUSPEND)
                .union(EffectSet::FS)
                .union(EffectSet::NET),
            EffectSet::HOST_ALL
        );
        assert_eq!(
            EffectSet::HOST_ALL.union(EffectSet::DEVICE).union(EffectSet::CONVERGENT),
            EffectSet::ALL_HOST_AND_DEVICE
        );
        assert!(!EffectSet::PURE_BOUND.contains(EffectSet::SUSPEND));
        assert!(!EffectSet::PURE_BOUND.contains(EffectSet::DEVICE));
        assert!(!EffectSet::PURE_BOUND.contains(EffectSet::CONVERGENT));
        assert!(!EffectSet::PURE_BOUND.contains(EffectSet::FS));
        assert!(!EffectSet::PURE_BOUND.contains(EffectSet::NET));
        assert_eq!(EffectSet::SUSPEND.first(), Some(5));
        assert_eq!(EffectSet::DEVICE.first(), Some(6));
        assert_eq!(EffectSet::CONVERGENT.first(), Some(7));
        assert_eq!(EffectSet::FS.first(), Some(8));
        assert_eq!(EffectSet::NET.first(), Some(9));
        assert!(!EffectSet::PURE_BOUND.contains(EffectSet::STATE));
        assert!(!EffectSet::PURE_BOUND.contains(EffectSet::BLOCK));
        assert_eq!(EffectSet::STATE.first(), Some(4));
        assert_eq!(EffectSet::PURE.first(), None);
        // Device violations helper catches host-only bits including `fs` and `net`.
        assert_eq!(EffectSet::DEVICE.device_violations(), EffectSet::PURE);
        assert_eq!(
            EffectSet::DEVICE
                .union(EffectSet::ALLOC)
                .union(EffectSet::SUSPEND)
                .union(EffectSet::FS)
                .union(EffectSet::NET)
                .device_violations(),
            EffectSet::ALLOC.union(EffectSet::SUSPEND).union(EffectSet::FS).union(EffectSet::NET)
        );
        assert_eq!(EffectSet::ALLOC.device_violations(), EffectSet::PURE);
    }

    #[test]
    fn state_survives_the_fn_header() {
        // The fifth bit is packed like the other four: a `fn() / {state}` pointer type keeps
        // it, and a `fn() / {}` pointer does not coerce from one.
        let state_fn = FnHeader::RUST.with_effects(EffectSet::STATE);
        assert_eq!(state_fn.declared_effects(), Some(EffectSet::STATE));
        let pure_fn = FnHeader::RUST.with_effects(EffectSet::PURE);
        assert_eq!(
            fn_ptr_coerces(state_fn, pure_fn),
            Err(EffectError::FnPtrEffectMismatch { expected: EffectSet::PURE, found: EffectSet::STATE })
        );
        // The bound variables above the effect bits are untouched.
        let h = FnHeader::new(0, false, false, 7).with_effects(EffectSet::ALL_HOST_AND_DEVICE);
        assert_eq!(h.bound_vars(), 7);
        assert_eq!(h.declared_effects(), Some(EffectSet::ALL_HOST_AND_DEVICE));
    }

    #[test]
    fn polymorphic_effect_row_for_higher_order_callbacks() {
        // fn map<F: Fn(u32) -> u32 / e0>(f: F) / {state | e0}
        let e = EffectVar(0);
        let map_row = EffectRow::poly(EffectSet::STATE, e);

        // Passing a pure callback leaves just the base effect.
        assert_eq!(map_row.instantiate(e, EffectSet::PURE), EffectRow::Concrete(EffectSet::STATE));
        // Passing a panicking callback adds panic.
        assert_eq!(
            map_row.instantiate(e, EffectSet::PANIC),
            EffectRow::Concrete(EffectSet::STATE.union(EffectSet::PANIC))
        );

        // Subrow check: `/ e0` <: `/ {state | e0}`, not vice versa.
        let cb_row = EffectRow::poly(EffectSet::PURE, e);
        assert!(cb_row.is_subrow_of(map_row));
        assert!(!map_row.is_subrow_of(cb_row));
    }

    #[test]
    fn fn_ptr_prints_declared_effects_and_keeps_rust_unchanged() {
        let h = heap();
        let a = h.alloc();
        let mut cx = TyCx::new_in(a);
        let u32_ty = Ty::uint(UintTy::U32);
        let sig = cx.tys.mk_list(&[u32_ty.arg(), u32_ty.arg()]);

        let rust_fn = cx.tys.fn_ptr(sig, FnHeader::RUST);
        let pure_fn = cx.tys.fn_ptr(sig, FnHeader::RUST.with_effects(EffectSet::PURE));
        let alloc_fn = cx.tys.fn_ptr(sig, FnHeader::RUST.with_effects(EffectSet::ALLOC));

        let mut out = StrOut(blaze_own::FixedString::new());
        print(&cx.tys, rust_fn.node(), &mut DefaultNames, &mut out);
        assert_eq!(out.0.as_str(), "fn(u32) -> u32");

        out.0.clear();
        print(&cx.tys, pure_fn.node(), &mut DefaultNames, &mut out);
        assert_eq!(out.0.as_str(), "fn(u32) -> u32 / {}");

        out.0.clear();
        print(&cx.tys, alloc_fn.node(), &mut DefaultNames, &mut out);
        assert_eq!(out.0.as_str(), "fn(u32) -> u32 / {alloc}");

        let suspend_fn = cx.tys.fn_ptr(sig, FnHeader::RUST.with_effects(EffectSet::SUSPEND));
        out.0.clear();
        print(&cx.tys, suspend_fn.node(), &mut DefaultNames, &mut out);
        assert_eq!(out.0.as_str(), "fn(u32) -> u32 / {suspend}");

        let dev_conv_fn = cx.tys.fn_ptr(sig, FnHeader::RUST.with_effects(EffectSet::DEVICE.union(EffectSet::CONVERGENT)));
        out.0.clear();
        print(&cx.tys, dev_conv_fn.node(), &mut DefaultNames, &mut out);
        assert_eq!(out.0.as_str(), "fn(u32) -> u32 / {device, convergent}");
    }

    #[test]
    fn suspend_effect_packs_into_fn_header_bit_16_and_enforces_subtyping() {
        assert_eq!(EffectSet::from_word("suspend"), Some(EffectSet::SUSPEND));
        assert_eq!(EffectSet::from_word("device"), Some(EffectSet::DEVICE));
        assert_eq!(EffectSet::from_word("convergent"), Some(EffectSet::CONVERGENT));
        assert_eq!(EffectSet::from_word("fs"), Some(EffectSet::FS));
        assert_eq!(EffectSet::from_word("net"), Some(EffectSet::NET));
        let h = FnHeader::new(7, false, true, 0x06EF).with_effects(EffectSet::SUSPEND);
        assert_eq!(h.abi(), 7);
        assert!(!h.is_unsafe());
        assert!(h.c_variadic());
        assert_eq!(h.bound_vars(), 0x06EF, "bits 11..21 must not clobber bound_vars in bits 21..32");
        assert_eq!(h.declared_effects(), Some(EffectSet::SUSPEND));

        let fs_net = EffectSet::FS.union(EffectSet::NET);
        let h_cap_base = FnHeader::new(3, false, false, 0x07FF);
        let h_cap = h_cap_base.with_effects(fs_net);
        assert_eq!(h_cap.bound_vars(), 0x07FF);
        assert_eq!(h_cap.declared_effects(), Some(fs_net));
        assert!(fn_ptr_coerces(h_cap_base.with_effects(EffectSet::PURE), h_cap).is_ok());
        assert!(fn_ptr_coerces(FnHeader::RUST.with_effects(EffectSet::FS), FnHeader::RUST.with_effects(fs_net)).is_ok());
        assert!(fn_ptr_coerces(FnHeader::RUST.with_effects(fs_net), FnHeader::RUST).is_ok());
        assert_eq!(
            fn_ptr_coerces(FnHeader::RUST.with_effects(EffectSet::FS), FnHeader::RUST.with_effects(EffectSet::PURE)),
            Err(EffectError::FnPtrEffectMismatch { expected: EffectSet::PURE, found: EffectSet::FS })
        );
        assert_eq!(
            fn_ptr_coerces(FnHeader::RUST.with_effects(EffectSet::NET), FnHeader::RUST.with_effects(EffectSet::FS)),
            Err(EffectError::FnPtrEffectMismatch { expected: EffectSet::FS, found: EffectSet::NET })
        );

        let pure_fn = FnHeader::RUST.with_effects(EffectSet::PURE);
        let suspend_fn = FnHeader::RUST.with_effects(EffectSet::SUSPEND);
        let alloc_suspend = FnHeader::RUST.with_effects(EffectSet::ALLOC.union(EffectSet::SUSPEND));
        assert!(fn_ptr_coerces(pure_fn, suspend_fn).is_ok());
        assert!(fn_ptr_coerces(suspend_fn, alloc_suspend).is_ok());
        assert!(fn_ptr_coerces(suspend_fn, FnHeader::RUST).is_ok());
        assert_eq!(
            fn_ptr_coerces(suspend_fn, pure_fn),
            Err(EffectError::FnPtrEffectMismatch { expected: EffectSet::PURE, found: EffectSet::SUSPEND })
        );

        let e = EffectVar(1);
        let map_row = EffectRow::poly(EffectSet::ALLOC, e);
        assert_eq!(
            map_row.instantiate(e, EffectSet::SUSPEND),
            EffectRow::Concrete(EffectSet::ALLOC.union(EffectSet::SUSPEND))
        );
    }

    #[test]
    fn device_eligibility_pure_panic_and_forbidden_effects() {
        assert_eq!(EffectSet::DEVICE_STRICT, EffectSet::PURE);
        assert_eq!(EffectSet::DEVICE_TRAPPING, EffectSet::PANIC);

        // Pure and GPU-marked functions are eligible in both StrictNoPanic and TrapOnPanic.
        for ok_set in [
            EffectSet::PURE,
            EffectSet::DEVICE,
            EffectSet::DEVICE.union(EffectSet::CONVERGENT),
        ] {
            assert!(ok_set.is_device_eligible(DeviceMode::StrictNoPanic));
            assert!(ok_set.is_device_eligible(DeviceMode::TrapOnPanic));
            let Ok(strict_proof) = check_device_eligible(ok_set, DeviceMode::StrictNoPanic) else {
                panic!("eligible in strict mode");
            };
            assert_eq!(strict_proof.mode(), DeviceMode::StrictNoPanic);
            let Ok(trap_proof) = check_device_eligible(ok_set, DeviceMode::TrapOnPanic) else {
                panic!("eligible in trap-on-panic mode");
            };
            assert_eq!(trap_proof.mode(), DeviceMode::TrapOnPanic);
        }

        // Panic-only: rejected in StrictNoPanic, accepted in TrapOnPanic.
        assert!(!EffectSet::PANIC.is_device_eligible(DeviceMode::StrictNoPanic));
        let Err(panic_err) = check_device_eligible(EffectSet::PANIC, DeviceMode::StrictNoPanic) else {
            panic!("panic rejected in strict mode");
        };
        assert_eq!(panic_err.mode(), DeviceMode::StrictNoPanic);
        assert_eq!(panic_err.forbidden(), EffectSet::PANIC);
        assert!(panic_err.is_panic_only_in_strict());
        let mut msg: blaze_own::FixedString<128> = blaze_own::FixedString::new();
        assert!(core::fmt::Write::write_fmt(&mut msg, format_args!("{panic_err}")).is_ok());
        assert!(msg.as_str().contains("/ {panic}"));
        assert!(msg.as_str().contains("strict-no-panic"));

        assert!(EffectSet::PANIC.is_device_eligible(DeviceMode::TrapOnPanic));
        let Ok(trap_proof) = check_device_eligible(
            EffectSet::DEVICE.union(EffectSet::PANIC),
            DeviceMode::TrapOnPanic,
        ) else {
            panic!("device + panic allowed in trap mode");
        };
        assert_eq!(trap_proof.mode(), DeviceMode::TrapOnPanic);

        // Alloc, Block, Diverge, State, Suspend are rejected in both modes.
        for forbidden in [
            EffectSet::ALLOC,
            EffectSet::BLOCK,
            EffectSet::DIVERGE,
            EffectSet::STATE,
            EffectSet::SUSPEND,
        ] {
            for mode in [DeviceMode::StrictNoPanic, DeviceMode::TrapOnPanic] {
                assert!(!forbidden.is_device_eligible(mode));
                let Err(err) = check_device_eligible(forbidden, mode) else {
                    panic!("forbidden on device");
                };
                assert_eq!(err.mode(), mode);
                assert_eq!(err.forbidden(), forbidden);
                assert!(!err.is_panic_only_in_strict());
            }
        }

        // Combined forbidden effects report the exact forbidden subset.
        let combo = EffectSet::DEVICE.union(EffectSet::ALLOC).union(EffectSet::DIVERGE);
        let Err(err) = check_device_eligible(combo, DeviceMode::TrapOnPanic) else {
            panic!("forbidden");
        };
        assert_eq!(err.forbidden(), EffectSet::ALLOC.union(EffectSet::DIVERGE));
        let mut combo_msg: blaze_own::FixedString<128> = blaze_own::FixedString::new();
        assert!(core::fmt::Write::write_fmt(&mut combo_msg, format_args!("{err}")).is_ok());
        assert!(combo_msg.as_str().contains("/ {alloc, diverge}"));
    }

    #[test]
    fn polymorphic_effect_row_device_eligibility() {
        let e = EffectVar(0);

        // Pure base + polymorphic var `e`: undetermined until `e` is instantiated.
        let map_pure_base = EffectRow::poly(EffectSet::PURE, e);
        assert_eq!(map_pure_base.is_device_eligible(DeviceMode::StrictNoPanic), None);
        assert_eq!(map_pure_base.is_device_eligible(DeviceMode::TrapOnPanic), None);

        // Instantiating `e = PURE` makes the row device-eligible in both modes.
        let inst_pure = map_pure_base.instantiate(e, EffectSet::PURE);
        assert_eq!(inst_pure.is_device_eligible(DeviceMode::StrictNoPanic), Some(true));
        assert_eq!(inst_pure.is_device_eligible(DeviceMode::TrapOnPanic), Some(true));

        // Instantiating `e = PANIC` is ineligible in StrictNoPanic, eligible in TrapOnPanic.
        let inst_panic = map_pure_base.instantiate(e, EffectSet::PANIC);
        assert_eq!(inst_panic.is_device_eligible(DeviceMode::StrictNoPanic), Some(false));
        assert_eq!(inst_panic.is_device_eligible(DeviceMode::TrapOnPanic), Some(true));

        // Instantiating `e = BLOCK` or `e = DIVERGE` is ineligible in both modes.
        for bad in [EffectSet::ALLOC, EffectSet::BLOCK, EffectSet::DIVERGE] {
            let inst_bad = map_pure_base.instantiate(e, bad);
            assert_eq!(inst_bad.is_device_eligible(DeviceMode::StrictNoPanic), Some(false));
            assert_eq!(inst_bad.is_device_eligible(DeviceMode::TrapOnPanic), Some(false));
        }

        // Base already contains `ALLOC`: permanently ineligible regardless of `e`.
        let map_alloc_base = EffectRow::poly(EffectSet::ALLOC, e);
        assert_eq!(map_alloc_base.is_device_eligible(DeviceMode::StrictNoPanic), Some(false));
        assert_eq!(map_alloc_base.is_device_eligible(DeviceMode::TrapOnPanic), Some(false));

        // Base already contains `PANIC`: ineligible in strict mode, undetermined in trap mode.
        let map_panic_base = EffectRow::poly(EffectSet::PANIC, e);
        assert_eq!(map_panic_base.is_device_eligible(DeviceMode::StrictNoPanic), Some(false));
        assert_eq!(map_panic_base.is_device_eligible(DeviceMode::TrapOnPanic), None);
    }

    #[test]
    fn cap_class_tree_ancestor_and_disjointness_queries() {
        // Every class is a subclass of itself and of Root.
        for c in CapClassId::ALL {
            assert!(c.is_sub_class(c));
            assert!(c.is_sub_class(CapClassId::Root));
            assert!(!c.is_disjoint(c));
            assert!(!c.is_disjoint(CapClassId::Root));
            assert!(!CapClassId::Root.is_disjoint(c));
        }

        // Io subtree: IoFs <: Io <: Root, IoNet <: Io <: Root, IoFs ⊥ IoNet.
        assert!(CapClassId::IoFs.is_sub_class(CapClassId::Io));
        assert!(CapClassId::IoNet.is_sub_class(CapClassId::Io));
        assert!(!CapClassId::Io.is_sub_class(CapClassId::IoFs));
        assert!(CapClassId::IoFs.is_disjoint(CapClassId::IoNet));
        assert!(!CapClassId::Io.is_disjoint(CapClassId::IoFs));
        assert!(!CapClassId::Io.is_disjoint(CapClassId::IoNet));

        // NonPortable subtree: LocalRegion <: NonPortable, ThreadLocal <: NonPortable.
        assert!(CapClassId::LocalRegion.is_sub_class(CapClassId::NonPortable));
        assert!(CapClassId::ThreadLocal.is_sub_class(CapClassId::NonPortable));
        assert!(CapClassId::LocalRegion.is_disjoint(CapClassId::ThreadLocal));
        assert!(CapClassId::LocalRegion.is_disjoint(CapClassId::Alloc));
        assert!(CapClassId::Alloc.is_disjoint(CapClassId::NonPortable));
        assert!(CapClassId::Alloc.is_disjoint(CapClassId::Io));
        assert!(CapClassId::Clock.is_disjoint(CapClassId::Rng));
    }

    #[test]
    fn cap_classifier_filters_and_presets_enforce_only_and_except() {
        // Preset `ACTOR_SPAWN_SAFE`: rejects LocalRegion, ThreadLocal, NonPortable, Root;
        // accepts Alloc, Io, IoFs, IoNet, Control, Clock, Rng.
        let spawn = CapClassifier::ACTOR_SPAWN_SAFE;
        assert!(!spawn.admits(CapClassId::LocalRegion));
        assert!(!spawn.admits(CapClassId::ThreadLocal));
        assert!(!spawn.admits(CapClassId::NonPortable));
        assert!(!spawn.admits(CapClassId::Root));
        assert!(spawn.admits(CapClassId::Alloc));
        assert!(spawn.admits(CapClassId::IoNet));
        assert!(spawn.admits(CapClassId::IoFs));
        assert!(spawn.admits(CapClassId::Control));
        assert!(spawn.admits(CapClassId::Clock));
        assert!(spawn.admits(CapClassId::Rng));

        // Preset `SANS_IO_PURE`: rejects Io, IoFs, IoNet, Clock, Rng, Root;
        // accepts Alloc, LocalRegion, Control.
        let sans_io = CapClassifier::SANS_IO_PURE;
        assert!(!sans_io.admits(CapClassId::Io));
        assert!(!sans_io.admits(CapClassId::IoFs));
        assert!(!sans_io.admits(CapClassId::IoNet));
        assert!(!sans_io.admits(CapClassId::Clock));
        assert!(!sans_io.admits(CapClassId::Rng));
        assert!(!sans_io.admits(CapClassId::Root));
        assert!(sans_io.admits(CapClassId::Alloc));
        assert!(sans_io.admits(CapClassId::LocalRegion));
        assert!(sans_io.admits(CapClassId::Control));

        // Composed `only[Io] ∩ except[IoFs]` admits strictly `IoNet`.
        let net_only = CapClassifier::ALL.only(CapClassId::Io).except(CapClassId::IoFs);
        assert!(net_only.admits(CapClassId::IoNet));
        assert!(!net_only.admits(CapClassId::IoFs));
        assert!(!net_only.admits(CapClassId::Io));
        assert!(!net_only.admits(CapClassId::Alloc));

        // `CapFilter::Union` and `CapFilter::Intersect` match compiled classifier ops.
        let alloc_only = CapFilter::Only(CapClassId::Alloc).compile();
        let net_cap = CapFilter::Only(CapClassId::IoNet).compile();
        let unioned = CapFilter::Union(alloc_only, net_cap).compile();
        assert!(unioned.admits(CapClassId::Alloc));
        assert!(unioned.admits(CapClassId::IoNet));
        assert!(!unioned.admits(CapClassId::IoFs));
        assert!(!unioned.admits(CapClassId::LocalRegion));

        let inter = CapFilter::Intersect(CapClassifier::SANS_IO_PURE, CapClassifier::ACTOR_SPAWN_SAFE).compile();
        assert!(inter.admits(CapClassId::Alloc));
        assert!(inter.admits(CapClassId::Control));
        assert!(!inter.admits(CapClassId::LocalRegion));
        assert!(!inter.admits(CapClassId::IoNet));
    }

    #[test]
    fn rcap_set_propagates_through_generic_container_and_checks_actor_spawn_safe() {
        // Closure captures `Alloc` and `IoNet`, stored into generic container `vec` (#7).
        let mut ok_closure = RcapSet::EMPTY;
        assert_eq!(ok_closure.insert(ReachCap::direct(CapClassId::Alloc)), Ok(()));
        assert_eq!(ok_closure.insert(ReachCap::direct(CapClassId::IoNet)), Ok(()));
        let Ok(vec_ok) = ok_closure.lift_through_container(7) else {
            panic!("lifting two capabilities exceeded the inline capacity");
        };
        assert_eq!(vec_ok.len(), 2);
        assert!(vec_ok.as_slice().iter().all(|c| c.existential && c.container_id == 7));
        assert_eq!(rcap_filter_check(&vec_ok, &CapClassifier::ACTOR_SPAWN_SAFE), Ok(()));

        // Closure capturing `LocalRegion` stored into generic container `vec` (#8) is REJECTED by
        // `ACTOR_SPAWN_SAFE`!
        let mut local_closure = RcapSet::EMPTY;
        assert_eq!(local_closure.insert(ReachCap::direct(CapClassId::Alloc)), Ok(()));
        assert_eq!(local_closure.insert(ReachCap::direct(CapClassId::LocalRegion)), Ok(()));
        let Ok(vec_local) = local_closure.lift_through_container(8) else {
            panic!("lifting two capabilities exceeded the inline capacity");
        };
        assert_eq!(
            rcap_filter_check(&vec_local, &CapClassifier::ACTOR_SPAWN_SAFE),
            Err(CapClassifierError::DisallowedCapability {
                cap: ReachCap::through_container(8, CapClassId::LocalRegion),
                classifier: CapClassifier::ACTOR_SPAWN_SAFE,
            })
        );

        // Closure capturing `NonPortable` stored into generic container `iter` (#9) is REJECTED by
        // `ACTOR_SPAWN_SAFE`!
        let Ok(iter_np) = RcapSet::single(ReachCap::direct(CapClassId::NonPortable))
            .lift_through_container(9) else {
            panic!("lifting a single capability exceeded the inline capacity");
        };
        assert_eq!(
            rcap_filter_check(&iter_np, &CapClassifier::ACTOR_SPAWN_SAFE),
            Err(CapClassifierError::DisallowedCapability {
                cap: ReachCap::through_container(9, CapClassId::NonPortable),
                classifier: CapClassifier::ACTOR_SPAWN_SAFE,
            })
        );

        // `SANS_IO_PURE` rejects `vec_ok` (because of `IoNet`) while accepting `Alloc`-only.
        assert_eq!(
            rcap_filter_check(&vec_ok, &CapClassifier::SANS_IO_PURE),
            Err(CapClassifierError::DisallowedCapability {
                cap: ReachCap::through_container(7, CapClassId::IoNet),
                classifier: CapClassifier::SANS_IO_PURE,
            })
        );
        let vec_alloc = RcapSet::single(ReachCap::through_container(10, CapClassId::Alloc));
        assert_eq!(rcap_filter_check(&vec_alloc, &CapClassifier::SANS_IO_PURE), Ok(()));
    }
}
