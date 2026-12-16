//! Least-Privilege Capability-Split `unsafe(caps)` & Structured Safety Contracts
//! (`blaze-ty::unsafe_cap`).
//!
//! Replaces monolithic all-powerful `unsafe { ... }` blocks and unchecked `// SAFETY:` prose
//! comments with two orthogonal compile-time mechanisms:
//!
//! 1. **Capability-Split `unsafe(caps)` ([`UnsafeCapSet`])**: an exact 8-bit least-privilege mask
//!    packed in `u16` (`BOUNDS`, `INIT`, `FFI`, `TRANSMUTE`, `ALIAS`, `ASM`, `RAW_PTR`,
//!    `STATIC_MUT`). An `unsafe(bounds)` block permits only bounds-checked elision and refuses
//!    privilege escalation into `FFI`, `TRANSMUTE`, `ASM`, `RAW_PTR`, or `STATIC_MUT`. Plain
//!    legacy `unsafe { ... }` corresponds to [`UnsafeCapSet::ALL`].
//! 2. **Structured Safety Contracts ([`SafetyContract`], [`SafetyPredicate`], [`DischargeTier`],
//!    [`ContractVerdict`])**: machine-checkable preconditions discharged in strict tier priority:
//!    `TypeSystem > FastSmt > LeanTheorem(id) > RuntimeAssert`.

use core::alloc::Allocator;
use core::cmp::Ordering;
use core::fmt;
use core::ops::{BitAnd, BitOr};

use blaze_own::{String, Vec};

use crate::ids::Ty;
use crate::pat_ty::SymLen;

/// Least-privilege capability bitset for scoped `unsafe(bounds|init|ffi|transmute|alias|asm|raw_ptr|static_mut)`
/// blocks and callee safety contracts.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default, Debug)]
pub struct UnsafeCapSet(u16);

impl UnsafeCapSet {
    /// No unsafe capabilities granted (safe Rust / Blaze code).
    pub const NONE: UnsafeCapSet = UnsafeCapSet(0);
    /// Eliding or bypassing dynamic bounds checks (`get_unchecked`, pointer offset within slice).
    pub const BOUNDS: UnsafeCapSet = UnsafeCapSet(1 << 0);
    /// Reading or assuming initialization of `MaybeUninit` / `&out` storage.
    pub const INIT: UnsafeCapSet = UnsafeCapSet(1 << 1);
    /// Invoking foreign C/OS ABI functions or accessing `extern` statics.
    pub const FFI: UnsafeCapSet = UnsafeCapSet(1 << 2);
    /// Reinterpreting bit patterns (`transmute`, reading `union` fields).
    pub const TRANSMUTE: UnsafeCapSet = UnsafeCapSet(1 << 3);
    /// Asserting pointer/place non-aliasing or disjoint mutable access.
    pub const ALIAS: UnsafeCapSet = UnsafeCapSet(1 << 4);
    /// Inline assembly (`asm!`) and unchecked `#[target_feature]` calls.
    pub const ASM: UnsafeCapSet = UnsafeCapSet(1 << 5);
    /// Dereferencing raw pointers (`*const T`, `*mut T`) and alignment/non-null pointer assumptions.
    pub const RAW_PTR: UnsafeCapSet = UnsafeCapSet(1 << 6);
    /// Reading or writing mutable global statics (`static mut`).
    pub const STATIC_MUT: UnsafeCapSet = UnsafeCapSet(1 << 7);
    /// All unsafe capabilities (equivalent to unconstrained legacy `unsafe { ... }`).
    pub const ALL: UnsafeCapSet = UnsafeCapSet(0b1111_1111);

    /// Constructs an [`UnsafeCapSet`] from its raw bitmask, clearing any undefined high bits.
    #[inline]
    pub const fn from_bits(bits: u16) -> Self {
        Self(bits & Self::ALL.0)
    }

    /// Returns the raw 16-bit capability mask (only bits `0..=7` may be set).
    #[inline]
    pub const fn bits(self) -> u16 {
        self.0
    }

    /// Returns `true` iff no unsafe capabilities are present (`self == NONE`).
    #[inline]
    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }

    /// Set union (`self ∪ other`).
    #[inline]
    pub const fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    /// Set intersection (`self ∩ other`).
    #[inline]
    pub const fn intersection(self, other: Self) -> Self {
        Self(self.0 & other.0)
    }

    /// Set difference (`self \ other`): capabilities in `self` not present in `other`.
    #[inline]
    pub const fn difference(self, other: Self) -> Self {
        Self(self.0 & !other.0)
    }

    /// Returns `true` iff `self` grants every capability bit present in `needed` (`needed ⊆ self`).
    #[inline]
    pub const fn contains(self, needed: Self) -> bool {
        (self.0 & needed.0) == needed.0
    }

    /// Returns `true` iff every capability bit in `self` is granted by `granted` (`self ⊆ granted`).
    #[inline]
    pub const fn is_subset_of(self, granted: Self) -> bool {
        (self.0 & !granted.0) == 0
    }

    /// Returns the capabilities required by `needed` that are NOT present in `self` (`needed \ self`).
    ///
    /// Returns [`UnsafeCapSet::NONE`] iff `self.contains(needed)`.
    #[inline]
    pub const fn missing(self, needed: Self) -> Self {
        Self(needed.0 & !self.0)
    }

    /// Checks whether `self` (the granted capability set) satisfies `needed`.
    #[inline]
    pub const fn check_grants(self, needed: Self) -> Result<(), CapabilityDeniedError> {
        if self.contains(needed) {
            Ok(())
        } else {
            Err(CapabilityDeniedError { needed, granted: self })
        }
    }

    /// Parses one canonical capability keyword (`"bounds"`, `"init"`, `"ffi"`, `"transmute"`,
    /// `"alias"`, `"asm"`, `"raw_ptr"`, `"static_mut"`, `"all"`, or `"none"`).
    pub fn parse_cap_name(name: &str) -> Option<Self> {
        match name {
            "none" => Some(Self::NONE),
            "bounds" => Some(Self::BOUNDS),
            "init" => Some(Self::INIT),
            "ffi" => Some(Self::FFI),
            "transmute" => Some(Self::TRANSMUTE),
            "alias" => Some(Self::ALIAS),
            "asm" => Some(Self::ASM),
            "raw_ptr" | "raw-ptr" => Some(Self::RAW_PTR),
            "static_mut" | "static-mut" => Some(Self::STATIC_MUT),
            "all" => Some(Self::ALL),
            _ => None,
        }
    }

    /// Parses a comma- or pipe-delimited capability list (e.g. `"bounds, init"` or `"bounds|alias"`).
    pub fn parse_cap_list(list: &str) -> Result<Self, CapParseError> {
        let trimmed = list.trim();
        if trimmed.is_empty() {
            return Err(CapParseError::EmptyList);
        }
        let mut acc = Self::NONE;
        for part in trimmed.split([',', '|']) {
            let token = part.trim();
            if token.is_empty() {
                return Err(CapParseError::UnknownCapability);
            }
            let Some(cap) = Self::parse_cap_name(token) else {
                return Err(CapParseError::UnknownCapability);
            };
            acc = acc.union(cap);
        }
        Ok(acc)
    }

    /// Formats the capability names in canonical bit order into an explicit allocator `alloc`
    /// (`"none"` when empty, otherwise e.g. `"bounds, init"`).
    pub fn format_caps<A: Allocator>(self, alloc: A) -> String<A> {
        let mut out = String::new_in(alloc);
        if self.is_empty() {
            out.push_str("none");
            return out;
        }
        let mut first = true;
        for &(cap, name) in &CAP_NAMES {
            if self.contains(cap) {
                if !first {
                    out.push_str(", ");
                }
                out.push_str(name);
                first = false;
            }
        }
        out
    }
}

/// Ordered `(capability, canonical_name)` table shared by [`UnsafeCapSet::format_caps`] and
/// [`fmt::Display`].
const CAP_NAMES: [(UnsafeCapSet, &str); 8] = [
    (UnsafeCapSet::BOUNDS, "bounds"),
    (UnsafeCapSet::INIT, "init"),
    (UnsafeCapSet::FFI, "ffi"),
    (UnsafeCapSet::TRANSMUTE, "transmute"),
    (UnsafeCapSet::ALIAS, "alias"),
    (UnsafeCapSet::ASM, "asm"),
    (UnsafeCapSet::RAW_PTR, "raw_ptr"),
    (UnsafeCapSet::STATIC_MUT, "static_mut"),
];

impl BitOr for UnsafeCapSet {
    type Output = Self;

    #[inline]
    fn bitor(self, rhs: Self) -> Self {
        self.union(rhs)
    }
}

impl BitAnd for UnsafeCapSet {
    type Output = Self;

    #[inline]
    fn bitand(self, rhs: Self) -> Self {
        self.intersection(rhs)
    }
}

impl fmt::Display for UnsafeCapSet {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("unsafe(")?;
        let mut first = true;
        for &(cap, name) in &CAP_NAMES {
            if self.contains(cap) {
                if !first {
                    f.write_str(", ")?;
                }
                f.write_str(name)?;
                first = false;
            }
        }
        f.write_str(")")
    }
}

/// Error produced when parsing an `unsafe(...)` capability list.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum CapParseError {
    /// Capability list was empty or whitespace-only.
    EmptyList,
    /// Encountered an unrecognized capability keyword.
    UnknownCapability,
}

impl fmt::Display for CapParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            CapParseError::EmptyList => f.write_str("empty `unsafe(...)` capability list"),
            CapParseError::UnknownCapability => {
                f.write_str("unknown capability name in `unsafe(...)`")
            }
        }
    }
}

impl core::error::Error for CapParseError {}

/// Typed error produced when an operation demands capabilities outside `granted`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct CapabilityDeniedError {
    pub needed: UnsafeCapSet,
    pub granted: UnsafeCapSet,
}

impl CapabilityDeniedError {
    /// Exact capabilities required by `needed` that `granted` lacks (`needed \ granted`).
    #[inline]
    pub const fn missing(self) -> UnsafeCapSet {
        self.granted.missing(self.needed)
    }
}

impl fmt::Display for CapabilityDeniedError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let missing = self.missing();
        write!(
            f,
            "unsafe capability denied: operation needs {}, scope grants {} (missing: {})",
            self.needed, self.granted, missing
        )
    }
}

impl core::error::Error for CapabilityDeniedError {}

/// Unified error type for `unsafe(caps)` parsing and capability-grant checks (Rule 93).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum UnsafeCapError {
    /// Syntax/name error in an `unsafe(...)` capability list.
    Parse(CapParseError),
    /// Privilege escalation attempt outside granted capabilities.
    Denied(CapabilityDeniedError),
}

blaze_own::enum_from!(UnsafeCapError {
    Parse(CapParseError),
    Denied(CapabilityDeniedError),
});

impl fmt::Display for UnsafeCapError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            UnsafeCapError::Parse(err) => err.fmt(f),
            UnsafeCapError::Denied(err) => err.fmt(f),
        }
    }
}

impl core::error::Error for UnsafeCapError {}

/// Item-relative handle naming a local, pointer, memory place, or JIT page referenced in a
/// [`SafetyPredicate`].
#[repr(transparent)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct SafetyPlace(pub u32);

impl SafetyPlace {
    /// Constructs a [`SafetyPlace`] from its item-relative slot id.
    #[inline]
    pub const fn new(id: u32) -> Self {
        Self(id)
    }

    /// Underlying item-relative slot id.
    #[inline]
    pub const fn id(self) -> u32 {
        self.0
    }
}

impl fmt::Display for SafetyPlace {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "place#{}", self.0)
    }
}

/// W^X memory page permission state (simultaneous Write+Execute is unrepresentable by design).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum WxPerm {
    /// Read-only mapping (`PROT_READ`).
    ReadOnly,
    /// Read-write non-executable mapping (`PROT_READ | PROT_WRITE`).
    ReadWrite,
    /// Read-execute immutable mapping (`PROT_READ | PROT_EXEC`).
    ReadExec,
}

impl WxPerm {
    /// Returns `true` iff this state permits writes (never simultaneously executable).
    #[inline]
    pub const fn is_writable(self) -> bool {
        matches!(self, Self::ReadWrite)
    }

    /// Returns `true` iff this state permits execution (never simultaneously writable).
    #[inline]
    pub const fn is_executable(self) -> bool {
        matches!(self, Self::ReadExec)
    }
}

impl fmt::Display for WxPerm {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            WxPerm::ReadOnly => f.write_str("R"),
            WxPerm::ReadWrite => f.write_str("RW"),
            WxPerm::ReadExec => f.write_str("RX"),
        }
    }
}

/// One structured, machine-checkable safety obligation in a `requires(...)` contract, replacing
/// unchecked `// SAFETY:` prose comments.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum SafetyPredicate {
    /// `0 <= idx < len`: index `idx` is strictly within the container's symbolic length `len`.
    InBounds { idx: SafetyPlace, len: SymLen },
    /// `ptr as usize % align == 0`: raw pointer `ptr` is aligned to `align` bytes (power of two).
    Aligned { ptr: SafetyPlace, align: u32 },
    /// `!ptr.is_null()`: raw pointer `ptr` is non-null.
    NonNull { ptr: SafetyPlace },
    /// Every bit pattern of `ty` is valid plain-old-data (zero padding, `Pod`).
    ValidPod { ty: Ty },
    /// Memory regions `a` and `b` do not overlap (non-aliasing / disjoint spans).
    Disjoint { a: SafetyPlace, b: SafetyPlace },
    /// Storage at `place` has been completely initialized before read or `assume_init`.
    Initialized { place: SafetyPlace },
    /// Memory page `page` is currently in W^X state `required`.
    WxState { page: SafetyPlace, required: WxPerm },
    /// Custom formal obligation discharged by a verified `#[blaze::theorem]` Lean 4 proof id.
    CustomTheorem { lean_id: u64 },
}

impl SafetyPredicate {
    /// Least-privilege [`UnsafeCapSet`] corresponding to the hazard guarded by this predicate.
    #[inline]
    pub const fn required_cap(self) -> UnsafeCapSet {
        match self {
            SafetyPredicate::InBounds { .. } => UnsafeCapSet::BOUNDS,
            SafetyPredicate::Aligned { .. }
            | SafetyPredicate::NonNull { .. }
            | SafetyPredicate::WxState { .. } => UnsafeCapSet::RAW_PTR,
            SafetyPredicate::ValidPod { .. } => UnsafeCapSet::TRANSMUTE,
            SafetyPredicate::Disjoint { .. } => UnsafeCapSet::ALIAS,
            SafetyPredicate::Initialized { .. } => UnsafeCapSet::INIT,
            SafetyPredicate::CustomTheorem { .. } => UnsafeCapSet::NONE,
        }
    }
}

impl fmt::Display for SafetyPredicate {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            SafetyPredicate::InBounds { idx, len } => write!(f, "in_bounds({idx}, {len})"),
            SafetyPredicate::Aligned { ptr, align } => write!(f, "aligned({ptr}, {align})"),
            SafetyPredicate::NonNull { ptr } => write!(f, "non_null({ptr})"),
            SafetyPredicate::ValidPod { ty } => write!(f, "valid_pod(ty#{})", ty.index()),
            SafetyPredicate::Disjoint { a, b } => write!(f, "disjoint({a}, {b})"),
            SafetyPredicate::Initialized { place } => write!(f, "initialized({place})"),
            SafetyPredicate::WxState { page, required } => {
                write!(f, "wx_state({page}, {required})")
            }
            SafetyPredicate::CustomTheorem { lean_id } => {
                write!(f, "theorem(#{lean_id:#018x})")
            }
        }
    }
}

/// Proof-discharge tier for a [`SafetyPredicate`], ordered strictly by priority:
/// `TypeSystem > FastSmt > LeanTheorem(_) > RuntimeAssert`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum DischargeTier {
    /// Tier 1 (highest priority): automatically discharged by Blaze's type system (`LenRefinedIdx`,
    /// `PodProof`, `InitProof`, `PureProof`, non-null/aligned/disjoint static facts).
    TypeSystem,
    /// Tier 2: statically discharged by a fast bounded SMT / linear-arithmetic solver.
    FastSmt,
    /// Tier 3: statically discharged by a verified `#[blaze::theorem]` Lean 4 kernel witness.
    LeanTheorem(u64),
    /// Tier 4 (lowest priority): undischarged statically; emits an explicit runtime assertion in
    /// debug and DST builds.
    RuntimeAssert,
}

impl DischargeTier {
    /// Numeric priority rank: `TypeSystem (3) > FastSmt (2) > LeanTheorem (1) > RuntimeAssert (0)`.
    #[inline]
    pub const fn priority(self) -> u8 {
        match self {
            DischargeTier::TypeSystem => 3,
            DischargeTier::FastSmt => 2,
            DischargeTier::LeanTheorem(_) => 1,
            DischargeTier::RuntimeAssert => 0,
        }
    }

    /// Returns `true` iff this tier statically eliminates the safety obligation at compile time.
    #[inline]
    pub const fn is_static(self) -> bool {
        !matches!(self, DischargeTier::RuntimeAssert)
    }

    /// Selects the higher-priority discharge tier when multiple witnesses apply to one obligation
    /// (`TypeSystem > FastSmt > LeanTheorem > RuntimeAssert`).
    #[inline]
    pub const fn pick_best(a: Self, b: Self) -> Self {
        if a.priority() >= b.priority() { a } else { b }
    }

    /// Combines two obligations' discharge tiers into the overall contract tier (the weakest /
    /// lowest-priority tier required across all obligations).
    #[inline]
    pub const fn combine_weakest(a: Self, b: Self) -> Self {
        if a.priority() <= b.priority() { a } else { b }
    }
}

impl Ord for DischargeTier {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        match self.priority().cmp(&other.priority()) {
            Ordering::Equal => {
                if let (DischargeTier::LeanTheorem(a), DischargeTier::LeanTheorem(b)) =
                    (*self, *other)
                {
                    a.cmp(&b)
                } else {
                    Ordering::Equal
                }
            }
            Ordering::Less => Ordering::Less,
            Ordering::Greater => Ordering::Greater,
        }
    }
}

impl PartialOrd for DischargeTier {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for DischargeTier {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            DischargeTier::TypeSystem => f.write_str("tier1:type-system"),
            DischargeTier::FastSmt => f.write_str("tier2:fast-smt"),
            DischargeTier::LeanTheorem(id) => write!(f, "tier3:lean-theorem(#{id:#018x})"),
            DischargeTier::RuntimeAssert => f.write_str("tier4:runtime-assert"),
        }
    }
}

/// Structured safety contract attached to an `unsafe(caps)` operation or callee: names the
/// least-privilege [`UnsafeCapSet`] required and all [`SafetyPredicate`] preconditions that callers
/// must discharge.
pub struct SafetyContract<A: Allocator> {
    /// Minimum capabilities required unless statically eliminated by Tier-1 type proofs.
    pub required_caps: UnsafeCapSet,
    /// Structured `requires(...)` safety obligations allocated in `A`.
    pub obligations: Vec<SafetyPredicate, A>,
}

impl<A: Allocator> fmt::Debug for SafetyContract<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SafetyContract")
            .field("required_caps", &self.required_caps)
            .field("obligations", &self.obligations.as_slice())
            .finish()
    }
}

impl<A: Allocator, B: Allocator> PartialEq<SafetyContract<B>> for SafetyContract<A> {
    #[inline]
    fn eq(&self, other: &SafetyContract<B>) -> bool {
        self.required_caps == other.required_caps
            && self.obligations.as_slice() == other.obligations.as_slice()
    }
}

impl<A: Allocator> Eq for SafetyContract<A> {}

impl<A: Allocator> SafetyContract<A> {
    /// Constructs an empty [`SafetyContract`] requiring `required_caps` in `alloc`.
    #[inline]
    pub const fn new_in(required_caps: UnsafeCapSet, alloc: A) -> Self {
        Self { required_caps, obligations: Vec::new_in(alloc) }
    }

    /// Constructs a [`SafetyContract`] populated with `obligations` in `alloc`.
    pub fn with_obligations_in(
        required_caps: UnsafeCapSet,
        obligations: &[SafetyPredicate],
        alloc: A,
    ) -> Self {
        let mut contract = Self {
            required_caps,
            obligations: Vec::with_capacity_in(obligations.len(), alloc),
        };
        for &predicate in obligations {
            contract.push_obligation(predicate);
        }
        contract
    }

    /// Include the hazard until the discharge pass proves it can be elided.
    #[inline]
    pub fn push_obligation(&mut self, predicate: SafetyPredicate) {
        self.obligations.push(predicate);
        self.required_caps = self.required_caps.union(predicate.required_cap());
    }

    /// Borrowed slice of all structured preconditions in this contract.
    #[inline]
    pub fn obligations(&self) -> &[SafetyPredicate] {
        self.obligations.as_slice()
    }

    /// Returns `true` iff `granted` covers every capability in `self.required_caps`.
    #[inline]
    pub const fn is_capability_allowed(&self, granted: UnsafeCapSet) -> bool {
        granted.contains(self.required_caps)
    }

    /// Capabilities demanded by this contract that `granted` lacks (`required_caps \ granted`).
    #[inline]
    pub const fn missing_caps(&self, granted: UnsafeCapSet) -> UnsafeCapSet {
        granted.missing(self.required_caps)
    }

    /// Verifies `self.required_caps ⊆ granted`, returning [`ContractVerdict::CapabilityDenied`]
    /// on privilege escalation.
    #[inline]
    pub const fn check_capabilities(&self, granted: UnsafeCapSet) -> Result<(), ContractVerdict> {
        if granted.contains(self.required_caps) {
            Ok(())
        } else {
            Err(ContractVerdict::CapabilityDenied { needed: self.required_caps, granted })
        }
    }
}

/// Overall compile-time verification verdict for a [`SafetyContract`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum ContractVerdict {
    /// All obligations discharged statically at `tier` (`TypeSystem`, `FastSmt`, or `LeanTheorem`).
    DischargedStatically { tier: DischargeTier },
    /// At least one obligation (`predicate`) was not statically discharged and requires a runtime
    /// assertion site in debug/DST builds.
    NeedsRuntimeAssert { predicate: SafetyPredicate },
    /// The enclosing `unsafe(granted)` scope does not grant `needed`.
    CapabilityDenied { needed: UnsafeCapSet, granted: UnsafeCapSet },
}

impl ContractVerdict {
    /// Returns `true` iff every obligation was statically discharged at compile time.
    #[inline]
    pub const fn is_discharged_statically(self) -> bool {
        match self {
            ContractVerdict::DischargedStatically { tier } => tier.is_static(),
            ContractVerdict::NeedsRuntimeAssert { .. }
            | ContractVerdict::CapabilityDenied { .. } => false,
        }
    }

    /// Returns `true` iff the contract fell back to a debug/DST runtime assertion.
    #[inline]
    pub const fn needs_runtime_assert(self) -> bool {
        match self {
            ContractVerdict::DischargedStatically { tier } => !tier.is_static(),
            ContractVerdict::NeedsRuntimeAssert { .. } => true,
            ContractVerdict::CapabilityDenied { .. } => false,
        }
    }

    /// Returns `true` iff capability checking refused the operation.
    #[inline]
    pub const fn is_capability_denied(self) -> bool {
        matches!(self, ContractVerdict::CapabilityDenied { .. })
    }
}

impl fmt::Display for ContractVerdict {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            ContractVerdict::DischargedStatically { tier: DischargeTier::RuntimeAssert } => {
                f.write_str("invalid static discharge: runtime assertion required")
            }
            ContractVerdict::DischargedStatically { tier } => {
                write!(f, "discharged statically via {tier}")
            }
            ContractVerdict::NeedsRuntimeAssert { predicate } => {
                write!(f, "requires debug/DST runtime assert for `{predicate}`")
            }
            ContractVerdict::CapabilityDenied { needed, granted } => {
                let missing = granted.missing(needed);
                write!(
                    f,
                    "capability denied: needs {needed}, scope grants {granted} (missing: {missing})"
                )
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use blaze_own::testing::heap;

    use crate::ids::{Ty, UintTy};
    use crate::pat_ty::SymLen;
    use crate::unsafe_cap::{
        CapParseError, CapabilityDeniedError, ContractVerdict, DischargeTier, SafetyContract,
        SafetyPlace, SafetyPredicate, UnsafeCapError, UnsafeCapSet, WxPerm,
    };

    #[test]
    fn obligations_cannot_omit_their_hazards_from_declared_caps() {
        let h = heap();
        let mut contract = SafetyContract::with_obligations_in(
            UnsafeCapSet::FFI,
            &[SafetyPredicate::Initialized { place: SafetyPlace(1) }],
            h.alloc(),
        );
        assert_eq!(contract.missing_caps(UnsafeCapSet::FFI), UnsafeCapSet::INIT);
        contract.push_obligation(SafetyPredicate::NonNull { ptr: SafetyPlace(2) });
        let granted = UnsafeCapSet::FFI.union(UnsafeCapSet::INIT);
        assert_eq!(contract.missing_caps(granted), UnsafeCapSet::RAW_PTR);
        assert!(contract.check_capabilities(granted).is_err());
    }

    #[test]
    fn runtime_tier_cannot_certify_static_discharge() {
        let verdict = ContractVerdict::DischargedStatically { tier: DischargeTier::RuntimeAssert };
        assert!(!verdict.is_discharged_statically());
        assert!(verdict.needs_runtime_assert());
    }

    #[test]
    fn least_privilege_bounds_denies_ffi_transmute_asm_and_other_caps() {
        let h = heap();
        let alloc = h.alloc();

        let granted = UnsafeCapSet::BOUNDS;
        assert!(granted.contains(UnsafeCapSet::NONE));
        assert!(granted.contains(UnsafeCapSet::BOUNDS));
        assert_eq!(granted.missing(UnsafeCapSet::BOUNDS), UnsafeCapSet::NONE);

        // `unsafe(bounds)` MUST deny FFI, TRANSMUTE, ASM, INIT, ALIAS, RAW_PTR, STATIC_MUT.
        let denied_caps = [
            UnsafeCapSet::INIT,
            UnsafeCapSet::FFI,
            UnsafeCapSet::TRANSMUTE,
            UnsafeCapSet::ALIAS,
            UnsafeCapSet::ASM,
            UnsafeCapSet::RAW_PTR,
            UnsafeCapSet::STATIC_MUT,
        ];
        for cap in denied_caps {
            assert!(!granted.contains(cap), "unsafe(bounds) must deny {cap}");
            assert_eq!(granted.missing(cap), cap);
            assert_eq!(
                granted.check_grants(cap),
                Err(CapabilityDeniedError { needed: cap, granted })
            );
        }

        // Combined requirement `BOUNDS | FFI | ASM` under `unsafe(bounds)` reports exact missing
        // bits `FFI | ASM`.
        let needed = UnsafeCapSet::BOUNDS.union(UnsafeCapSet::FFI).union(UnsafeCapSet::ASM);
        let expected_missing = UnsafeCapSet::FFI.union(UnsafeCapSet::ASM);
        assert!(!granted.contains(needed));
        assert_eq!(granted.missing(needed), expected_missing);
        assert_eq!(expected_missing.format_caps(alloc).as_str(), "ffi, asm");
        assert_eq!(UnsafeCapSet::NONE.format_caps(alloc).as_str(), "none");
        assert!(UnsafeCapSet::ALL.contains(needed));

        // Parsing single names and delimited lists.
        assert_eq!(UnsafeCapSet::parse_cap_name("bounds"), Some(UnsafeCapSet::BOUNDS));
        assert_eq!(UnsafeCapSet::parse_cap_name("init"), Some(UnsafeCapSet::INIT));
        assert_eq!(UnsafeCapSet::parse_cap_name("ffi"), Some(UnsafeCapSet::FFI));
        assert_eq!(UnsafeCapSet::parse_cap_name("transmute"), Some(UnsafeCapSet::TRANSMUTE));
        assert_eq!(UnsafeCapSet::parse_cap_name("alias"), Some(UnsafeCapSet::ALIAS));
        assert_eq!(UnsafeCapSet::parse_cap_name("asm"), Some(UnsafeCapSet::ASM));
        assert_eq!(UnsafeCapSet::parse_cap_name("raw_ptr"), Some(UnsafeCapSet::RAW_PTR));
        assert_eq!(UnsafeCapSet::parse_cap_name("static_mut"), Some(UnsafeCapSet::STATIC_MUT));
        assert_eq!(UnsafeCapSet::parse_cap_name("unknown_cap"), None);

        let parsed = UnsafeCapSet::parse_cap_list("bounds | init, raw_ptr");
        assert_eq!(
            parsed,
            Ok(UnsafeCapSet::BOUNDS.union(UnsafeCapSet::INIT).union(UnsafeCapSet::RAW_PTR))
        );
        assert_eq!(UnsafeCapSet::parse_cap_list("  "), Err(CapParseError::EmptyList));
        assert_eq!(UnsafeCapSet::parse_cap_list("bounds, nope"), Err(CapParseError::UnknownCapability));

        // Verify Rule 93 `enum_from!` conversions into `UnsafeCapError`.
        let parse_err: UnsafeCapError = CapParseError::EmptyList.into();
        assert_eq!(parse_err, UnsafeCapError::Parse(CapParseError::EmptyList));
        let denied_err: UnsafeCapError =
            CapabilityDeniedError { needed: UnsafeCapSet::FFI, granted }.into();
        assert_eq!(
            denied_err,
            UnsafeCapError::Denied(CapabilityDeniedError { needed: UnsafeCapSet::FFI, granted })
        );
    }

    #[test]
    fn tiered_discharge_priority_order_is_strict() {
        let t1 = DischargeTier::TypeSystem;
        let t2 = DischargeTier::FastSmt;
        let t3 = DischargeTier::LeanTheorem(0xCAFE_BABE);
        let t4 = DischargeTier::RuntimeAssert;

        // Strict priority ordering: TypeSystem > FastSmt > LeanTheorem > RuntimeAssert.
        assert!(t1 > t2);
        assert!(t2 > t3);
        assert!(t3 > t4);
        assert!(t1 > t4);
        assert!(t1.is_static());
        assert!(t2.is_static());
        assert!(t3.is_static());
        assert!(!t4.is_static());

        // `pick_best` chooses the strongest witness; `combine_weakest` computes contract summary.
        assert_eq!(DischargeTier::pick_best(t1, t2), t1);
        assert_eq!(DischargeTier::pick_best(t3, t2), t2);
        assert_eq!(DischargeTier::pick_best(t4, t3), t3);
        assert_eq!(DischargeTier::combine_weakest(t1, t2), t2);
        assert_eq!(DischargeTier::combine_weakest(t2, t3), t3);
        assert_eq!(DischargeTier::combine_weakest(t3, t4), t4);
    }

    #[test]
    fn safety_contract_predicates_and_wx_invariant() {
        let h = heap();
        let alloc = h.alloc();

        let p_bounds = SafetyPredicate::InBounds { idx: SafetyPlace::new(1), len: SymLen(7) };
        let p_pod = SafetyPredicate::ValidPod { ty: Ty::uint(UintTy::U32) };
        let p_init = SafetyPredicate::Initialized { place: SafetyPlace::new(2) };
        let p_disjoint =
            SafetyPredicate::Disjoint { a: SafetyPlace::new(3), b: SafetyPlace::new(4) };
        let p_wx = SafetyPredicate::WxState {
            page: SafetyPlace::new(5),
            required: WxPerm::ReadExec,
        };
        let p_lean = SafetyPredicate::CustomTheorem { lean_id: 42 };

        assert_eq!(p_bounds.required_cap(), UnsafeCapSet::BOUNDS);
        assert_eq!(p_pod.required_cap(), UnsafeCapSet::TRANSMUTE);
        assert_eq!(p_init.required_cap(), UnsafeCapSet::INIT);
        assert_eq!(p_disjoint.required_cap(), UnsafeCapSet::ALIAS);
        assert_eq!(p_wx.required_cap(), UnsafeCapSet::RAW_PTR);
        assert_eq!(p_lean.required_cap(), UnsafeCapSet::NONE);

        // W^X invariant: no WxPerm is both writable and executable.
        for perm in [WxPerm::ReadOnly, WxPerm::ReadWrite, WxPerm::ReadExec] {
            assert!(!(perm.is_writable() && perm.is_executable()));
        }

        let mut contract = SafetyContract::with_obligations_in(
            UnsafeCapSet::BOUNDS.union(UnsafeCapSet::INIT),
            &[p_bounds],
            alloc,
        );
        contract.push_obligation(p_init);
        assert_eq!(contract.obligations().len(), 2);
        assert!(!contract.is_capability_allowed(UnsafeCapSet::BOUNDS));
        assert_eq!(contract.missing_caps(UnsafeCapSet::BOUNDS), UnsafeCapSet::INIT);
        assert_eq!(
            contract.check_capabilities(UnsafeCapSet::BOUNDS),
            Err(ContractVerdict::CapabilityDenied {
                needed: UnsafeCapSet::BOUNDS.union(UnsafeCapSet::INIT),
                granted: UnsafeCapSet::BOUNDS,
            })
        );
        assert!(contract.is_capability_allowed(UnsafeCapSet::BOUNDS.union(UnsafeCapSet::INIT)));
    }
}
