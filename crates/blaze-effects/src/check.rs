//! A summary judged at its root, then checked against what is declared, and a value passed to a
//! bounded parameter checked against the bound; each refusal names the word and its chain.
//!
//! **The root's judgement.** `state` through parameter `j` by hops `m` is the caller's business
//! only when `m` joined with the parameter's own first hop is `Shared`: memory reached only by
//! `&mut`, `Box` or by value is the caller's to hand over exclusively, and the signature says so
//! (`fn bump(x: &mut u32)` is pure). A `&RefCell` parameter's interior is shared: mutating it is
//! `state`. A closure's environment is its parameter 0 (`&Self` for `Fn`, by value for
//! `FnOnce`): what it captures by shared reference and mutates is `state` the same way.
#![blaze::sans_io]

#[cfg(feature = "cap")]
use blaze_cap::CapSet;
use blaze_own::cap::{BTreeMap, BTreeSet, Vec};
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, Refused};
use blaze_ty::effect_ty::{EFFECT_BITS, EffectError, EffectSet, check_exact_effects};

use crate::guard;
use crate::facts::{Mode, Target};
#[cfg(feature = "cap")]
use crate::marks::EffectCapBridge;
use crate::marks::{EffectEdition, ItemRow, MarkError};
use crate::scan::{BoundArg, Cause, Via, Witness};
use crate::solve::Summary;

/// Structured compile-time evaluation (CTFE) refusal naming the exact blocking
/// intrinsic effects and/or non-arena capabilities.
#[cfg(feature = "cap")]
#[blaze::no_auto]
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct CtfeEligibilityError {
    pub blocking_effects: EffectSet,
    pub blocking_caps: CapSet,
}

#[cfg(feature = "cap")]
impl core::fmt::Debug for CtfeEligibilityError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("CtfeEligibilityError")
            .field("blocking_effects", &self.blocking_effects)
            .field("blocking_caps", &self.blocking_caps.bits())
            .finish()
    }
}

#[cfg(feature = "cap")]
impl CtfeEligibilityError {
    pub const fn blocking_effects(self) -> EffectSet {
        self.blocking_effects
    }

    pub const fn blocking_caps(self) -> CapSet {
        self.blocking_caps
    }

    /// Report both blocking rows in canonical order without allocating.
    pub fn format_one_shot_witness(&self, out: &mut dyn core::fmt::Write) -> core::fmt::Result {
        out.write_str("cannot evaluate at compile time")?;
        let mut prefix = ": function has ";
        if !self.blocking_effects.is_pure() {
            write!(out, "{prefix}{}", self.blocking_effects)?;
            prefix = " and ";
        }
        if !self.blocking_caps.is_empty() {
            out.write_str(prefix)?;
            out.write_str("using (")?;
            let mut separator = "";
            for (name, domain) in CapSet::DOMAINS {
                if self.blocking_caps.contains(domain) {
                    out.write_str(separator)?;
                    out.write_str(name)?;
                    separator = ", ";
                }
            }
            out.write_str(")")?;
        }
        Ok(())
    }
}

#[cfg(feature = "cap")]
impl core::fmt::Display for CtfeEligibilityError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        self.format_one_shot_witness(f)
    }
}

/// Canonical CTFE eligibility oracle for `blaze-2026.11` and later.
/// Pure functions may use only `using ()` or a compile-time arena via `using (alloc)`.
#[cfg(feature = "cap")]
pub const fn check_ctfe_eligibility(
    effects: EffectSet,
    caps: CapSet,
) -> Result<(), CtfeEligibilityError> {
    let blocking_effects = effects.ctfe_blocking_effects();
    let packed = EffectCapBridge::legacy_caps_from_effects(effects.capability_bits());
    let blocking_caps = caps.union(packed).ctfe_blocking_caps();
    if blocking_effects.is_pure() && blocking_caps.is_empty() {
        Ok(())
    } else {
        Err(CtfeEligibilityError { blocking_effects, blocking_caps })
    }
}

/// A summary as its root sees it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Judged<I> {
    pub row: EffectSet,
    /// The first site of each word (`state` through the parameter that made it count).
    pub witness: [Option<Witness<I>>; EFFECT_BITS],
}

/// Judges `summary` at its root.
pub fn judge<I: Copy + Ord>(summary: &Summary<I>) -> Judged<I> {
    let mut row = summary.row;
    let mut witness = summary.witness;
    if !row.contains(EffectSet::STATE) {
        let shared = summary.via.iter().filter(|v| {
            let first = match summary.hops.get(crate_usize(v.param)) {
                // A pointer parameter: its type's hop.
                Some(Some(h)) => *h,
                // Passed by value: the caller handed it over.
                Some(None) => Mode::Excl,
                // A parameter the summary does not know: held as shared, never assumed owned.
                None => Mode::Shared,
            };
            v.mode.join(first) == Mode::Shared
        });
        if let Some(v) = shared.min_by_key(|v| via_key(**v)) {
            row = row.union(EffectSet::STATE);
            if let Some(slot) = EffectSet::STATE.first().and_then(|i| witness.get_mut(i)) {
                *slot = Some(v.witness);
            }
        }
    }
    Judged { row, witness }
}

// External summaries can repeat a parameter. Follow its strongest path, breaking
// ties by site and cause so the root and the chain agree on the same witness.
pub(crate) fn via_key<I: Copy + Ord>(v: Via<I>) -> impl Ord {
    (v.param, core::cmp::Reverse(v.mode), v.witness.at.lo, v.witness.at.hi, v.witness.cause)
}

fn crate_usize(n: u32) -> usize {
    blaze_int::Cast::<u32, usize>::widen(n)
}

/// What an item declares.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Declared {
    /// `#[blaze::expect(..)]`: exactly these words (a stale word is an error too).
    Exact(EffectSet),
    /// The absences (`pure`, `noalloc`, `nopanic`, `nonblocking`), intersected: at most these.
    Bound(EffectSet),
}

impl Declared {
    const fn row(self) -> EffectSet {
        match self {
            Self::Exact(row) | Self::Bound(row) => row,
        }
    }

    /// The legacy absences as one bound, `None` when none is written. `pure` is
    /// [`EffectSet::PURE_BOUND`] (no `state`, no `block`; D227); `noalloc`, `nopanic` and
    /// `nonblocking` each take one word away.
    pub fn from_marks(pure: bool, noalloc: bool, nopanic: bool, nonblocking: bool) -> Option<Declared> {
        if !(pure || noalloc || nopanic || nonblocking) {
            return None;
        }
        let mut drop = EffectSet::PURE;
        if noalloc {
            drop = drop.union(EffectSet::ALLOC);
        }
        if nopanic {
            drop = drop.union(EffectSet::PANIC);
        }
        if nonblocking {
            drop = drop.union(EffectSet::BLOCK);
        }
        let base = if pure { EffectSet::PURE_BOUND } else { EffectSet::HOST_ALL };
        Some(Declared::Bound(base.difference(drop)))
    }
}

/// A declaration the body does not keep.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Violation<I> {
    pub error: EffectError,
    /// The reported word and its witness (`None` for a stale row word).
    pub word: EffectSet,
    pub witness: Option<Witness<I>>,
}

// A declared host word need not occur in the body.
const fn declared_device_violations(declared_row: EffectSet, observed: EffectSet) -> EffectSet {
    let declared_bad = declared_row.device_violations();
    let observed_bad = observed.device_violations();
    let host_in_device = if declared_row.contains(EffectSet::DEVICE) {
        observed.intersection(EffectSet::DEVICE_FORBIDDEN)
    } else {
        EffectSet::PURE
    };
    declared_bad.union(observed_bad).union(host_in_device)
}

/// Checks `judged` against `declared`.
pub fn check_declared<I: Copy>(judged: &Judged<I>, declared: Declared) -> Result<(), Violation<I>> {
    let missing = declared_device_violations(declared.row(), judged.row);
    if !missing.is_pure() {
        let error = EffectError::UndeclaredEffects { missing };
        let (word, witness) = first_site(judged, missing);
        return Err(Violation { error, word, witness });
    }
    check_row(judged, declared)
}

fn first_site<I: Copy>(judged: &Judged<I>, set: EffectSet) -> (EffectSet, Option<Witness<I>>) {
    match set.first().and_then(|i| EffectSet::bit(i).map(|b| (i, b))) {
        Some((i, b)) if judged.row.contains(b) => (b, judged.witness.get(i).copied().flatten()),
        Some((_, b)) => (b, None),
        None => (EffectSet::PURE, None),
    }
}

// Both callers check device compatibility before projecting observations.
fn check_row<I: Copy>(judged: &Judged<I>, declared: Declared) -> Result<(), Violation<I>> {
    let error = match declared {
        Declared::Exact(row) => match check_exact_effects(row, judged.row) {
            Ok(()) => return Ok(()),
            Err(e) => e,
        },
        Declared::Bound(bound) => {
            let missing = judged.row.difference(bound);
            if missing.is_pure() {
                return Ok(());
            }
            EffectError::UndeclaredEffects { missing }
        }
    };
    let set = match error {
        EffectError::UndeclaredEffects { missing } => missing,
        EffectError::UnfulfilledEffects { extra } => extra,
        EffectError::FnPtrEffectMismatch { found, .. } => found,
        EffectError::FnHeaderIncompatible => EffectSet::PURE,
    };
    let (word, witness) = first_site(judged, set);
    Err(Violation { error, word, witness })
}

/// The first failed obligation for an item's edition.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum EditionCheckError<I> {
    MalformedMark(MarkError),
    Intrinsic(Violation<I>),
    /// The body performs `/ {device}`. Adding it to the bound would form an illegal
    /// row until the conflicting host-only effects are removed from the bound.
    DeviceBoundConflict {
        forbidden_in_bound: EffectSet,
        violation: Violation<I>,
    },
    /// A device body performed host-only effects (`alloc`, `block`, `suspend`, `fs`, `net`).
    HostInDevice {
        forbidden: EffectSet,
        word: EffectSet,
        witness: Option<Witness<I>>,
    },
    MissingUsingCaps {
        /// Legacy observations that require separate `using` clauses.
        caps: EffectSet,
        word: EffectSet,
        witness: Option<Witness<I>>,
    },
}

/// Resolve the declaration first, then check intrinsic effects before reporting
/// any remaining legacy capability observations to the `using` checker.
pub fn check_item_for_edition<I: Copy>(
    judged: &Judged<I>,
    item: ItemRow,
    edition: EffectEdition,
) -> Result<(), EditionCheckError<I>> {
    let effective = item.effective_for_edition(edition).map_err(EditionCheckError::MalformedMark)?;
    let Some(declared) = effective else {
        return Ok(());
    };
    // Neither a trusted mark nor a using clause permits host operations on a device.
    let declared_row = declared.row();
    let forbidden = declared_device_violations(declared_row, judged.row);
    if !forbidden.is_pure() {
        let (word, witness) = first_site(judged, forbidden);
        return Err(EditionCheckError::HostInDevice { forbidden, word, witness });
    }
    let mut observed = judged.row;
    if let ItemRow::Trusted { trusted, .. } = item {
        observed = observed.difference(trusted);
    }
    let (row, caps) = match edition {
        EffectEdition::LegacyRust => (observed, EffectSet::PURE),
        EffectEdition::Blaze2026_11 => (observed.intrinsic_only(), observed.capability_bits()),
    };
    if let Err(violation) = check_row(&Judged { row, ..*judged }, declared) {
        let forbidden_in_bound = declared_row.intersection(EffectSet::DEVICE_FORBIDDEN);
        if let EffectError::UndeclaredEffects { .. } = violation.error
            && judged.row.contains(EffectSet::DEVICE)
            && !forbidden_in_bound.is_pure()
        {
            let (word, witness) = first_site(judged, EffectSet::DEVICE);
            let violation = Violation { word, witness, ..violation };
            return Err(EditionCheckError::DeviceBoundConflict { forbidden_in_bound, violation });
        }
        return Err(EditionCheckError::Intrinsic(violation));
    }
    if !caps.is_pure() {
        let (word, witness) = first_site(judged, caps);
        return Err(EditionCheckError::MissingUsingCaps { caps, word, witness });
    }
    Ok(())
}

/// A proposed edit, independent of source locations and the rendering of item names.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum RowFixAction {
    AddIntrinsicRow(EffectSet),
    RemoveStaleRow(EffectSet),
    AddUsingCapabilities(EffectSet),
    ForbidHostInDevice(EffectSet),
    CoerceFnPtr { expected: EffectSet, found: EffectSet },
    IncompatibleFnHeader,
}

impl core::fmt::Display for RowFixAction {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match *self {
            Self::AddIntrinsicRow(row) => write!(f, "add {row}"),
            Self::RemoveStaleRow(row) => write!(f, "remove {row}"),
            Self::AddUsingCapabilities(caps) => {
                let caps = caps.capability_bits();
                let mut separator = "add using ";
                for (name, bit) in EffectSet::WORDS {
                    if caps.contains(bit) {
                        f.write_str(separator)?;
                        f.write_str(name)?;
                        separator = ", ";
                    }
                }
                Ok(())
            }
            Self::ForbidHostInDevice(row) => write!(f, "remove host effect {row} from / {{device}}"),
            Self::CoerceFnPtr { expected, found } => {
                write!(f, "change function pointer effects from {found} to {expected}")
            }
            Self::IncompatibleFnHeader => f.write_str("match function pointer ABI, safety and variadic flags"),
        }
    }
}

impl<I> Violation<I> {
    /// Suggest an edit for the legacy checker, which accepts packed capability bits.
    pub const fn suggested_fix(&self) -> RowFixAction {
        self.suggested_fix_for_edition(EffectEdition::LegacyRust)
    }

    /// Recover the device context omitted from the legacy checker's missing words.
    pub const fn suggested_fix_for_declared(
        &self,
        declared: Declared,
        observed: EffectSet,
        edition: EffectEdition,
    ) -> RowFixAction {
        let declared_row = declared.row();
        if let EffectError::UndeclaredEffects { missing } = self.error
            && declared_row.union(observed).contains(EffectSet::DEVICE)
        {
            let missing_host = missing.intersection(EffectSet::DEVICE_FORBIDDEN);
            if !missing_host.is_pure() {
                return RowFixAction::ForbidHostInDevice(missing_host);
            }
            let declared_host = declared_row.intersection(EffectSet::DEVICE_FORBIDDEN);
            if !declared_host.is_pure() {
                return RowFixAction::ForbidHostInDevice(declared_host);
            }
        }
        self.suggested_fix_for_edition(edition)
    }

    pub const fn suggested_fix_for_edition(&self, edition: EffectEdition) -> RowFixAction {
        match self.error {
            EffectError::UndeclaredEffects { missing } => {
                let forbidden = missing.device_violations();
                if !forbidden.is_pure() {
                    RowFixAction::ForbidHostInDevice(forbidden)
                } else if !edition.forbids_capability_effects() {
                    RowFixAction::AddIntrinsicRow(missing)
                } else if missing.is_pure_intrinsic() && missing.has_legacy_capability_bits() {
                    RowFixAction::AddUsingCapabilities(missing.capability_bits())
                } else {
                    RowFixAction::AddIntrinsicRow(missing.intrinsic_only())
                }
            }
            EffectError::UnfulfilledEffects { extra } => RowFixAction::RemoveStaleRow(extra),
            EffectError::FnPtrEffectMismatch { expected, found } => {
                RowFixAction::CoerceFnPtr { expected, found }
            }
            EffectError::FnHeaderIncompatible => RowFixAction::IncompatibleFnHeader,
        }
    }
}

impl<I> EditionCheckError<I> {
    pub const fn suggested_fix(&self) -> Option<RowFixAction> {
        match self {
            Self::MalformedMark(_) => None,
            // Intrinsic observations were already projected for the item's edition.
            Self::Intrinsic(v) => Some(v.suggested_fix()),
            Self::DeviceBoundConflict { forbidden_in_bound, .. } => {
                Some(RowFixAction::ForbidHostInDevice(*forbidden_in_bound))
            }
            Self::HostInDevice { forbidden, .. } => Some(RowFixAction::ForbidHostInDevice(*forbidden)),
            Self::MissingUsingCaps { caps, .. } => Some(RowFixAction::AddUsingCapabilities(*caps)),
        }
    }
}

impl<I: Copy> EditionCheckError<I> {
    /// The index used by `chain` and the first site, if the refusal has a site.
    pub const fn primary_witness(&self) -> Option<(usize, Witness<I>)> {
        let (word, witness) = match self {
            Self::MalformedMark(_) => return None,
            Self::Intrinsic(v) | Self::DeviceBoundConflict { violation: v, .. } => (v.word, v.witness),
            Self::HostInDevice { word, witness, .. }
            | Self::MissingUsingCaps { word, witness, .. } => (*word, *witness),
        };
        if let (Some(index), Some(site)) = (word.first(), witness) {
            return Some((index, site));
        }
        None
    }
}

/// One step of a refusal's chain: the body it is in, and the site.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Step<I> {
    pub body: I,
    pub witness: Witness<I>,
}

impl<I: Copy + Ord> Step<I> {
    fn next<'s>(self, word: usize, summary: &impl Fn(I) -> Option<&'s Summary<I>>) -> Option<Self>
    where
        I: 's,
    {
        let Cause::Call { callee, via } = self.witness.cause else { return None };
        let s = summary(callee)?;
        let witness = match via {
            None => s.witness.get(word).copied().flatten(),
            Some(p) => s.via.iter().filter(|v| v.param == p)
                .min_by_key(|v| via_key(**v)).map(|v| v.witness),
        }?;
        Some(Self { body: callee, witness })
    }
}

/// The chain of `word` from `root`'s witness down to the primitive, through each callee's
/// summary (`summary` looks one up); ends at a site the body has itself, at a row, at an unseen
/// call, at recursion, or at a body met twice. Use [`try_chain`] to handle allocation refusal.
pub fn chain<'s, I: Copy + Ord + 's>(
    root: I,
    first: Witness<I>,
    word: usize,
    summary: impl Fn(I) -> Option<&'s Summary<I>>,
) -> Vec<Step<I>> using alloc: Alloc<'_> {
    match try_chain(root, first, word, summary) {
        Ok(steps) => steps,
        Err(error) => allocation_failed(error.why, alloc),
    }
}

/// Like [`chain`], returning a refusal instead of a partial chain on allocation failure.
pub fn try_chain<'s, I: Copy + Ord + 's>(
    root: I,
    first: Witness<I>,
    word: usize,
    summary: impl Fn(I) -> Option<&'s Summary<I>>,
) -> Result<Vec<Step<I>>, WitnessAllocError> using alloc: Alloc<'_> {
    collect_chain(Step { body: root, witness: first }, word, summary, core::convert::identity)
}

fn collect_chain<'s, I: Copy + Ord + 's, T: Copy>(
    mut step: Step<I>,
    word: usize,
    summary: impl Fn(I) -> Option<&'s Summary<I>>,
    project: impl Fn(Step<I>) -> T,
) -> Result<Vec<T>, WitnessAllocError> using alloc: Alloc<'_> {
    let mut steps = guard(Vec::<T>::new(), alloc);
    let mut seen = guard(BTreeSet::new(), alloc);
    while seen.try_insert(step.body)? {
        steps.try_push(project(step))?;
        let Some(next) = step.next(word, &summary) else { break };
        step = next;
    }
    Ok(LinearGuard::dismiss(steps))
}

// The ladder's original signatures have no allocation error channel. Keep their
// fail-fast policy at that boundary, including the allocator's refusal details.
#[cold]
#[track_caller]
fn allocation_failed(why: AllocFailure, alloc: Alloc<'_>) -> ! {
    match blaze_own::alloc_ref::Describe::refusal(&alloc) {
        Some(full) => panic!("blaze-effects: {why}: {full}"),
        None => panic!("blaze-effects: {why}"),
    }
}

/// The evidence at one body-relative site, independent of how names are printed.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum WitnessStepKind<I> {
    Primitive(crate::scan::Op),
    Call { callee: I, via_param: Option<u32> },
    DeclaredRow(crate::facts::RowFrom),
    Unseen(crate::facts::Unseen),
    Cycle { callee: I },
}

impl<I: Copy> WitnessStepKind<I> {
    pub const fn from_cause(cause: Cause<I>) -> Self {
        match cause {
            Cause::Op(op) => Self::Primitive(op),
            Cause::Call { callee, via } => Self::Call { callee, via_param: via },
            Cause::Row(from) => Self::DeclaredRow(from),
            Cause::Unseen(unseen) => Self::Unseen(unseen),
            Cause::Recursion { callee } => Self::Cycle { callee },
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct StructuredStep<I> {
    pub body: I,
    pub span: blaze_air::Span,
    pub kind: WitnessStepKind<I>,
}

impl<I: Copy> StructuredStep<I> {
    pub const fn from_step(step: Step<I>) -> Self {
        Self {
            body: step.body,
            span: step.witness.at,
            kind: WitnessStepKind::from_cause(step.witness.cause),
        }
    }
}

/// Allocation failed while recording a witness or tracking visited bodies.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct WitnessAllocError {
    pub why: AllocFailure,
}

impl<T> From<Refused<T>> for WitnessAllocError {
    fn from(refused: Refused<T>) -> Self {
        Self { why: refused.why }
    }
}

#[blaze::linear]
pub struct WitnessDiagnostic<I> {
    pub fix: RowFixAction,
    pub word: EffectSet,
    pub steps: Vec<StructuredStep<I>>,
}

impl<I> DropWith<Alloc<'_>> for WitnessDiagnostic<I> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.steps.drop_with(alloc);
    }
}

impl<I> WitnessDiagnostic<I> {
    pub fn steps(&self) -> &[StructuredStep<I>] {
        self.steps.as_slice()
    }

    pub fn format_one_shot_fix<F>(&self, name_of: F, out: &mut dyn core::fmt::Write) -> core::fmt::Result
    where
        I: Copy,
        F: Fn(I, &mut dyn core::fmt::Write) -> core::fmt::Result,
    {
        write!(out, "{}", self.fix)?;
        let mut separator = " — reached via ";
        for step in self.steps() {
            out.write_str(separator)?;
            name_of(step.body, out)?;
            separator = " -> ";
        }
        Ok(())
    }
}

/// Walk the same edges as [`chain`], keeping the first visit to each body.
pub fn build_witness_diagnostic<'s, I: Copy + Ord + 's>(
    root: I,
    fix: RowFixAction,
    word: EffectSet,
    first: Option<Witness<I>>,
    summary: impl Fn(I) -> Option<&'s Summary<I>>,
) -> Result<WitnessDiagnostic<I>, WitnessAllocError> using alloc: Alloc<'_> {
    let steps = if let (Some(witness), Some(index)) = (first, word.first()) {
        collect_chain(Step { body: root, witness }, index, summary, StructuredStep::from_step)?
    } else {
        Vec::new()
    };
    Ok(WitnessDiagnostic { fix, word, steps })
}

/// With a declaration, use [`diagnose_violation_for_declared`] so legacy
/// [`check_declared`] device violations get the correct repair. For edition
/// checks, use [`diagnose_edition_error`].
pub fn diagnose_violation<'s, I: Copy + Ord + 's>(
    root: I,
    violation: Violation<I>,
    edition: EffectEdition,
    summary: impl Fn(I) -> Option<&'s Summary<I>>,
) -> Result<WitnessDiagnostic<I>, WitnessAllocError> using alloc: Alloc<'_> {
    let fix = violation.suggested_fix_for_edition(edition);
    diagnose_with_fix(root, violation, fix, summary)
}

/// Select a repair using the declaration and judged body row, then trace its witness.
pub fn diagnose_violation_for_declared<'s, I: Copy + Ord + 's>(
    root: I,
    violation: Violation<I>,
    declared: Declared,
    observed: EffectSet,
    edition: EffectEdition,
    summary: impl Fn(I) -> Option<&'s Summary<I>>,
) -> Result<WitnessDiagnostic<I>, WitnessAllocError> using alloc: Alloc<'_> {
    let fix = violation.suggested_fix_for_declared(declared, observed, edition);
    diagnose_with_fix(root, violation, fix, summary)
}

fn diagnose_with_fix<'s, I: Copy + Ord + 's>(
    root: I,
    violation: Violation<I>,
    fix: RowFixAction,
    summary: impl Fn(I) -> Option<&'s Summary<I>>,
) -> Result<WitnessDiagnostic<I>, WitnessAllocError> using alloc: Alloc<'_> {
    // A legacy violation may lead with a capability that the intrinsic repair omits.
    // Its site cannot witness a different word.
    let words = match fix {
        RowFixAction::AddIntrinsicRow(row)
        | RowFixAction::AddUsingCapabilities(row)
        | RowFixAction::RemoveStaleRow(row) => row,
        // A forbidden host word may occur only in the bound, with DEVICE at the body site.
        RowFixAction::ForbidHostInDevice(forbidden)
            if !forbidden.contains(violation.word) && violation.word != EffectSet::DEVICE =>
        {
            let word = EffectSet::DEVICE;
            let witness = word.first().and_then(|i| {
                summary(root).and_then(|s| s.witness.get(i).copied().flatten())
            });
            return build_witness_diagnostic(root, fix, word, witness, summary);
        }
        RowFixAction::ForbidHostInDevice(_)
        | RowFixAction::CoerceFnPtr { .. }
        | RowFixAction::IncompatibleFnHeader => violation.word,
    };
    if !words.contains(violation.word) && let Some(word) = words.first().and_then(EffectSet::bit) {
        let witness = summary(root).and_then(|s| first_site(&judge(s), word).1);
        return build_witness_diagnostic(root, fix, word, witness, summary);
    }
    build_witness_diagnostic(root, fix, violation.word, violation.witness, summary)
}

/// A malformed mark has no body-level repair. Stale rows have a fix but no sites.
pub fn diagnose_edition_error<'s, I: Copy + Ord + 's>(
    root: I,
    err: EditionCheckError<I>,
    edition: EffectEdition,
    summary: impl Fn(I) -> Option<&'s Summary<I>>,
) -> Result<Option<WitnessDiagnostic<I>>, WitnessAllocError> using alloc: Alloc<'_> {
    match err {
        EditionCheckError::MalformedMark(_) => Ok(None),
        EditionCheckError::Intrinsic(v) => diagnose_violation(root, v, edition, summary).map(Some),
        EditionCheckError::DeviceBoundConflict { forbidden_in_bound, violation } => build_witness_diagnostic(
            root,
            RowFixAction::ForbidHostInDevice(forbidden_in_bound),
            violation.word,
            violation.witness,
            summary,
        )
        .map(Some),
        EditionCheckError::HostInDevice { forbidden, word, witness } => {
            build_witness_diagnostic(root, RowFixAction::ForbidHostInDevice(forbidden), word, witness, summary)
                .map(Some)
        }
        EditionCheckError::MissingUsingCaps { caps, word, witness } => {
            build_witness_diagnostic(root, RowFixAction::AddUsingCapabilities(caps), word, witness, summary)
                .map(Some)
        }
    }
}

/// A value passed to a bounded parameter that does more than the bound allows.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ArgViolation<I> {
    pub arg: BoundArg<I>,
    /// The words the value has beyond the bound, and the first one's witness inside the value's
    /// body (`None` for a row or an unseen value: the call site is the witness).
    pub extra: EffectSet,
    pub witness: Option<Witness<I>>,
}

/// Checks each value passed to a bounded parameter (`#[blaze::pure] F`): its body's judged
/// summary, its row, or every word when it is unseen, against the bound. `summary` looks up a
/// settled summary; a body with none yet is an error of the driver's order (it solves the
/// values first), returned as `Err(inst)`. Use [`try_check_bound_args`] to handle allocation refusal.
pub fn check_bound_args<'s, I: Copy + Ord + 's>(
    args: &[BoundArg<I>],
    summary: impl Fn(I) -> Option<&'s Summary<I>>,
) -> Result<Vec<ArgViolation<I>>, I> using alloc: Alloc<'_> {
    match try_check_bound_args(args, summary) {
        Ok(out) => Ok(out),
        Err(BoundArgError::Unsolved(i)) => Err(i),
        Err(BoundArgError::Allocation(why)) => allocation_failed(why, alloc),
    }
}

/// An unsettled summary and a refused allocation require different recovery.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BoundArgError<I> {
    Unsolved(I),
    Allocation(AllocFailure),
}

/// Like [`check_bound_args`], reporting a refusal without returning partial results.
pub fn try_check_bound_args<'s, I: Copy + Ord + 's>(
    args: &[BoundArg<I>],
    summary: impl Fn(I) -> Option<&'s Summary<I>>,
) -> Result<Vec<ArgViolation<I>>, BoundArgError<I>> using alloc: Alloc<'_> {
    let mut out = guard(Vec::new(), alloc);
    let mut judged = guard(BTreeMap::<I, Judged<I>>::new(), alloc);
    // Canonicalize before lookup so even the first missing summary is deterministic.
    let mut ordered = guard(Vec::try_from_slice(args).map_err(BoundArgError::Allocation)?, alloc);
    ordered.sort_unstable_by_key(|a| (a.at.lo, a.at.hi, a.arg, a.bound, a.value));
    for a in ordered.iter() {
        let (row, witness) = match a.value {
            Target::Body(i) | Target::Allocator(i) => {
                let j = match judged.get(&i) {
                    Some(j) => *j,
                    None => {
                        let s = summary(i).ok_or(BoundArgError::Unsolved(i))?;
                        let j = judge(s);
                        let _previous = judged.try_insert(i, j)
                            .map_err(|refused| BoundArgError::Allocation(refused.why))?;
                        j
                    }
                };
                (j.row, Some(j.witness))
            }
            Target::Row { row, .. } => (row, None),
            Target::Unseen(_) => (EffectSet::HOST_ALL, None),
        };
        // A broad bound cannot legalize host operations in device code.
        let extra = row.difference(a.bound).union(row.device_violations());
        if extra.is_pure() {
            continue;
        }
        let w = match (witness, extra.first()) {
            (Some(ws), Some(i)) => ws.get(i).copied().flatten(),
            (None, _) | (Some(_), None) => None,
        };
        out.try_push(ArgViolation { arg: *a, extra, witness: w })
            .map_err(|refused| BoundArgError::Allocation(refused.why))?;
    }
    Ok(LinearGuard::dismiss(out))
}
