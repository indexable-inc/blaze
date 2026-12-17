//! `capability-in-sans-io` (`#[blaze::capability]` firewall for `#![blaze::sans_io]` ADTs;
//! `docs/plan/design/drop-with.md`, section 6):
//!
//! Any `struct`, `enum`, or `union` defined inside a `#![blaze::sans_io]` crate or module (or
//! marked `#[blaze::sans_io]`) must satisfy `NoCapability`: no field may directly or transitively
//! own or borrow a `#[blaze::capability]` type (`Alloc`, `BrandedAlloc`, `Fs`, `Net`, `Clock`,
//! `Mutex`, `GpuDevice`, etc.).
//!
//! - Fast path: O(1) bit check (`!attrs.is_sans_io() || attrs.is_capability()` -> zero work).
//! - Transitive walk: walks nested ADTs, generic type arguments (`Option<Cap>`, `Vec<Cap>`,
//!   `Wrap<Cap>`), references (`&Cap`, `&mut Cap`), raw pointers (`*const Cap`, `*mut Cap`),
//!   tuples, arrays, slices, pattern types, structural records, and structural unions.
//! - Function pointers (`fn(&Cap) -> T`) and the `PhantomData<Cap>` language item store no capability.
//! - Cycle-safe & bounded (Rule 18): tracks the active ADT stack and caps recursion at
//!   [`MAX_WALK_DEPTH`] so recursive types (`struct Node { next: *const Node }`) terminate cleanly.

use blaze_own::{Alloc, DropWith, LinearGuard, cap::Vec};
use blaze_ty::effect_ty::{
    CapClassId, CapClassifier, CapClassifierError, EffectSet, RcapSet, ReachCap,
    rcap_filter_check,
};
use blaze_ty::syscall_ty::{
    AsyncSignalSafetyError, SyscallPolicyError, SyscallSet, check_async_signal_safe, check_sans_io,
    check_syscall_policy,
};

use crate::body::Pat;
use crate::diag::At;
use crate::error::{CheckError, Limit, Stop, table_alloc};
use crate::ids::{ExprId, ItemKey, Name};
use crate::machine::Machine;
use crate::portable::{PNode, PTy, PTys};
use crate::rules::args_inline::TypedFinding;
use crate::ty::{TyView, TypeCtx};
use crate::world::{AdtKind, PClause, Reads, TypeAttrs, World};

/// Maximum nesting depth for transitive capability field walks (Rule 18).
const MAX_WALK_DEPTH: usize = 32;
/// Maximum visit steps per `walk_pty` call (Rule 18: bounds DAG/generic fan-out).
const MAX_WALK_STEPS: usize = 4096;
/// Maximum supertrait resolution steps when checking whether a trait bound implies a capability
/// trait (Rule 18: bounds cyclic or deep trait hierarchies).
const MAX_SUPERTRAIT_STEPS: usize = 128;

/// What kind of capability violation was reached from a field of a `#![blaze::sans_io]` or
/// `#[blaze::handle]` ADT.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CapabilityFindingKind {
    /// A concrete `#[blaze::capability]` ADT (`Alloc`, `BrandedAlloc`, `Fs`, `Net`, `Clock`,
    /// `Mutex`, `GpuDevice`, etc.).
    ConcreteCapability(ItemKey),
    /// An uninstantiated generic type parameter `PNode::Param(ix)` bounded by a capability trait
    /// (`core::alloc::Allocator`, `bstd::own::Capability`, or a supertrait thereof), reached
    /// directly (`alloc: A`) or transitively (`records: Vec<u8, A>` -> `RawBuf<u8, A>` -> `alloc`).
    GenericCapabilityParam(u32),
}

/// One violation reported by the strict capability firewall (both concrete `#[blaze::capability]`
/// ADTs and uninstantiated generic type parameters bounded by `Allocator` / `Capability`).
#[derive(Debug, PartialEq, Eq)]
#[blaze::linear]
pub struct StrictCapabilityFinding {
    /// The `#![blaze::sans_io]` or `#[blaze::handle]` ADT whose definition violates the firewall.
    pub adt: ItemKey,
    /// Whether the violation is a concrete `#[blaze::capability]` ADT or a capability-bounded
    /// generic type parameter (`PNode::Param(ix)`).
    pub kind: CapabilityFindingKind,
    /// Top-level field name on `adt` through which the capability is reached.
    pub field: Name,
    /// Enclosing variant name if `adt` is an `enum` (empty/`None` for `struct`/`union`).
    pub variant: Option<Name>,
    /// Full field-name path from `adt` down to the capability (e.g. `["records", "buf", "alloc"]`).
    pub path: Vec<Name>,
    /// Immediate intermediate ADT if the capability was reached transitively through another ADT.
    pub via_adt: Option<ItemKey>,
    /// `true` if the capability was reached behind a reference (`&T`/`&mut T`) or raw pointer.
    pub borrowed: bool,
}

/// Returns `true` iff generic parameter index `ix` has its bit set in `mask` (parameters `>= 64`
/// are never set in a 64-bit mask).
#[inline]
const fn param_in_mask(mask: u64, ix: u32) -> bool {
    ix < 64 && (mask & (1u64 << ix)) != 0
}

/// One violation of `blaze::capability_in_sans_io`: a `#[blaze::capability]` type stored
/// (directly or transitively, owned or borrowed) as a field of a `#![blaze::sans_io]` ADT.
#[derive(Debug, PartialEq, Eq)]
#[blaze::linear]
pub struct CapabilityFinding {
    /// The `#![blaze::sans_io]` ADT whose definition violates the capability firewall.
    pub adt: ItemKey,
    /// The offending `#[blaze::capability]` type reached from a field of `adt`.
    pub capability: ItemKey,
    /// Top-level field name on `adt` through which `capability` is reached.
    pub field: Name,
    /// Enclosing variant name if `adt` is an `enum` (empty/`None` for `struct`/`union`).
    pub variant: Option<Name>,
    /// Full field-name path from `adt` down to `capability` (e.g. `["inner", "scratch"]`).
    pub path: Vec<Name>,
    /// Immediate intermediate ADT if `capability` was reached transitively through another ADT.
    pub via_adt: Option<ItemKey>,
    /// `true` if `capability` was reached behind a reference (`&T`/`&mut T`) or raw pointer.
    pub borrowed: bool,
}

impl DropWith<Alloc<'_>> for StrictCapabilityFinding {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.path.drop_with(alloc);
    }
}

impl DropWith<Alloc<'_>> for CapabilityFinding {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.path.drop_with(alloc);
    }
}

impl DropWith<Alloc<'_>> for CoarseKeyFinding {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.path.drop_with(alloc);
    }
}

/// Checks whether `adt` (if defined in `#![blaze::sans_io]` and not itself a
/// `#[blaze::capability]` definition) stores any `#[blaze::capability]` type directly or
/// transitively in any field.
///
/// Queries `world` through [`Reads`] so all `Question::Attrs` / `Question::Adt` dependencies are
/// recorded cleanly. A fact the world lacks is `Stop::Need` naming it (the caller asks and
/// comes back), never "no findings"; so is a hole the world answered with a stand-in.
/// Release the returned rows and paths with `drop_with_alloc_elems(alloc)`.
pub fn check_adt_capabilities<'a, W: World>(
    world: &W,
    adt: ItemKey,
    alloc: Alloc<'a>,
) -> Result<Vec<CapabilityFinding>, Stop> {
    let mut reads = Reads::new_in(world, alloc);
    let findings = crate::guard_nested_vec(check_adt_capabilities_in(&mut reads, adt, alloc)?, alloc);
    if let Some(q) = reads.first_hole() {
        return Err(Stop::Need(q));
    }
    Ok(LinearGuard::dismiss(findings))
}

/// Shared sans-IO core driven by both standalone [`check_adt_capabilities`] and body typeck
/// ([`Machine::capability_in_sans_io`]).
///
/// Checks only concrete `#[blaze::capability]` ADTs (`capability_param_mask = 0`) so existing
/// legacy `#![blaze::sans_io]` files in `std-allow-rust` crates that still store `Vec<T, A>`
/// remain backwards-compatible until migrated. Use [`check_adt_capabilities_strict_in`] or
/// [`check_adt_generic_capability_params`] to enforce the strict generic-allocator firewall.
pub(crate) fn check_adt_capabilities_in<'a, W: World>(
    reads: &mut Reads<'_, 'a, W>,
    adt: ItemKey,
    alloc: Alloc<'a>,
) -> Result<Vec<CapabilityFinding>, Stop> {
    let mut strict = crate::guard_nested_vec(check_adt_capabilities_strict_in(reads, adt, 0, alloc)?, alloc);
    let mut out = crate::guard_nested_vec(Vec::<CapabilityFinding>::new(), alloc);
    for finding in strict.iter_mut() {
        match finding.kind {
            CapabilityFindingKind::ConcreteCapability(capability) => {
                crate::push_linear(&mut out, CapabilityFinding {
                    adt: finding.adt,
                    capability,
                    field: finding.field,
                    variant: finding.variant,
                    path: blaze_own::replace_linear(&mut finding.path, Vec::new()),
                    via_adt: finding.via_adt,
                    borrowed: finding.borrowed,
                }, alloc)?;
            }
            CapabilityFindingKind::GenericCapabilityParam(_) => {}
        }
    }
    Ok(LinearGuard::dismiss(out))
}

/// Standalone checks cannot return a resumable need. Reject both an immediate
/// stop and a completed walk that read a stand-in for a missing answer.
fn complete_capability_check<T, W: World>(
    result: Result<T, Stop>,
    reads: &Reads<'_, '_, W>,
) -> Result<T, CheckError> {
    match result {
        Ok(value) if reads.first_hole().is_none() => Ok(value),
        Ok(_) | Err(Stop::Need(_)) => Err(CheckError::Malformed(crate::Malformed::HoleInAnswer)),
        Err(Stop::Error(error)) => Err(error),
    }
}

/// Strict standalone capability check for `adt`: catches both concrete `#[blaze::capability]`
/// ADTs and uninstantiated generic type parameters whose bit is set in `capability_param_mask`
/// (e.g. `A: Allocator` or `A: Capability`), whether stored directly (`alloc: A`) or transitively
/// through generic containers (`records: Vec<u8, A>` -> `RawBuf<u8, A>` -> `alloc: A`).
/// Release the returned rows and paths with `drop_with_alloc_elems(alloc)`.
pub fn check_adt_capabilities_strict<'a, W: World>(
    world: &W,
    adt: ItemKey,
    capability_param_mask: u64,
    alloc: Alloc<'a>,
) -> Result<Vec<StrictCapabilityFinding>, CheckError> {
    let mut reads = Reads::new_in(world, alloc);
    let result = check_adt_capabilities_strict_in(&mut reads, adt, capability_param_mask, alloc);
    complete_capability_check(result.map(|rows| crate::guard_nested_vec(rows, alloc)), &reads)
        .map(LinearGuard::dismiss)
}

/// Computes the bitmask of `adt`'s generic type parameters (`0..64`) bounded in `world`'s
/// predicates by any trait in `capability_traits`, any trait marked `#[blaze::capability]`, or
/// any subtrait thereof (e.g. `trait BumpAlloc: Allocator`).
pub fn capability_param_mask<'a, W: World>(
    world: &W,
    adt: ItemKey,
    capability_traits: &[ItemKey],
    alloc: Alloc<'a>,
) -> Result<u64, CheckError> {
    let mut reads = Reads::new_in(world, alloc);
    let result = capability_param_mask_in(&mut reads, adt, capability_traits, alloc);
    complete_capability_check(result, &reads)
}

/// Queries `reads.predicates(adt)` to determine which generic type parameters `PNode::Param(ix)`
/// (`ix < 64`) of `adt` are bounded by a capability trait (`core::alloc::Allocator`,
/// `bstd::own::Capability`, any trait with `TypeAttrs::CAPABILITY`, or a supertrait chain
/// leading to one).
pub(crate) fn capability_param_mask_in<'a, W: World>(
    reads: &mut Reads<'_, 'a, W>,
    adt: ItemKey,
    capability_traits: &[ItemKey],
    alloc: Alloc<'a>,
) -> Result<u64, Stop> {
    let preds = reads.predicates(adt)?;
    let mut known = blaze_hash::HashSet::new_in(alloc);
    for &key in capability_traits {
        known.insert(key);
    }
    let mut mask: u64 = 0;
    for &clause in preds.clauses {
        match clause {
            PClause::Trait { trait_, args } => {
                let PNode::Param(ix) = trait_self_node(preds.types, args)? else {
                    continue;
                };
                if is_capability_trait_in(reads, trait_, &known, alloc)? {
                    mask |= 1u64.checked_shl(ix).ok_or(CheckError::Limit(Limit::Table))?;
                }
            }
            PClause::Projection { .. }
            | PClause::Const { .. }
            | PClause::TypeOutlives { .. }
            | PClause::RegionOutlives { .. }
            | PClause::ForFields { .. }
            | PClause::RowLacks { .. } => {}
        }
    }
    Ok(mask)
}

fn trait_self_node(types: PTys<'_>, args: crate::ids::List) -> Result<PNode, CheckError> {
    let &self_ty = types.list(args)?.first().ok_or(CheckError::Malformed(crate::Malformed::List {
        column: "trait arguments including Self",
        start: args.start,
        len: args.len,
    }))?;
    types.node(self_ty)
}

/// Iterative, cycle-safe, bounded check (`MAX_SUPERTRAIT_STEPS`, Rule 18) for whether
/// `root_trait` (or any `Self`-bounded supertrait of `root_trait`) is listed in
/// `capability_traits` or marked `TypeAttrs::CAPABILITY`.
fn is_capability_trait_in<'a, W: World>(
    reads: &mut Reads<'_, 'a, W>,
    root_trait: ItemKey,
    capability_traits: &blaze_hash::HashSet<ItemKey, Alloc<'a>>,
    alloc: Alloc<'a>,
) -> Result<bool, Stop> {
    let mut visited = blaze_hash::HashSet::new_in(alloc);
    let mut work = crate::scratch_vec::<ItemKey>(alloc);
    with alloc = alloc { work.try_push(root_trait) }.map_err(|r| table_alloc(r.why))?;
    let mut steps: usize = 0;

    while let Some(tr) = work.pop() {
        if steps >= MAX_SUPERTRAIT_STEPS {
            return Err(CheckError::Limit(Limit::Supertraits).into());
        }
        steps += 1;
        if !visited.insert(tr) {
            continue;
        }
        if capability_traits.contains(&tr) || reads.attrs(tr)?.is_capability() {
            return Ok(true);
        }
        if let Some(def) = reads.trait_def(tr)? {
            for &sup in def.supertraits {
                match sup {
                    PClause::Trait { trait_: super_tr, args } => {
                        let self_is_param0 = trait_self_node(def.types, args)? == PNode::Param(0);
                        if self_is_param0 && !visited.contains(&super_tr) {
                            if work.len() >= MAX_SUPERTRAIT_STEPS - steps {
                                return Err(CheckError::Limit(Limit::Supertraits).into());
                            }
                            with alloc = alloc { work.try_push(super_tr) }.map_err(|r| table_alloc(r.why))?;
                        }
                    }
                    PClause::Projection { .. }
                    | PClause::Const { .. }
                    | PClause::TypeOutlives { .. }
                    | PClause::RegionOutlives { .. }
                    | PClause::ForFields { .. }
                    | PClause::RowLacks { .. } => {}
                }
            }
        }
    }
    Ok(false)
}

/// Checks `adt` (if `#![blaze::sans_io]` or `#[blaze::handle]` and not itself
/// `#[blaze::capability]`) against both concrete `#[blaze::capability]` ADTs and generic type
/// parameters bounded by capability traits (`capability_param_mask` unioned with any bounds
/// discovered from `world.predicates(adt)` against `capability_traits` or `TypeAttrs::CAPABILITY`).
/// Release the returned rows and paths with `drop_with_alloc_elems(alloc)`.
pub fn check_adt_generic_capability_params<'a, W: World>(
    world: &W,
    adt: ItemKey,
    capability_param_mask: u64,
    capability_traits: &[ItemKey],
    alloc: Alloc<'a>,
) -> Result<Vec<StrictCapabilityFinding>, CheckError> {
    let mut reads = Reads::new_in(world, alloc);
    let result = check_adt_generic_capability_params_in(
        &mut reads,
        adt,
        capability_param_mask,
        capability_traits,
        alloc,
    );
    complete_capability_check(result.map(|rows| crate::guard_nested_vec(rows, alloc)), &reads)
        .map(LinearGuard::dismiss)
}

/// Sans-IO core for [`check_adt_generic_capability_params`]: performs the O(1) attribute fast
/// path before querying `reads.predicates(adt)`, then runs [`check_adt_capabilities_strict_in`]
/// with the combined capability-parameter bitmask.
pub(crate) fn check_adt_generic_capability_params_in<'a, W: World>(
    reads: &mut Reads<'_, 'a, W>,
    adt: ItemKey,
    capability_param_mask: u64,
    capability_traits: &[ItemKey],
    alloc: Alloc<'a>,
) -> Result<Vec<StrictCapabilityFinding>, Stop> {
    let attrs = reads.attrs(adt)?;
    if (!attrs.is_sans_io() && !attrs.is_handle()) || attrs.is_capability() {
        return Ok(Vec::new());
    }
    let derived_mask = capability_param_mask_in(reads, adt, capability_traits, alloc)?;
    check_adt_capabilities_strict_in(reads, adt, capability_param_mask | derived_mask, alloc)
}

/// Resolves the [`CapClassId`] of a concrete `#[blaze::capability]` ADT from `cap_classes`,
/// defaulting conservatively to [`CapClassId::Root`] (the universal capability class, rejected by
/// both [`CapClassifier::SANS_IO_PURE`] and [`CapClassifier::ACTOR_SPAWN_SAFE`]).
#[inline]
fn lookup_cap_class(adt: ItemKey, cap_classes: &[(ItemKey, CapClassId)]) -> CapClassId {
    for &(key, class) in cap_classes {
        if key == adt {
            return class;
        }
    }
    CapClassId::Root
}

/// Shared sans-IO core for the strict capability firewall over `reads`: walks every field of
/// `adt` under [`CapClassifier::SANS_IO_PURE`] and flags both concrete `#[blaze::capability]`
/// ADTs and any uninstantiated root generic parameter `PNode::Param(ix)` whose bit is set in
/// `capability_param_mask`.
pub(crate) fn check_adt_capabilities_strict_in<'a, W: World>(
    reads: &mut Reads<'_, 'a, W>,
    adt: ItemKey,
    capability_param_mask: u64,
    alloc: Alloc<'a>,
) -> Result<Vec<StrictCapabilityFinding>, Stop> {
    check_adt_capabilities_classified_in(
        reads,
        adt,
        capability_param_mask,
        CapClassifier::SANS_IO_PURE,
        &[],
        alloc,
    )
}

/// Classifier-aware capability check (`only[C]` / `except[C]`; Scala 3 Capless) on a
/// `#![blaze::sans_io]` or `#[blaze::handle]` ADT: admits capabilities whose [`CapClassId`] in
/// `cap_classes` satisfies `classifier`, and rejects every disallowed concrete or generic
/// capability reached directly or transitively.
/// Release the returned rows and paths with `drop_with_alloc_elems(alloc)`.
pub fn check_adt_capabilities_classified<'a, W: World>(
    world: &W,
    adt: ItemKey,
    capability_param_mask: u64,
    classifier: CapClassifier,
    cap_classes: &[(ItemKey, CapClassId)],
    alloc: Alloc<'a>,
) -> Result<Vec<StrictCapabilityFinding>, CheckError> {
    let mut reads = Reads::new_in(world, alloc);
    let result = check_adt_capabilities_classified_in(
        &mut reads,
        adt,
        capability_param_mask,
        classifier,
        cap_classes,
        alloc,
    );
    complete_capability_check(result.map(|rows| crate::guard_nested_vec(rows, alloc)), &reads)
        .map(LinearGuard::dismiss)
}

/// Shared sans-IO core for [`check_adt_capabilities_classified`] over a sealed [`Reads`] recorder.
/// Release the returned rows and paths with `drop_with_alloc_elems(alloc)`.
pub fn check_adt_capabilities_classified_in<'a, W: World>(
    reads: &mut Reads<'_, 'a, W>,
    adt: ItemKey,
    capability_param_mask: u64,
    classifier: CapClassifier,
    cap_classes: &[(ItemKey, CapClassId)],
    alloc: Alloc<'a>,
) -> Result<Vec<StrictCapabilityFinding>, Stop> {
    let attrs = reads.attrs(adt)?;
    // Fast path: non-sans-IO, non-handle ADTs and `#[blaze::capability]` definitions themselves
    // (e.g. `BrandedAlloc` wrapping `Alloc`) are allowed to contain capabilities.
    // A `#[blaze::handle]` ADT is allowed as a field inside `#![blaze::sans_io]` states, so it is
    // checked here to guarantee it never smuggles an executing `#[blaze::capability]` field.
    if (!attrs.is_sans_io() && !attrs.is_handle()) || attrs.is_capability() {
        return Ok(Vec::new());
    }
    walk_adt_fields_capabilities_in(reads, adt, capability_param_mask, classifier, cap_classes, alloc)
}

/// Checks that a closure or container ADT passed across `actors.spawn` satisfies
/// [`CapClassifier::ACTOR_SPAWN_SAFE`] (`except(LocalRegion) ∩ except(ThreadLocal) ∩
/// except(NonPortable)`): accepts portable `Alloc` / `IoNet` captures while rejecting
/// `LocalRegion`, `ThreadLocal`, `NonPortable`, and unclassified `Root` captures (directly or
/// transitively through generic containers).
/// Release the returned rows and paths with `drop_with_alloc_elems(alloc)`.
pub fn check_actor_spawn_closure<'a, W: World>(
    world: &W,
    closure_adt: ItemKey,
    capability_param_mask: u64,
    cap_classes: &[(ItemKey, CapClassId)],
    alloc: Alloc<'a>,
) -> Result<Vec<StrictCapabilityFinding>, CheckError> {
    let mut reads = Reads::new_in(world, alloc);
    let result = check_actor_spawn_closure_in(
        &mut reads,
        closure_adt,
        capability_param_mask,
        cap_classes,
        alloc,
    );
    complete_capability_check(result.map(|rows| crate::guard_nested_vec(rows, alloc)), &reads)
        .map(LinearGuard::dismiss)
}

/// Shared sans-IO core for [`check_actor_spawn_closure`] over a sealed [`Reads`] recorder.
/// Release the returned rows and paths with `drop_with_alloc_elems(alloc)`.
pub fn check_actor_spawn_closure_in<'a, W: World>(
    reads: &mut Reads<'_, 'a, W>,
    closure_adt: ItemKey,
    capability_param_mask: u64,
    cap_classes: &[(ItemKey, CapClassId)],
    alloc: Alloc<'a>,
) -> Result<Vec<StrictCapabilityFinding>, Stop> {
    if reads.attrs(closure_adt)?.is_capability() {
        let cap_class = lookup_cap_class(closure_adt, cap_classes);
        let witness = RcapSet::single(ReachCap::direct(cap_class));
        if rcap_filter_check(&witness, &CapClassifier::ACTOR_SPAWN_SAFE).is_err() {
            let mut out = crate::guard_nested_vec(Vec::<StrictCapabilityFinding>::new(), alloc);
            crate::push_linear(&mut out, StrictCapabilityFinding {
                adt: closure_adt,
                kind: CapabilityFindingKind::ConcreteCapability(closure_adt),
                field: Name::of("self"),
                variant: None,
                path: Vec::new(),
                via_adt: None,
                borrowed: false,
            }, alloc)?;
            return Ok(LinearGuard::dismiss(out));
        }
    }
    walk_adt_fields_capabilities_in(
        reads,
        closure_adt,
        capability_param_mask,
        CapClassifier::ACTOR_SPAWN_SAFE,
        cap_classes,
        alloc,
    )
}

/// Checks that a closure environment ADT (`closure_adt`) passed across `fork()` (e.g.
/// `Boot::fork_zygote`) satisfies `NoCapability` ([`CapClassifier::NONE`]): captures zero
/// `#[blaze::capability]` values (`File`, `Conn`, `Lock`, `Mutex`, `Io`, `Fs`, `Net`, `Alloc`,
/// `BrandedAlloc`, direct or transitive, owned or borrowed) and zero generic type parameters
/// marked in `capability_param_mask`.
///
/// Unlike [`check_adt_capabilities_strict`], this check does NOT require `#![blaze::sans_io]` on
/// `closure_adt` itself (closures created in `main` or driver code are still checked), and also
/// rejects a callable ADT that is itself marked `#[blaze::capability]`.
/// Release the returned rows and paths with `drop_with_alloc_elems(alloc)`.
pub fn check_fork_safe_closure<'a, W: World>(
    world: &W,
    closure_adt: ItemKey,
    capability_param_mask: u64,
    alloc: Alloc<'a>,
) -> Result<Vec<StrictCapabilityFinding>, CheckError> {
    let mut reads = Reads::new_in(world, alloc);
    let result = check_fork_safe_closure_in(&mut reads, closure_adt, capability_param_mask, alloc);
    complete_capability_check(result.map(|rows| crate::guard_nested_vec(rows, alloc)), &reads)
        .map(LinearGuard::dismiss)
}

/// Shared sans-IO core for [`check_fork_safe_closure`] over a sealed [`Reads`] recorder.
/// Release the returned rows and paths with `drop_with_alloc_elems(alloc)`.
pub fn check_fork_safe_closure_in<'a, W: World>(
    reads: &mut Reads<'_, 'a, W>,
    closure_adt: ItemKey,
    capability_param_mask: u64,
    alloc: Alloc<'a>,
) -> Result<Vec<StrictCapabilityFinding>, Stop> {
    if reads.attrs(closure_adt)?.is_capability() {
        let mut out = crate::guard_nested_vec(Vec::<StrictCapabilityFinding>::new(), alloc);
        crate::push_linear(&mut out, StrictCapabilityFinding {
            adt: closure_adt,
            kind: CapabilityFindingKind::ConcreteCapability(closure_adt),
            field: Name::of("self"),
            variant: None,
            path: Vec::new(),
            via_adt: None,
            borrowed: false,
        }, alloc)?;
        return Ok(LinearGuard::dismiss(out));
    }
    walk_adt_fields_capabilities_in(
        reads,
        closure_adt,
        capability_param_mask,
        CapClassifier::NONE,
        &[],
        alloc,
    )
}

fn variant_fields<'t>(
    fields: &'t [crate::world::Field],
    list: crate::ids::List,
) -> Result<&'t [crate::world::Field], CheckError> {
    list.start.checked_add(list.len)
        .and_then(|_| fields.get(list.range()))
        .ok_or(CheckError::Malformed(crate::Malformed::List {
            column: "ADT fields",
            start: list.start,
            len: list.len,
        }))
}

/// Walks every field of every variant of `adt` via [`walk_pty`] under `classifier`, reporting
/// concrete `#[blaze::capability]` ADTs rejected by `classifier` and root generic parameters
/// selected by `capability_param_mask`.
fn walk_adt_fields_capabilities_in<'a, W: World>(
    reads: &mut Reads<'_, 'a, W>,
    adt: ItemKey,
    capability_param_mask: u64,
    classifier: CapClassifier,
    cap_classes: &[(ItemKey, CapClassId)],
    alloc: Alloc<'a>,
) -> Result<Vec<StrictCapabilityFinding>, Stop> {
    let mut out = crate::guard_nested_vec(Vec::<StrictCapabilityFinding>::new(), alloc);
    let Some(def) = reads.adt(adt)? else {
        return Ok(LinearGuard::dismiss(out));
    };
    let is_enum = def.kind == AdtKind::Enum;
    let phantom_data = reads.lang_item(crate::ids::LangItem::PhantomData)?;
    let mut visited = blaze_hash::HashSet::new_in(alloc);
    let mut path_buf = crate::scratch_vec::<Name>(alloc);

    for variant in def.variants {
        let variant_name = is_enum.then_some(variant.name);
        for field in variant_fields(def.fields, variant.fields)? {
            visited.clear();
            visited.insert(adt);
            path_buf.clear();
            with alloc = alloc { path_buf.try_push(field.name) }.map_err(|r| table_alloc(r.why))?;
            let mut hit: Option<Hit> = None;
            walk_pty(
                reads,
                def.types,
                field.ty,
                WalkTarget::Capability {
                    param_mask: capability_param_mask,
                    phantom_data,
                    classifier,
                    cap_classes,
                },
                &mut visited,
                &mut path_buf,
                &mut hit,
                alloc,
            )?;
            if let Some(hit) = hit {
                let kind = match hit.kind {
                    WalkHitKind::Adt(cap) => CapabilityFindingKind::ConcreteCapability(cap),
                    WalkHitKind::GenericParam(ix) => CapabilityFindingKind::GenericCapabilityParam(ix),
                };
                let mut saved_path = crate::scratch_vec::<Name>(alloc);
                with alloc = alloc { saved_path.try_extend_from_slice(path_buf.as_slice()) }.map_err(table_alloc)?;
                crate::push_linear(&mut out, StrictCapabilityFinding {
                    adt,
                    kind,
                    field: field.name,
                    variant: variant_name,
                    path: LinearGuard::dismiss(saved_path),
                    via_adt: hit.via_adt,
                    borrowed: hit.borrowed,
                }, alloc)?;
            }
        }
    }
    Ok(LinearGuard::dismiss(out))
}

/// One violation of `blaze::coarse_key_in_item_query`: a `#[blaze::coarse_key]` ADT reached
/// (directly or transitively, owned or borrowed) by a parameter type of a `#[blaze::item_query]`
/// function.
#[derive(Debug, PartialEq, Eq)]
#[blaze::linear]
pub struct CoarseKeyFinding {
    /// The `#[blaze::item_query]` function whose parameter reaches a coarse key.
    pub func: ItemKey,
    /// Zero-based index of the offending parameter in `fn_sig.inputs`.
    pub param_index: u32,
    /// The offending `#[blaze::coarse_key]` ADT reached from the parameter type.
    pub coarse_adt: ItemKey,
    /// Immediate intermediate ADT if `coarse_adt` was reached transitively through another ADT
    /// (such as `Option<Coarse>`, `Result<T, Coarse>`, `Vec<Coarse>`, or a wrapper struct).
    pub via_adt: Option<ItemKey>,
    /// Field-name path through intermediate structs/enums from the parameter down to `coarse_adt`.
    pub path: Vec<Name>,
    /// `true` if `coarse_adt` was reached behind a reference (`&T`/`&mut T`) or raw pointer.
    pub borrowed: bool,
}

/// Checks whether `func` (if marked `#[blaze::item_query]`) takes any parameter whose type
/// directly or transitively reaches a `#[blaze::coarse_key]` ADT (through structs, enums,
/// references, raw pointers, slices, arrays, tuples, `Option`, `Result`, or generic wrappers).
///
/// Queries `world` through [`Reads`] so all `Question::Attrs`, `Question::FnSig`, and
/// `Question::Adt` dependencies are recorded cleanly. Any missing world fact or hole returns
/// `Stop::Need` naming it.
/// Release the returned rows and paths with `drop_with_alloc_elems(alloc)`.
pub fn check_item_query_params<'a, W: World>(
    world: &W,
    func: ItemKey,
    alloc: Alloc<'a>,
) -> Result<Vec<CoarseKeyFinding>, Stop> {
    let mut reads = Reads::new_in(world, alloc);
    let findings = crate::guard_nested_vec(check_item_query_params_in(&mut reads, func, alloc)?, alloc);
    if let Some(q) = reads.first_hole() {
        return Err(Stop::Need(q));
    }
    Ok(LinearGuard::dismiss(findings))
}

/// Shared sans-IO core for [`check_item_query_params`] and [`Machine::coarse_key_in_item_query`].
pub(crate) fn check_item_query_params_in<'a, W: World>(
    reads: &mut Reads<'_, 'a, W>,
    func: ItemKey,
    alloc: Alloc<'a>,
) -> Result<Vec<CoarseKeyFinding>, Stop> {
    let mut out = crate::guard_nested_vec(Vec::<CoarseKeyFinding>::new(), alloc);
    if !reads.attrs(func)?.is_item_query() {
        return Ok(LinearGuard::dismiss(out));
    }
    let Some(sig) = reads.fn_sig(func)? else {
        return Ok(LinearGuard::dismiss(out));
    };
    let mut visited = blaze_hash::HashSet::new_in(alloc);
    let mut path_buf = crate::scratch_vec::<Name>(alloc);

    for (idx, &param_ty) in sig.inputs.iter().enumerate() {
        let param_index = crate::table_index(idx)?;
        visited.clear();
        path_buf.clear();
        let mut hit: Option<Hit> = None;
        walk_pty(
            reads,
            sig.types,
            param_ty,
            WalkTarget::CoarseKey,
            &mut visited,
            &mut path_buf,
            &mut hit,
            alloc,
        )?;
        if let Some(Hit { kind: WalkHitKind::Adt(coarse_adt), via_adt, borrowed }) = hit {
            let mut saved_path = crate::scratch_vec::<Name>(alloc);
            with alloc = alloc { saved_path.try_extend_from_slice(path_buf.as_slice()) }.map_err(table_alloc)?;
            crate::push_linear(&mut out, CoarseKeyFinding {
                func,
                param_index,
                coarse_adt,
                via_adt,
                path: LinearGuard::dismiss(saved_path),
                borrowed,
            }, alloc)?;
        }
    }
    Ok(LinearGuard::dismiss(out))
}

/// Which [`TypeAttrs`] bit (or root generic parameter mask) [`walk_pty`] searches for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum WalkTarget<'c> {
    /// Any ADT carrying [`TypeAttrs::CAPABILITY`] whose [`CapClassId`] is rejected by
    /// `classifier`, plus any uninstantiated root generic parameter whose index is set in
    /// `param_mask` (classified conservatively as [`CapClassId::Root`]).
    Capability {
        param_mask: u64,
        phantom_data: Option<ItemKey>,
        classifier: CapClassifier,
        cap_classes: &'c [(ItemKey, CapClassId)],
    },
    /// Any ADT carrying [`TypeAttrs::COARSE_KEY`].
    CoarseKey,
}

#[derive(Clone, Copy)]
enum WalkHitKind {
    Adt(ItemKey),
    GenericParam(u32),
}

#[derive(Clone, Copy)]
struct Hit {
    kind: WalkHitKind,
    via_adt: Option<ItemKey>,
    borrowed: bool,
}

/// Active substitution environment when descending into a generic ADT `Foo<A, B>` whose field types
/// reference `PNode::Param(i)` in `owner_types`: maps parameter `i` back to `(caller_types, args[i])`.
#[derive(Clone, Copy)]
struct SubstNode<'t> {
    caller_types: PTys<'t>,
    args: &'t [PTy],
    parent: Option<usize>,
}

enum WalkStep<'t> {
    Visit {
        types: PTys<'t>,
        ty: PTy,
        subst: Option<usize>,
        depth: usize,
        borrowed: bool,
        via_adt: Option<ItemKey>,
    },
    PushField(Name),
    PopField,
    PopVisited { adt: ItemKey, monomorphic: bool, skipped_at_entry: usize },
}

fn walk_pty<'a, 't, W: World>(
    reads: &mut Reads<'t, 'a, W>,
    root_types: PTys<'t>,
    root_ty: PTy,
    target: WalkTarget<'_>,
    visited: &mut blaze_hash::HashSet<ItemKey, Alloc<'a>>,
    path_buf: &mut Vec<Name>,
    hit: &mut Option<Hit>,
    alloc: Alloc<'a>,
) -> Result<(), Stop> {
    let mut substs = crate::scratch_vec::<SubstNode<'t>>(alloc);
    let mut clean_mono = blaze_hash::HashSet::new_in(alloc);
    // Each skipped edge invalidates every active frame's completeness proof, but
    // not later siblings. At most one skip per visit, bounded by MAX_WALK_STEPS.
    let mut skipped = 0usize;
    let mut work = crate::scratch_vec::<WalkStep<'t>>(alloc);
    // Charge visits when scheduled. Every queued visit has at most two field
    // markers and one ADT exit marker, so even a wide list has bounded storage.
    let mut remaining = MAX_WALK_STEPS - 1;
    with alloc = alloc { work.try_push(WalkStep::Visit {
        types: root_types,
        ty: root_ty,
        subst: None,
        depth: 0,
        borrowed: false,
        via_adt: None,
    }) }.map_err(|r| table_alloc(r.why))?;

    while let Some(step) = work.pop() {
        match step {
            WalkStep::PushField(name) => with alloc = alloc { path_buf.try_push(name) }.map_err(|r| table_alloc(r.why))?,
            WalkStep::PopField => {
                let _ = path_buf.pop();
            }
            WalkStep::PopVisited { adt, monomorphic, skipped_at_entry } => {
                visited.remove(&adt);
                let _ = substs.pop();
                if monomorphic && hit.is_none() && skipped == skipped_at_entry && reads.first_hole().is_none() {
                    clean_mono.insert(adt);
                }
            }
            WalkStep::Visit { types, ty, subst, depth, borrowed, via_adt } => {
                if depth >= MAX_WALK_DEPTH {
                    return Err(CheckError::Limit(Limit::Steps).into());
                }
                // A node or list the table cannot read fails the walk by name: skipping it could
                // miss a target ADT or capability parameter under it.
                let node = types.node(ty)?;
                match node {
                    PNode::Param(ix) => {
                        if let Some(s_idx) = subst {
                            let s = substs.get(s_idx).ok_or(CheckError::Limit(Limit::Frames))?;
                            let arg_ix = crate::u32_to_usize(ix);
                            let Some(&arg_ty) = s.args.get(arg_ix) else {
                                return Err(CheckError::Malformed(crate::Malformed::Param {
                                    index: ix,
                                    args: crate::table_index(s.args.len())?,
                                    site: crate::ParamSite::PortableSubstitution { root: root_ty, node: ty },
                                }).into());
                            };
                            remaining = remaining.checked_sub(1).ok_or(CheckError::Limit(Limit::Steps))?;
                            with alloc = alloc { work.try_push(WalkStep::Visit {
                                types: s.caller_types,
                                ty: arg_ty,
                                subst: s.parent,
                                depth: depth + 1,
                                borrowed,
                                via_adt,
                            }) }.map_err(|r| table_alloc(r.why))?;
                        } else if let WalkTarget::Capability { param_mask, classifier, .. } = target {
                            if !param_in_mask(param_mask, ix) || classifier.admits(CapClassId::Root) {
                                continue;
                            }
                            *hit = Some(Hit {
                                kind: WalkHitKind::GenericParam(ix),
                                via_adt,
                                borrowed,
                            });
                            break;
                        }
                    }
                    PNode::Ref(_, inner) | PNode::OutRef(inner) | PNode::Ptr(_, inner) => {
                        remaining = remaining.checked_sub(1).ok_or(CheckError::Limit(Limit::Steps))?;
                        with alloc = alloc { work.try_push(WalkStep::Visit {
                            types,
                            ty: inner,
                            subst,
                            depth: depth + 1,
                            borrowed: true,
                            via_adt,
                        }) }.map_err(|r| table_alloc(r.why))?;
                    }
                    PNode::Array(elem, _) | PNode::Slice(elem) | PNode::Pat(elem, _) => {
                        remaining = remaining.checked_sub(1).ok_or(CheckError::Limit(Limit::Steps))?;
                        with alloc = alloc { work.try_push(WalkStep::Visit {
                            types,
                            ty: elem,
                            subst,
                            depth: depth + 1,
                            borrowed,
                            via_adt,
                        }) }.map_err(|r| table_alloc(r.why))?;
                    }
                    PNode::Tuple(list) | PNode::Record(_, list) | PNode::Union(list) => {
                        let elems = types.list(list)?;
                        remaining = remaining.checked_sub(elems.len()).ok_or(CheckError::Limit(Limit::Steps))?;
                        for &elem in elems.iter().rev() {
                            with alloc = alloc { work.try_push(WalkStep::Visit {
                                types,
                                ty: elem,
                                subst,
                                depth: depth + 1,
                                borrowed,
                                via_adt,
                            }) }.map_err(|r| table_alloc(r.why))?;
                        }
                    }
                    PNode::Adt(inner_adt, args_list) => {
                        // A marker mentions a type without storing it. Check identity before
                        // the conservative argument walk for opaque and owning containers.
                        if matches!(target, WalkTarget::Capability { phantom_data: Some(key), .. } if key == inner_adt) {
                            continue;
                        }
                        let inner_attrs = reads.attrs(inner_adt)?;
                        let matched = match target {
                            WalkTarget::Capability { classifier, cap_classes, .. } => {
                                if inner_attrs.is_capability() {
                                    let cap_class = lookup_cap_class(inner_adt, cap_classes);
                                    !classifier.admits(cap_class)
                                } else {
                                    false
                                }
                            }
                            WalkTarget::CoarseKey => inner_attrs.is_coarse_key(),
                        };
                        if matched {
                            *hit = Some(Hit {
                                kind: WalkHitKind::Adt(inner_adt),
                                via_adt,
                                borrowed,
                            });
                            break;
                        }
                        let arg_slice = types.list(args_list)?;
                        remaining = remaining.checked_sub(arg_slice.len()).ok_or(CheckError::Limit(Limit::Steps))?;
                        let next_via = via_adt.or(Some(inner_adt));
                        // 2. Queued first (runs after field walk): scan generic type arguments
                        //    directly for opaque/external wrappers whose bodies aren't populated
                        //    in `world` or hold `PhantomData<T>` (`Option<T>`, `Result<T, E>`,
                        //    `Box<T>`, `Vec<T>`).
                        for &arg_ty in arg_slice.iter().rev() {
                            with alloc = alloc { work.try_push(WalkStep::Visit {
                                types,
                                ty: arg_ty,
                                subst,
                                depth: depth + 1,
                                borrowed,
                                via_adt: next_via,
                            }) }.map_err(|r| table_alloc(r.why))?;
                        }
                        // 1. Queued last (runs first): inspect inner ADT's fields with generic
                        //    arguments substituted so `Wrap<T>` reports full nested field paths.
                        let monomorphic = arg_slice.is_empty();
                        if visited.contains(&inner_adt) {
                            skipped += 1;
                        } else if !monomorphic || !clean_mono.contains(&inner_adt) {
                            let Some(inner_def) = reads.adt(inner_adt)? else {
                                skipped += 1;
                                continue;
                            };
                            visited.insert(inner_adt);
                            let next_subst = substs.len();
                            with alloc = alloc { substs.try_push(SubstNode { caller_types: types, args: arg_slice, parent: subst }) }.map_err(|r| table_alloc(r.why))?;
                            with alloc = alloc { work.try_push(WalkStep::PopVisited {
                                adt: inner_adt,
                                monomorphic,
                                skipped_at_entry: skipped,
                            }) }.map_err(|r| table_alloc(r.why))?;
                            for variant in inner_def.variants.iter().rev() {
                                let fields = variant_fields(inner_def.fields, variant.fields)?;
                                remaining = remaining.checked_sub(fields.len()).ok_or(CheckError::Limit(Limit::Steps))?;
                                for field in fields.iter().rev() {
                                    with alloc = alloc { work.try_push(WalkStep::PopField) }.map_err(|r| table_alloc(r.why))?;
                                    with alloc = alloc { work.try_push(WalkStep::Visit {
                                        types: inner_def.types,
                                        ty: field.ty,
                                        subst: Some(next_subst),
                                        depth: depth + 1,
                                        borrowed,
                                        via_adt: next_via,
                                    }) }.map_err(|r| table_alloc(r.why))?;
                                    with alloc = alloc { work.try_push(WalkStep::PushField(field.name)) }.map_err(|r| table_alloc(r.why))?;
                                }
                            }
                        }
                    }
                    // Function pointers (`fn(&Cap) -> T`, including `Brand<'id>`'s `fn(&'id ()) -> &'id ()`)
                    // take values as call parameters rather than storing them.
                    PNode::FnPtr(..)
                    | PNode::FnDef(..)
                    | PNode::Bool
                    | PNode::Char
                    | PNode::Int(_)
                    | PNode::Uint(_)
                    | PNode::Float(_)
                    | PNode::Str
                    | PNode::Never
                    | PNode::Closure { .. }
                    | PNode::Future(..)
                    | PNode::Coroutine { .. }
                    | PNode::Alias { .. }
                    | PNode::Opaque(..)
                    | PNode::Infer
                    | PNode::Error
                    | PNode::ConstValue { .. }
                    | PNode::ConstParam(_)
                    | PNode::Dynamic(_)
                    | PNode::ExTrait(..)
                    | PNode::ExProj { .. }
                    | PNode::ExAuto(_)
                    | PNode::Foreign(_) => {}
                }
            }
        }
    }
    Ok(())
}

impl<'a, W: World, C: TypeCtx> Machine<'_, '_, '_, 'a, W, C> {
    /// Body-level `capability-in-sans-io` check after the end sequence: checks every ADT
    /// constructed via a struct literal in the body (once per distinct ADT) and emits a
    /// [`TypedFinding::CapabilityInSansIo`] for any `#![blaze::sans_io]` ADT storing a
    /// `#[blaze::capability]` field directly or transitively.
    pub(crate) fn capability_in_sans_io(&mut self) -> Result<(), Stop> {
        use crate::expr_buckets::ExprArchetype;
        if !self.expr_buckets.has(ExprArchetype::Struct) && !self.expr_buckets.has(ExprArchetype::Record) {
            return Ok(());
        }
        let alloc = self.alloc;
        let mut targets = crate::scratch_vec::<ExprId>(alloc);
        self.expr_buckets.try_for_each_pair_sorted(
            ExprArchetype::Struct,
            ExprArchetype::Record,
            |e| -> Result<(), Stop> {
                with alloc = alloc { targets.try_push(e) }.map_err(|r| table_alloc(r.why))?;
                Ok(())
            },
        )?;
        let mut checked = blaze_hash::HashSet::new_in(alloc);
        for &e in targets.iter() {
            let &t = self.expr_ty.get(e.ix()).ok_or(CheckError::Malformed(crate::Malformed::Expr(e)))?;
            let TyView::Adt(adt, _) = self.view(t) else {
                continue;
            };
            if !checked.insert(adt) {
                continue;
            }
            let findings = crate::guard_nested_vec(check_adt_capabilities_in(&mut self.reads, adt, alloc)?, alloc);
            let at = self.range_of(At::Expr(e));
            for f in findings.iter() {
                self.typed_findings.try_push(TypedFinding::CapabilityInSansIo {
                    adt: f.adt,
                    capability: f.capability,
                    field: f.field,
                    via_adt: f.via_adt,
                    borrowed: f.borrowed,
                    at,
                }).map_err(|r| table_alloc(r.why))?;
            }
        }
        Ok(())
    }

    /// Body-level `suspend-in-sans-io` check after the end sequence: rejects any `.do`
    /// suspension point inside a `#![blaze::sans_io]` body (unless marked `#[blaze::capability]`)
    /// with [`TypedFinding::SuspendInSansIo`].
    pub(crate) fn suspend_in_sans_io(&mut self) -> Result<(), Stop> {
        use crate::expr_buckets::ExprArchetype;
        // O(1) fast path: skip immediately if this body contains no `.do` expressions.
        if !self.expr_buckets.has(ExprArchetype::Do) {
            return Ok(());
        }
        let owner = self.body.owner;
        let attrs = self.reads.attrs(owner)?;
        if !attrs.is_sans_io() || attrs.is_capability() {
            return Ok(());
        }
        for &e in self.expr_buckets.of(ExprArchetype::Do) {
            let at = self.range_of(At::Expr(e));
            self.typed_findings.try_push(TypedFinding::SuspendInSansIo { owner, at }).map_err(|r| table_alloc(r.why))?;
        }
        Ok(())
    }

    /// Signature-level `coarse-key-in-item-query` check after the end sequence: when the body's
    /// owner function carries `#[blaze::item_query]`, walks every parameter `PTy` transitively
    /// via [`check_item_query_params_in`] and emits [`TypedFinding::CoarseKeyInItemQuery`] for
    /// any parameter that reaches a `#[blaze::coarse_key]` ADT (directly or transitively, owned
    /// or borrowed).
    pub(crate) fn coarse_key_in_item_query(&mut self) -> Result<(), Stop> {
        let owner = self.body.owner;
        if !self.reads.attrs(owner)?.is_item_query() {
            return Ok(());
        }
        let alloc = self.alloc;
        let findings = crate::guard_nested_vec(check_item_query_params_in(&mut self.reads, owner, alloc)?, alloc);
        for f in findings.iter() {
            let index = crate::u32_to_usize(f.param_index);
            let param_pat = self.body.params.get(index).copied();
            let (param, at) = match param_pat {
                Some(pat_id) => {
                    let name = if let Pat::Bind { name, .. } = self.body.pat(pat_id)? {
                        name
                    } else {
                        Name::of("_")
                    };
                    (name, self.range_of(At::Pat(pat_id)))
                }
                None => (Name::of("_"), self.range_of(At::Expr(self.body.root))),
            };
            self.typed_findings.try_push(TypedFinding::CoarseKeyInItemQuery {
                func: f.func,
                param,
                param_index: f.param_index,
                coarse_adt: f.coarse_adt,
                via_adt: f.via_adt,
                borrowed: f.borrowed,
                at,
            }).map_err(|r| table_alloc(r.why))?;
        }
        Ok(())
    }
}

/// One type-level violation of `#![blaze::sans_io]` or an explicit syscall policy on a body
/// (`blaze_ty::syscall_ty`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SansIoBodyFinding {
    /// The body's owner item.
    pub owner: ItemKey,
    /// The typed effect/syscall policy error (`SansIoViolation` or `SyscallExceedsPolicy`).
    pub error: SyscallPolicyError,
}

/// Validates a body's inferred `(effects, syscalls)` against its [`TypeAttrs`] `#![blaze::sans_io]`
/// mark via [`check_sans_io`].
///
/// - Fast path: non-`#![blaze::sans_io]` items and `#[blaze::capability]` definitions pass
///   immediately without restriction.
/// - `#![blaze::sans_io]` bodies (including pure methods on inert `#[blaze::handle]` tokens):
///   permits pure, stateful, panicking, or diverging computation with [`SyscallSet::EMPTY`],
///   and refuses any non-empty [`SyscallSet`], [`EffectSet::BLOCK`], or [`EffectSet::SUSPEND`]
///   with [`SansIoBodyFinding`] carrying [`SyscallPolicyError::SansIoViolation`].
#[inline]
pub const fn check_sans_io_effects(
    owner: ItemKey,
    attrs: TypeAttrs,
    effects: EffectSet,
    syscalls: SyscallSet,
) -> Result<(), SansIoBodyFinding> {
    if !attrs.is_sans_io() || attrs.is_capability() {
        return Ok(());
    }
    match check_sans_io(effects, syscalls) {
        Ok(()) => Ok(()),
        Err(error) => Err(SansIoBodyFinding { owner, error }),
    }
}

/// Validates a body's required [`SyscallSet`] against an explicit allowed syscall policy via
/// [`check_syscall_policy`], returning a typed [`SansIoBodyFinding`] carrying
/// [`SyscallPolicyError::SyscallExceedsPolicy`] on any disallowed kernel domain.
#[inline]
pub const fn check_body_syscall_policy(
    owner: ItemKey,
    required: SyscallSet,
    allowed: SyscallSet,
) -> Result<(), SansIoBodyFinding> {
    match check_syscall_policy(required, allowed) {
        Ok(()) => Ok(()),
        Err(error) => Err(SansIoBodyFinding { owner, error }),
    }
}

/// Checks a body's inferred `(effects, syscalls)` against its `#![blaze::sans_io]` attribute in
/// `world` through [`Reads`] so the `Question::Attrs` dependency is recorded cleanly. A fact the
/// world lacks is `Stop::Need` naming it (the caller asks and comes back), never a pass; so is a
/// hole the world answered with a stand-in (as [`check_adt_capabilities`]).
pub fn check_sans_io_body<'a, W: World>(
    world: &W,
    owner: ItemKey,
    effects: EffectSet,
    syscalls: SyscallSet,
    alloc: Alloc<'a>,
) -> Result<Result<(), SansIoBodyFinding>, Stop> {
    let mut reads = Reads::new_in(world, alloc);
    let verdict = check_sans_io_body_in(&mut reads, owner, effects, syscalls)?;
    if let Some(q) = reads.first_hole() {
        return Err(Stop::Need(q));
    }
    Ok(verdict)
}

/// Shared sans-IO body effect/syscall check driven over a sealed [`Reads`] recorder.
pub(crate) fn check_sans_io_body_in<'a, W: World>(
    reads: &mut Reads<'_, 'a, W>,
    owner: ItemKey,
    effects: EffectSet,
    syscalls: SyscallSet,
) -> Result<Result<(), SansIoBodyFinding>, Stop> {
    let attrs = reads.attrs(owner)?;
    Ok(check_sans_io_effects(owner, attrs, effects, syscalls))
}

/// One type-level async-signal-safety violation on a `pre_exec` or signal-handler body
/// (`blaze_ty::syscall_ty::check_async_signal_safe`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PreExecBodyFinding {
    /// The body's owner item.
    pub owner: ItemKey,
    /// The effect or syscall violation reported by [`check_async_signal_safe`].
    pub error: AsyncSignalSafetyError,
}

/// Validates a `pre_exec` or signal-handler body's inferred `(effects, syscalls)` against
/// async-signal-safety via [`check_async_signal_safe`].
///
/// Permits pure, panicking (trap/abort), or diverging (`_exit`) bodies whose syscall authority
/// stays within [`SyscallSet::ASYNC_SIGNAL_SAFE`]. All other intrinsic effects, including
/// [`EffectSet::STATE`], [`EffectSet::BLOCK`], and [`EffectSet::SUSPEND`], are rejected.
#[inline]
pub const fn check_pre_exec_body(
    owner: ItemKey,
    effects: EffectSet,
    syscalls: SyscallSet,
) -> Result<(), PreExecBodyFinding> {
    match check_async_signal_safe(effects, syscalls) {
        Ok(()) => Ok(()),
        Err(error) => Err(PreExecBodyFinding { owner, error }),
    }
}

/// Projects a body's inferred `(effects, syscalls)` into a Capless [`RcapSet`] and validates it
/// against `classifier` (e.g. [`CapClassifier::SANS_IO_PURE`] or
/// [`CapClassifier::ACTOR_SPAWN_SAFE`]).
pub fn check_body_rcap_classifier(
    effects: EffectSet,
    syscalls: SyscallSet,
    classifier: &CapClassifier,
) -> Result<(), CapClassifierError> {
    let mut rcaps = RcapSet::from_effects(effects);
    if syscalls.contains(SyscallSet::FS) {
        rcaps.insert(ReachCap::direct(CapClassId::IoFs))?;
    }
    if syscalls.contains(SyscallSet::NET) {
        rcaps.insert(ReachCap::direct(CapClassId::IoNet))?;
    }
    if syscalls.contains(SyscallSet::CLOCK) {
        rcaps.insert(ReachCap::direct(CapClassId::Clock))?;
    }
    if syscalls.contains(SyscallSet::RNG) {
        rcaps.insert(ReachCap::direct(CapClassId::Rng))?;
    }
    if syscalls.contains(SyscallSet::PROC) || syscalls.contains(SyscallSet::SYNC) {
        rcaps.insert(ReachCap::direct(CapClassId::Io))?;
    }
    rcap_filter_check(&rcaps, classifier)
}

#[cfg(test)]
mod tests {
    use core::fmt::Write;
    use super::{
        AsyncSignalSafetyError, CapClassId, CapClassifier, CapClassifierError, CapabilityFindingKind,
        CheckError, EffectSet, ItemKey, Limit, MAX_WALK_DEPTH, MAX_WALK_STEPS, Name, PClause,
        PNode, PTy, PTys, PreExecBodyFinding, ReachCap, Reads, SansIoBodyFinding, Stop,
        SyscallPolicyError, SyscallSet, TypeAttrs, World, capability_param_mask,
        check_actor_spawn_closure, check_adt_capabilities, check_adt_capabilities_classified,
        check_adt_capabilities_strict, check_adt_generic_capability_params,
        check_body_rcap_classifier, check_body_syscall_policy, check_fork_safe_closure,
        check_fork_safe_closure_in, check_item_query_params, check_pre_exec_body,
        check_sans_io_body, check_sans_io_body_in, check_sans_io_effects, is_capability_trait_in,
    };
    use crate::tests::success;
    use crate::fixture::Fx;

    const ALL_DOMAINS: [SyscallSet; 8] = [
        SyscallSet::CLOCK,
        SyscallSet::RNG,
        SyscallSet::VM,
        SyscallSet::STAT,
        SyscallSet::FS,
        SyscallSet::NET,
        SyscallSet::PROC,
        SyscallSet::SYNC,
    ];

    const TAIL_RESUMPTIVE_DOMAINS: [SyscallSet; 4] = [
        SyscallSet::CLOCK,
        SyscallSet::RNG,
        SyscallSet::VM,
        SyscallSet::STAT,
    ];

    const SUSPENDING_DOMAINS: [SyscallSet; 4] = [
        SyscallSet::FS,
        SyscallSet::NET,
        SyscallSet::PROC,
        SyscallSet::SYNC,
    ];

    #[test]
    fn check_sans_io_effects_allows_pure_compute_and_rejects_block_suspend_and_all_syscall_domains() {
        let owner = ItemKey(101);
        let sans_io = TypeAttrs(TypeAttrs::SANS_IO);
        let sans_io_handle = TypeAttrs(TypeAttrs::SANS_IO | TypeAttrs::HANDLE);

        // Shared state is allowed in sans-IO code even though it is not signal-safe.
        let allowed_effects = [
            EffectSet::PURE,
            EffectSet::STATE,
            EffectSet::PANIC,
            EffectSet::DIVERGE,
            EffectSet::STATE.union(EffectSet::PANIC).union(EffectSet::DIVERGE),
        ];
        for effects in allowed_effects {
            assert_eq!(check_sans_io_effects(owner, sans_io, effects, SyscallSet::EMPTY), Ok(()));
            assert_eq!(check_sans_io_effects(owner, sans_io_handle, effects, SyscallSet::EMPTY), Ok(()));
        }

        // Blocking and suspension are forbidden even without syscalls.
        let forbidden_effects = [
            EffectSet::BLOCK,
            EffectSet::SUSPEND,
            EffectSet::BLOCK.union(EffectSet::SUSPEND),
            EffectSet::STATE.union(EffectSet::SUSPEND),
            EffectSet::PANIC.union(EffectSet::BLOCK),
            EffectSet::DIVERGE.union(EffectSet::SUSPEND),
            EffectSet::INTRINSIC_HOST_ALL,
        ];
        for effects in forbidden_effects {
            let expected = Err(SansIoBodyFinding {
                owner,
                error: SyscallPolicyError::SansIoViolation { effects, syscalls: SyscallSet::EMPTY },
            });
            assert_eq!(check_sans_io_effects(owner, sans_io, effects, SyscallSet::EMPTY), expected);
            assert_eq!(check_sans_io_effects(owner, sans_io_handle, effects, SyscallSet::EMPTY), expected);
        }

        // Every one of the 8 kernel syscall domains (plus tier masks and ALL) is refused under
        // `#![blaze::sans_io]`, regardless of the intrinsic effects.
        for domain in ALL_DOMAINS {
            for effects in [EffectSet::PURE, EffectSet::STATE, EffectSet::BLOCK, EffectSet::SUSPEND] {
                assert_eq!(
                    check_sans_io_effects(owner, sans_io, effects, domain),
                    Err(SansIoBodyFinding {
                        owner,
                        error: SyscallPolicyError::SansIoViolation { effects, syscalls: domain },
                    })
                );
            }
        }
        for mask in [SyscallSet::TAIL_RESUMPTIVE, SyscallSet::SUSPENDING, SyscallSet::ALL] {
            assert_eq!(
                check_sans_io_effects(owner, sans_io, EffectSet::PURE, mask),
                Err(SansIoBodyFinding {
                    owner,
                    error: SyscallPolicyError::SansIoViolation { effects: EffectSet::PURE, syscalls: mask },
                })
            );
        }

        // Fast-path exemptions: non-sans-IO items, plain handles without sans-IO, and
        // `#[blaze::capability]` definitions (even inside sans-IO crates) bypass the restriction.
        for exempt in [
            TypeAttrs::default(),
            TypeAttrs(TypeAttrs::HANDLE),
            TypeAttrs(TypeAttrs::CAPABILITY),
            TypeAttrs(TypeAttrs::SANS_IO | TypeAttrs::CAPABILITY),
        ] {
            assert_eq!(check_sans_io_effects(owner, exempt, EffectSet::INTRINSIC_HOST_ALL, SyscallSet::ALL), Ok(()));
            assert_eq!(check_sans_io_effects(owner, exempt, EffectSet::SUSPEND, SyscallSet::FS), Ok(()));
            assert_eq!(check_sans_io_effects(owner, exempt, EffectSet::BLOCK, SyscallSet::SYNC), Ok(()));
        }
    }

    #[test]
    fn check_body_syscall_policy_enforces_exact_subset_across_all_eight_domains() {
        let owner = ItemKey(202);

        // Empty requirement is permitted under every policy, including EMPTY.
        assert_eq!(check_body_syscall_policy(owner, SyscallSet::EMPTY, SyscallSet::EMPTY), Ok(()));
        assert_eq!(check_body_syscall_policy(owner, SyscallSet::EMPTY, SyscallSet::ALL), Ok(()));

        // Each of the 8 domains passes under itself and ALL, and fails under EMPTY and its exact
        // complement `ALL \ domain`.
        for domain in ALL_DOMAINS {
            assert_eq!(check_body_syscall_policy(owner, domain, domain), Ok(()));
            assert_eq!(check_body_syscall_policy(owner, domain, SyscallSet::ALL), Ok(()));

            assert_eq!(
                check_body_syscall_policy(owner, domain, SyscallSet::EMPTY),
                Err(SansIoBodyFinding {
                    owner,
                    error: SyscallPolicyError::SyscallExceedsPolicy { required: domain, allowed: SyscallSet::EMPTY },
                })
            );

            let complement = SyscallSet::ALL.difference(domain);
            assert_eq!(
                check_body_syscall_policy(owner, domain, complement),
                Err(SansIoBodyFinding {
                    owner,
                    error: SyscallPolicyError::SyscallExceedsPolicy { required: domain, allowed: complement },
                })
            );
        }

        // Tier separation: tail-resumptive (`CLOCK|RNG|VM|STAT`) vs suspending (`FS|NET|PROC|SYNC`).
        for domain in TAIL_RESUMPTIVE_DOMAINS {
            assert_eq!(check_body_syscall_policy(owner, domain, SyscallSet::TAIL_RESUMPTIVE), Ok(()));
            assert_eq!(
                check_body_syscall_policy(owner, domain, SyscallSet::SUSPENDING),
                Err(SansIoBodyFinding {
                    owner,
                    error: SyscallPolicyError::SyscallExceedsPolicy {
                        required: domain,
                        allowed: SyscallSet::SUSPENDING,
                    },
                })
            );
        }
        for domain in SUSPENDING_DOMAINS {
            assert_eq!(check_body_syscall_policy(owner, domain, SyscallSet::SUSPENDING), Ok(()));
            assert_eq!(
                check_body_syscall_policy(owner, domain, SyscallSet::TAIL_RESUMPTIVE),
                Err(SansIoBodyFinding {
                    owner,
                    error: SyscallPolicyError::SyscallExceedsPolicy {
                        required: domain,
                        allowed: SyscallSet::TAIL_RESUMPTIVE,
                    },
                })
            );
        }

        // Composite policy intersection/difference edge case.
        let allowed = SyscallSet::CLOCK.union(SyscallSet::STAT).union(SyscallSet::FS);
        let ok_req = SyscallSet::CLOCK.union(SyscallSet::FS);
        let bad_req = SyscallSet::FS.union(SyscallSet::NET);
        assert_eq!(check_body_syscall_policy(owner, ok_req, allowed), Ok(()));
        assert_eq!(
            check_body_syscall_policy(owner, bad_req, allowed),
            Err(SansIoBodyFinding {
                owner,
                error: SyscallPolicyError::SyscallExceedsPolicy { required: bad_req, allowed },
            })
        );
    }

    #[test]
    fn check_sans_io_body_enforces_do_suspension_via_world_reads() {
        let mut fx = Fx::new();
        let u32_ = fx.u32();
        let sans_io_fn = fx.func("core_fn", 0, &[u32_], u32_, Default::default());
        fx.set_attrs(sans_io_fn, TypeAttrs(TypeAttrs::SANS_IO));
        let driver_fn = fx.func("driver_fn", 0, &[u32_], u32_, Default::default());
        fx.finish();

        let alloc = blaze_own::testing::heap().alloc();
        assert_eq!(
            success(check_sans_io_body(&fx, sans_io_fn, EffectSet::PURE, SyscallSet::EMPTY, alloc)),
            Ok(())
        );
        assert_eq!(
            success(check_sans_io_body(&fx, sans_io_fn, EffectSet::SUSPEND, SyscallSet::EMPTY, alloc)),
            Err(SansIoBodyFinding {
                owner: sans_io_fn,
                error: SyscallPolicyError::SansIoViolation {
                    effects: EffectSet::SUSPEND,
                    syscalls: SyscallSet::EMPTY,
                },
            })
        );
        assert_eq!(
            success(check_sans_io_body(&fx, driver_fn, EffectSet::SUSPEND, SyscallSet::FS, alloc)),
            Ok(())
        );

        // Verify `check_sans_io_body_in` records the `Question::Attrs(owner)` read on `Reads`.
        let mut reads = Reads::new_in(&fx, alloc);
        let verdict = success(check_sans_io_body_in(&mut reads, sans_io_fn, EffectSet::BLOCK, SyscallSet::SYNC));
        assert_eq!(
            verdict,
            Err(SansIoBodyFinding {
                owner: sans_io_fn,
                error: SyscallPolicyError::SansIoViolation {
                    effects: EffectSet::BLOCK,
                    syscalls: SyscallSet::SYNC,
                },
            })
        );
        let (read_list, _) = reads.finish(alloc);
        assert!(read_list.holds(&crate::world::Question::Attrs(sans_io_fn)));
    }

    struct PredWorld<'a> {
        inner: &'a Fx,
        adt_preds: &'a [(ItemKey, &'a [PClause])],
        watch_adt: Option<ItemKey>,
        adt_reads: core::cell::Cell<usize>,
    }

    impl World for PredWorld<'_> {
        fn fn_sig(&self, seal: crate::world::Seal, item: ItemKey) -> crate::world::Fetch<Option<crate::world::FnSig<'_>>> {
            self.inner.fn_sig(seal, item)
        }
        fn predicates(&self, seal: crate::world::Seal, item: ItemKey) -> crate::world::Fetch<crate::world::Predicates<'_>> {
            for &(k, clauses) in self.adt_preds {
                if k == item {
                    return Ok(crate::world::Predicates {
                        clauses,
                        types: self.inner.t.view(),
                        regions: None,
                    });
                }
            }
            self.inner.predicates(seal, item)
        }
        fn adt(&self, seal: crate::world::Seal, item: ItemKey) -> crate::world::Fetch<Option<crate::world::Adt<'_>>> {
            if self.watch_adt == Some(item) {
                self.adt_reads.set(self.adt_reads.get() + 1);
            }
            self.inner.adt(seal, item)
        }
        fn impls_of(&self, seal: crate::world::Seal, trait_: ItemKey, shape: crate::world::Shape) -> crate::world::Fetch<&[ItemKey]> {
            self.inner.impls_of(seal, trait_, shape)
        }
        fn impl_header(&self, seal: crate::world::Seal, item: ItemKey) -> crate::world::Fetch<Option<crate::world::ImplHeader<'_>>> {
            self.inner.impl_header(seal, item)
        }
        fn inherent(&self, seal: crate::world::Seal, shape: crate::world::Shape, name: Name) -> crate::world::Fetch<&[crate::world::AssocItem]> {
            self.inner.inherent(seal, shape, name)
        }
        fn assoc_item(&self, seal: crate::world::Seal, container: ItemKey, name: Name) -> crate::world::Fetch<Option<crate::world::AssocItem>> {
            self.inner.assoc_item(seal, container, name)
        }
        fn traits_in_scope(&self, seal: crate::world::Seal, scope: crate::ids::ScopeId) -> crate::world::Fetch<&[ItemKey]> {
            self.inner.traits_in_scope(seal, scope)
        }
        fn resolve_path(
            &self,
            seal: crate::world::Seal,
            scope: crate::ids::ScopeId,
            path: crate::ids::PathIdx,
            segments: &[Name],
        ) -> crate::world::Fetch<crate::path_miss::PathAnswer> {
            self.inner.resolve_path(seal, scope, path, segments)
        }
        fn lang_item(&self, seal: crate::world::Seal, item: crate::ids::LangItem) -> crate::world::Fetch<Option<ItemKey>> {
            self.inner.lang_item(seal, item)
        }
        fn lang_path(&self, seal: crate::world::Seal, item: crate::ids::LangItem) -> crate::world::Fetch<Option<crate::world::Def>> {
            self.inner.lang_path(seal, item)
        }
        fn const_value(&self, seal: crate::world::Seal, item: ItemKey) -> crate::world::Fetch<Option<u64>> {
            self.inner.const_value(seal, item)
        }
        fn opaque_hidden(&self, seal: crate::world::Seal, item: ItemKey) -> crate::world::Fetch<Option<crate::world::Hidden<'_>>> {
            self.inner.opaque_hidden(seal, item)
        }
        fn closure(&self, seal: crate::world::Seal, owner: ItemKey, ordinal: u32) -> crate::world::Fetch<Option<crate::world::ClosureFacts<'_>>> {
            self.inner.closure(seal, owner, ordinal)
        }
        fn attrs(&self, seal: crate::world::Seal, item: ItemKey) -> crate::world::Fetch<TypeAttrs> {
            self.inner.attrs(seal, item)
        }
        fn trait_def(&self, seal: crate::world::Seal, trait_: ItemKey) -> crate::world::Fetch<Option<crate::world::TraitDef<'_>>> {
            self.inner.trait_def(seal, trait_)
        }
        fn assoc_parent(&self, seal: crate::world::Seal, item: ItemKey) -> crate::world::Fetch<Option<crate::world::AssocParent>> {
            self.inner.assoc_parent(seal, item)
        }
        fn const_holds(
            &self,
            seal: crate::world::Seal,
            cond: ItemKey,
            args: &[PTy],
            types: PTys<'_>,
        ) -> crate::world::Fetch<crate::world::ConstHolds> {
            self.inner.const_holds(seal, cond, args, types)
        }
        fn const_params(&self, seal: crate::world::Seal, item: ItemKey) -> crate::world::Fetch<crate::world::ConstParams<'_>> {
            self.inner.const_params(seal, item)
        }
    }

    #[test]
    fn capability_firewall_skips_only_the_phantom_data_language_item() {
        let mut fx = Fx::new();
        let cap = fx.strukt("Arena", 0, &[]);
        fx.set_attrs(cap, TypeAttrs(TypeAttrs::CAPABILITY));
        let arena = Fx::adt(&mut fx, cap, &[]);
        let marker = fx.strukt("Marker", 1, &[]);
        fx.lang(crate::ids::LangItem::PhantomData, marker);
        let marked = Fx::adt(&mut fx, marker, &[arena]);
        let param = fx.param(0);
        let marked_param = Fx::adt(&mut fx, marker, &[param]);
        let owner = fx.strukt("PhantomData", 1, &[("value", param)]);
        let stored = Fx::adt(&mut fx, owner, &[arena]);
        let data = fx.strukt("Data", 1, &[("marker", marked), ("generic", marked_param), ("real", stored)]);
        fx.set_attrs(data, TypeAttrs(TypeAttrs::SANS_IO));
        fx.finish();

        let alloc = blaze_own::testing::heap().alloc();
        let findings = crate::guard_nested_vec(
            success(check_adt_capabilities_strict(&fx, data, 1, alloc)), alloc,
        );
        assert_eq!(findings.len(), 1);
        assert_eq!(findings[0].kind, CapabilityFindingKind::ConcreteCapability(cap));
        assert_eq!(findings[0].path.as_slice(), &[Name::of("real"), Name::of("value")]);
    }

    #[test]
    fn strict_firewall_catches_generic_allocator_param_directly_and_through_vec() {
        let mut fx = Fx::new();
        let u8_ = fx.u8();
        let u32_ = fx.u32();
        let usize_ = fx.usize();
        let p0 = fx.param(0);
        let p1 = fx.param(1);
        let ptr_p0 = fx.ty(PNode::Ptr(crate::ids::Mutbl::Mut, p0));

        // struct RawBuf<T, A> { ptr: *mut T, cap: usize, alloc: A }
        let raw_buf = fx.strukt("RawBuf", 2, &[("ptr", ptr_p0), ("cap", usize_), ("alloc", p1)]);
        let raw_buf_t_a = Fx::adt(&mut fx, raw_buf, &[p0, p1]);

        // struct Vec<T, A> { buf: RawBuf<T, A>, len: usize }
        let vec_adt = fx.strukt("Vec", 2, &[("buf", raw_buf_t_a), ("len", usize_)]);
        let vec_u8_a = Fx::adt(&mut fx, vec_adt, &[u8_, p0]);

        // #[blaze::sans_io] struct SignedSliceResponse<A: Allocator> { header: u32, records: Vec<u8, A> }
        let signed_slice_resp = fx.strukt(
            "SignedSliceResponse",
            1,
            &[("header", u32_), ("records", vec_u8_a)],
        );
        fx.set_attrs(signed_slice_resp, TypeAttrs(TypeAttrs::SANS_IO));

        // Opaque external `OpaqueVec<T, A>` with no ADT body in `world`.
        let opaque_vec_key = ItemKey(0x7777);
        let opaque_vec_u8_a = Fx::adt(&mut fx, opaque_vec_key, &[u8_, p0]);
        let opaque_resp = fx.strukt("OpaqueResp", 1, &[("records", opaque_vec_u8_a)]);
        fx.set_attrs(opaque_resp, TypeAttrs(TypeAttrs::SANS_IO));

        // Direct `alloc: A` and borrowed `alloc: &A` inside `#![blaze::sans_io]`.
        let direct_param = fx.strukt("DirectParam", 1, &[("alloc", p0)]);
        fx.set_attrs(direct_param, TypeAttrs(TypeAttrs::SANS_IO));

        let ref_p0 = fx.r(crate::ids::Mutbl::Not, p0);
        let borrowed_param = fx.strukt("BorrowedParam", 1, &[("alloc", ref_p0)]);
        fx.set_attrs(borrowed_param, TypeAttrs(TypeAttrs::SANS_IO));

        // Pure struct storing non-capability `T` (`Param(0)`) and fn pointer `fn(&A) -> u32`:
        // MUST pass with zero false positives when only `A` (`Param(1)`) is a capability param.
        let ref_p1 = fx.r(crate::ids::Mutbl::Not, p1);
        let fn_sig = fx.list(&[ref_p1, u32_]);
        let fn_ptr = fx.ty(PNode::FnPtr(
            fn_sig,
            crate::ids::FnPtrHeader {
                safety: crate::ids::Safety::Safe,
                abi: crate::ids::Abi::Rust,
                c_variadic: false,
            },
        ));
        let clean_generic = fx.strukt("CleanGeneric", 2, &[("data", p0), ("cb", fn_ptr)]);
        fx.set_attrs(clean_generic, TypeAttrs(TypeAttrs::SANS_IO));

        // `#[blaze::handle]` trying to smuggle `A: Allocator` is rejected;
        // `#[blaze::capability]` wrapper and non-sans-IO driver struct are exempt.
        let bad_handle = fx.strukt("SmugglingHandle", 1, &[("alloc", p0)]);
        fx.set_attrs(bad_handle, TypeAttrs(TypeAttrs::HANDLE));

        let branded_alloc = fx.strukt("BrandedAlloc", 1, &[("alloc", p0)]);
        fx.set_attrs(branded_alloc, TypeAttrs(TypeAttrs::SANS_IO | TypeAttrs::CAPABILITY));

        let driver_struct = fx.strukt("DriverStruct", 1, &[("records", vec_u8_a)]);

        fx.finish();
        let alloc = blaze_own::testing::heap().alloc();

        // 1. Legacy `check_adt_capabilities` stays 100% backwards-compatible (returns empty for
        //    uninstantiated generic `Vec<u8, A>`).
        let legacy = check_adt_capabilities(&fx, signed_slice_resp, alloc).map(|rows| crate::guard_nested_vec(rows, alloc));
        assert!(legacy.is_ok());
        if let Ok(findings) = legacy {
            assert!(findings.is_empty());
        }

        // 2. Strict check catches `SignedSliceResponse<A: Allocator>` through `Vec<u8, A> -> RawBuf -> alloc`.
        let strict = check_adt_capabilities_strict(&fx, signed_slice_resp, 1u64 << 0, alloc).map(|rows| crate::guard_nested_vec(rows, alloc));
        assert!(strict.is_ok());
        if let Ok(findings) = strict {
            assert_eq!(findings.len(), 1);
            assert_eq!(findings[0].adt, signed_slice_resp);
            assert_eq!(findings[0].kind, CapabilityFindingKind::GenericCapabilityParam(0));
            assert_eq!(findings[0].field, Name::of("records"));
            assert_eq!(findings[0].variant, None);
            assert_eq!(findings[0].via_adt, Some(vec_adt));
            assert!(!findings[0].borrowed);
            assert_eq!(
                findings[0].path.as_slice(),
                &[Name::of("records"), Name::of("buf"), Name::of("alloc")]
            );
        }

        // 3. Opaque generic container `OpaqueVec<u8, A>` (no body in world) is still caught via arg scan.
        let opaque_res = check_adt_capabilities_strict(&fx, opaque_resp, 1u64 << 0, alloc).map(|rows| crate::guard_nested_vec(rows, alloc));
        assert!(opaque_res.is_ok());
        if let Ok(findings) = opaque_res {
            assert_eq!(findings.len(), 1);
            assert_eq!(findings[0].kind, CapabilityFindingKind::GenericCapabilityParam(0));
            assert_eq!(findings[0].via_adt, Some(opaque_vec_key));
            assert_eq!(findings[0].path.as_slice(), &[Name::of("records")]);
        }

        // 4. Direct `alloc: A` and borrowed `alloc: &A` are caught with exact `borrowed` flag.
        let direct_res = check_adt_capabilities_strict(&fx, direct_param, 1u64 << 0, alloc).map(|rows| crate::guard_nested_vec(rows, alloc));
        assert!(direct_res.is_ok());
        if let Ok(findings) = direct_res {
            assert_eq!(findings.len(), 1);
            assert_eq!(findings[0].kind, CapabilityFindingKind::GenericCapabilityParam(0));
            assert_eq!(findings[0].via_adt, None);
            assert!(!findings[0].borrowed);
        }

        let borrowed_res = check_adt_capabilities_strict(&fx, borrowed_param, 1u64 << 0, alloc).map(|rows| crate::guard_nested_vec(rows, alloc));
        assert!(borrowed_res.is_ok());
        if let Ok(findings) = borrowed_res {
            assert_eq!(findings.len(), 1);
            assert_eq!(findings[0].kind, CapabilityFindingKind::GenericCapabilityParam(0));
            assert!(findings[0].borrowed);
        }

        // 5. Non-capability `T` and `fn(&A) -> u32` produce zero false positives.
        let clean_res = check_adt_capabilities_strict(&fx, clean_generic, 1u64 << 1, alloc).map(|rows| crate::guard_nested_vec(rows, alloc));
        assert!(clean_res.is_ok());
        if let Ok(findings) = clean_res {
            assert!(findings.is_empty());
        }

        // 6. `#[blaze::handle]` smuggling generic `A` is caught; `#[blaze::capability]` & driver pass.
        let handle_res = check_adt_capabilities_strict(&fx, bad_handle, 1u64 << 0, alloc).map(|rows| crate::guard_nested_vec(rows, alloc));
        assert!(handle_res.is_ok());
        if let Ok(findings) = handle_res {
            assert_eq!(findings.len(), 1);
            assert_eq!(findings[0].kind, CapabilityFindingKind::GenericCapabilityParam(0));
        }

        let branded_res = check_adt_capabilities_strict(&fx, branded_alloc, 1u64 << 0, alloc).map(|rows| crate::guard_nested_vec(rows, alloc));
        assert!(branded_res.is_ok());
        if let Ok(findings) = branded_res {
            assert!(findings.is_empty());
        }

        let driver_res = check_adt_capabilities_strict(&fx, driver_struct, 1u64 << 0, alloc).map(|rows| crate::guard_nested_vec(rows, alloc));
        assert!(driver_res.is_ok());
        if let Ok(findings) = driver_res {
            assert!(findings.is_empty());
        }
    }

    #[test]
    fn generic_capability_params_derives_mask_from_world_predicates_and_supertraits() {
        let mut fx = Fx::new();
        let u8_ = fx.u8();
        let usize_ = fx.usize();
        let p0 = fx.param(0);
        let p1 = fx.param(1);
        let ptr_p0 = fx.ty(PNode::Ptr(crate::ids::Mutbl::Mut, p0));

        // Traits: `Allocator`, `Capability` (marked `#[blaze::capability]`), `BumpAlloc: Allocator`,
        // plus cyclic non-capability traits `CycA: CycB` and `CycB: CycA`.
        let allocator_trait = fx.tr("Allocator", 1, [].into(), &[]);
        let capability_trait = fx.tr("Capability", 1, [].into(), &[]);
        fx.set_attrs(capability_trait, TypeAttrs(TypeAttrs::CAPABILITY));
        let bump_super = fx.bound(allocator_trait, &[p0]);
        let bump_alloc_trait = fx.tr("BumpAlloc", 1, [bump_super].into(), &[]);

        let cyc_a = fx.tr("CycA", 1, [].into(), &[]);
        let cyc_b = fx.tr("CycB", 1, [].into(), &[]);
        let sup_b = fx.bound(cyc_b, &[p0]);
        let sup_a = fx.bound(cyc_a, &[p0]);
        fx.set_supers(cyc_a, [sup_b].into());
        fx.set_supers(cyc_b, [sup_a].into());

        // `RawBuf<T, A>` and `Vec<T, A>`.
        let raw_buf = fx.strukt("RawBuf", 2, &[("ptr", ptr_p0), ("cap", usize_), ("alloc", p1)]);
        let raw_buf_t_a = Fx::adt(&mut fx, raw_buf, &[p0, p1]);
        let vec_adt = fx.strukt("Vec", 2, &[("buf", raw_buf_t_a), ("len", usize_)]);
        let vec_u8_a = Fx::adt(&mut fx, vec_adt, &[u8_, p0]);
        let vec_t_b = Fx::adt(&mut fx, vec_adt, &[p0, p1]);

        // 1. `SignedSliceResponse<A: Allocator> { records: Vec<u8, A> }`
        let resp_alloc = fx.strukt("SignedSliceResponse", 1, &[("records", vec_u8_a)]);
        fx.set_attrs(resp_alloc, TypeAttrs(TypeAttrs::SANS_IO));
        let resp_alloc_clause = fx.bound(allocator_trait, &[p0]);

        // 2. `CapState<C: Capability> { cap: C }` (detected via `TypeAttrs::CAPABILITY` on trait)
        let cap_state = fx.strukt("CapState", 1, &[("cap", p0)]);
        fx.set_attrs(cap_state, TypeAttrs(TypeAttrs::SANS_IO));
        let cap_state_clause = fx.bound(capability_trait, &[p0]);

        // 3. `BumpState<T, B: BumpAlloc> { item: T, buf: Vec<T, B> }` (supertrait `BumpAlloc: Allocator`)
        let bump_state = fx.strukt("BumpState", 2, &[("item", p0), ("buf", vec_t_b)]);
        fx.set_attrs(bump_state, TypeAttrs(TypeAttrs::SANS_IO));
        let bump_state_clause = fx.bound(bump_alloc_trait, &[p1]);

        // 4. `CyclicOk<T: CycA> { val: T }` (terminates cleanly, mask == 0)
        let cyclic_ok = fx.strukt("CyclicOk", 1, &[("val", p0)]);
        fx.set_attrs(cyclic_ok, TypeAttrs(TypeAttrs::SANS_IO));
        let cyclic_clause = fx.bound(cyc_a, &[p0]);

        fx.finish();

        let resp_clauses = [resp_alloc_clause];
        let cap_clauses = [cap_state_clause];
        let bump_clauses = [bump_state_clause];
        let cyclic_clauses = [cyclic_clause];
        let adt_preds: [(ItemKey, &[PClause]); 4] = [
            (resp_alloc, &resp_clauses),
            (cap_state, &cap_clauses),
            (bump_state, &bump_clauses),
            (cyclic_ok, &cyclic_clauses),
        ];
        let world = PredWorld {
            inner: &fx,
            adt_preds: &adt_preds,
            watch_adt: None,
            adt_reads: core::cell::Cell::new(0),
        };
        let alloc = blaze_own::testing::heap().alloc();

        // 1. `Allocator` predicate on `Param(0)` -> mask == 0b01 -> catches `records.buf.alloc`.
        assert_eq!(capability_param_mask(&world, resp_alloc, &[allocator_trait], alloc), Ok(1u64 << 0));
        let f_resp = check_adt_generic_capability_params(&world, resp_alloc, 0, &[allocator_trait], alloc).map(|rows| crate::guard_nested_vec(rows, alloc));
        assert!(f_resp.is_ok());
        if let Ok(findings) = f_resp {
            assert_eq!(findings.len(), 1);
            assert_eq!(findings[0].kind, CapabilityFindingKind::GenericCapabilityParam(0));
            assert_eq!(
                findings[0].path.as_slice(),
                &[Name::of("records"), Name::of("buf"), Name::of("alloc")]
            );
        }

        // 2. `TypeAttrs::CAPABILITY` on trait needs no explicit `capability_traits` entry.
        assert_eq!(capability_param_mask(&world, cap_state, &[], alloc), Ok(1u64 << 0));
        let f_cap = check_adt_generic_capability_params(&world, cap_state, 0, &[], alloc).map(|rows| crate::guard_nested_vec(rows, alloc));
        assert!(f_cap.is_ok());
        if let Ok(findings) = f_cap {
            assert_eq!(findings.len(), 1);
            assert_eq!(findings[0].kind, CapabilityFindingKind::GenericCapabilityParam(0));
            assert_eq!(findings[0].field, Name::of("cap"));
        }

        // 3. Supertrait `BumpAlloc: Allocator` on `Param(1)` -> mask == 0b10 -> catches `buf.buf.alloc`, ignores `item: T`.
        assert_eq!(capability_param_mask(&world, bump_state, &[allocator_trait], alloc), Ok(1u64 << 1));
        let f_bump = check_adt_generic_capability_params(&world, bump_state, 0, &[allocator_trait], alloc).map(|rows| crate::guard_nested_vec(rows, alloc));
        assert!(f_bump.is_ok());
        if let Ok(findings) = f_bump {
            assert_eq!(findings.len(), 1);
            assert_eq!(findings[0].kind, CapabilityFindingKind::GenericCapabilityParam(1));
            assert_eq!(findings[0].field, Name::of("buf"));
            assert_eq!(
                findings[0].path.as_slice(),
                &[Name::of("buf"), Name::of("buf"), Name::of("alloc")]
            );
        }

        // 4. Cyclic non-capability supertraits terminate cleanly with zero findings.
        assert_eq!(capability_param_mask(&world, cyclic_ok, &[allocator_trait], alloc), Ok(0));
        let f_cyc = check_adt_generic_capability_params(&world, cyclic_ok, 0, &[allocator_trait], alloc).map(|rows| crate::guard_nested_vec(rows, alloc));
        assert!(f_cyc.is_ok());
        if let Ok(findings) = f_cyc {
            assert!(findings.is_empty());
        }
    }

    #[test]
    fn fork_safe_closure_allows_plain_data_and_compact_vec() {
        let mut fx = Fx::new();
        let u8_ = fx.u8();
        let u32_ = fx.u32();
        let usize_ = fx.usize();
        let p0 = fx.param(0);
        let ptr_p0 = fx.ty(PNode::Ptr(crate::ids::Mutbl::Mut, p0));

        // `CompactVec<T> { ptr: *mut T, len: u32, cap: u32 }` (no allocator capability).
        let compact_vec = fx.strukt("CompactVec", 1, &[("ptr", ptr_p0), ("len", u32_), ("cap", u32_)]);
        let compact_vec_u8 = Fx::adt(&mut fx, compact_vec, &[u8_]);

        // `[u8; 32]` fixed byte array.
        let len_32 = fx.ty(PNode::ConstValue { ty: usize_, bits: 32 });
        let bytes_32 = fx.ty(PNode::Array(u8_, len_32));

        // A `#[blaze::capability]` type referenced only behind a `fn(&Mutex) -> u32` pointer.
        let mutex_cap = fx.strukt("Mutex", 0, &[("state", u32_)]);
        fx.set_attrs(mutex_cap, TypeAttrs(TypeAttrs::CAPABILITY));
        let mutex_ty = Fx::adt(&mut fx, mutex_cap, &[]);
        let ref_mutex = fx.r(crate::ids::Mutbl::Not, mutex_ty);
        let fn_sig = fx.list(&[ref_mutex, u32_]);
        let fn_ptr = fx.ty(PNode::FnPtr(
            fn_sig,
            crate::ids::FnPtrHeader {
                safety: crate::ids::Safety::Safe,
                abi: crate::ids::Abi::Rust,
                c_variadic: false,
            },
        ));

        // Closure environment ADT without `#![blaze::sans_io]`: captures plain data + `CompactVec<u8>`.
        let plain_closure = fx.strukt(
            "ZygotePlainClosure",
            0,
            &[("worker_id", u32_), ("seed", bytes_32), ("buf", compact_vec_u8), ("hook", fn_ptr)],
        );
        fx.finish();

        let alloc = blaze_own::testing::heap().alloc();
        let res = check_fork_safe_closure(&fx, plain_closure, 0, alloc).map(|rows| crate::guard_nested_vec(rows, alloc));
        assert!(res.is_ok());
        if let Ok(findings) = res {
            assert!(findings.is_empty());
        }

        // Verify `_in` helper records `Question::Attrs` and `Question::Adt` on `Reads`.
        let mut reads = Reads::new_in(&fx, alloc);
        let in_res = check_fork_safe_closure_in(&mut reads, plain_closure, 0, alloc).map(|rows| crate::guard_nested_vec(rows, alloc));
        assert!(in_res.is_ok());
        if let Ok(findings) = in_res {
            assert!(findings.is_empty());
        }
        let (read_list, _) = reads.finish(alloc);
        assert!(read_list.holds(&crate::world::Question::Attrs(plain_closure)));
        assert!(read_list.holds(&crate::world::Question::Adt(plain_closure)));
    }

    #[test]
    fn fork_safe_closure_rejects_direct_transitive_borrowed_and_generic_capabilities() {
        let mut fx = Fx::new();
        let u8_ = fx.u8();
        let u32_ = fx.u32();
        let usize_ = fx.usize();
        let p0 = fx.param(0);
        let p1 = fx.param(1);
        let ptr_p0 = fx.ty(PNode::Ptr(crate::ids::Mutbl::Mut, p0));

        // `#[blaze::capability]` OS/sync/IO authorities.
        let mutex_cap = fx.strukt("Mutex", 0, &[("state", u32_)]);
        fx.set_attrs(mutex_cap, TypeAttrs(TypeAttrs::CAPABILITY));
        let mutex_ty = Fx::adt(&mut fx, mutex_cap, &[]);

        let io_cap = fx.strukt("Io", 0, &[("ring_fd", u32_)]);
        fx.set_attrs(io_cap, TypeAttrs(TypeAttrs::CAPABILITY));
        let io_ty = Fx::adt(&mut fx, io_cap, &[]);

        let fs_cap = fx.strukt("Fs", 0, &[("dir_fd", u32_)]);
        fx.set_attrs(fs_cap, TypeAttrs(TypeAttrs::CAPABILITY));
        let fs_ty = Fx::adt(&mut fx, fs_cap, &[]);

        // Transitive chain: `DriverCtx { storage: Storage }` -> `Storage { fs: Fs }`.
        let storage = fx.strukt("Storage", 0, &[("fs", fs_ty)]);
        let storage_ty = Fx::adt(&mut fx, storage, &[]);
        let driver_ctx = fx.strukt("DriverCtx", 0, &[("storage", storage_ty)]);
        let driver_ctx_ty = Fx::adt(&mut fx, driver_ctx, &[]);

        // Generic container `Vec<T, A>` -> `RawBuf<T, A>` -> `alloc: A`.
        let raw_buf = fx.strukt("RawBuf", 2, &[("ptr", ptr_p0), ("cap", usize_), ("alloc", p1)]);
        let raw_buf_t_a = Fx::adt(&mut fx, raw_buf, &[p0, p1]);
        let vec_adt = fx.strukt("Vec", 2, &[("buf", raw_buf_t_a), ("len", usize_)]);
        let vec_u8_a = Fx::adt(&mut fx, vec_adt, &[u8_, p0]);

        let ref_io = fx.r(crate::ids::Mutbl::Not, io_ty);
        let mut_ref_fs = fx.r(crate::ids::Mutbl::Mut, fs_ty);

        // 1. Direct `Mutex` capture (NOTE: closure ADT has NO `TypeAttrs::SANS_IO`!).
        let direct_closure = fx.strukt("DirectMutexClosure", 0, &[("id", u32_), ("lock", mutex_ty)]);

        // 2. Transitive `Fs` capture through `driver.storage.fs`.
        let transitive_closure = fx.strukt("TransitiveFsClosure", 0, &[("driver", driver_ctx_ty)]);

        // 3. Borrowed `&Io` and `&mut Fs` captures.
        let borrowed_closure =
            fx.strukt("BorrowedCapsClosure", 0, &[("io", ref_io), ("fs", mut_ref_fs)]);

        // 4. Generic capability parameter `A` captured transitively via `Vec<u8, A>`.
        let generic_closure = fx.strukt("GenericAllocClosure", 1, &[("records", vec_u8_a)]);

        // 5. Callable struct that is itself marked `#[blaze::capability]`.
        let cap_callable = fx.strukt("CapCallable", 0, &[("fd", u32_)]);
        fx.set_attrs(cap_callable, TypeAttrs(TypeAttrs::CAPABILITY));

        fx.finish();
        let alloc = blaze_own::testing::heap().alloc();

        // Confirm `check_adt_capabilities_strict` skips non-`sans_io` closure ADTs, while
        // `check_fork_safe_closure` enforces `NoCapability` unconditionally.
        let strict_non_sans_io = check_adt_capabilities_strict(&fx, direct_closure, 0, alloc).map(|rows| crate::guard_nested_vec(rows, alloc));
        assert!(strict_non_sans_io.is_ok());
        if let Ok(findings) = strict_non_sans_io {
            assert!(findings.is_empty());
        }

        // 1. Direct `Mutex` capture rejected with exact path `["lock"]`.
        let r_direct = check_fork_safe_closure(&fx, direct_closure, 0, alloc).map(|rows| crate::guard_nested_vec(rows, alloc));
        assert!(r_direct.is_ok());
        if let Ok(findings) = r_direct {
            assert_eq!(findings.len(), 1);
            assert_eq!(findings[0].adt, direct_closure);
            assert_eq!(findings[0].kind, CapabilityFindingKind::ConcreteCapability(mutex_cap));
            assert_eq!(findings[0].field, Name::of("lock"));
            assert_eq!(findings[0].via_adt, None);
            assert!(!findings[0].borrowed);
            assert_eq!(findings[0].path.as_slice(), &[Name::of("lock")]);
        }

        // 2. Transitive `Fs` capture rejected with exact path `["driver", "storage", "fs"]`.
        let r_trans = check_fork_safe_closure(&fx, transitive_closure, 0, alloc).map(|rows| crate::guard_nested_vec(rows, alloc));
        assert!(r_trans.is_ok());
        if let Ok(findings) = r_trans {
            assert_eq!(findings.len(), 1);
            assert_eq!(findings[0].adt, transitive_closure);
            assert_eq!(findings[0].kind, CapabilityFindingKind::ConcreteCapability(fs_cap));
            assert_eq!(findings[0].field, Name::of("driver"));
            assert_eq!(findings[0].via_adt, Some(driver_ctx));
            assert!(!findings[0].borrowed);
            assert_eq!(
                findings[0].path.as_slice(),
                &[Name::of("driver"), Name::of("storage"), Name::of("fs")]
            );
        }

        // 3. Borrowed `&Io` and `&mut Fs` captures both rejected with `borrowed == true`.
        let r_borrowed = check_fork_safe_closure(&fx, borrowed_closure, 0, alloc).map(|rows| crate::guard_nested_vec(rows, alloc));
        assert!(r_borrowed.is_ok());
        if let Ok(findings) = r_borrowed {
            assert_eq!(findings.len(), 2);
            assert_eq!(findings[0].kind, CapabilityFindingKind::ConcreteCapability(io_cap));
            assert_eq!(findings[0].field, Name::of("io"));
            assert!(findings[0].borrowed);
            assert_eq!(findings[0].path.as_slice(), &[Name::of("io")]);

            assert_eq!(findings[1].kind, CapabilityFindingKind::ConcreteCapability(fs_cap));
            assert_eq!(findings[1].field, Name::of("fs"));
            assert!(findings[1].borrowed);
            assert_eq!(findings[1].path.as_slice(), &[Name::of("fs")]);
        }

        // 4. Generic capability param `A` inside `Vec<u8, A>` rejected with exact path `["records", "buf", "alloc"]`.
        let r_generic = check_fork_safe_closure(&fx, generic_closure, 1u64 << 0, alloc).map(|rows| crate::guard_nested_vec(rows, alloc));
        assert!(r_generic.is_ok());
        if let Ok(findings) = r_generic {
            assert_eq!(findings.len(), 1);
            assert_eq!(findings[0].kind, CapabilityFindingKind::GenericCapabilityParam(0));
            assert_eq!(findings[0].field, Name::of("records"));
            assert_eq!(findings[0].via_adt, Some(vec_adt));
            assert!(!findings[0].borrowed);
            assert_eq!(
                findings[0].path.as_slice(),
                &[Name::of("records"), Name::of("buf"), Name::of("alloc")]
            );
        }

        // 5. Callable ADT that is itself `#[blaze::capability]` is rejected directly.
        let r_cap_self = check_fork_safe_closure(&fx, cap_callable, 0, alloc).map(|rows| crate::guard_nested_vec(rows, alloc));
        assert!(r_cap_self.is_ok());
        if let Ok(findings) = r_cap_self {
            assert_eq!(findings.len(), 1);
            assert_eq!(findings[0].adt, cap_callable);
            assert_eq!(findings[0].kind, CapabilityFindingKind::ConcreteCapability(cap_callable));
            assert_eq!(findings[0].field, Name::of("self"));
            assert!(!findings[0].borrowed);
        }
    }

    #[test]
    fn check_pre_exec_body_enforces_async_signal_safety() {
        let owner = ItemKey(303);

        // Pure, panicking, and diverging bodies with zero coarse syscall domains pass.
        for effects in [
            EffectSet::PURE,
            EffectSet::PANIC,
            EffectSet::DIVERGE,
            EffectSet::PANIC.union(EffectSet::DIVERGE),
        ] {
            assert_eq!(check_pre_exec_body(owner, effects, SyscallSet::EMPTY), Ok(()));
            assert_eq!(check_pre_exec_body(owner, effects, SyscallSet::ASYNC_SIGNAL_SAFE), Ok(()));
        }

        // The diagnostic isolates shared state even when the body may also diverge.
        for effects in [EffectSet::STATE, EffectSet::STATE.union(EffectSet::DIVERGE)] {
            assert_eq!(
                check_pre_exec_body(owner, effects, SyscallSet::EMPTY),
                Err(PreExecBodyFinding {
                    owner,
                    error: AsyncSignalSafetyError::DisallowedEffects { disallowed: EffectSet::STATE },
                })
            );
        }

        // Blocking bodies are rejected (`BlockNotSignalSafe`).
        assert_eq!(
            check_pre_exec_body(owner, EffectSet::BLOCK, SyscallSet::EMPTY),
            Err(PreExecBodyFinding { owner, error: AsyncSignalSafetyError::BlockNotSignalSafe })
        );

        // Suspending bodies are rejected (`SuspendNotSignalSafe`).
        assert_eq!(
            check_pre_exec_body(owner, EffectSet::SUSPEND, SyscallSet::EMPTY),
            Err(PreExecBodyFinding { owner, error: AsyncSignalSafetyError::SuspendNotSignalSafe })
        );

        // Disallowed coarse syscall domains are rejected with exact disallowed mask.
        for domain in ALL_DOMAINS {
            let disallowed = domain.difference(SyscallSet::ASYNC_SIGNAL_SAFE);
            assert_eq!(
                check_pre_exec_body(owner, EffectSet::PURE, domain),
                Err(PreExecBodyFinding {
                    owner,
                    error: AsyncSignalSafetyError::DisallowedSyscalls { disallowed },
                })
            );
        }
    }

    #[test]
    fn check_item_query_params_rejects_direct_and_transitive_coarse_keys() {
        let mut fx = Fx::new();
        let u32_ = fx.u32();
        let p0 = fx.param(0);
        let p1 = fx.param(1);

        // `#[blaze::coarse_key] struct CoarseDigest { bits: u32 }`
        let coarse_adt = fx.strukt("CoarseDigest", 0, &[("bits", u32_)]);
        fx.set_attrs(coarse_adt, TypeAttrs(TypeAttrs::COARSE_KEY));
        let coarse_ty = Fx::adt(&mut fx, coarse_adt, &[]);

        // Plain item-grained key `struct ItemId { bits: u32 }`
        let fine_adt = fx.strukt("ItemId", 0, &[("bits", u32_)]);
        let fine_ty = Fx::adt(&mut fx, fine_adt, &[]);

        // Wrapper struct `struct Wrapper { digest: CoarseDigest }`
        let wrapper_adt = fx.strukt("Wrapper", 0, &[("digest", coarse_ty)]);
        let wrapper_ty = Fx::adt(&mut fx, wrapper_adt, &[]);

        // Generic `Option<T>` and `Result<T, E>` (opaque ADTs in world)
        let opt_key = ItemKey(0x9001);
        let res_key = ItemKey(0x9002);
        let opt_coarse = Fx::adt(&mut fx, opt_key, &[coarse_ty]);
        let res_coarse = Fx::adt(&mut fx, res_key, &[u32_, coarse_ty]);

        // Generic struct `struct Boxed<T> { inner: T }`
        let boxed_adt = fx.strukt("Boxed", 1, &[("inner", p0)]);
        let boxed_coarse = Fx::adt(&mut fx, boxed_adt, &[coarse_ty]);

        let ref_coarse = fx.r(crate::ids::Mutbl::Not, coarse_ty);
        let slice_coarse = fx.ty(PNode::Slice(coarse_ty));
        let ref_slice_coarse = fx.r(crate::ids::Mutbl::Not, slice_coarse);
        let tuple_coarse = fx.tuple(&[u32_, coarse_ty]);

        // Function pointer `fn(&CoarseDigest) -> u32`: does not pass a coarse key value.
        let fn_sig_list = fx.list(&[ref_coarse, u32_]);
        let fn_ptr_ty = fx.ty(PNode::FnPtr(
            fn_sig_list,
            crate::ids::FnPtrHeader {
                safety: crate::ids::Safety::Safe,
                abi: crate::ids::Abi::Rust,
                c_variadic: false,
            },
        ));
        let _ = p1;

        // 1. Clean `#[blaze::item_query]` taking item-grained inputs + fn pointer.
        let clean_q = fx.func("clean_item_query", 0, &[u32_, fine_ty, fn_ptr_ty], u32_, Default::default());
        fx.set_attrs(clean_q, TypeAttrs(TypeAttrs::ITEM_QUERY | TypeAttrs::PURE));

        // 2. Non-`#[blaze::item_query]` taking `CoarseDigest` directly (allowed).
        let coarse_fn = fx.func("bundle_query", 0, &[coarse_ty], u32_, Default::default());

        // 3. `#[blaze::item_query]` taking direct, borrowed, slice, tuple, Option, Result, wrapper, generic.
        let bad_q = fx.func(
            "bad_item_query",
            0,
            &[
                fine_ty,          // 0: clean
                coarse_ty,        // 1: direct
                ref_coarse,       // 2: borrowed
                ref_slice_coarse, // 3: borrowed slice
                tuple_coarse,     // 4: tuple
                opt_coarse,       // 5: Option<CoarseDigest>
                res_coarse,       // 6: Result<u32, CoarseDigest>
                wrapper_ty,       // 7: struct Wrapper { digest: CoarseDigest }
                boxed_coarse,     // 8: generic Boxed<CoarseDigest>
            ],
            u32_,
            Default::default(),
        );
        fx.set_attrs(bad_q, TypeAttrs(TypeAttrs::ITEM_QUERY));

        fx.finish();
        let alloc = blaze_own::testing::heap().alloc();

        // Clean item query passes with zero findings.
        let clean_res = crate::guard_nested_vec(
            success(check_item_query_params(&fx, clean_q, alloc)), alloc,
        );
        assert!(clean_res.is_empty());

        // Non-item-query function skips check completely.
        let bundle_res = crate::guard_nested_vec(
            success(check_item_query_params(&fx, coarse_fn, alloc)), alloc,
        );
        assert!(bundle_res.is_empty());

        // Bad item query catches all 8 coarse parameters with exact metadata.
        let bad_res = crate::guard_nested_vec(
            success(check_item_query_params(&fx, bad_q, alloc)), alloc,
        );
        assert_eq!(bad_res.len(), 8);

        assert_eq!(bad_res[0].param_index, 1);
        assert_eq!(bad_res[0].coarse_adt, coarse_adt);
        assert_eq!(bad_res[0].via_adt, None);
        assert!(!bad_res[0].borrowed);

        assert_eq!(bad_res[1].param_index, 2);
        assert_eq!(bad_res[1].coarse_adt, coarse_adt);
        assert_eq!(bad_res[1].via_adt, None);
        assert!(bad_res[1].borrowed);

        assert_eq!(bad_res[2].param_index, 3);
        assert_eq!(bad_res[2].coarse_adt, coarse_adt);
        assert!(bad_res[2].borrowed);

        assert_eq!(bad_res[3].param_index, 4);
        assert_eq!(bad_res[3].coarse_adt, coarse_adt);
        assert!(!bad_res[3].borrowed);

        assert_eq!(bad_res[4].param_index, 5);
        assert_eq!(bad_res[4].coarse_adt, coarse_adt);
        assert_eq!(bad_res[4].via_adt, Some(opt_key));

        assert_eq!(bad_res[5].param_index, 6);
        assert_eq!(bad_res[5].coarse_adt, coarse_adt);
        assert_eq!(bad_res[5].via_adt, Some(res_key));

        assert_eq!(bad_res[6].param_index, 7);
        assert_eq!(bad_res[6].coarse_adt, coarse_adt);
        assert_eq!(bad_res[6].via_adt, Some(wrapper_adt));
        assert_eq!(bad_res[6].path.as_slice(), &[Name::of("digest")]);

        assert_eq!(bad_res[7].param_index, 8);
        assert_eq!(bad_res[7].coarse_adt, coarse_adt);
        assert_eq!(bad_res[7].via_adt, Some(boxed_adt));
        assert_eq!(bad_res[7].path.as_slice(), &[Name::of("inner")]);
    }

    #[test]
    fn cap_classifier_enforces_sans_io_pure_actor_spawn_safe_and_custom_only_except() {
        let mut fx = Fx::new();
        let u32_ = fx.u32();
        let p0 = fx.param(0);

        // Capability ADTs with explicit Scala 3 capability classes.
        let alloc_cap = fx.strukt("AllocCap", 0, &[("id", u32_)]);
        fx.set_attrs(alloc_cap, TypeAttrs(TypeAttrs::CAPABILITY));
        let alloc_ty = Fx::adt(&mut fx, alloc_cap, &[]);

        let net_cap = fx.strukt("NetCap", 0, &[("sock", u32_)]);
        fx.set_attrs(net_cap, TypeAttrs(TypeAttrs::CAPABILITY));
        let net_ty = Fx::adt(&mut fx, net_cap, &[]);

        let fs_cap = fx.strukt("FsCap", 0, &[("fd", u32_)]);
        fx.set_attrs(fs_cap, TypeAttrs(TypeAttrs::CAPABILITY));
        let fs_ty = Fx::adt(&mut fx, fs_cap, &[]);

        let region_cap = fx.strukt("LocalRegionCap", 0, &[("frame", u32_)]);
        fx.set_attrs(region_cap, TypeAttrs(TypeAttrs::CAPABILITY));
        let region_ty = Fx::adt(&mut fx, region_cap, &[]);

        let non_portable_cap = fx.strukt("NonPortableCap", 0, &[("tls", u32_)]);
        fx.set_attrs(non_portable_cap, TypeAttrs(TypeAttrs::CAPABILITY));
        let np_ty = Fx::adt(&mut fx, non_portable_cap, &[]);

        let clock_cap = fx.strukt("ClockCap", 0, &[("tick", u32_)]);
        fx.set_attrs(clock_cap, TypeAttrs(TypeAttrs::CAPABILITY));
        let clock_ty = Fx::adt(&mut fx, clock_cap, &[]);

        // Generic container `Container<T> { item: T }`.
        let container = fx.strukt("Container", 1, &[("item", p0)]);
        let container_region = Fx::adt(&mut fx, container, &[region_ty]);
        let container_net = Fx::adt(&mut fx, container, &[net_ty]);

        // `#![blaze::sans_io]` ADTs for `SANS_IO_PURE` & custom `only`/`except` checks.
        let sans_io_alloc_only = fx.strukt("SansIoAllocOnly", 0, &[("alloc", alloc_ty)]);
        fx.set_attrs(sans_io_alloc_only, TypeAttrs(TypeAttrs::SANS_IO));

        let sans_io_with_clock = fx.strukt("SansIoWithClock", 0, &[("clock", clock_ty)]);
        fx.set_attrs(sans_io_with_clock, TypeAttrs(TypeAttrs::SANS_IO));

        let sans_io_with_net = fx.strukt("SansIoWithNet", 0, &[("net", net_ty)]);
        fx.set_attrs(sans_io_with_net, TypeAttrs(TypeAttrs::SANS_IO));

        let sans_io_with_fs = fx.strukt("SansIoWithFs", 0, &[("fs", fs_ty)]);
        fx.set_attrs(sans_io_with_fs, TypeAttrs(TypeAttrs::SANS_IO));

        // Actor-spawn closures (no `#![blaze::sans_io]` needed).
        let actor_ok = fx.strukt(
            "ActorPortableClosure",
            0,
            &[("alloc", alloc_ty), ("net_box", container_net)],
        );
        let actor_local_region =
            fx.strukt("ActorLocalRegionClosure", 0, &[("boxed", container_region)]);
        let actor_non_portable =
            fx.strukt("ActorNonPortableClosure", 0, &[("tls", np_ty)]);

        fx.finish();

        let cap_classes = [
            (alloc_cap, CapClassId::Alloc),
            (net_cap, CapClassId::IoNet),
            (fs_cap, CapClassId::IoFs),
            (region_cap, CapClassId::LocalRegion),
            (non_portable_cap, CapClassId::NonPortable),
            (clock_cap, CapClassId::Clock),
        ];
        let alloc = blaze_own::testing::heap().alloc();

        // 1. `CapClassifier::SANS_IO_PURE` admits `Alloc` while rejecting `Clock` and `IoNet`.
        let ok_sans = crate::guard_nested_vec(success(check_adt_capabilities_classified(
            &fx,
            sans_io_alloc_only,
            0,
            CapClassifier::SANS_IO_PURE,
            &cap_classes,
            alloc,
        )), alloc);
        assert!(ok_sans.is_empty(), "SANS_IO_PURE must admit Alloc: {:?}", ok_sans.as_slice());

        let bad_clock = crate::guard_nested_vec(success(check_adt_capabilities_classified(
            &fx,
            sans_io_with_clock,
            0,
            CapClassifier::SANS_IO_PURE,
            &cap_classes,
            alloc,
        )), alloc);
        assert_eq!(bad_clock.len(), 1);
        assert_eq!(bad_clock[0].kind, CapabilityFindingKind::ConcreteCapability(clock_cap));

        let bad_net = crate::guard_nested_vec(success(check_adt_capabilities_classified(
            &fx,
            sans_io_with_net,
            0,
            CapClassifier::SANS_IO_PURE,
            &cap_classes,
            alloc,
        )), alloc);
        assert_eq!(bad_net.len(), 1);
        assert_eq!(bad_net[0].kind, CapabilityFindingKind::ConcreteCapability(net_cap));

        // 2. Custom `only[Io] ∩ except[IoFs]` admits `IoNet` and rejects `IoFs` & `Alloc`.
        let net_only = CapClassifier::ALL.only(CapClassId::Io).except(CapClassId::IoFs);
        let net_ok = crate::guard_nested_vec(success(check_adt_capabilities_classified(
            &fx,
            sans_io_with_net,
            0,
            net_only,
            &cap_classes,
            alloc,
        )), alloc);
        assert!(net_ok.is_empty());

        let fs_bad = crate::guard_nested_vec(success(check_adt_capabilities_classified(
            &fx,
            sans_io_with_fs,
            0,
            net_only,
            &cap_classes,
            alloc,
        )), alloc);
        assert_eq!(fs_bad.len(), 1);
        assert_eq!(fs_bad[0].kind, CapabilityFindingKind::ConcreteCapability(fs_cap));

        let alloc_bad = crate::guard_nested_vec(success(check_adt_capabilities_classified(
            &fx,
            sans_io_alloc_only,
            0,
            net_only,
            &cap_classes,
            alloc,
        )), alloc);
        assert_eq!(alloc_bad.len(), 1);
        assert_eq!(alloc_bad[0].kind, CapabilityFindingKind::ConcreteCapability(alloc_cap));

        // 3. `check_actor_spawn_closure` (`ACTOR_SPAWN_SAFE`): accepts `Alloc + Container<IoNet>`,
        //    rejects `Container<LocalRegion>` and `NonPortable` with exact field paths!
        let spawn_ok = crate::guard_nested_vec(
            success(check_actor_spawn_closure(&fx, actor_ok, 0, &cap_classes, alloc)), alloc,
        );
        assert!(spawn_ok.is_empty(), "Alloc + IoNet must pass ACTOR_SPAWN_SAFE: {:?}", spawn_ok.as_slice());

        let spawn_reg = crate::guard_nested_vec(
            success(check_actor_spawn_closure(&fx, actor_local_region, 0, &cap_classes, alloc)), alloc,
        );
        assert_eq!(spawn_reg.len(), 1);
        assert_eq!(spawn_reg[0].kind, CapabilityFindingKind::ConcreteCapability(region_cap));
        assert_eq!(spawn_reg[0].via_adt, Some(container));
        assert_eq!(spawn_reg[0].path.as_slice(), &[Name::of("boxed"), Name::of("item")]);

        let spawn_np = crate::guard_nested_vec(
            success(check_actor_spawn_closure(&fx, actor_non_portable, 0, &cap_classes, alloc)), alloc,
        );
        assert_eq!(spawn_np.len(), 1);
        assert_eq!(spawn_np[0].kind, CapabilityFindingKind::ConcreteCapability(non_portable_cap));

        // 4. Body-level `check_body_rcap_classifier` bridges `(EffectSet, SyscallSet)` into `RcapSet`.
        assert_eq!(
            check_body_rcap_classifier(
                EffectSet::STATE,
                SyscallSet::EMPTY,
                &CapClassifier::SANS_IO_PURE,
            ),
            Ok(())
        );
        assert_eq!(
            check_body_rcap_classifier(
                EffectSet::PURE,
                SyscallSet::CLOCK,
                &CapClassifier::SANS_IO_PURE,
            ),
            Err(CapClassifierError::DisallowedCapability {
                cap: ReachCap::direct(CapClassId::Clock),
                classifier: CapClassifier::SANS_IO_PURE,
            })
        );
        assert_eq!(
            check_body_rcap_classifier(
                EffectSet::PURE,
                SyscallSet::NET,
                &CapClassifier::ACTOR_SPAWN_SAFE,
            ),
            Ok(())
        );
        assert_eq!(
            check_body_rcap_classifier(EffectSet::PURE, SyscallSet::NET, &CapClassifier::SANS_IO_PURE),
            Err(CapClassifierError::DisallowedCapability {
                cap: ReachCap::direct(CapClassId::IoNet),
                classifier: CapClassifier::SANS_IO_PURE,
            })
        );
    }

    #[test]
    fn deep_adt_cannot_hide_a_capability() {
        let mut fx = Fx::new();
        let cap = fx.strukt("Net", 0, &[]);
        fx.set_attrs(cap, TypeAttrs(TypeAttrs::CAPABILITY));
        let mut inner = Fx::adt(&mut fx, cap, &[]);
        for i in 0..=MAX_WALK_DEPTH {
            let mut name = blaze_own::FixedString::<32>::new();
            success(write!(name, "Layer{i}"));
            let layer = fx.strukt(&name, 0, &[("inside", inner)]);
            inner = Fx::adt(&mut fx, layer, &[]);
        }
        let root = fx.strukt("State", 0, &[("data", inner)]);
        fx.set_attrs(root, TypeAttrs(TypeAttrs::SANS_IO));
        fx.finish();
        let alloc = blaze_own::testing::heap().alloc();
        assert_eq!(
            check_adt_capabilities_strict(&fx, root, 0, alloc).map(|rows| crate::guard_nested_vec(rows, alloc)).err(),
            Some(CheckError::Limit(Limit::Steps)),
        );
    }

    #[test]
    fn wide_tuple_cannot_hide_a_capability_beyond_the_step_limit() {
        let mut fx = Fx::new();
        let cap = fx.strukt("Net", 0, &[]);
        fx.set_attrs(cap, TypeAttrs(TypeAttrs::CAPABILITY));
        let alloc = blaze_own::testing::heap().alloc();
        let mut fields = crate::scratch_vec(alloc);
        with alloc = alloc {
            fields.resize(MAX_WALK_STEPS - 1, fx.u8());
            fields.push(Fx::adt(&mut fx, cap, &[]));
        }
        let tuple = fx.tuple(&fields);
        let root = fx.strukt("State", 0, &[("data", tuple)]);
        fx.set_attrs(root, TypeAttrs(TypeAttrs::SANS_IO));
        fx.finish();
        assert_eq!(
            check_adt_capabilities_strict(&fx, root, 0, alloc).map(|rows| crate::guard_nested_vec(rows, alloc)).err(),
            Some(CheckError::Limit(Limit::Steps)),
        );
    }

    #[test]
    fn supertrait_budget_cannot_certify_a_negative_result() {
        let mut fx = Fx::new();
        let param = fx.param(0);
        let cap = fx.tr("Capability", 1, [].into(), &[]);
        fx.set_attrs(cap, TypeAttrs(TypeAttrs::CAPABILITY));
        let mut root = cap;
        for i in 0..MAX_SUPERTRAIT_STEPS {
            let parent = fx.bound(root, &[param]);
            let mut name = blaze_own::FixedString::<32>::new();
            success(write!(name, "Sub{i}"));
            root = fx.tr(&name, 1, [parent].into(), &[]);
        }
        fx.finish();
        let alloc = blaze_own::testing::heap().alloc();
        let mut reads = Reads::new_in(&fx, alloc);
        let known = blaze_hash::HashSet::new_in(alloc);
        assert_eq!(
            is_capability_trait_in(&mut reads, root, &known, alloc),
            Err(Stop::Error(CheckError::Limit(Limit::Supertraits))),
        );
    }

    #[test]
    fn incomplete_capability_bounds_cannot_produce_an_empty_mask() {
        let mut fx = Fx::new();
        let cap = fx.tr("Capability", 1, [].into(), &[]);
        let missing_self = fx.bound(cap, &[]);
        let sub = fx.tr("Sub", 1, [missing_self].into(), &[]);
        let first = fx.param(0);
        let last = fx.param(64);
        let malformed = fx.strukt("Malformed", 1, &[]);
        let wide = fx.strukt("Wide", 65, &[]);
        let missing = fx.strukt("Missing", 1, &[]);
        let unavailable = fx.tr("Unavailable", 1, [].into(), &[]);
        fx.withhold(crate::world::Question::TraitDef(unavailable));
        let malformed_bounds = [fx.bound(sub, &[first])];
        let wide_bounds = [fx.bound(cap, &[last])];
        let missing_bounds = [fx.bound(unavailable, &[first])];
        fx.finish();
        let adt_preds: [(ItemKey, &[PClause]); 3] = [
            (malformed, &malformed_bounds),
            (wide, &wide_bounds),
            (missing, &missing_bounds),
        ];
        let world = PredWorld {
            inner: &fx,
            adt_preds: &adt_preds,
            watch_adt: None,
            adt_reads: core::cell::Cell::new(0),
        };
        let alloc = blaze_own::testing::heap().alloc();
        assert!(matches!(
            capability_param_mask(&world, malformed, &[cap], alloc),
            Err(CheckError::Malformed(crate::Malformed::List { len: 0, .. }))
        ));
        assert_eq!(capability_param_mask(&world, wide, &[cap], alloc), Err(CheckError::Limit(Limit::Table)));
        assert_eq!(
            capability_param_mask(&world, missing, &[cap], alloc),
            Err(CheckError::Malformed(crate::Malformed::HoleInAnswer)),
        );
    }

    #[test]
    fn cyclic_subtree_is_revisited_before_checking_the_second_entry_payload() {
        let mut fx = Fx::new();
        let cap = fx.strukt("Net", 0, &[]);
        fx.set_attrs(cap, TypeAttrs(TypeAttrs::CAPABILITY));
        let cap_ty = Fx::adt(&mut fx, cap, &[]);
        let byte = fx.u8();
        let entry = fx.strukt("Entry", 1, &[]);
        let first = Fx::adt(&mut fx, entry, &[byte]);
        let second = Fx::adt(&mut fx, entry, &[cap_ty]);
        let back = fx.ty(PNode::Ptr(crate::ids::Mutbl::Not, first));
        let link = fx.strukt("Link", 0, &[("back", back)]);
        let link_ty = Fx::adt(&mut fx, link, &[]);
        let shared = fx.strukt("Shared", 0, &[("link", link_ty)]);
        let shared_ty = Fx::adt(&mut fx, shared, &[]);
        let param = fx.param(0);
        fx.set_struct_fields(entry, &[("shared", shared_ty), ("payload", param)]);
        // Both entries must be in the same field walk to share clean_mono.
        let pair = fx.tuple(&[first, second]);
        let root = fx.strukt("State", 0, &[("pair", pair)]);
        fx.set_attrs(root, TypeAttrs(TypeAttrs::SANS_IO));
        fx.finish();

        let world = PredWorld {
            inner: &fx,
            adt_preds: &[],
            watch_adt: Some(shared),
            adt_reads: core::cell::Cell::new(0),
        };
        let alloc = blaze_own::testing::heap().alloc();
        let findings = crate::guard_nested_vec(
            success(check_adt_capabilities_strict(&world, root, 0, alloc)), alloc,
        );
        // Link skipped its active Entry ancestor. Shared inherits that incomplete walk.
        assert_eq!(world.adt_reads.get(), 2);
        assert_eq!(findings.len(), 1);
        assert_eq!(findings[0].kind, CapabilityFindingKind::ConcreteCapability(cap));
        assert_eq!(findings[0].path.as_slice(), &[Name::of("pair"), Name::of("payload")]);
    }
}

#[cfg(test)]
mod closure_forwarding {
    use crate::tests::present;
    use crate::columns::{CaptureKind, Checked, UsingPassMode};
    use crate::diag::DiagCode;
    use crate::fixture::{Bb, Fx};
    use crate::ids::{ExprId, ItemKey, LangItem, Mutbl, Name, PatId};
    use crate::infer::InferPlant;
    use crate::machine::Plant;
    use crate::suite::check_body_by;
    use crate::world::UsingParam;

    struct Program {
        fx: Fx,
        with_alloc: ItemKey,
        plain: ItemKey,
        provide: ItemKey,
    }

    fn program() -> Program {
        let mut fx = Fx::new();
        let sized = fx.tr("Sized", 1, [].into(), &[]);
        let copy = fx.tr("Copy", 1, [].into(), &[]);
        fx.lang(LangItem::Sized, sized);
        fx.lang(LangItem::Copy, copy);
        let f = fx.param(0);
        let args = fx.param(1);
        let once = fx.tr("FnOnce", 2, [].into(), &["Output"]);
        let sup = fx.bound(once, &[f, args]);
        let mutable = fx.tr("FnMut", 2, [sup].into(), &[]);
        let sup = fx.bound(mutable, &[f, args]);
        let shared = fx.tr("Fn", 2, [sup].into(), &[]);
        fx.lang(LangItem::FnOnce, once);
        fx.lang(LangItem::FnMut, mutable);
        fx.lang(LangItem::Fn, shared);
        let unit = fx.unit();
        let item = fx.u32();
        fx.imp("impl Copy for u32", 0, item, Some((copy, &[])), &[], [].into());
        let inputs = fx.tuple(&[item]);
        let sig = fx.list(&[item, unit]);
        let pointer = fx.ty(crate::PNode::FnPtr(sig, crate::ids::FnPtrHeader::RUST));
        fx.func("bare", 0, &[pointer], unit, [].into());
        for (name, callable) in [("once", once), ("helper", mutable), ("shared", shared)] {
            let bound = fx.bound(callable, &[f, inputs]);
            let output = fx.proj(once, &[f, inputs], "Output", unit);
            fx.func(name, 1, &[f], unit, [bound, output].into());
        }

        let handle = fx.strukt("Alloc", 0, &[("id", item)]);
        let alloc = fx.adt(handle, &[]);
        fx.imp("impl Copy for Alloc", 0, alloc, Some((copy, &[])), &[], [].into());
        let arena = fx.strukt("Arena", 0, &[("id", item)]);
        let arena = fx.adt(arena, &[]);
        let provider = fx.tr("Provide", 2, [].into(), &[]);
        fx.lang(LangItem::Provide, provider);
        let self_ref = fx.r(Mutbl::Not, f);
        let provide = fx.trait_fn(provider, "provide", true, &[self_ref], args);
        let imp = fx.imp("impl Provide<Alloc> for Arena", 0, arena, Some((provider, &[alloc])), &[], [].into());
        let arena_ref = fx.r(Mutbl::Not, arena);
        fx.impl_fn(imp, "provide", true, &[arena_ref], alloc);
        fx.func("scratch", 0, &[], arena, [].into());

        let cap = UsingParam { name: Name::of("alloc"), param_index: 0, mutbl: Mutbl::Not };
        let buffer = fx.strukt("Buffer", 0, &[]);
        let buffer = fx.adt(buffer, &[]);
        let receiver = fx.r(Mutbl::Mut, buffer);
        let imp = fx.imp("impl Buffer", 0, buffer, None, &[], [].into());
        let method = fx.impl_fn(imp, "push_pair", true, &[receiver, item, item, alloc], unit);
        fx.set_using_params(method, &[UsingParam { param_index: 3, ..cap }]);
        fx.func("buffer", 0, &[], buffer, [].into());
        let push = fx.func("push", 0, &[item, alloc], unit, [].into());
        fx.set_using_params(push, &[UsingParam { param_index: 1, ..cap }]);
        let mutable = fx.r(Mutbl::Mut, arena);
        let with_mut = fx.func("with_mut", 0, &[mutable], unit, [].into());
        fx.set_using_params(with_mut, &[cap]);
        let update = fx.func("update", 0, &[item, mutable], unit, [].into());
        fx.set_using_params(update, &[UsingParam { param_index: 1, ..cap }]);
        let consume = fx.func("consume", 0, &[item, arena], unit, [].into());
        fx.set_using_params(consume, &[UsingParam { param_index: 1, ..cap }]);
        let with_alloc = fx.func("with_alloc", 0, &[alloc], unit, [].into());
        fx.set_using_params(with_alloc, &[cap]);
        let plain = fx.func("plain", 0, &[], unit, [].into());
        fx.finish();
        Program { fx, with_alloc, plain, provide }
    }

    fn check(p: &Program, bb: &Bb, owner: ItemKey, root: ExprId) -> Checked<'static> {
        check_body_by(&p.fx, bb, owner, root, Plant::None, InferPlant::None, false).0
    }

    fn push(bb: &mut Bb, x: PatId) -> ExprId {
        let callee = bb.path(&["push"]);
        let arg = bb.local(x);
        bb.call(callee, &[arg])
    }

    fn apply(bb: &mut Bb, name: &str, x: PatId, body: ExprId) -> (ExprId, ExprId) {
        let closure = bb.closure(&[x], body);
        let helper = bb.path(&[name]);
        (closure, bb.call(helper, &[closure]))
    }

    fn only_capture(c: &Checked<'_>, closure: ExprId, binding: PatId) -> CaptureKind {
        let mut fields = c.env_fields_by::<crate::Places>(closure);
        let field = present(fields.next());
        assert_eq!(field.base, binding);
        assert!(field.is_whole());
        assert_eq!(fields.next(), None);
        let mut whole = c.env_fields_by::<crate::WholeBindings>(closure);
        assert_eq!(whole.next().map(|f| (f.base, f.how)), Some((binding, field.how)));
        assert!(whole.next().is_none());
        field.how
    }

    #[test]
    fn using_argument_stays_out_of_all_three_callable_signatures() {
        let p = program();
        for name in ["shared", "helper", "once"] {
            let mut bb = Bb::new();
            let alloc = bb.param("alloc");
            let x = bb.bind("x");
            let call = push(&mut bb, x);
            let (closure, root) = apply(&mut bb, name, x, call);
            let c = check(&p, &bb, p.with_alloc, root);
            assert!(c.diags.is_empty(), "{name}: {:?}", c.diags);
            assert!(c.call_using_args_of(root).is_empty());
            let args = c.call_using_args_of(call);
            assert_eq!(args.len(), 1);
            assert_eq!(args[0].binding, alloc);
            assert_eq!(args[0].pass, UsingPassMode::CopyLocal);
            assert_eq!(only_capture(&c, closure, alloc), CaptureKind::ByRef);
            assert_eq!(c.closures.column::<1>(), &[crate::ClosureKind::Fn]);
        }
    }

    #[test]
    fn provider_inside_the_closure_needs_no_environment_but_an_outer_one_does() {
        let p = program();
        for inside in [false, true] {
            let mut bb = Bb::new();
            let arena = bb.bind("alloc");
            let scratch = bb.path(&["scratch"]);
            let init = bb.call(scratch, &[]);
            let stmt = bb.let_(arena, None, init);
            bb.mark_with(stmt);
            let x = bb.bind("x");
            let call = push(&mut bb, x);
            let body = if inside { bb.block(&[stmt], Some(call)) } else { call };
            let (closure, invoke) = apply(&mut bb, "bare", x, body);
            let root = if inside { invoke } else { bb.block(&[stmt], Some(invoke)) };
            let c = check(&p, &bb, p.plain, root);
            assert_eq!(c.call_using_args_of(call)[0].binding, arena);
            if inside {
                assert!(c.diags.is_empty(), "{:?}", c.diags);
                assert!(c.env_fields_by::<crate::Places>(closure).next().is_none());
            } else {
                assert_eq!(c.diags.len(), 1, "{:?}", c.diags);
                assert_eq!(c.diags[0].code, DiagCode::Mismatch);
                assert_eq!(c.diags[0].at, bb.view(p.plain, root).expr_range(closure));
                assert_eq!(only_capture(&c, closure, arena), CaptureKind::ByRef);
            }
        }
    }

    #[test]
    fn implicit_mutable_borrow_and_move_determine_callable_kind() {
        let p = program();
        for (name, helper, mode, kind) in [
            ("update", "helper", CaptureKind::ByMutRef, crate::ClosureKind::FnMut),
            ("consume", "once", CaptureKind::ByValue, crate::ClosureKind::FnOnce),
        ] {
            let mut bb = Bb::new();
            let arena = bb.bind_mut("alloc");
            let scratch = bb.path(&["scratch"]);
            let init = bb.call(scratch, &[]);
            let stmt = bb.let_(arena, None, init);
            bb.mark_with(stmt);
            let x = bb.bind("x");
            let callee = bb.path(&[name]);
            let arg = bb.local(x);
            let call = bb.call(callee, &[arg]);
            let (closure, invoke) = apply(&mut bb, helper, x, call);
            let root = bb.block(&[stmt], Some(invoke));
            let c = check(&p, &bb, p.plain, root);
            assert!(c.diags.is_empty(), "{name}: {:?}", c.diags);
            assert_eq!(c.call_using_args_of(call)[0].binding, arena);
            assert_eq!(only_capture(&c, closure, arena), mode);
            assert_eq!(c.closures.column::<1>(), &[kind]);
        }
    }

    #[test]
    fn reborrowing_a_mutable_reference_stays_fn_mut_even_when_moved() {
        let p = program();
        for moved in [false, true] {
            let mut bb = Bb::new();
            let alloc = bb.param("alloc");
            let x = bb.bind("x");
            let update = bb.path(&["update"]);
            let arg = bb.local(x);
            let call = bb.call(update, &[arg]);
            let closure = if moved { bb.move_closure(&[x], call) } else { bb.closure(&[x], call) };
            let helper = bb.path(&["helper"]);
            let root = bb.call(helper, &[closure]);
            let c = check(&p, &bb, p.fx.key_of("with_mut"), root);
            assert!(c.diags.is_empty(), "{:?}", c.diags);
            let [arg] = c.call_using_args_of(call) else { panic!("expected one reborrow") };
            assert_eq!(arg.binding, alloc);
            assert_eq!(arg.pass, UsingPassMode::Reborrow { mutbl: Mutbl::Mut });
            let mode = if moved { CaptureKind::ByValue } else { CaptureKind::ByMutRef };
            assert_eq!(only_capture(&c, closure, alloc), mode);
            assert_eq!(c.closures.column::<1>(), &[crate::ClosureKind::FnMut]);
        }
    }

    #[test]
    fn nested_method_forwards_the_receiver_and_capability_but_only_the_inner_captures_a() {
        let p = program();
        let mut bb = Bb::new();
        let alloc = bb.param("alloc");
        let out = bb.bind_mut("out");
        let buffer = bb.path(&["buffer"]);
        let init = bb.call(buffer, &[]);
        let stmt = bb.let_(out, None, init);
        let a = bb.bind("a");
        let b = bb.bind("b");
        let receiver = bb.local(out);
        let left = bb.local(a);
        let right = bb.local(b);
        let call = bb.method(receiver, "push_pair", &[left, right]);
        let (inner, invoke) = apply(&mut bb, "helper", b, call);
        let (middle, outer) = apply(&mut bb, "helper", a, invoke);
        let root = bb.block(&[stmt], Some(outer));
        let c = check(&p, &bb, p.with_alloc, root);
        assert!(c.diags.is_empty(), "{:?}", c.diags);
        let [arg] = c.call_using_args_of(call) else { panic!("expected one method capability") };
        assert_eq!((arg.binding, arg.pass), (alloc, UsingPassMode::CopyLocal));
        assert_eq!(c.closures.column::<1>(), &[crate::ClosureKind::FnMut; 2]);
        for closure in [middle, inner] {
            for fields in [c.env_fields_by::<crate::Places>(closure), c.env_fields_by::<crate::WholeBindings>(closure)] {
                assert_eq!(fields.clone().count(), if closure == inner { 3 } else { 2 });
                for (base, mode) in [(out, CaptureKind::ByMutRef), (alloc, CaptureKind::ByRef), (a, CaptureKind::ByRef)] {
                    if base != a || closure == inner {
                        assert!(fields.clone().any(|f| f.is_whole() && f.base == base && f.how == mode));
                    }
                }
            }
        }
    }

    #[test]
    fn nested_helper_forwards_the_provider_through_the_middle_environment() {
        let p = program();
        let mut bb = Bb::new();
        let arena = bb.bind("alloc");
        let scratch = bb.path(&["scratch"]);
        let init = bb.call(scratch, &[]);
        let stmt = bb.let_(arena, None, init);
        bb.mark_with(stmt);
        let a = bb.bind("a");
        let b = bb.bind("b");
        let call = push(&mut bb, b);
        let (inner, invoke) = apply(&mut bb, "helper", b, call);
        let (middle, outer) = apply(&mut bb, "helper", a, invoke);
        let root = bb.block(&[stmt], Some(outer));
        let c = check(&p, &bb, p.plain, root);
        assert!(c.diags.is_empty(), "{:?}", c.diags);
        let args = c.call_using_args_of(call);
        assert_eq!(args.len(), 1);
        assert_eq!(args[0].binding, arena);
        assert_eq!(args[0].pass, UsingPassMode::Convert { fn_key: p.provide, reborrow: false });
        for closure in [middle, inner] {
            assert_eq!(only_capture(&c, closure, arena), CaptureKind::ByRef);
        }
    }

    #[test]
    fn with_inside_closure_shadows_using_without_capturing_either_binding() {
        let p = program();
        let mut bb = Bb::new();
        bb.param("alloc");
        let x = bb.bind("x");
        let local = bb.bind("alloc");
        let scratch = bb.path(&["scratch"]);
        let init = bb.call(scratch, &[]);
        let stmt = bb.let_(local, None, init);
        bb.mark_with(stmt);
        let call = push(&mut bb, x);
        let body = bb.block(&[stmt], Some(call));
        let (closure, root) = apply(&mut bb, "helper", x, body);
        let c = check(&p, &bb, p.with_alloc, root);
        assert!(c.diags.is_empty(), "{:?}", c.diags);
        let args = c.call_using_args_of(call);
        assert_eq!(args.len(), 1);
        assert_eq!(args[0].binding, local);
        assert_eq!(args[0].pass, UsingPassMode::Convert { fn_key: p.provide, reborrow: false });
        assert_eq!(c.env_fields(closure).next(), None);
    }

    #[test]
    fn leaving_a_with_block_restores_the_outer_using_capture() {
        let p = program();
        let mut bb = Bb::new();
        let alloc = bb.param("alloc");
        let x = bb.bind("x");
        let local = bb.bind("alloc");
        let scratch = bb.path(&["scratch"]);
        let init = bb.call(scratch, &[]);
        let stmt = bb.let_(local, None, init);
        bb.mark_with(stmt);
        let inside = push(&mut bb, x);
        let block = bb.block(&[stmt], Some(inside));
        let scoped = bb.semi(block);
        let outside = push(&mut bb, x);
        let body = bb.block(&[scoped], Some(outside));
        let (closure, root) = apply(&mut bb, "shared", x, body);
        let c = check(&p, &bb, p.with_alloc, root);
        assert!(c.diags.is_empty(), "{:?}", c.diags);
        assert_eq!(c.call_using_args_of(inside)[0].binding, local);
        assert_eq!(c.call_using_args_of(outside)[0].binding, alloc);
        assert_eq!(only_capture(&c, closure, alloc), CaptureKind::ByRef);
    }

    #[test]
    fn missing_capability_points_to_the_call_inside_the_closure() {
        let p = program();
        let mut bb = Bb::new();
        let x = bb.bind("x");
        let call = push(&mut bb, x);
        let (closure, root) = apply(&mut bb, "helper", x, call);
        let c = check(&p, &bb, p.plain, root);
        assert_eq!(c.diags.len(), 1, "{:?}", c.diags);
        let diag = &c.diags[0];
        assert_eq!(diag.code, DiagCode::MissingCapability);
        assert_eq!(diag.at, bb.view(p.plain, root).expr_range(call));
        assert_eq!(diag.name, Some(Name::of("alloc")));
        let expected = present(diag.expected);
        assert!(matches!(c.types.view().node(expected), Ok(crate::PNode::Adt(key, _)) if key == p.fx.key_of("Alloc")));
        assert!(diag.found.is_none());
        assert!(c.call_using_args_of(call).is_empty());
        assert_eq!(c.env_fields(closure).next(), None);
    }

    #[test]
    fn explicit_borrow_and_implicit_use_share_one_move_capture() {
        let p = program();
        let mut bb = Bb::new();
        let alloc = bb.param("alloc");
        let x = bb.bind("x");
        let explicit = bb.local(alloc);
        let borrow = bb.borrow(Mutbl::Not, explicit);
        let stmt = bb.semi(borrow);
        let call = push(&mut bb, x);
        let body = bb.block(&[stmt], Some(call));
        let closure = bb.move_closure(&[x], body);
        let helper = bb.path(&["shared"]);
        let root = bb.call(helper, &[closure]);
        let c = check(&p, &bb, p.with_alloc, root);
        assert!(c.diags.is_empty(), "{:?}", c.diags);
        assert_eq!(c.call_using_args_of(call)[0].binding, alloc);
        assert_eq!(only_capture(&c, closure, alloc), CaptureKind::ByValue);
        assert_eq!(c.closures.column::<1>(), &[crate::ClosureKind::Fn]);
    }
}
