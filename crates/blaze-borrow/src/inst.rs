//! A callee's signature instantiated at one call (end-state.md D156; the audit's C4 and C5).
//!
//! THE RULE (rustc's MIR borrowck: every region of a call's substitution is an inference
//! variable of the caller; the Reference, "Generic parameters", "Lifetime elision"):
//! - an EARLY-BOUND lifetime parameter `Param(i)` is the origin at the call's generic argument
//!   slot that carries it ([`GenericArgs::lifetimes`]: the slots of the callee value's own
//!   regions, which the caller made for this call; a turbofish's `'static` is an origin the
//!   caller knows to be `'static`). A trait's lifetimes are a method's LEADING lifetime
//!   parameters (D148's numbering puts the container's first), so a method of
//!   `Deserializer<'de>` takes `'de` from the call too, and the clause `Self: Deserializer<'de>`
//!   ties it to the caller's bound (relate.rs `tie`);
//! - a LATE-BOUND one (`ParamsView::is_late`) is a fresh origin per call;
//! - a type parameter `Param(t)` is the caller's type at [`GenericArgs::types`]`[t]`, with its
//!   slots: the instantiated type is never interned; a walk that meets `Param(t)` on the
//!   signature's side goes on in the caller's type ([`Side`], [`Slots`]);
//! - a closure's or a fn-pointer-like value's free regions are the CALLER's own
//!   ([`crate::Reg::Owner`]), and the binder its signature is under is instantiated fresh per
//!   call; a binder deeper inside an input stays bound ([`crate::Reg::Bound`]).
//!
//! NORMALIZATION (relate.rs `normalize`): an alias whose impl the type checker selected at this
//! call ([`Selected`]) is that impl's `type Name = U;` value, U's column in the impl's numbering,
//! the impl's parameters bound by walking its header against the alias's arguments. An
//! unselected alias keeps its argument slots; it is refused only where normalization is needed
//! (the other side is not the same alias).
#![blaze::sans_io]

use core::alloc::Allocator;

use blaze_flow::{ScratchVec, flow::Origin};
use blaze_own::{FixedVec, Vec};
use blaze_query::Answer;
use blaze_typeck::region_facts::{ClauseView, ColView, Outlives, ParamsView, RegionsUnread};
use blaze_typeck::regions::Region;
use blaze_typeck::{ItemKey, Name, PTy};

use crate::relate::MOST_WALK_STEPS;
use crate::types::{RegionTypes, SlotCount, SlotRange};
use crate::{Bad, Refused, Reg};

/// A declared type and its region column (in its item's numbering).
#[derive(Clone, Copy, Debug)]
pub struct Typed<'c> {
    pub ty: PTy,
    pub col: &'c [Region],
}

/// A where-clause or bound of a callee, its regions in the callee's numbering.
#[derive(Clone, Copy, Debug)]
pub enum ClauseIn<'c> {
    /// `T: 'r` (`PClause::TypeOutlives`; the subject's column from the clause's `ClauseView`).
    TypeOutlives { subject: Typed<'c>, region: Region },
    /// `'long: 'short` beyond the lifetime parameters' own (`ParamsView::outlives` is read
    /// already; pass only what it does not hold).
    RegionOutlives { long: Region, short: Region },
    /// `Subject: Trait<..>` whose trait reference holds slots (`V: Visitor<'de>`, and a
    /// method's `Self: Trait<'a>`): `trait_ref` an `ExTrait` node and its column.
    Trait { subject: Typed<'c>, trait_ref: Typed<'c> },
    /// `T: Trait<A..>` as a head's clause column lays it (blaze-ladder heads_regions.rs): one
    /// `ExTrait(Trait, [T, A..])` node, the subject its FIRST argument, its column the trait's
    /// lifetime arguments then `T`'s slots then each `A`'s: the form of [`ImplHead::trait_ref`]
    /// too. `binders` is `ClauseView::binders` (how many `for<..>` lifetimes at `binder: 0` the
    /// clause itself quantifies). Tied as [`ClauseIn::Trait`] is, the subject read off the node
    /// (relate.rs `tie_of`).
    TraitOf { trait_ref: Typed<'c>, binders: u32 },
    /// `<T as Trait<A..>>::N == U` as a head's clause column lays it: one `ExProj { Trait, N,
    /// [T, A..], U }` node, its column EMPTY (a projection clause that writes a region is
    /// refused by the caller by name). `binders` is `ClauseView::binders`. Related by relate.rs
    /// `proj_of`: nothing where `U` names no region of the call (its parent `T: Trait<A..>`
    /// clause, laid apart, ties the rest); else refused by name ([`NotSelected::WhereProjection`]).
    ProjOf { proj: Typed<'c>, binders: u32 },
}

/// A fn item's signature as its head record lays it (D148 `SigRegions`, split by
/// [`split_fn_col`]): its lifetime parameters, inputs, output and clauses.
#[derive(Clone, Copy, Debug)]
pub struct Sig<'c> {
    pub item: ItemKey,
    pub params: ParamsView<'c>,
    pub inputs: &'c [Typed<'c>],
    pub output: Typed<'c>,
    pub clauses: &'c [ClauseIn<'c>],
}

/// What a value callee is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ValueKind {
    /// A value of a fn pointer type: its type's column.
    FnPtr,
    /// A `dyn Fn*` object: the object's `ExTrait` arguments tuple and its `Output` term.
    Dyn,
    /// A value of a type parameter `F: Fn*(..) -> ..`: the clause's column.
    Bound,
}

/// Every thing that is called through the one call rule.
#[derive(Clone, Copy, Debug)]
pub enum Callee<'c> {
    /// A fn item.
    Fn(Sig<'c>),
    /// A method of trait `trait_` (its lifetimes are the leading parameters of `sig`, its
    /// `Self` type parameter 0) or of an inherent impl (`trait_` the impl's self type's item).
    Method { trait_: ItemKey, sig: Sig<'c> },
    /// An operator: its trait's method (`a + b` is `Add::add(a, b)`).
    Operator { trait_: ItemKey, sig: Sig<'c> },
    /// A struct or variant constructor: a fn whose inputs are its fields' columns and whose
    /// output is the ADT over its own parameters, every lifetime early-bound.
    Ctor { adt: ItemKey, variant: u32, lifetimes: u32, fields: &'c [Typed<'c>], output: Typed<'c> },
    /// A closure of `owner`: its signature's column (`SigFrom::Clause`), whose `Param` slots
    /// are the owner's and whose `Late { binder, .. }` slots are its own binder's.
    Closure { owner: ItemKey, ordinal: u32, binder: u32, inputs: &'c [Typed<'c>], output: Typed<'c> },
    /// A fn pointer, `dyn Fn*` or `F: Fn*` value of `owner`'s body: from the type's or the
    /// clause's column, in the owner's numbering, `binder` the one its signature is under.
    Value { kind: ValueKind, owner: ItemKey, binder: u32, inputs: &'c [Typed<'c>], output: Typed<'c> },
}

impl Callee<'_> {
    /// The item a refusal names: the callee, or the owner of a closure or a value.
    pub fn item(&self) -> ItemKey {
        match self {
            Callee::Fn(sig) | Callee::Method { sig, .. } | Callee::Operator { sig, .. } => sig.item,
            Callee::Ctor { adt, .. } => *adt,
            Callee::Closure { owner, .. } | Callee::Value { owner, .. } => *owner,
        }
    }
}

/// A caller's value: its type (in the caller's table) and its slots in the caller's origin
/// column.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Arg {
    pub ty: PTy,
    pub at: SlotRange,
}

/// The callee's generic arguments at this call.
#[derive(Clone, Copy, Debug)]
pub struct GenericArgs<'g> {
    /// One slot per EARLY-BOUND lifetime parameter, in `Param` order (late-bound ones skipped):
    /// origins the caller made for this call (rustc renumbers a call's substitution fresh).
    pub lifetimes: SlotRange,
    /// One per type parameter, by its `PNode::Param` index (parents first, `Self` 0; lifetimes
    /// are not counted there): the caller's type and the slots the caller made for it.
    pub types: &'g [Arg],
}

/// What a fresh origin is made for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Late {
    /// The callee's late-bound lifetime parameter.
    Param(u32),
    /// A variable of the binder this call instantiates.
    Bound { binder: u32, var: u32 },
}

/// An environment of an instantiation, by index.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EnvId(u32);

impl EnvId {
    pub(crate) fn index(self) -> usize {
        usize::try_from(self.0).unwrap_or(usize::MAX)
    }
}

/// Where a side's region slots are.
#[derive(Clone, Copy, Debug)]
pub enum Slots<'c> {
    /// The caller's slots.
    Caller(SlotRange),
    /// A declared column (in `sig_types`), its regions read through environment `env`.
    Sig { col: &'c [Region], env: EnvId },
    /// A caller-table type (in `types`, e.g. a closure's `FnPtr` signature), its regions read
    /// through environment `env`.
    CallerEnv { col: &'c [Region], env: EnvId },
    /// A caller-table type (in `types`, e.g. an anonymous `async { .. }` block's `Future::Output`)
    /// whose `len` slots are fresh existential origins bound at `Param(start..start + len)` in `env`.
    CallerFresh { env: EnvId, start: u32, len: SlotCount },
}

impl<'c> Slots<'c> {
    /// How many slots.
    pub fn len(self) -> Option<SlotCount> {
        match self {
            Slots::Caller(r) => Some(r.count()),
            Slots::Sig { col, .. } | Slots::CallerEnv { col, .. } => SlotCount::of_len(col.len()),
            Slots::CallerFresh { len, .. } => Some(len),
        }
    }

    /// The first `n` and the rest.
    pub fn split(self, n: SlotCount) -> Option<(Slots<'c>, Slots<'c>)> {
        match self {
            Slots::Caller(r) => r.split(n).map(|(a, b)| (Slots::Caller(a), Slots::Caller(b))),
            Slots::Sig { col, env } => {
                let (a, b) = (col.get(..n.len())?, col.get(n.len()..)?);
                Some((Slots::Sig { col: a, env }, Slots::Sig { col: b, env }))
            }
            Slots::CallerEnv { col, env } => {
                let (a, b) = (col.get(..n.len())?, col.get(n.len()..)?);
                Some((Slots::CallerEnv { col: a, env }, Slots::CallerEnv { col: b, env }))
            }
            Slots::CallerFresh { env, start, len } => {
                start.checked_add(len.get())?;
                let mid = start.checked_add(n.get())?;
                let rem = len.checked_sub(n)?;
                Some((Slots::CallerFresh { env, start, len: n }, Slots::CallerFresh { env, start: mid, len: rem }))
            }
        }
    }
}

/// One side of a relation: a type and where its slots are.
#[derive(Clone, Copy, Debug)]
pub struct Side<'c> {
    pub ty: PTy,
    pub slots: Slots<'c>,
}

impl Side<'_> {
    /// A caller's value.
    pub fn caller(a: Arg) -> Side<'static> {
        Side { ty: a.ty, slots: Slots::Caller(a.at) }
    }
}

/// An instantiated clause.
#[derive(Clone, Copy, Debug)]
pub enum Clause<'c> {
    /// `long: short`; `at` the node a refusal names.
    Outlives { long: Reg, short: Reg, at: PTy },
    /// Every slot of `subject` outlives `region` (its outlives components).
    TypeOutlives { subject: Side<'c>, region: Reg },
    /// `subject: trait_ref`, whose regions are tied to the impl or the caller's bound that
    /// proves it.
    Trait { subject: Side<'c>, trait_ref: Side<'c> },
    /// [`ClauseIn::TraitOf`]: the subject is `trait_ref`'s first argument.
    TraitOf { trait_ref: Side<'c>, binders: u32 },
    /// [`ClauseIn::ProjOf`].
    ProjOf { proj: Side<'c>, binders: u32 },
}

#[derive(Clone, Copy, Debug)]
enum Mode {
    /// A callee's or an impl's own numbering: `Param(i)` is `regs[i]`; `bindable` for an
    /// impl's, whose parameters a header walk binds; `gat_base` is where a GAT's own
    /// lifetimes (`Region::Late { binder: u32::MAX, var }`) start inside `regs`.
    Item { bindable: bool, gat_base: u32 },
    /// The caller's numbering: `Param(i)` is the caller's own; `binder`'s variables are
    /// instantiated (`late`).
    Owner { binder: Option<u32> },
}

#[derive(Clone, Copy)]
enum Binding<'c> {
    Region(u32, Reg),
    Type(u32, Side<'c>),
}

impl Binding<'_> {
    fn key(self) -> u64 {
        match self {
            Self::Region(i, _) => u64::from(i) << 1,
            Self::Type(i, _) => (u64::from(i) << 1) | 1,
        }
    }
}

// One node per newly bound slot. Search by successive low bits of the
// 33-bit (parameter, kind) key, so even adversarial insertion orders take
// at most 33 branches. The separate list visits only this frame's writes.
const END_CHANGE: usize = usize::MAX;

#[derive(Clone, Copy)]
struct Change<'c> {
    binding: Binding<'c>,
    epoch: u64,
    child: [usize; 2],
    previous: usize,
}

#[derive(Clone, Copy)]
struct Delta {
    root: usize,
    last: usize,
    // A fork sees only parent writes strictly before its creation epoch.
    parent: Option<(EnvId, u64)>,
}

impl Delta {
    const EMPTY: Self = Self { root: END_CHANGE, last: END_CHANGE, parent: None };
}

#[derive(Clone, Copy)]
struct EnvMeta {
    mode: Mode,
    // A dense root starts recording writes only once a clause shares it.
    delta: Option<Delta>,
    // A clause can share an older substitution. Rewind to its own pool marks,
    // never to the borrowed ranges.
    regs_mark: u32,
    types_mark: u32,
    // Slots change only from None to Some. Zero proves a range immutable.
    open_regs: u32,
    open_types: u32,
    regs_start: u32,
    regs_len: u32,
    late_start: u32,
    late_len: u32,
    inherited_late: Option<EnvId>,
    types_start: u32,
    types_len: u32,
}

/// A region slot read through its environment.
#[derive(Clone, Copy, Debug)]
pub(crate) enum RegAt {
    Known(Reg),
    /// An impl's lifetime parameter its header walk has not bound yet.
    Unbound { env: EnvId, param: u32 },
}

/// A type parameter read through its environment.
#[derive(Clone, Copy, Debug)]
pub(crate) enum TypeAt<'c> {
    Bound(Side<'c>),
    /// The caller's own type parameter, or a closure owner's: a leaf.
    Rigid,
    /// An impl's type parameter its header walk has not bound yet.
    Unbound { env: EnvId, param: u32 },
}

/// Contiguous inline-first buffer: zero heap allocation up to `N` items, spilling to a single
/// `ScratchVec<T, A>` only past `N`. Always exposes a contiguous slice for `env_types`, inputs, clauses.
pub(crate) enum SmallBuf<T, const N: usize, A: Allocator> {
    Inline { buf: FixedVec<T, N>, alloc: A },
    Heap(ScratchVec<T, A>),
}

impl<T, const N: usize, A: Allocator + Copy> SmallBuf<T, N, A> {
    #[inline]
    pub(crate) fn new_in(alloc: A) -> Self {
        Self::Inline { buf: FixedVec::new(), alloc }
    }

    #[inline]
    pub(crate) fn len(&self) -> usize {
        match self {
            Self::Inline { buf, .. } => buf.len(),
            Self::Heap(v) => v.len(),
        }
    }

    #[inline]
    pub(crate) fn as_slice(&self) -> &[T] {
        match self {
            Self::Inline { buf, .. } => buf.as_slice(),
            Self::Heap(v) => v.as_slice(),
        }
    }

    #[inline]
    pub(crate) fn as_mut_slice(&mut self) -> &mut [T] {
        match self {
            Self::Inline { buf, .. } => buf.as_mut_slice(),
            Self::Heap(v) => v.as_mut_slice(),
        }
    }

    #[inline]
    pub(crate) fn clear(&mut self) {
        match self {
            Self::Inline { buf, .. } => buf.clear(),
            Self::Heap(v) => v.clear(),
        }
    }

    #[inline]
    pub(crate) fn truncate(&mut self, len: usize) {
        match self {
            Self::Inline { buf, .. } => {
                while buf.len() > len {
                    let _ = buf.pop();
                }
            }
            Self::Heap(v) => v.truncate(len),
        }
    }

    #[cold]
    fn spill(&mut self, extra: usize) {
        let Self::Inline { buf, alloc } = self else { return };
        let alloc = *alloc;
        let cap = N.saturating_mul(2).max(buf.len().saturating_add(extra));
        let mut v = ScratchVec::with_capacity_in(cap, alloc);
        while !buf.is_empty() {
            v.push(buf.remove_shift(0));
        }
        *self = Self::Heap(v);
    }

    #[inline]
    pub(crate) fn reserve(&mut self, additional: usize) {
        match self {
            Self::Inline { buf, .. } => {
                if buf.len().saturating_add(additional) > N {
                    self.spill(additional);
                }
            }
            Self::Heap(v) => v.reserve(additional),
        }
    }

    #[inline]
    pub(crate) fn push(&mut self, value: T) {
        match self {
            Self::Inline { buf, .. } => {
                if let Err(full) = buf.push(value) {
                    self.spill(1);
                    if let Self::Heap(v) = self {
                        v.push(full.value);
                    }
                }
            }
            Self::Heap(v) => v.push(value),
        }
    }

    #[inline]
    pub(crate) fn get<I: core::slice::SliceIndex<[T]>>(&self, index: I) -> Option<&I::Output> {
        self.as_slice().get(index)
    }
}

impl<T: Copy, const N: usize, A: Allocator + Copy> SmallBuf<T, N, A> {
    #[inline]
    pub(crate) fn resize(&mut self, new_len: usize, value: T) {
        let cur = self.len();
        if new_len <= cur {
            self.truncate(new_len);
            return;
        }
        let add = new_len - cur;
        self.reserve(add);
        match self {
            Self::Inline { buf, .. } => {
                for _ in 0..add {
                    let _ = buf.push(value);
                }
            }
            Self::Heap(v) => v.resize(new_len, value),
        }
    }
}

/// The environments of one call: the callee's, and one per impl a normalization or a bound
/// read (most a handful).
///
/// Four LIFO pools (`envs`, `regs`, `late`, `types`) and a shared change pool let
/// `truncate` and `clear` reclaim space without per-environment allocation.
/// `types` stays inline up to 16 entries so typical calls never allocate on the heap for it.
pub struct Envs<'c, A: Allocator> {
    envs: ScratchVec<EnvMeta, A>,
    regs: ScratchVec<Option<Reg>, A>,
    late: ScratchVec<(u32, u32, Origin), A>,
    types: SmallBuf<Option<Side<'c>>, 16, A>,
    changes: SmallBuf<Change<'c>, 4, A>,
    free_change: usize,
    epoch: u64,
    owner: Option<EnvId>,
    alloc: A,
}

/// Lifetime-free storage pools of [`Envs`], moved in and out of [`crate::CallScratch`].
pub(crate) struct EnvPools<A: Allocator> {
    envs: ScratchVec<EnvMeta, A>,
    regs: ScratchVec<Option<Reg>, A>,
    late: ScratchVec<(u32, u32, Origin), A>,
}

impl<A: Allocator + Copy> EnvPools<A> {
    pub(crate) fn new_in(alloc: A) -> Self {
        Self { envs: ScratchVec::new_in(alloc), regs: ScratchVec::new_in(alloc), late: ScratchVec::new_in(alloc) }
    }

    pub(crate) fn clear(&mut self) {
        self.envs.clear();
        self.regs.clear();
        self.late.clear();
    }
}

/// The most environments one call makes (rule 18; deeply chained iterator adaptors and
/// Reth node-builder trait stacks open many nested impl/supertrait environments).
pub const MOST_ENVS: usize = 65536;

#[inline]
fn range_of(start: u32, len: u32) -> Option<core::ops::Range<usize>> {
    Some(usize::try_from(start).ok()?..usize::try_from(start.checked_add(len)?).ok()?)
}

// A single scalar in malformed IR must not allocate billions of slots before
// the relation walk gets to charge any steps. Bound each live pool by its fuel.
fn pool_end(start: u32, len: u32) -> Option<usize> {
    let end = start.checked_add(len)?;
    if end > MOST_WALK_STEPS {
        return None;
    }
    usize::try_from(end).ok()
}

/// Each environment's slice is sorted by (binder, variable). Dense binders also
/// store variable i at i, so the common case needs just one probe.
fn late_origin(late: &[(u32, u32, Origin)], binder: u32, var: u32) -> Option<Origin> {
    if let Some(&(b, v, o)) = late.get(usize::try_from(var).ok()?) {
        if (b, v) == (binder, var) {
            return Some(o);
        }
    }
    match late.binary_search_by_key(&(binder, var), |&(b, v, _)| (b, v)) {
        Ok(i) => late.get(i).map(|entry| entry.2),
        Err(_) => None,
    }
}

impl<'c, A: Allocator + Copy> Envs<'c, A> {
    pub fn new_in(alloc: A) -> Envs<'c, A> {
        Envs {
            envs: ScratchVec::new_in(alloc),
            regs: ScratchVec::new_in(alloc),
            late: ScratchVec::new_in(alloc),
            types: SmallBuf::new_in(alloc),
            changes: SmallBuf::new_in(alloc),
            free_change: END_CHANGE,
            epoch: 0,
            owner: None,
            alloc,
        }
    }

    pub(crate) fn from_pools(mut pools: EnvPools<A>, alloc: A) -> Envs<'c, A> {
        pools.clear();
        Envs {
            envs: pools.envs,
            regs: pools.regs,
            late: pools.late,
            types: SmallBuf::new_in(alloc),
            changes: SmallBuf::new_in(alloc),
            free_change: END_CHANGE,
            epoch: 0,
            owner: None,
            alloc,
        }
    }

    pub(crate) fn into_pools(self) -> EnvPools<A> {
        EnvPools { envs: self.envs, regs: self.regs, late: self.late }
    }

    /// Clears every environment while retaining all pool capacities for reuse across calls.
    pub fn clear(&mut self) {
        self.envs.clear();
        self.regs.clear();
        self.late.clear();
        self.types.clear();
        self.changes.clear();
        self.free_change = END_CHANGE;
        self.epoch = 0;
        self.owner = None;
    }

    pub(crate) fn alloc(&self) -> A {
        self.alloc
    }

    pub(crate) fn len(&self) -> usize {
        self.envs.len()
    }

    pub(crate) fn env_regs(&self, env: EnvId) -> Option<&[Option<Reg>]> {
        let meta = self.envs.get(env.index())?;
        // Only impl roots have contiguous cache keys. Never compare forks
        // using their underlying root's (possibly newer) substitution.
        if meta.delta.map_or(false, |d| d.parent.is_some()) {
            return None;
        }
        self.regs.get(range_of(meta.regs_start, meta.regs_len)?)
    }

    pub(crate) fn env_types(&self, env: EnvId) -> Option<&[Option<Side<'c>>]> {
        let meta = self.envs.get(env.index())?;
        if meta.delta.map_or(false, |d| d.parent.is_some()) {
            return None;
        }
        self.types.get(range_of(meta.types_start, meta.types_len)?)
    }

    pub(crate) fn all_types_bound(&self, env: EnvId) -> bool {
        self.envs.get(env.index()).map_or(false, |meta| meta.open_types == 0)
    }

    pub(crate) fn all_impl_bound(&self, env: EnvId, lifetimes: u32) -> bool {
        let Some(meta) = self.envs.get(env.index()) else { return false };
        if meta.open_types != 0 || lifetimes > meta.regs_len {
            return false;
        }
        if meta.open_regs == 0 {
            return true;
        }
        // GAT lifetimes may still be unbound beyond the requested impl prefix.
        lifetimes < meta.regs_len && (0..lifetimes).all(|i| matches!(self.region_binding(meta, i), Ok(Some(_))))
    }

    pub(crate) fn truncate(&mut self, len: usize) {
        if let Some(first_dropped) = self.envs.get(len) {
            self.regs.truncate(crate::index32(first_dropped.regs_mark));
            self.late.truncate(crate::index32(first_dropped.late_start));
            self.types.truncate(crate::index32(first_dropped.types_mark));
            // A committed parent write may follow a discarded child write
            // in the pool. Reclaim by ownership, never by allocation time.
            for env in self.envs.iter().skip(len) {
                if let Some(delta) = env.delta {
                    let mut at = delta.last;
                    while at != END_CHANGE {
                        let change = &mut self.changes.as_mut_slice()[at];
                        let previous = change.previous;
                        change.previous = self.free_change;
                        self.free_change = at;
                        at = previous;
                    }
                }
            }
        }
        if self.owner.map_or(false, |id| id.index() >= len) {
            self.owner = None;
        }
        self.envs.truncate(len);
    }

    /// A fresh environment for an impl of `lifetimes` lifetime and `types` type parameters,
    /// every one unbound.
    pub(crate) fn impl_env(&mut self, lifetimes: u32, types: u32) -> Option<EnvId> {
        self.impl_env_gat(lifetimes, 0, types)
    }

    /// A fresh environment for an impl of `impl_lifetimes` + `gat_lifetimes` lifetime parameters
    /// and `types` type parameters: `Region::Late { binder: u32::MAX, var }` reads `regs[impl_lifetimes + var]`.
    pub(crate) fn impl_env_gat(&mut self, impl_lifetimes: u32, gat_lifetimes: u32, types: u32) -> Option<EnvId> {
        if self.envs.len() >= MOST_ENVS {
            return None;
        }
        let total = impl_lifetimes.checked_add(gat_lifetimes)?;
        let id = EnvId(u32::try_from(self.envs.len()).ok()?);
        let regs_start = u32::try_from(self.regs.len()).ok()?;
        let late_start = u32::try_from(self.late.len()).ok()?;
        let types_start = u32::try_from(self.types.len()).ok()?;
        let regs_end = pool_end(regs_start, total)?;
        let types_end = pool_end(types_start, types)?;
        self.regs.resize(regs_end, None);
        self.types.resize(types_end, None);
        self.envs.push(EnvMeta {
            mode: Mode::Item { bindable: true, gat_base: impl_lifetimes },
            delta: None,
            inherited_late: None,
            open_regs: total,
            open_types: types,
            regs_mark: regs_start,
            types_mark: types_start,
            regs_start,
            regs_len: total,
            late_start,
            late_len: 0,
            types_start,
            types_len: types,
        });
        Some(id)
    }

    /// An environment in the caller's numbering (a bound of the caller's read for a tie).
    /// Cached per call since `Mode::Owner { binder: None }` is immutable and empty.
    pub(crate) fn owner_env(&mut self) -> Option<EnvId> {
        if let Some(id) = self.owner {
            return Some(id);
        }
        if self.envs.len() >= MOST_ENVS {
            return None;
        }
        let id = EnvId(u32::try_from(self.envs.len()).ok()?);
        let regs_start = u32::try_from(self.regs.len()).ok()?;
        let late_start = u32::try_from(self.late.len()).ok()?;
        let types_start = u32::try_from(self.types.len()).ok()?;
        self.envs.push(EnvMeta {
            mode: Mode::Owner { binder: None },
            delta: None,
            inherited_late: None,
            open_regs: 0,
            open_types: 0,
            regs_mark: regs_start,
            types_mark: types_start,
            regs_start,
            regs_len: 0,
            late_start,
            late_len: 0,
            types_start,
            types_len: 0,
        });
        self.owner = Some(id);
        Some(id)
    }

    /// Forks a snapshot of `base` and instantiates the clause's `for<..>` binder
    /// (`binder: 0`, variables `0..binders`) with fresh origins produced by `make`.
    /// Higher binders retain the original environment's interpretation.
    pub(crate) fn skolemize_clause(&mut self, base: EnvId, binders: u32, mut make: impl FnMut() -> Origin) -> Option<EnvId> {
        if binders == 0 {
            return Some(base);
        }
        if self.envs.len() >= MOST_ENVS {
            return None;
        }
        let src = *self.envs.get(usize::try_from(base.0).ok()?)?;
        let mode = match src.mode {
            Mode::Item { bindable, gat_base } => Mode::Item { bindable, gat_base },
            Mode::Owner { binder } => Mode::Owner { binder: binder.or(Some(0)) },
        };
        let id = EnvId(u32::try_from(self.envs.len()).ok()?);
        let regs_mark = u32::try_from(self.regs.len()).ok()?;
        let late_start = u32::try_from(self.late.len()).ok()?;
        let types_mark = u32::try_from(self.types.len()).ok()?;
        let additional = pool_end(late_start, binders)?.checked_sub(self.late.len())?;
        let delta = if src.open_regs != 0 || src.open_types != 0 || src.delta.is_some() {
            self.epoch = self.epoch.checked_add(1)?;
            self.envs.get_mut(base.index())?.delta.get_or_insert(Delta::EMPTY);
            Some(Delta { parent: Some((base, self.epoch)), ..Delta::EMPTY })
        } else {
            None
        };
        // Binder zero is local. Any other binder is read directly from the
        // original environment, even when this is a fork of another fork.
        self.late.reserve(additional);
        for var in 0..binders {
            self.late.push((0, var, make()));
        }
        self.envs.push(EnvMeta {
            mode,
            delta,
            regs_mark,
            types_mark,
            late_start,
            late_len: binders,
            inherited_late: Some(src.inherited_late.unwrap_or(base)),
            ..src
        });
        Some(id)
    }

    /// Commit a successful clause's writes into still-empty slots in its parent.
    /// This keeps impl parameters constrained by a higher-ranked projection
    /// bound for the remaining clauses and associated-type values.
    pub(crate) fn propagate_bindings(&mut self, from: EnvId, to: EnvId) {
        let Some(delta) = self.envs.get(from.index()).and_then(|src| src.delta) else { return };
        let Some((parent, _)) = delta.parent else { return };
        if parent != to {
            return;
        }
        let mut at = delta.last;
        while at != END_CHANGE {
            let change = self.changes.as_slice()[at];
            // This slot was empty in the parent at fork time. Only a new
            // local write to the parent can have filled it since then.
            if self.local_change(&self.envs[to.index()], change.binding.key()).is_none() {
                self.record(to, change.binding);
            }
            at = change.previous;
        }
    }

    fn local_change(&self, env: &EnvMeta, key: u64) -> Option<Change<'c>> {
        let mut at = env.delta?.root;
        let mut bits = key;
        while at != END_CHANGE {
            let change = &self.changes.as_slice()[at];
            if change.binding.key() == key {
                return Some(*change);
            }
            at = change.child[usize::from(bits & 1 != 0)];
            bits >>= 1;
        }
        None
    }

    // Every slot is written at most once per environment. A write newer
    // than the snapshot therefore proves the slot was empty at fork time,
    // even when the dense root now holds a value.
    fn lookup(&self, env: &EnvMeta, key: u64, dense: Option<Binding<'c>>) -> Option<Binding<'c>> {
        let Some((mut parent, mut cutoff)) = env.delta.and_then(|d| d.parent) else { return dense };
        if let Some(change) = self.local_change(env, key) {
            return Some(change.binding);
        }
        loop {
            let ancestor = &self.envs[parent.index()];
            if let Some(change) = self.local_change(ancestor, key) {
                return (change.epoch < cutoff).then_some(change.binding);
            }
            let Some(snapshot) = ancestor.delta.and_then(|d| d.parent) else { return dense };
            (parent, cutoff) = snapshot;
        }
    }

    fn region_binding(&self, env: &EnvMeta, i: u32) -> Result<Option<Reg>, Bad> {
        let slot = pool_end(env.regs_start, i).ok_or(Bad::StepBound)?;
        let dense = self.regs.get(slot).copied().ok_or(Bad::LifetimePast { index: i })?.map(|r| Binding::Region(i, r));
        match self.lookup(env, u64::from(i) << 1, dense) {
            Some(Binding::Region(_, r)) => Ok(Some(r)),
            Some(Binding::Type(..)) => Err(Bad::NotOfKind),
            None => Ok(None),
        }
    }

    fn type_binding(&self, env: &EnvMeta, i: u32) -> Result<Option<Side<'c>>, Bad> {
        let slot = pool_end(env.types_start, i).ok_or(Bad::StepBound)?;
        let dense = self.types.get(slot).copied().ok_or(Bad::TypeArg { index: i })?.map(|t| Binding::Type(i, t));
        match self.lookup(env, (u64::from(i) << 1) | 1, dense) {
            Some(Binding::Type(_, t)) => Ok(Some(t)),
            Some(Binding::Region(..)) => Err(Bad::NotOfKind),
            None => Ok(None),
        }
    }

    /// Record a proved-empty slot. Root writes also update the contiguous
    /// impl cache key. Child writes stay private until propagation.
    fn record(&mut self, e: EnvId, binding: Binding<'c>) {
        let env = &mut self.envs[e.index()];
        let dense = env.delta.and_then(|d| d.parent).is_none();
        match binding {
            Binding::Region(i, r) => {
                env.open_regs -= 1;
                if dense {
                    self.regs[crate::index32(env.regs_start) + crate::index32(i)] = Some(r);
                }
            }
            Binding::Type(i, t) => {
                env.open_types -= 1;
                if dense {
                    self.types.as_mut_slice()[crate::index32(env.types_start) + crate::index32(i)] = Some(t);
                }
            }
        }
        let Some(delta) = &mut env.delta else { return };
        let change = Change { binding, epoch: self.epoch, child: [END_CHANGE; 2], previous: delta.last };
        let index = self.free_change;
        if index == END_CHANGE {
            delta.last = self.changes.len();
            self.changes.push(change);
        } else {
            delta.last = index;
            let slot = &mut self.changes.as_mut_slice()[index];
            self.free_change = slot.previous;
            *slot = change;
        }
        let mut at = delta.root;
        if at == END_CHANGE {
            delta.root = delta.last;
            return;
        }
        let mut bits = binding.key();
        let changes = self.changes.as_mut_slice();
        loop {
            let branch = usize::from(bits & 1 != 0);
            let next = changes[at].child[branch];
            if next == END_CHANGE {
                changes[at].child[branch] = delta.last;
                return;
            }
            at = next;
            bits >>= 1;
        }
    }

    fn meta(&self, e: EnvId) -> Result<EnvMeta, Bad> {
        self.envs.get(e.index()).copied().ok_or(Bad::StepBound)
    }

    /// Region `r` of a column read in `env`.
    pub(crate) fn reg(&self, e: EnvId, r: Region) -> Result<RegAt, Bad> {
        let env = self.meta(e)?;
        let read = |i: u32| {
            if i >= env.regs_len {
                return Err(Bad::LifetimePast { index: i });
            }
            Ok(match self.region_binding(&env, i)? {
                Some(reg) => RegAt::Known(reg),
                None => RegAt::Unbound { env: e, param: i },
            })
        };
        Ok(match (env.mode, r) {
            (Mode::Item { .. } | Mode::Owner { .. }, Region::Static) => RegAt::Known(Reg::Static),
            (Mode::Item { .. }, Region::Param(i)) => read(i)?,
            (Mode::Item { gat_base, .. }, Region::Late { binder: u32::MAX, var }) => {
                read(gat_base.checked_add(var).ok_or(Bad::LifetimePast { index: u32::MAX })?)?
            }
            (Mode::Owner { .. }, Region::Param(i)) => RegAt::Known(Reg::Owner(Region::Param(i))),
            (Mode::Item { .. } | Mode::Owner { .. }, Region::Late { binder, var }) => {
                let source = match env.inherited_late {
                    Some(parent) if binder != 0 => self.meta(parent)?,
                    Some(_) | None => env,
                };
                let range = range_of(source.late_start, source.late_len).ok_or(Bad::StepBound)?;
                let late = self.late.get(range).ok_or(Bad::StepBound)?;
                match late_origin(late, binder, var) {
                    Some(o) => RegAt::Known(Reg::Origin(o)),
                    None if matches!(env.mode, Mode::Owner { binder: Some(b) } if b == binder)
                        || (binder == 0 && matches!(late.first(), Some((0, _, _)))) =>
                    {
                        return Err(Bad::LateUnmade { binder, var });
                    }
                    None => RegAt::Known(Reg::Bound { binder, var }),
                }
            }
        })
    }

    /// Type parameter `t` read in `env`.
    pub(crate) fn type_of(&self, e: EnvId, t: u32) -> Result<TypeAt<'c>, Bad> {
        let env = self.meta(e)?;
        if env.types_len == 0 && matches!(env.mode, Mode::Owner { .. }) {
            return Ok(TypeAt::Rigid);
        }
        if t >= env.types_len {
            return Err(Bad::TypeArg { index: t });
        }
        match self.type_binding(&env, t)? {
            Some(side) => Ok(TypeAt::Bound(side)),
            None if matches!(env.mode, Mode::Item { bindable: true, .. }) => Ok(TypeAt::Unbound { env: e, param: t }),
            None => Err(Bad::TypeArg { index: t }),
        }
    }

    pub(crate) fn bind_reg(&mut self, e: EnvId, param: u32, to: Reg) -> Result<(), Bad> {
        let env = self.envs.get(e.index()).ok_or(Bad::StepBound)?;
        if param >= env.regs_len {
            return Err(Bad::LifetimePast { index: param });
        }
        if self.region_binding(env, param)?.is_some() {
            return Err(Bad::Unconstrained { index: param });
        }
        self.record(e, Binding::Region(param, to));
        Ok(())
    }

    pub(crate) fn bind_type(&mut self, e: EnvId, param: u32, to: Side<'c>) -> Result<(), Bad> {
        let env = self.envs.get(e.index()).ok_or(Bad::StepBound)?;
        if param >= env.types_len || self.type_binding(env, param)?.is_some() {
            return Err(Bad::TypeArg { index: param });
        }
        self.record(e, Binding::Type(param, to));
        Ok(())
    }
}

/// A callee's signature at one call: its inputs, output and clauses as sides and instantiated
/// clauses, over its environments.
pub struct Inst<'c, A: Allocator> {
    pub item: ItemKey,
    pub inputs: Vec<Side<'c>, A>,
    pub output: Side<'c>,
    pub clauses: Vec<Clause<'c>, A>,
    pub envs: Envs<'c, A>,
}

/// The lifetime parameters a callee is instantiated over.
#[derive(Clone, Copy)]
enum Lifetimes<'c> {
    /// A fn's or a method's: early from the call's slots, late fresh.
    Params(ParamsView<'c>),
    /// A constructor's: `n`, every one early.
    Early(u32),
}

/// Shared sink for public output vectors, lowering scratch and inline call buffers.
pub(crate) trait PushBuf<T> {
    fn clear_buf(&mut self);
    fn reserve_buf(&mut self, additional: usize);
    fn push_buf(&mut self, value: T);
}

impl<T, A: Allocator> PushBuf<T> for Vec<T, A> {
    #[inline]
    fn clear_buf(&mut self) {
        self.clear();
    }
    #[inline]
    fn reserve_buf(&mut self, additional: usize) {
        self.reserve(additional);
    }
    #[inline]
    fn push_buf(&mut self, value: T) {
        self.push(value);
    }
}

impl<T, A: Allocator> PushBuf<T> for ScratchVec<T, A> {
    #[inline]
    fn clear_buf(&mut self) {
        self.clear();
    }
    #[inline]
    fn reserve_buf(&mut self, additional: usize) {
        self.reserve(additional);
    }
    #[inline]
    fn push_buf(&mut self, value: T) {
        self.push(value);
    }
}

impl<T, const N: usize, A: Allocator + Copy> PushBuf<T> for SmallBuf<T, N, A> {
    #[inline]
    fn clear_buf(&mut self) {
        self.clear();
    }
    #[inline]
    fn reserve_buf(&mut self, additional: usize) {
        self.reserve(additional);
    }
    #[inline]
    fn push_buf(&mut self, value: T) {
        self.push(value);
    }
}

/// Instantiates `callee` into reusable `envs`, `inputs_out`, and `clauses_out` buffers (clearing
/// them first so their capacities are reused across calls), returning the instantiated output.
pub fn instantiate_into<'c, A: Allocator + Copy>(
    callee: Callee<'c>,
    generics: GenericArgs<'_>,
    fresh: &mut impl FnMut(Late) -> Origin,
    envs: &mut Envs<'c, A>,
    inputs_out: &mut Vec<Side<'c>, A>,
    clauses_out: &mut Vec<Clause<'c>, A>,
) -> Result<Side<'c>, Refused> {
    instantiate_into_buf(callee, generics, fresh, envs, inputs_out, clauses_out)
}

pub(crate) fn instantiate_into_buf<'c, A: Allocator + Copy>(
    callee: Callee<'c>,
    generics: GenericArgs<'_>,
    fresh: &mut impl FnMut(Late) -> Origin,
    envs: &mut Envs<'c, A>,
    inputs_out: &mut impl PushBuf<Side<'c>>,
    clauses_out: &mut impl PushBuf<Clause<'c>>,
) -> Result<Side<'c>, Refused> {
    let item = callee.item();
    envs.clear();
    inputs_out.clear_buf();
    clauses_out.clear_buf();
    let (inputs, output, clauses_in, lifetimes): (&'c [Typed<'c>], Typed<'c>, &'c [ClauseIn<'c>], Option<Lifetimes<'c>>) = match callee {
        Callee::Fn(sig) | Callee::Method { sig, .. } | Callee::Operator { sig, .. } => {
            (sig.inputs, sig.output, sig.clauses, Some(Lifetimes::Params(sig.params)))
        }
        Callee::Ctor { lifetimes, fields, output, .. } => (fields, output, &[], Some(Lifetimes::Early(lifetimes))),
        Callee::Closure { inputs, output, .. } | Callee::Value { inputs, output, .. } => (inputs, output, &[], None),
    };
    let malformed = |node: PTy, what: Bad| Refused::Malformed { item, node, what };
    let step_bound = || malformed(output.ty, Bad::StepBound);
    let types_len = u32::try_from(generics.types.len()).map_err(|_| step_bound())?;
    pool_end(0, types_len).ok_or_else(step_bound)?;
    // This is the first environment after clear. No pool has a prefix.
    let (regs_start, late_start, types_start) = (0, 0, 0);
    let e0 = match lifetimes {
        Some(l) => {
            let count = match l {
                Lifetimes::Params(p) => p.count(),
                Lifetimes::Early(n) => {
                    let got = generics.lifetimes.count().get();
                    if n != got {
                        return Err(malformed(output.ty, Bad::LifetimeArgs { want: n, got }));
                    }
                    n
                }
            };
            envs.regs.reserve(pool_end(0, count).ok_or_else(step_bound)?);
            let mut early = 0u32;
            for i in 0..count {
                let late = match l {
                    Lifetimes::Params(p) => p.is_late(i).map_err(|_| malformed(output.ty, Bad::LifetimePast { index: i }))?,
                    Lifetimes::Early(_) => false,
                };
                if late {
                    envs.regs.push(Some(Reg::Origin(fresh(Late::Param(i)))));
                } else {
                    let next = early.checked_add(1).ok_or_else(step_bound)?;
                    let slot = generics.lifetimes.nth(early).ok_or(malformed(output.ty, Bad::LifetimeArgs { want: next, got: generics.lifetimes.count().get() }))?;
                    envs.regs.push(Some(Reg::Slot(slot)));
                    early = next;
                }
            }
            if early != generics.lifetimes.count().get() {
                return Err(malformed(output.ty, Bad::LifetimeArgs { want: early, got: generics.lifetimes.count().get() }));
            }
            envs.types.reserve(generics.types.len());
            for a in generics.types {
                envs.types.push(Some(Side::caller(*a)));
            }
            let id = EnvId(u32::try_from(envs.envs.len()).map_err(|_| malformed(output.ty, Bad::StepBound))?);
            envs.envs.push(EnvMeta {
                mode: Mode::Item { bindable: false, gat_base: count },
                delta: None,
                inherited_late: None,
                open_regs: 0,
                open_types: 0,
                regs_mark: regs_start,
                types_mark: types_start,
                regs_start,
                regs_len: count,
                late_start,
                late_len: 0,
                types_start,
                types_len,
            });
            id
        }
        None => {
            let binder = match callee {
                Callee::Closure { binder, .. } | Callee::Value { binder, .. } => binder,
                Callee::Fn(_) | Callee::Method { .. } | Callee::Operator { .. } | Callee::Ctor { .. } => {
                    return Err(malformed(output.ty, Bad::NotOfKind));
                }
            };
            envs.types.reserve(generics.types.len());
            for a in generics.types {
                envs.types.push(Some(Side::caller(*a)));
            }
            // The binder's variables, fresh once each, in column order (inputs, then output).
            // Freeze the dense prefix on the first gap. Allocate fresh origins on first
            // encounter, but append the sparse suffix in key order for binary search.
            let mut sparse = blaze_own::BTreeMap::new_in(envs.alloc);
            for t in inputs.iter().chain(core::iter::once(&output)) {
                for r in t.col {
                    if let Region::Late { binder: b, var } = *r {
                        let dense = u32::try_from(envs.late.len()).map_err(|_| step_bound())?;
                        if b != binder || var < dense {
                            continue;
                        }
                        let suffix = u32::try_from(sparse.len()).map_err(|_| step_bound())?;
                        if dense.saturating_add(suffix) >= MOST_WALK_STEPS {
                            if sparse.contains_key(&var) {
                                continue;
                            }
                            return Err(step_bound());
                        }
                        if sparse.is_empty() && var == dense {
                            envs.late.push((binder, var, fresh(Late::Bound { binder, var })));
                        } else {
                            sparse.entry(var).or_insert_with(|| fresh(Late::Bound { binder, var }));
                        }
                    }
                }
            }
            for (var, origin) in sparse {
                envs.late.push((binder, var, origin));
            }
            let late_len = u32::try_from(envs.late.len()).map_err(|_| step_bound())?;
            let id = EnvId(u32::try_from(envs.envs.len()).map_err(|_| malformed(output.ty, Bad::StepBound))?);
            envs.envs.push(EnvMeta {
                mode: Mode::Owner { binder: Some(binder) },
                delta: None,
                inherited_late: None,
                open_regs: 0,
                open_types: 0,
                regs_mark: regs_start,
                types_mark: types_start,
                regs_start,
                regs_len: 0,
                late_start,
                late_len,
                types_start,
                types_len,
            });
            id
        }
    };
    let sig_side = |t: Typed<'c>| Side { ty: t.ty, slots: Slots::Sig { col: t.col, env: e0 } };
    inputs_out.reserve_buf(inputs.len());
    for t in inputs {
        inputs_out.push_buf(sig_side(*t));
    }
    let known = |envs: &Envs<'c, A>, r: Region| -> Result<Reg, Refused> {
        match envs.reg(e0, r).map_err(|w| malformed(output.ty, w))? {
            RegAt::Known(reg) => Ok(reg),
            RegAt::Unbound { param, .. } => Err(malformed(output.ty, Bad::Unconstrained { index: param })),
        }
    };
    if let Some(Lifetimes::Params(p)) = lifetimes {
        for &(long, short) in p.outlives() {
            clauses_out.push_buf(Clause::Outlives { long: known(envs, long)?, short: known(envs, short)?, at: output.ty });
        }
    }
    for c in clauses_in {
        clauses_out.push_buf(match *c {
            ClauseIn::TypeOutlives { subject, region } => Clause::TypeOutlives { subject: sig_side(subject), region: known(envs, region)? },
            ClauseIn::RegionOutlives { long, short } => Clause::Outlives { long: known(envs, long)?, short: known(envs, short)?, at: output.ty },
            ClauseIn::Trait { subject, trait_ref } => Clause::Trait { subject: sig_side(subject), trait_ref: sig_side(trait_ref) },
            ClauseIn::TraitOf { trait_ref, binders } => Clause::TraitOf { trait_ref: sig_side(trait_ref), binders },
            ClauseIn::ProjOf { proj, binders } => Clause::ProjOf { proj: sig_side(proj), binders },
        });
    }
    Ok(sig_side(output))
}

/// `callee`'s signature at this call: early-bound regions from `generics`' slots, late-bound and
/// the instantiated binder's fresh (`fresh`, called once per region in `Param` order, then per
/// binder variable in column order), its clauses instantiated. Normalization is done as the
/// relation meets an alias (relate.rs `normalize`), with the same environments.
pub fn instantiate<'c, A: Allocator + Copy>(
    callee: Callee<'c>,
    generics: GenericArgs<'_>,
    fresh: &mut impl FnMut(Late) -> Origin,
    alloc: A,
) -> Result<Inst<'c, A>, Refused> {
    let item = callee.item();
    let mut envs: Envs<'c, A> = Envs::new_in(alloc);
    let mut inputs: Vec<Side<'c>, A> = Vec::new_in(alloc);
    let mut clauses: Vec<Clause<'c>, A> = Vec::new_in(alloc);
    let output = instantiate_into(callee, generics, fresh, &mut envs, &mut inputs, &mut clauses)?;
    Ok(Inst { item, inputs, output, clauses, envs })
}

/// [`split_fn_col`], writing the inputs into a reusable `inputs_out` buffer (cleared first).
pub fn split_fn_col_into<'c, A: Allocator>(
    types: &dyn RegionTypes,
    item: ItemKey,
    col: ColView<'c>,
    inputs_out: &mut Vec<Typed<'c>, A>,
) -> Result<Typed<'c>, Refused> {
    split_fn_col_buf(types, item, col, inputs_out)
}

pub(crate) fn split_fn_col_buf<'c>(
    types: &dyn RegionTypes,
    item: ItemKey,
    col: ColView<'c>,
    inputs_out: &mut impl PushBuf<Typed<'c>>,
) -> Result<Typed<'c>, Refused> {
    inputs_out.clear_buf();
    let root = col.ty();
    let kids = types.kids(root).map_err(|unknown| Refused::Count { item, unknown })?;
    let n = kids.len();
    if n == 0 || col.children() != n || !col.own().is_empty() {
        let want = SlotCount::new(n);
        let got = SlotCount::new(col.children());
        return Err(Refused::Malformed { item, node: root, what: Bad::ColumnLength { want, got } });
    }
    let typed = |k: u32| -> Result<Typed<'c>, Refused> {
        let ty = kids.get(k).ok_or(Refused::Malformed { item, node: root, what: Bad::NotOfKind })?;
        let slots = col.child(k).ok_or(Refused::Malformed { item, node: root, what: Bad::NotOfKind })?;
        Ok(Typed { ty, col: slots })
    };
    let output = n - 1;
    let capacity = pool_end(0, output).ok_or(Refused::Malformed { item, node: root, what: Bad::StepBound })?;
    inputs_out.reserve_buf(capacity);
    for k in 0..output {
        inputs_out.push_buf(typed(k)?);
    }
    typed(output)
}

/// A fn's signature column (laid over `fn(inputs..) -> output`, D148) split into its inputs and
/// output, each with its own slots.
pub fn split_fn_col<'c, A: Allocator>(
    types: &dyn RegionTypes,
    item: ItemKey,
    col: ColView<'c>,
    alloc: A,
) -> Result<(Vec<Typed<'c>, A>, Typed<'c>), Refused> {
    let mut inputs: Vec<Typed<'c>, A> = Vec::new_in(alloc);
    let output = split_fn_col_into(types, item, col, &mut inputs)?;
    Ok((inputs, output))
}

/// What the call rule asks the type checker's record: which impl decided an alias or a trait
/// bound at THIS call. `written` is the node as the signature (or a normalized impl value)
/// writes it; `name` the associated type, `None` for a trait bound.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ask {
    pub trait_: ItemKey,
    pub name: Option<Name>,
    pub written: PTy,
}

/// A selected impl's header, in the impl's numbering (`Param(i)` its lifetimes, `PNode::Param`
/// its type parameters): `impl<..> Trait<..> for SelfTy`.
#[derive(Clone, Copy, Debug)]
pub struct ImplHead<'s> {
    pub imp: ItemKey,
    pub lifetimes: u32,
    pub types: u32,
    /// `SelfTy: Trait<A..>` SUBJECT-FIRST, as the head record lays it (blaze-ladder
    /// heads_regions.rs `header_trait`) and as a clause column is laid ([`ClauseIn::TraitOf`]):
    /// one `ExTrait(Trait, [SelfTy, A..])` node, its column the trait's lifetime arguments, then
    /// `SelfTy`'s slots, then each `A`'s. ONE form for a trait reference with its subject: the
    /// self type is its first child, read nowhere else.
    pub trait_ref: Typed<'s>,
}

/// A selected impl's `type Name = U;`: U and its column in the impl's numbering, a GAT's own
/// lifetimes numbered after the impl's.
#[derive(Clone, Copy, Debug)]
pub struct ImplValue<'s> {
    pub value: Typed<'s>,
    pub gat_lifetimes: u32,
}

/// Why no impl decided an alias or a bound at a call.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NotSelected {
    /// The arguments name the caller's generics: decided per instance, not at the call.
    Generic,
    /// Proven by a builtin rule or a global where-clause: no impl text gives a value.
    NotImpl,
    /// Selecting needed a fact the check had not read.
    Unanswered,
    /// The subject is the caller's type parameter and the caller has no such bound.
    NoBound,
    /// The type checker selected an impl, and that impl's header regions (its lifetime
    /// parameters, its self type's and trait reference's columns, the asked value's column)
    /// were not read: the impl is named and its regions are not known here.
    HeadUnread,
    /// Two rows under ONE key (the trait, the name and the whole erased argument list, as far
    /// as [`AskArgs`] tells them apart) name two different answers: no answer, never a pick.
    TwoSources,
    /// The arguments are ground, no impl holds, and the caller assumes no where-clause past
    /// `Sized` (the row's `global_env`): a builtin rule proves it (`Sized`, `Copy`/`Clone` of a
    /// tuple, an array, a fn pointer or a closure, ..). The Reference, "Special types and
    /// traits". No impl text: the rule relates its regions only where the trait has none.
    Builtin,
    /// The type checker named no source: the arguments name the caller's generics, an opaque
    /// type, a closure or a trait object (blaze-typeck selected_rows.rs `ground`). Split by the
    /// head of `Self`, the argument the candidate kinds turn on, until the record names the
    /// source itself (the census's ranking; the typeck scratch edit).
    GenericSelf(SelfHead),
    /// The selected impl has a where-clause `<X as Tr>::N == U` (an `ExProj` clause column):
    /// no rule relates a projection equality yet, so the impl's proof is not related whole.
    WhereProjection,
}

/// A selected impl's where-clauses, in the impl's numbering. blaze-ladder heads.rs `impl_`
/// files them into the impl's head record (heads_regions.rs `impl_header_regions` lays the
/// header's columns, then `fill_clauses` the where clauses after them, as a fn's);
/// they are read by `RegionFacts::clauses(imp)`, `outlives(imp)` and
/// `lifetime_params(imp).outlives()`. Relating an impl's header without them would take the
/// impl's proof for free (relate.rs `impl_where`).
#[derive(Clone, Copy, Debug)]
pub struct ImplWhere<'s> {
    /// The declared `'a: 'b` among the impl's lifetime parameters.
    pub params: &'s [(Region, Region)],
    /// `T: 'r` (naming a clause of `views` by its `nth`) and `'a: 'b` beyond `params`.
    pub outlives: &'s [Outlives],
    /// The clause columns: `T: 'r` subjects, and `T: Tr<..>` laid subject-first.
    pub views: &'s [ClauseView<'s>],
}

impl ImplWhere<'_> {
    /// An impl with no where-clause.
    pub const NONE: ImplWhere<'static> = ImplWhere { params: &[], outlives: &[], views: &[] };
}

/// The head of a selection row's `Self` argument where the type checker named no source.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SelfHead {
    /// The caller's type parameter: its where-clauses, or a blanket impl.
    Param,
    /// An opaque type: its own bounds, or a blanket impl.
    Opaque,
    /// A trait object: its principal or projection bounds, or an impl for `dyn ..`.
    Object,
    /// A closure, an async block's future or a coroutine: a builtin rule, or a blanket impl.
    Closure,
    /// An unnormalized alias.
    Alias,
    /// Any other head (an ADT, a reference, a tuple ..) whose arguments name the caller's
    /// generics: a generic impl the record did not name.
    Other,
    /// The row's arguments were not read.
    Unread,
}

/// How one asked argument compares with a row's, every region erased.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Keyed {
    Same,
    Differ,
    /// Not decided by structure: an alias, an opaque type, a hole, an impl parameter not yet
    /// bound, a count not read, or the comparison's step bound.
    Unknown,
}

pub use blaze_typeck::borrow_air::SelfShape;

/// The asked alias's or bound's arguments `[Self, trait args..]` at the call, as the walk reads
/// them (relate.rs `Keyer`): what a selection row is keyed against.
pub trait AskArgs {
    /// How many arguments; `None` where the asked node's children were not read.
    fn count(&self) -> Option<u32>;
    /// Start a fresh structural comparison budget for one row or prefix.
    /// All its arguments share the bound. Ask-wide faults stay recorded.
    fn begin_row(&self) {}
    /// The `k`-th argument against `ty`, a type of the CALLER's table (a row's argument).
    fn compare(&self, k: u32, ty: PTy) -> Keyed;
    /// Hash of the first `n` erased arguments, and whether a different
    /// structure could still compare Unknown. Only filters candidates.
    fn prefix_key(&self, _n: u32) -> Option<(u64, bool)> {
        None
    }
    /// If argument 0 (`Self`) resolves to an `Adt`, `Ref`, or `Tuple`, its outer shape.
    fn self_shape(&self) -> Option<SelfShape> {
        None
    }
}

/// An ask with no arguments to key by: every comparison [`Keyed::Unknown`].
pub struct Unkeyed;

impl AskArgs for Unkeyed {
    fn count(&self) -> Option<u32> {
        None
    }
    fn compare(&self, _: u32, _: PTy) -> Keyed {
        Keyed::Unknown
    }
}

/// Normalization target of a trait fn's RPITIT opaque (`Opaque(op_key, ..)`) at a concrete
/// call site (RFC 3425).
#[derive(Clone, Copy, Debug)]
pub enum RpititTarget<'s> {
    /// The selected impl inherits the trait's provided fn (`rpitit::Twin`): identical captured
    /// lifetimes and type arguments, with `Opaque(twin, ..)` replacing `Opaque(op_key, ..)`.
    Twin { twin: ItemKey },
    /// The selected impl overrides the fn with `impl_fn`: bind `impl_fn`'s environment from
    /// `head`, `impl_col` vs `trait_col` inputs, and take the return subtree at `op_key`'s place
    /// inside `impl_col`'s output.
    ImplFn {
        trait_: ItemKey,
        head: ImplHead<'s>,
        trait_types: u32,
        impl_fn: ItemKey,
        impl_params: ParamsView<'s>,
        impl_col: ColView<'s>,
        trait_col: ColView<'s>,
    },
}

/// What a fact asked of [`Selected`] needs made first: the head record of `item` (its regions:
/// clauses, lifetime parameters, header, signature), not filed when the call was related. The
/// need of a [`blaze_query::Answer`]; passed up as [`Refused::Unmade`], never read as "no
/// clause" (docs/plan/design/query-answers.md).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct HeadNeed {
    pub item: ItemKey,
}

/// Why a fact asked of [`Selected`] has no answer at all (not absent, not unmade): an error,
/// passed up as [`Refused::Fact`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FactRefused {
    /// The head is filed and its regions are refused (`HeadRefused`, `RecordForm`, `Refused`),
    /// or a part asked of it is not in it.
    Regions(RegionsUnread),
    /// An input that does not fit its own description: a type list the table does not hold, a
    /// selected trait impl whose header has no trait reference, a count past `u32`.
    Malformed { item: ItemKey },
    /// Two rows the ask cannot tell apart name two different impls for `opaque`'s trait: no
    /// answer, never a pick (as [`NotSelected::TwoSources`]).
    TwoSources { opaque: ItemKey },
}

/// A trait's, an associated type's or an opaque type's declared clauses and its lifetime
/// parameter count, as [`Selected`] answers them.
pub type Clauses<'s> = Result<Answer<(u32, &'s [ClauseView<'s>]), HeadNeed>, FactRefused>;

/// An RPITIT opaque's normalization target at a call, as [`Selected::rpitit_target`] answers it.
pub type Rpitit<'s> = Result<Answer<RpititTarget<'s>, HeadNeed>, FactRefused>;

/// A region read of a head record as a query's answer: made (have), not filed (the head is the
/// need), or refused (the error). The one map from [`RegionsUnread`] to [`Answer`], for every
/// [`Selected`] that reads a [`blaze_typeck::region_facts::RegionFacts`]: `NoHead` is "not
/// filed" for the reads the four clause facts make (`clauses`, `lifetime_params`, an impl's
/// header, a fn's signature: every such item has the part once its head is filed).
pub fn head_read<T>(read: Result<T, RegionsUnread>) -> Result<Answer<T, HeadNeed>, FactRefused> {
    match read {
        Ok(t) => Ok(Answer::have(t)),
        Err(RegionsUnread { item, why: blaze_typeck::region_facts::UnreadWhy::NoHead }) => Ok(Answer::need(HeadNeed { item })),
        Err(unread) => Err(FactRefused::Regions(unread)),
    }
}

/// The answer to an [`Ask`].
#[derive(Clone, Copy, Debug)]
pub enum Selection<'s> {
    Impl { head: ImplHead<'s>, value: Option<ImplValue<'s>> },
    Not(NotSelected),
}

/// The one question the call rule asks of the type checker's selections (`Checked::selected`,
/// blaze-typeck selected.rs): never selected again here (rule 77).
///
/// The four clause facts (`trait_clauses`, `assoc_clauses`, `opaque_clauses`,
/// `rpitit_target`) answer [`Answer`]: have, absent, or the head to make ([`HeadNeed`]), with
/// errors outside ([`FactRefused`]); no provided body, so a table that forgets one does not
/// answer "none" for it. Not marked `#[blaze::query]` yet: the eight `bool` facts below forward
/// borrow lowering `Facts`' (`trait_relates_nothing`, `is_auto_trait`, ..), whose `false` is
/// "not known" and "no" at once, and are ported with `Facts` (tools/switches.txt).
pub trait Selected {
    fn select(&self, ask: Ask) -> Selection<'_>;
    /// [`Selected::select`] keyed by the ask's whole erased trait reference: a row whose
    /// arguments `args` proves different does not answer, and rows that are not told apart
    /// must agree ([`NotSelected::TwoSources`]). The walk asks only this. The provided body is
    /// for tables with one row per trait and name (blaze-borrow's tests' stub), where the key
    /// can tell nothing apart; the type checker's table (borrow lowering one_call.rs
    /// `CallSel`) keys.
    fn select_keyed(&self, ask: Ask, args: &dyn AskArgs) -> Selection<'_> {
        let _ = args;
        self.select(ask)
    }
    /// The where-clauses of an impl this table selected ([`ImplWhere`]); `Err` names why they
    /// were not read. The provided body answers [`ImplWhere::NONE`]: blaze-borrow's tests'
    /// stub, whose fixture impls have no where-clause. The type checker's table
    /// (borrow lowering one_call.rs `CallSel`) reads the head record. The body goes when the
    /// stub answers it itself (scratch call-census-5).
    fn impl_where(&self, imp: ItemKey) -> Result<ImplWhere<'_>, NotSelected> {
        let _ = imp;
        Ok(ImplWhere::NONE)
    }
    /// Whether EVERY proof of `trait_` relates no region, whatever its instance: no impl may be
    /// written for it and its builtin rule reads no lifetime (`Sized` and its kin, `Destruct`
    /// outside a const context: core's `#[rustc_deny_explicit_impl]` traits whose rule is
    /// structural). Such a clause asks no selection (relate.rs `tie_of`). The provided body
    /// answers `false`, not known: the clause is then tied through what selected it, or refused
    /// by name (stricter, never looser). The type checker's table answers from the lowering's
    /// facts (borrow lowering `Facts::trait_relates_nothing`).
    fn relates_nothing(&self, trait_: ItemKey) -> bool {
        let _ = trait_;
        false
    }
    /// Whether `trait_` is an `auto trait` (`Send`, `Sync`, `Unpin`, `Freeze`, etc.). When
    /// `blaze-typeck` proved `T: AutoTrait` structurally or from an opaque/generic bound (never a
    /// manual `impl` with extra `where` clauses, which returns `Selection::Impl`), the proof
    /// relates no region.
    fn is_auto_trait(&self, trait_: ItemKey) -> bool {
        let _ = trait_;
        false
    }
    /// Whether `<T as trait_>::name` is a compiler-builtin associated type whose normalized value
    /// always carries zero lifetimes (`DiscriminantKind::Discriminant`, `Pointee::Metadata`).
    fn is_zero_slot_builtin_assoc(&self, trait_: ItemKey, name: Name) -> bool {
        let _ = (trait_, name);
        false
    }
    /// Whether `trait_` is one of the `Fn` / `FnMut` / `FnOnce` language traits.
    fn is_fn_trait(&self, trait_: ItemKey) -> bool {
        let _ = trait_;
        false
    }
    /// Whether `trait_` is `core::future::Future`.
    fn is_future_trait(&self, trait_: ItemKey) -> bool {
        let _ = trait_;
        false
    }
    /// Whether `trait_` is `core::future::IntoFuture`.
    fn is_into_future_trait(&self, trait_: ItemKey) -> bool {
        let _ = trait_;
        false
    }
    /// Whether `trait_` is `core::convert::From` (which carries the coherent reflexive blanket
    /// `impl<T> From<T> for T`).
    fn is_from_trait(&self, trait_: ItemKey) -> bool {
        let _ = trait_;
        false
    }
    /// Whether `trait_` is `core::any::TryAsDynCompatible` (`#[lang = "try_as_dyn"]`):
    /// compiler-builtin (`#[rustc_deny_explicit_impl]`) for `dyn Trait<'b, ..> + 'a`, tying
    /// the trait's lifetime parameter `'a` invariantly to the object's lifetime.
    fn is_try_as_dyn_trait(&self, trait_: ItemKey) -> bool {
        let _ = trait_;
        false
    }
    /// The signature column and where-clauses of a `FnDef` item (a fn, method, or tuple
    /// constructor), for proving builtin `Fn` / `FnMut` / `FnOnce` bounds and `Output`.
    fn fn_def_sig(&self, item: ItemKey) -> Result<(ParamsView<'_>, ColView<'_>, ImplWhere<'_>), NotSelected> {
        let _ = item;
        Err(NotSelected::Builtin)
    }
    /// The declared supertrait and associated-type bound clauses of `trait_` (`regions.clauses(trait_)`),
    /// along with `trait_`'s declared lifetime parameter count (`ParamsView::count()`). The need
    /// is the trait's head when it is not filed.
    fn trait_clauses(&self, trait_: ItemKey) -> Clauses<'_>;
    /// The declared item-bound clauses of associated type `trait_::name` (filed under
    /// `AssocTyDef::item`), along with its total lifetime parameter count (trait + GAT
    /// lifetimes). Absent: the trait has no such associated item.
    fn assoc_clauses(&self, trait_: ItemKey, name: Name) -> Clauses<'_>;
    /// The declared bound clauses of an opaque type `opaque` (`regions.clauses(opaque)`),
    /// along with its defining item's lifetime parameter count (`regions.lifetime_params(opaque).count()`).
    fn opaque_clauses(&self, opaque: ItemKey) -> Clauses<'_>;
    /// If `opaque` is an RPITIT opaque of a trait fn whose impl was selected at this call
    /// (`args` = `[Self, trait_args.., fn_args..]`), its concrete normalization target. Absent:
    /// `opaque` is no RPITIT opaque, or no impl was selected for its trait at this call.
    fn rpitit_target(&self, opaque: ItemKey, args: &dyn AskArgs) -> Rpitit<'_>;
    /// Whether `opaque` is the trait-fn RPITIT opaque corresponding to the synthetic RPITIT
    /// associated type `(trait_, name)` (written as `Opaque` in the trait signature and as
    /// `Alias { trait_, name, .. }` in typeck).
    fn is_rpitit_alias(&self, opaque: ItemKey, trait_: ItemKey, name: Name) -> bool {
        let _ = (opaque, trait_, name);
        false
    }
}
