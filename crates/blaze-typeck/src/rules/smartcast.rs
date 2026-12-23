//! Borrowck-Safe Flow-Sensitive Smartcasts (`blaze-typeck::rules::smartcast`).
//!
//! Tracks flow-sensitive type and variant narrowings for local bindings and non-interior-mutable
//! field projections across control-flow branches, strictly safer than TypeScript or Kotlin
//! because Blaze's ownership and mutability prevent aliased mutation bugs by construction:
//!
//! 1. **Branch narrowing**:
//!    - `if x is T { /* x: T */ } else { /* x: Original \ T */ }`
//!    - `if let Some(_) = x` -> `then: T`, `else: None`. Method names and overloaded equality
//!      alone do not prove a discriminant.
//!    - `if x is Ok` / `if x is Err` -> narrows `Result<T, E>` to `T` or `E` in each branch
//!    - `if method == "GET"` / `if status != 404` -> narrows [`LiteralUnionSet`] via `subtract`
//!    - Full logical propagation (`&&`, `||`, `!`) obeying De Morgan's laws and short-circuiting.
//! 2. **Early-exit / guard-clause complement narrowing**:
//!    - When the `then` branch diverges (`return`, `break`, `continue`, `panic!`, `!`), the
//!      complement narrowing persists to all subsequent statements in the enclosing block:
//!      `if x is Timeout { return retry(); } if x is NotFound { return default_user(); } // x: User`.
//! 3. **Strict soundness invalidation**:
//!    - Kill-set invalidation: ANY reassignment (`x = ...`), `&mut x` borrow, or move of `x`
//!      immediately clears `x` and all projections `x.f` from [`NarrowEnv`].
//!    - CFG join-point lattice intersection: narrowings from only one branch NEVER leak past an
//!      `if`/`else` merge, and mutations in one branch clear pre-`if` narrowings at the merge.
//!    - Interior-mutability refusal: NEVER narrows through `Cell`, `RefCell`, `UnsafeCell`,
//!      `Atomic*`, `Mutex`/`RwLock`, or shared mutable statics — only immutable locals, unmutated
//!      owned locals, and `&T` paths proven free of interior mutability.
//!
//! Pure `#![no_std]`, `#![blaze::sans_io]`, `#![forbid(unsafe_code)]`, explicit `Alloc<'a>`,
//! bounded depth (Rule 18), zero `as` casts.

#![blaze::sans_io]

use core::fmt;

use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, cap::Vec};
use blaze_ty::lit_union::{LiteralAtom, LiteralUnionSet};

use crate::body::{BinOp, Expr, Pat, UnOp};
use crate::error::{CheckError, Limit, Malformed, Stop, table_alloc};
use crate::ids::{ExprId, Mutbl, Name, PatId};
use crate::machine::{Lower, Machine, Node};
use crate::ty::{Cause, Ty, TyView, TypeCtx};
use crate::world::{AdtKind, Def, World};

/// Canonical local binding identifier tracked by [`NarrowEnv`].
pub type LocalId = PatId;

/// Maximum nesting depth evaluated for logical condition trees (`&&`, `||`, `!`) (Rule 18).
const MAX_COND_DEPTH: u32 = 32;

// A public CondArena can encode a shared DAG or a cycle. Depth alone permits 2^32 visits.
const MAX_COND_STEPS: usize = 1024;

/// Maximum ADT traversal steps when checking transitive interior mutability (Rule 18).
const MAX_INTERIOR_MUT_STEPS: u32 = 64;

/// Maximum expression wrapper peel depth when extracting a place root (Rule 18).
const MAX_PLACE_PEEL_DEPTH: u32 = 32;

/// Place tracked by [`NarrowEnv`]: a local binding or a direct immutable projection from one.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum PlaceKey {
    /// Local binding `x`.
    Local(LocalId),
    /// Named field projection `x.field`.
    Field { root: LocalId, field: Name },
    /// Positional tuple field projection `x.0`.
    TupleField { root: LocalId, index: u32 },
}

impl PlaceKey {
    /// Returns the root local binding that owns or anchors this place.
    ///
    /// Invalidating `root_local` clears `Local(root)` and every projected `Field`/`TupleField`.
    #[inline]
    pub const fn root_local(self) -> LocalId {
        match self {
            Self::Local(local) => local,
            Self::Field { root, .. } => root,
            Self::TupleField { root, .. } => root,
        }
    }
}

/// Kind of interior mutability that disqualifies a place from sound smartcast narrowing.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum InteriorMutKind {
    Cell,
    RefCell,
    UnsafeCell,
    Atomic,
    MutexOrRwLock,
    SharedMutableStatic,
}

impl fmt::Display for InteriorMutKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let label = match *self {
            Self::Cell => "Cell",
            Self::RefCell => "RefCell",
            Self::UnsafeCell => "UnsafeCell",
            Self::Atomic => "Atomic*",
            Self::MutexOrRwLock => "Mutex/RwLock",
            Self::SharedMutableStatic => "static mut",
        };
        f.write_str(label)
    }
}

/// Recognizes standard interior-mutability wrapper type names (`Cell`, `RefCell`, `UnsafeCell`,
/// `Atomic*`, `Mutex`, `RwLock`, `OnceCell`, `OnceLock`, `LazyCell`, `LazyLock`).
pub fn classify_interior_mut_name(name: &str) -> Option<InteriorMutKind> {
    if name.starts_with("Atomic") {
        return Some(InteriorMutKind::Atomic);
    }
    match name {
        "Cell" => Some(InteriorMutKind::Cell),
        "RefCell" => Some(InteriorMutKind::RefCell),
        "UnsafeCell" | "SyncUnsafeCell" | "UnsafePinned" => Some(InteriorMutKind::UnsafeCell),
        "Mutex" | "RwLock" | "OnceCell" | "OnceLock" | "LazyCell" | "LazyLock" => {
            Some(InteriorMutKind::MutexOrRwLock)
        }
        _ => None,
    }
}

/// Borrowck-level mutability and aliasing classification of a place.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum PlaceEligibility {
    /// Immutable local (`let x = ...`) containing no interior mutability.
    ImmutableLocal,
    /// Owned mutable local (`let mut x = ...`) containing no interior mutability.
    /// Narrowable until reassigned, `&mut`-borrowed, moved, or entering a loop.
    UnmutatedOwnedLocal,
    /// Shared reference `&T` where `T` is proven free of interior mutability (`T: Freeze`).
    SharedRefNoInteriorMut,
    /// Place contains or projects through interior mutability (`Cell`/`RefCell`/`UnsafeCell`/`Atomic*`).
    InteriorMutable(InteriorMutKind),
    /// Shared mutable static (`static mut` or interior-mutable `static`).
    MutableStatic,
    /// Mutable reference `&mut T` or raw pointer (`*const`/`*mut`) where aliasing/mutation cannot be ruled out.
    MutRefAliased,
}

impl PlaceEligibility {
    /// Checks whether this place may soundly hold a smartcast narrowing.
    #[inline]
    pub const fn check(self) -> Result<(), NarrowRefusal> {
        match self {
            Self::ImmutableLocal | Self::UnmutatedOwnedLocal | Self::SharedRefNoInteriorMut => Ok(()),
            Self::InteriorMutable(kind) => Err(NarrowRefusal::InteriorMutability(kind)),
            Self::MutableStatic => Err(NarrowRefusal::SharedMutableStatic),
            Self::MutRefAliased => Err(NarrowRefusal::AliasedMutRef),
        }
    }

    /// Returns `true` iff a narrowing on this place remains valid across loop backedges
    /// (immutable locals and freeze `&T` cannot be reassigned inside the loop body).
    #[inline]
    pub const fn survives_loop_backedge(self) -> bool {
        match self {
            Self::ImmutableLocal | Self::SharedRefNoInteriorMut => true,
            Self::UnmutatedOwnedLocal
            | Self::InteriorMutable(_)
            | Self::MutableStatic
            | Self::MutRefAliased => false,
        }
    }
}

/// Typed reason why a requested smartcast narrowing was soundly refused.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum NarrowRefusal {
    Allocation(crate::AllocationCause),
    InteriorMutability(InteriorMutKind),
    SharedMutableStatic,
    AliasedMutRef,
    UnknownPlace,
    IncompatibleNarrowing,
}

impl fmt::Display for NarrowRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::Allocation(cause) => fmt::Display::fmt(&cause, f),
            Self::InteriorMutability(kind) => {
                write!(f, "cannot smartcast through interior-mutable type `{kind}`")
            }
            Self::SharedMutableStatic => {
                f.write_str("cannot smartcast a shared mutable static")
            }
            Self::AliasedMutRef => {
                f.write_str("cannot smartcast through a mutable reference or raw pointer")
            }
            Self::UnknownPlace => {
                f.write_str("cannot smartcast an unregistered place")
            }
            Self::IncompatibleNarrowing => {
                f.write_str("predicate does not match the place's declared domain")
            }
        }
    }
}

/// Why an active narrowing was invalidated (kill-set event).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum KillReason {
    Reassignment,
    MutBorrow,
    Move,
    InteriorMutAccess,
    LoopBackedge,
}

/// Original declared type domain of a registered [`PlaceKey`].
#[derive(Debug)]
#[blaze::linear]
pub enum PlaceDomain<'a, 's> {
    /// Structural union `A | B | C` (canonicalized member list, `len >= 2`).
    Union(Vec<Ty>),
    /// `Option<inner_ty>`.
    Option { option_ty: Ty, inner_ty: Ty },
    /// `Result<ok_ty, err_ty>`.
    Result { result_ty: Ty, ok_ty: Ty, err_ty: Ty },
    /// Literal singleton union (`"GET" | "POST" | "DELETE"`, `200 | 404 | 500`).
    LiteralUnion(LiteralUnionSet<'a, 's>),
    /// Any other single concrete type.
    Other(Ty),
}

impl DropWith<Alloc<'_>> for PlaceDomain<'_, '_> {
    fn drop_with(#[blaze::consumes] self, alloc: Alloc<'_>) {
        match self {
            Self::Union(members) => members.drop_with(alloc),
            Self::Option { .. } | Self::Result { .. } | Self::LiteralUnion(_) | Self::Other(_) => {}
        }
    }
}

impl<'a, 's> PlaceDomain<'a, 's> {
    /// Constructs a structural union domain, deduplicating members in deterministic ascending order.
    pub fn union(members: impl IntoIterator<Item = Ty>) -> Result<Self, AllocFailure> using alloc: Alloc<'_> {
        let mut out = crate::scratch_vec::<Ty>(alloc);
        out.try_extend_from_iter(members)?;
        out.sort_unstable();
        out.dedup();
        if let [only] = out.as_slice() {
            Ok(Self::Other(*only))
        } else {
            Ok(Self::Union(LinearGuard::dismiss(out)))
        }
    }

    /// Check the payload and sorted-set invariant of caller-supplied facts.
    fn accepts(&self, fact: &NarrowFact<'_, 's>) -> bool {
        match fact {
            NarrowFact::Never => true,
            NarrowFact::Exact(t) => matches!(self, Self::Union(m) if m.binary_search(t).is_ok())
                || matches!(self, Self::Other(ty) if ty == t),
            NarrowFact::UnionResidual(rem) => matches!(self, Self::Union(m)
                if rem.len() >= 2
                    && rem.iter().zip(rem.iter().skip(1)).all(|(a, b)| a < b)
                    && rem.iter().all(|t| m.binary_search(t).is_ok())),
            NarrowFact::OptionSome { option_ty, inner_ty } => matches!(self,
                Self::Option { option_ty: o, inner_ty: i } if o == option_ty && i == inner_ty),
            NarrowFact::OptionNone { option_ty } => matches!(self,
                Self::Option { option_ty: o, .. } if o == option_ty),
            NarrowFact::ResultOk { result_ty, ok_ty, err_ty }
            | NarrowFact::ResultErr { result_ty, ok_ty, err_ty } => matches!(self,
                Self::Result { result_ty: r, ok_ty: o, err_ty: e }
                    if r == result_ty && o == ok_ty && e == err_ty),
            NarrowFact::LiteralUnion(rem) => matches!(self,
                Self::LiteralUnion(set) if !rem.is_empty() && rem.is_subset_of(set)),
        }
    }

    /// Returns `true` iff `fact` covers the entire declared domain (so no narrowing remains).
    fn covers_whole_domain(&self, fact: &NarrowFact<'_, 's>) -> bool {
        match (self, fact) {
            (Self::Union(orig), NarrowFact::UnionResidual(rem)) => orig.as_slice() == rem.as_slice(),
            (Self::LiteralUnion(orig), NarrowFact::LiteralUnion(rem)) => orig.eq_canonical(rem),
            (Self::Other(orig), NarrowFact::Exact(t)) => *orig == *t,
            (
                Self::Union(_)
                | Self::Option { .. }
                | Self::Result { .. }
                | Self::LiteralUnion(_)
                | Self::Other(_),
                NarrowFact::Exact(_)
                | NarrowFact::UnionResidual(_)
                | NarrowFact::OptionSome { .. }
                | NarrowFact::OptionNone { .. }
                | NarrowFact::ResultOk { .. }
                | NarrowFact::ResultErr { .. }
                | NarrowFact::LiteralUnion(_)
                | NarrowFact::Never,
            ) => false,
        }
    }
}

/// Active narrowed static type/variant fact proven true for a [`PlaceKey`] at the current CFG point.
#[derive(Debug)]
#[blaze::linear]
pub enum NarrowFact<'a, 's> {
    /// Narrowed to one concrete [`Ty`] (e.g. `User` from `User | NotFound | Timeout`).
    Exact(Ty),
    /// Narrowed to a residual structural union of 2+ remaining members (sorted, deduplicated).
    UnionResidual(Vec<Ty>),
    /// `Option<T>` proven to hold `Some(inner_ty)`.
    OptionSome { option_ty: Ty, inner_ty: Ty },
    /// `Option<T>` proven to hold `None`.
    OptionNone { option_ty: Ty },
    /// `Result<T, E>` proven to hold `Ok(ok_ty)`.
    ResultOk { result_ty: Ty, ok_ty: Ty, err_ty: Ty },
    /// `Result<T, E>` proven to hold `Err(err_ty)`.
    ResultErr { result_ty: Ty, ok_ty: Ty, err_ty: Ty },
    /// Narrowed literal singleton union (`"POST" | "DELETE"` or singleton `"POST"`).
    LiteralUnion(LiteralUnionSet<'a, 's>),
    /// Proven uninhabited (`!`): contradictory branch predicates.
    Never,
}

impl DropWith<Alloc<'_>> for NarrowFact<'_, '_> {
    fn drop_with(#[blaze::consumes] self, alloc: Alloc<'_>) {
        match self {
            Self::UnionResidual(members) => members.drop_with(alloc),
            Self::Exact(_)
            | Self::OptionSome { .. }
            | Self::OptionNone { .. }
            | Self::ResultOk { .. }
            | Self::ResultErr { .. }
            | Self::LiteralUnion(_)
            | Self::Never => {}
        }
    }
}

impl<'a, 's> NarrowFact<'a, 's> {
    /// Clones this fact into allocator `alloc`.
    pub fn clone_in<'b>(&self, alloc: Alloc<'b>) -> Result<NarrowFact<'b, 's>, AllocFailure> {
        Ok(match self {
            Self::Exact(t) => NarrowFact::Exact(*t),
            Self::UnionResidual(members) => {
                NarrowFact::UnionResidual(with alloc = alloc { Vec::try_from_slice(members.as_slice()) }?)
            }
            Self::OptionSome { option_ty, inner_ty } => {
                NarrowFact::OptionSome { option_ty: *option_ty, inner_ty: *inner_ty }
            }
            Self::OptionNone { option_ty } => NarrowFact::OptionNone { option_ty: *option_ty },
            Self::ResultOk { result_ty, ok_ty, err_ty } => {
                NarrowFact::ResultOk { result_ty: *result_ty, ok_ty: *ok_ty, err_ty: *err_ty }
            }
            Self::ResultErr { result_ty, ok_ty, err_ty } => {
                NarrowFact::ResultErr { result_ty: *result_ty, ok_ty: *ok_ty, err_ty: *err_ty }
            }
            Self::LiteralUnion(set) => NarrowFact::LiteralUnion(set.clone_in(alloc)),
            Self::Never => NarrowFact::Never,
        })
    }

    /// Returns the narrowed single type if this fact resolves to a concrete single type
    /// (`Exact(T)`, `OptionSome` -> `inner_ty`, `ResultOk` -> `ok_ty`, `ResultErr` -> `err_ty`).
    #[inline]
    pub const fn single_ty(&self) -> Option<Ty> {
        match *self {
            Self::Exact(t) => Some(t),
            Self::OptionSome { inner_ty, .. } => Some(inner_ty),
            Self::OptionNone { option_ty } => Some(option_ty),
            Self::ResultOk { ok_ty, .. } => Some(ok_ty),
            Self::ResultErr { err_ty, .. } => Some(err_ty),
            Self::UnionResidual(_) | Self::LiteralUnion(_) | Self::Never => None,
        }
    }

    /// Returns the narrowed [`LiteralUnionSet`] if this fact narrows a literal singleton union.
    #[inline]
    pub fn literal_union(&self) -> Option<&LiteralUnionSet<'a, 's>> {
        match self {
            Self::LiteralUnion(set) => Some(set),
            Self::Exact(_)
            | Self::UnionResidual(_)
            | Self::OptionSome { .. }
            | Self::OptionNone { .. }
            | Self::ResultOk { .. }
            | Self::ResultErr { .. }
            | Self::Never => None,
        }
    }
}

impl<'a, 'b, 's> PartialEq<NarrowFact<'b, 's>> for NarrowFact<'a, 's> {
    fn eq(&self, other: &NarrowFact<'b, 's>) -> bool {
        match (self, other) {
            (Self::Exact(a), NarrowFact::Exact(b)) => a == b,
            (Self::UnionResidual(a), NarrowFact::UnionResidual(b)) => a.as_slice() == b.as_slice(),
            (
                Self::OptionSome { option_ty: oa, inner_ty: ia },
                NarrowFact::OptionSome { option_ty: ob, inner_ty: ib },
            ) => oa == ob && ia == ib,
            (Self::OptionNone { option_ty: oa }, NarrowFact::OptionNone { option_ty: ob }) => {
                oa == ob
            }
            (
                Self::ResultOk { result_ty: ra, ok_ty: oa, err_ty: ea },
                NarrowFact::ResultOk { result_ty: rb, ok_ty: ob, err_ty: eb },
            ) => ra == rb && oa == ob && ea == eb,
            (
                Self::ResultErr { result_ty: ra, ok_ty: oa, err_ty: ea },
                NarrowFact::ResultErr { result_ty: rb, ok_ty: ob, err_ty: eb },
            ) => ra == rb && oa == ob && ea == eb,
            (Self::LiteralUnion(a), NarrowFact::LiteralUnion(b)) => a.eq_canonical(b),
            (Self::Never, NarrowFact::Never) => true,
            (
                Self::Exact(_)
                | Self::UnionResidual(_)
                | Self::OptionSome { .. }
                | Self::OptionNone { .. }
                | Self::ResultOk { .. }
                | Self::ResultErr { .. }
                | Self::LiteralUnion(_)
                | Self::Never,
                NarrowFact::Exact(_)
                | NarrowFact::UnionResidual(_)
                | NarrowFact::OptionSome { .. }
                | NarrowFact::OptionNone { .. }
                | NarrowFact::ResultOk { .. }
                | NarrowFact::ResultErr { .. }
                | NarrowFact::LiteralUnion(_)
                | NarrowFact::Never,
            ) => false,
        }
    }
}

impl Eq for NarrowFact<'_, '_> {}

/// Arena handle for a condition node inside [`CondArena`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct CondId(pub u32);

/// Logical predicate node evaluated by [`NarrowEnv`] to produce positive and complement narrowings.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CondNode<'s> {
    /// `place is target_ty`
    IsType { place: PlaceKey, target_ty: Ty },
    /// `place is Some` / `place != None` / `place.is_some()`
    IsSome { place: PlaceKey },
    /// `place is None` / `place == None` / `place.is_none()`
    IsNone { place: PlaceKey },
    /// `place is Ok` / `place.is_ok()`
    IsOk { place: PlaceKey },
    /// `place is Err` / `place.is_err()`
    IsErr { place: PlaceKey },
    /// `place == atom` (e.g. `method == "GET"`, `status == 200`)
    EqLiteral { place: PlaceKey, atom: LiteralAtom<'s> },
    /// `place != atom` (e.g. `method != "GET"`, `status != 404`)
    NeLiteral { place: PlaceKey, atom: LiteralAtom<'s> },
    /// Logical negation `!inner`
    Not(CondId),
    /// Short-circuit conjunction `lhs && rhs`
    And(CondId, CondId),
    /// Short-circuit disjunction `lhs || rhs`
    Or(CondId, CondId),
    /// Opaque predicate contributing no narrowing facts.
    Unknown,
}

/// Flat arena storing condition AST nodes without heap-per-node `Box` allocations.
#[blaze::linear]
pub struct CondArena<'s> {
    nodes: blaze_own::cap::Vec<CondNode<'s>>,
}

impl blaze_own::DropWith<Alloc<'_>> for CondArena<'_> {
    fn drop_with(#[blaze::consumes] self, alloc: Alloc<'_>) {
        let Self { nodes } = self;
        nodes.drop_with(alloc);
    }
}

impl<'s> CondArena<'s> {
    #[inline]
    pub const fn new() -> Self {
        Self { nodes: blaze_own::cap::Vec::new() }
    }

    /// Store a node, refusing work beyond the evaluation budget.
    pub fn push(&mut self, node: CondNode<'s>) -> Result<CondId, CheckError> using alloc: Alloc<'_> {
        if self.nodes.len() >= MAX_COND_STEPS {
            return Err(CheckError::Limit(Limit::Steps));
        }
        let id = CondId(crate::table_index(self.nodes.len())?);
        self.nodes.try_push(node).map_err(|r| crate::error::table_alloc(r.why))?;
        Ok(id)
    }

    /// Invalid references cannot establish a narrowing.
    #[inline]
    pub fn get(&self, id: CondId) -> CondNode<'s> {
        self.nodes.get(crate::u32_to_usize(id.0)).copied().unwrap_or(CondNode::Unknown)
    }
}

/// Registered metadata for a tracked place.
struct PlaceMeta<'a, 's> {
    place: PlaceKey,
    eligibility: PlaceEligibility,
    domain: PlaceDomain<'a, 's>,
}

/// One active narrowing binding in a [`NarrowMap`].
struct NarrowEntry<'a, 's> {
    place: PlaceKey,
    fact: NarrowFact<'a, 's>,
}

/// Sparse map from [`PlaceKey`] to active [`NarrowFact`], allocated in the task arena.
struct NarrowMap<'a, 's> {
    entries: Vec<NarrowEntry<'a, 's>>,
    alloc: Alloc<'a>,
}

impl Drop for NarrowMap<'_, '_> {
    fn drop(&mut self) {
        self.clear();
        with alloc = self.alloc { self.entries.clear_and_free() }
    }
}

impl<'a, 's> NarrowMap<'a, 's> {
    #[inline]
    fn new_in(alloc: Alloc<'a>) -> Self {
        Self { entries: Vec::new(), alloc }
    }

    fn clear(&mut self) {
        while let Some(entry) = self.entries.pop() {
            entry.fact.drop_with(self.alloc);
        }
    }

    fn retain(&mut self, mut keep: impl FnMut(&NarrowEntry<'a, 's>) -> bool) {
        let alloc = self.alloc;
        self.entries.retain_mut(|entry| {
            if keep(entry) {
                return true;
            }
            core::mem::replace(&mut entry.fact, NarrowFact::Never).drop_with(alloc);
            false
        });
    }

    fn append(&mut self, place: PlaceKey, #[blaze::consumes] fact: NarrowFact<'a, 's>) -> Result<(), AllocFailure> {
        with alloc = self.alloc { self.entries.try_push(NarrowEntry { place, fact }) }.map_err(|r| {
            r.value.fact.drop_with(self.alloc);
            r.why
        })
    }

    fn append_cloned(&mut self, entry: &NarrowEntry<'_, 's>) -> Result<(), AllocFailure> {
        self.append(entry.place, entry.fact.clone_in(self.alloc)?)
    }

    fn clone_in<'b>(&self, alloc: Alloc<'b>) -> Result<NarrowMap<'b, 's>, AllocFailure> {
        let mut copy = NarrowMap::new_in(alloc);
        with alloc = alloc { copy.entries.try_reserve(self.entries.len()) }?;
        for entry in self.entries.iter() {
            copy.append_cloned(entry)?;
        }
        Ok(copy)
    }

    #[inline]
    fn get(&self, place: PlaceKey) -> Option<&NarrowFact<'a, 's>> {
        let Ok(idx) = self.entries.binary_search_by_key(&place, |e| e.place) else { return None };
        self.entries.get(idx).map(|e| &e.fact)
    }

    fn set(&mut self, place: PlaceKey, #[blaze::consumes] fact: NarrowFact<'a, 's>) -> Result<(), AllocFailure> {
        let idx = match self.entries.binary_search_by_key(&place, |e| e.place) {
            Ok(idx) => {
                if let Some(entry) = self.entries.get_mut_at(idx) {
                    blaze_own::replace_linear(&mut entry.fact, fact).drop_with(self.alloc);
                    return Ok(());
                }
                idx
            }
            Err(idx) => idx,
        };
        with alloc = self.alloc { self.entries.try_insert_shift(idx, NarrowEntry { place, fact }) }.map_err(|r| {
            r.value.fact.drop_with(self.alloc);
            r.why
        })
    }

    fn kill_root(&mut self, root: LocalId) {
        self.retain(|e| e.place.root_local() != root);
    }

    #[blaze::max_complexity(O(N))]
    fn refine_with(&mut self, delta: &NarrowMap<'a, 's>) -> Result<(), AllocFailure> {
        if delta.entries.is_empty() {
            return Ok(());
        }
        let mut merged = NarrowMap::new_in(self.alloc);
        let mut old = self.entries.iter().peekable();
        let mut updates = delta.entries.iter().peekable();
        while let (Some(&o), Some(&d)) = (old.peek(), updates.peek()) {
            match o.place.cmp(&d.place) {
                core::cmp::Ordering::Less => {
                    merged.append_cloned(o)?;
                    let _ = old.next();
                }
                core::cmp::Ordering::Greater => {
                    merged.append_cloned(d)?;
                    let _ = updates.next();
                }
                core::cmp::Ordering::Equal => {
                    merged.append(d.place, meet_facts(&o.fact, &d.fact, self.alloc)?)?;
                    let _ = old.next();
                    let _ = updates.next();
                }
            }
        }
        for entry in old.chain(updates) {
            merged.append_cloned(entry)?;
        }
        *self = merged;
        Ok(())
    }
}

/// Saved branch state for an active `if cond { then } [else { else_ }]`.
struct IfBranchFrame<'a, 's> {
    /// Active environment entering the `else` branch (pre-`if` refined by `when_false(cond)`).
    else_entry: NarrowMap<'a, 's>,
    /// Active environment exiting the `then` branch (populated when switching to `else`).
    then_exit: Option<NarrowMap<'a, 's>>,
    /// Whether the `then` branch diverged (`!`).
    then_diverges: bool,
}

/// Unknown writes also invalidate places first discovered *after* the write, when
/// extracting conditions. A log of only previously registered roots cannot do that.
#[derive(Clone, Copy)]
struct KillMark {
    locals: usize,
    aliases: u64,
}

/// Saved state across the RHS of a short-circuit `&&` / `||` expression.
struct ShortCircuitFrame<'a, 's> {
    /// Environment before evaluating the RHS.
    pre_rhs: NarrowMap<'a, 's>,
    /// Index into `NarrowEnv::kills` at entry to RHS so any mutation inside RHS still kills `pre_rhs`.
    kills_mark: KillMark,
}

/// Saved state across a lexical block `{ ... }`.
struct BlockFrame<'a, 's> {
    /// Environment before entering the block.
    pre_block: NarrowMap<'a, 's>,
    /// Index into `NarrowEnv::kills` at block entry so mutations inside the block remain killed.
    kills_mark: KillMark,
}

/// Flow-sensitive borrowck-safe narrowing environment for one function body.
pub struct NarrowEnv<'a, 's> {
    alloc: Alloc<'a>,
    places: Vec<PlaceMeta<'a, 's>>,
    active: NarrowMap<'a, 's>,
    refusals: Vec<(PlaceKey, NarrowRefusal)>,
    kills: Vec<(LocalId, KillReason)>,
    if_stack: Vec<IfBranchFrame<'a, 's>>,
    shortcircuit_stack: Vec<ShortCircuitFrame<'a, 's>>,
    block_stack: Vec<BlockFrame<'a, 's>>,
    loop_stack: Vec<BlockFrame<'a, 's>>,
    cond_kills_stack: Vec<KillMark>,
    alias_writes: u64,
}

impl Drop for NarrowEnv<'_, '_> {
    fn drop(&mut self) {
        while let Some(meta) = self.places.pop() {
            meta.domain.drop_with(self.alloc);
        }
        with alloc = self.alloc {
            self.places.clear_and_free();
            self.refusals.clear_and_free();
            self.kills.clear_and_free();
            self.if_stack.clear_and_free();
            self.shortcircuit_stack.clear_and_free();
            self.block_stack.clear_and_free();
            self.loop_stack.clear_and_free();
            self.cond_kills_stack.clear_and_free();
        }
    }
}

impl<'a, 's> NarrowEnv<'a, 's> {
    /// Creates an empty narrowing environment backed by `alloc`.
    pub fn new_in(alloc: Alloc<'a>) -> Self {
        Self {
            alloc,
            places: Vec::new(),
            active: NarrowMap::new_in(alloc),
            refusals: Vec::new(),
            kills: Vec::new(),
            if_stack: Vec::new(),
            shortcircuit_stack: Vec::new(),
            block_stack: Vec::new(),
            loop_stack: Vec::new(),
            cond_kills_stack: Vec::new(),
            alias_writes: 0,
        }
    }

    #[inline]
    fn place_index(&self, place: PlaceKey) -> Option<usize> {
        self.places.binary_search_by_key(&place, |m| m.place).ok()
    }

    /// Registers (or updates) a place's borrowck eligibility and declared type domain.
    /// Construct structural union members using this environment's allocation grant.
    pub fn register_place(
        &mut self,
        place: PlaceKey,
        eligibility: PlaceEligibility,
        #[blaze::consumes] domain: PlaceDomain<'a, 's>,
    ) -> Result<(), AllocFailure> {
        let domain = guard_linear(domain, self.alloc);
        let alloc = self.alloc;
        match self.places.binary_search_by_key(&place, |m| m.place) {
            Ok(idx) => {
                // Registration metadata is shared by every branch. No snapshot may
                // restore a proof made under the old domain or eligibility.
                let root = place.root_local();
                self.invalidate_on_assign(root)?;
                for frame in self.if_stack.iter_mut() {
                    frame.else_entry.kill_root(root);
                    if let Some(exit) = frame.then_exit.as_mut() {
                        exit.kill_root(root);
                    }
                }
                if let Some(meta) = self.places.get_mut(idx) {
                    meta.eligibility = eligibility;
                    blaze_own::replace_linear(&mut meta.domain, LinearGuard::dismiss(domain)).drop_with(alloc);
                }
            }
            Err(idx) => {
                with alloc = alloc {
                    self.places.try_insert_shift(idx, PlaceMeta { place, eligibility, domain: LinearGuard::dismiss(domain) })
                }.map_err(|r| {
                    r.value.domain.drop_with(alloc);
                    r.why
                })?;
            }
        }
        Ok(())
    }

    /// Returns `true` iff `place` has already been registered with its original declared domain.
    #[inline]
    pub fn is_registered(&self, place: PlaceKey) -> bool {
        self.place_index(place).is_some()
    }

    /// Looks up the active narrowed fact for `place`, if any.
    #[inline]
    pub fn lookup(&self, place: PlaceKey) -> Option<&NarrowFact<'a, 's>> {
        self.active.get(place)
    }

    /// Returns the narrowed single type for `place`, falling back to `fallback` if un-narrowed.
    #[inline]
    pub fn active_narrowed_ty(&self, place: PlaceKey, fallback: Ty) -> Ty {
        self.active
            .get(place)
            .and_then(NarrowFact::single_ty)
            .unwrap_or(fallback)
    }

    /// Returns all recorded soundness refusals (e.g. interior-mutability `Cell`/`RefCell`).
    #[inline]
    pub fn refusals(&self) -> &[(PlaceKey, NarrowRefusal)] {
        self.refusals.as_slice()
    }

    /// Returns all recorded kill-set invalidations (reassignment, `&mut` borrow, move, loop).
    #[inline]
    pub fn kills(&self) -> &[(LocalId, KillReason)] {
        self.kills.as_slice()
    }

    /// Attempts to narrow `place` directly, enforcing borrowck & interior-mutability eligibility.
    /// Allocate any residual union members with this environment's grant.
    pub fn try_narrow_place(
        &mut self,
        place: PlaceKey,
        #[blaze::consumes] fact: NarrowFact<'a, 's>,
    ) -> Result<(), NarrowRefusal> {
        let fact = guard_linear(fact, self.alloc);
        let alloc = self.alloc;
        let failure = |cause: AllocFailure| NarrowRefusal::Allocation(cause.into());
        let Some(meta) = self.place_index(place).and_then(|idx| self.places.get(idx)) else {
            with alloc = alloc { self.refusals.try_push((place, NarrowRefusal::UnknownPlace)) }.map_err(|r| failure(r.why))?;
            return Err(NarrowRefusal::UnknownPlace);
        };
        if let Err(refusal) = meta.eligibility.check() {
            with alloc = alloc { self.refusals.try_push((place, refusal)) }.map_err(|r| failure(r.why))?;
            return Err(refusal);
        }
        if !meta.domain.accepts(&fact) {
            with alloc = alloc { self.refusals.try_push((place, NarrowRefusal::IncompatibleNarrowing)) }.map_err(|r| failure(r.why))?;
            return Err(NarrowRefusal::IncompatibleNarrowing);
        }
        if meta.domain.covers_whole_domain(&fact) {
            return Ok(());
        }
        if let Some(existing) = self.active.get(place) {
            return meet_facts(existing, &fact, alloc)
                .and_then(|merged| self.active.set(place, merged))
                .map_err(failure);
        }
        self.active.set(place, LinearGuard::dismiss(fact)).map_err(failure)
    }

    /// Kill-set invalidation: immediately clears `local` AND all projections rooted at `local`.
    pub fn kill_local(&mut self, local: LocalId, reason: KillReason) -> Result<(), AllocFailure> {
        with alloc = self.alloc { self.kills.try_push((local, reason)) }.map_err(|r| r.why)?;
        self.active.kill_root(local);
        Ok(())
    }

    /// Invalidates all narrowings rooted at `local` due to reassignment (`x = ...`).
    #[inline]
    pub fn invalidate_on_assign(&mut self, local: LocalId) -> Result<(), AllocFailure> {
        self.kill_local(local, KillReason::Reassignment)?;
        Ok(())
    }

    /// Invalidates all narrowings rooted at `local` due to `&mut x` / `&out x` borrow.
    #[inline]
    pub fn invalidate_on_mut_borrow(&mut self, local: LocalId) -> Result<(), AllocFailure> {
        self.kill_local(local, KillReason::MutBorrow)?;
        Ok(())
    }

    /// Invalidates all narrowings rooted at `local` due to a move.
    #[inline]
    pub fn invalidate_on_move(&mut self, local: LocalId) -> Result<(), AllocFailure> {
        self.kill_local(local, KillReason::Move)?;
        Ok(())
    }

    /// Records the kill-set watermark before evaluating an `if` condition or `&&`/`||` LHS so
    /// any mutation performed inside the condition (`if x.is_some() && { x = None; true }`)
    /// strips stale narrowings from the branch deltas.
    #[inline]
    pub fn begin_cond(&mut self) -> Result<(), AllocFailure> {
        let mark = self.kill_mark();
        with alloc = self.alloc { self.cond_kills_stack.try_push(mark) }.map_err(|r| r.why)?;
        Ok(())
    }

    fn kill_mark(&self) -> KillMark {
        KillMark { locals: self.kills.len(), aliases: self.alias_writes }
    }

    pub(super) fn invalidate_aliases(&mut self) {
        self.active.clear();
        self.alias_writes = self.alias_writes.saturating_add(1);
    }

    fn strip_kills(&self, mark: KillMark, map: &mut NarrowMap<'a, 's>) -> Result<(), AllocFailure> {
        if mark.aliases != self.alias_writes || mark.aliases == u64::MAX {
            map.clear();
            return Ok(());
        }
        if map.entries.is_empty() || mark.locals == self.kills.len() {
            return Ok(());
        }
        let Some(killed) = self.kills.get(mark.locals..) else {
            map.clear();
            return Ok(());
        };
        if let [(root, _)] = killed {
            map.kill_root(*root);
            return Ok(());
        }
        let mut roots = blaze_hash::HashSet::new_in(self.alloc);
        roots.try_reserve(killed.len())?;
        for &(local, _) in killed {
            roots.insert(local);
        }
        map.retain(|e| !roots.contains(&e.place.root_local()));
        Ok(())
    }

    /// Enters a loop body: drops narrowings on mutable owned locals (which could be reassigned on
    /// a later iteration) while soundly preserving immutable-local and freeze-`&T` narrowings,
    /// and saves a loop-exit frame for `break` joining.
    pub fn enter_loop(&mut self) -> Result<(), AllocFailure> {
        with alloc = self.alloc { self.loop_stack.try_reserve(1) }?;
        let mut to_kill = crate::scratch_vec::<LocalId>(self.alloc);
        for entry in self.active.entries.iter() {
            let survives = self
                .place_index(entry.place)
                .and_then(|i| self.places.get(i))
                .is_some_and(|meta| meta.eligibility.survives_loop_backedge());
            if !survives {
                with alloc = self.alloc { to_kill.try_push(entry.place.root_local()) }.map_err(|r| r.why)?;
            }
        }
        if !to_kill.is_empty() {
            to_kill.sort_unstable();
            to_kill.dedup();
            with alloc = self.alloc { self.kills.try_reserve(to_kill.len()) }?;
            self.active.retain(|e| to_kill.binary_search(&e.place.root_local()).is_err());
            for &local in to_kill.iter() {
                with alloc = self.alloc { self.kills.try_push((local, KillReason::LoopBackedge)) }.map_err(|r| r.why)?;
            }
        }
        let pre_block = self.active.clone_in(self.alloc)?;
        let kills_mark = self.kill_mark();
        with alloc = self.alloc { self.loop_stack.try_push(BlockFrame { pre_block, kills_mark }) }.map_err(|r| r.why)?;
        Ok(())
    }

    /// Exits a loop body: when the loop can `break` (`may_break == true`), restores the pre-loop
    /// environment minus any locals killed inside the loop so post-`break` guard clauses inside
    /// the loop body never leak past the loop.
    pub fn exit_loop(&mut self, may_break: bool) -> Result<(), AllocFailure> {
        let Some(mut frame) = self.loop_stack.pop() else {
            return Ok(());
        };
        if !may_break {
            self.active = NarrowMap::new_in(self.alloc);
            return Ok(());
        }
        self.strip_kills(frame.kills_mark, &mut frame.pre_block)?;
        self.active = frame.pre_block;
        Ok(())
    }

    /// Enters the `then` branch of `if cond { then } [else { else_ }]`.
    ///
    /// Applies positive narrowings (`when_true(cond)`) to `self.active` and saves complement
    /// narrowings (`when_false(cond)`) on the `if` stack for `else` or guard-clause exit.
    /// Any local killed during `cond` evaluation (since [`Self::begin_cond`]) is stripped from
    /// both `then` and `else` deltas.
    pub fn enter_if_then(&mut self, arena: &CondArena<'s>, cond: CondId) -> Result<(), AllocFailure> {
        with alloc = self.alloc { self.if_stack.try_reserve(1) }?;
        let cond_kills_mark = self.cond_kills_stack.pop();
        let base = self.active.clone_in(self.alloc)?;
        let mut fuel = MAX_COND_STEPS;
        let (mut then_delta, mut else_delta) = self.eval_cond_in(&base, arena, cond, 0, &mut fuel)?;
        if let Some(mark) = cond_kills_mark {
            self.strip_kills(mark, &mut then_delta)?;
            self.strip_kills(mark, &mut else_delta)?;
        }
        let mut else_entry = base;
        Self::apply_delta_with(&self.places, &mut else_entry, &else_delta)?;
        Self::apply_delta_with(&self.places, &mut self.active, &then_delta)?;
        with alloc = self.alloc { self.if_stack.try_push(IfBranchFrame {
            else_entry,
            then_exit: None,
            then_diverges: false,
        }) }.map_err(|r| r.why)?;
        Ok(())
    }

    /// Finishes the `then` branch and switches `self.active` to the complement-narrowed `else`
    /// branch.
    pub fn switch_to_else(&mut self, then_diverges: bool) {
        let Some(frame) = self.if_stack.last_mut() else {
            return;
        };
        let else_entry = core::mem::replace(&mut frame.else_entry, NarrowMap::new_in(self.alloc));
        let then_exit = core::mem::replace(&mut self.active, else_entry);
        frame.then_exit = Some(then_exit);
        frame.then_diverges = then_diverges;
    }

    /// Finishes an `if cond { then }` with no `else` branch.
    ///
    /// - If `then_diverges` (`return`/`break`/`continue`/`panic!`/`!`), the **complement**
    ///   narrowing persists into the enclosing block (guard-clause narrowing!).
    /// - Otherwise, takes the exact CFG lattice intersection of `then_exit` and `else_entry` so
    ///   branch-local narrowings never leak and mutations inside `then` clear pre-`if` narrowings.
    pub fn finish_if_no_else(&mut self, then_diverges: bool) -> Result<(), AllocFailure> {
        let Some(frame) = self.if_stack.pop() else {
            return Ok(());
        };
        let then_exit = core::mem::replace(&mut self.active, NarrowMap::new_in(self.alloc));
        if then_diverges {
            self.active = frame.else_entry;
        } else {
            self.active = self.join_maps(&then_exit, &frame.else_entry)?;
        }
        Ok(())
    }

    /// Finishes an `if cond { then } else { else_ }` at the CFG join point.
    ///
    /// - If `then` diverged and `else` did not: `else`'s surviving narrowings persist.
    /// - If `else` diverged and `then` did not: `then`'s surviving narrowings persist.
    /// - If neither diverged: exact CFG lattice intersection of `then_exit` and `else_exit`.
    pub fn finish_if_with_else(&mut self, else_diverges: bool) -> Result<(), AllocFailure> {
        let Some(frame) = self.if_stack.pop() else {
            return Ok(());
        };
        let else_exit = core::mem::replace(&mut self.active, NarrowMap::new_in(self.alloc));
        let then_exit = frame
            .then_exit
            .unwrap_or_else(|| NarrowMap::new_in(self.alloc));
        match (frame.then_diverges, else_diverges) {
            (true, true) => {
                // Both branches diverged; subsequent code is unreachable.
                self.active = NarrowMap::new_in(self.alloc);
            }
            (true, false) => {
                self.active = else_exit;
            }
            (false, true) => {
                self.active = then_exit;
            }
            (false, false) => {
                self.active = self.join_maps(&then_exit, &else_exit)?;
            }
        }
        Ok(())
    }

    /// Enters the RHS of a short-circuit `lhs && rhs` (assuming `when_true(lhs)`) or
    /// `lhs || rhs` (assuming `when_false(lhs)`).
    pub fn enter_shortcircuit_rhs(&mut self, op: BinOp, arena: &CondArena<'s>, lhs: CondId) -> Result<(), AllocFailure> {
        with alloc = self.alloc { self.shortcircuit_stack.try_reserve(1) }?;
        let lhs_kills_mark = self.cond_kills_stack.pop();
        let pre_rhs = self.active.clone_in(self.alloc)?;
        let kills_mark = self.kill_mark();
        let mut fuel = MAX_COND_STEPS;
        let (mut when_true, mut when_false) = self.eval_cond_in(&pre_rhs, arena, lhs, 0, &mut fuel)?;
        if let Some(mark) = lhs_kills_mark {
            self.strip_kills(mark, &mut when_true)?;
            self.strip_kills(mark, &mut when_false)?;
        }
        match op {
            BinOp::And => Self::apply_delta_with(&self.places, &mut self.active, &when_true)?,
            BinOp::Or => Self::apply_delta_with(&self.places, &mut self.active, &when_false)?,
            BinOp::Add
            | BinOp::Sub
            | BinOp::Mul
            | BinOp::Div
            | BinOp::Rem
            | BinOp::BitXor
            | BinOp::BitAnd
            | BinOp::BitOr
            | BinOp::Shl
            | BinOp::Shr
            | BinOp::Eq
            | BinOp::Ne
            | BinOp::Lt
            | BinOp::Le
            | BinOp::Gt
            | BinOp::Ge => {}
        }
        with alloc = self.alloc { self.shortcircuit_stack.try_push(ShortCircuitFrame { pre_rhs, kills_mark }) }.map_err(|r| r.why)?;
        Ok(())
    }

    /// Exits the RHS of `&&` / `||`, restoring the pre-RHS environment minus any locals killed
    /// while evaluating the RHS.
    pub fn exit_shortcircuit_rhs(&mut self) -> Result<(), AllocFailure> {
        let Some(mut frame) = self.shortcircuit_stack.pop() else {
            return Ok(());
        };
        self.strip_kills(frame.kills_mark, &mut frame.pre_rhs)?;
        self.active = frame.pre_rhs;
        Ok(())
    }

    /// Saves the pre-block narrowing state before entering `{ stmts; tail }`.
    pub fn enter_block(&mut self) -> Result<(), AllocFailure> {
        let pre_block = self.active.clone_in(self.alloc)?;
        let kills_mark = self.kill_mark();
        with alloc = self.alloc { self.block_stack.try_push(BlockFrame { pre_block, kills_mark }) }.map_err(|r| r.why)?;
        Ok(())
    }

    /// Exits a block `{ stmts; tail }`.
    ///
    /// If the block had an early `break` (`may_break == true`), joins `self.active` with
    /// `pre_block` (minus any locals killed inside the block) so guard clauses occurring after a
    /// `break` never leak past the labeled block.
    pub fn exit_block(&mut self, may_break: bool) -> Result<(), AllocFailure> {
        let Some(mut frame) = self.block_stack.pop() else {
            return Ok(());
        };
        if may_break {
            self.strip_kills(frame.kills_mark, &mut frame.pre_block)?;
            let exit_env = core::mem::replace(&mut self.active, NarrowMap::new_in(self.alloc));
            self.active = self.join_maps(&exit_env, &frame.pre_block)?;
        }
        Ok(())
    }

    // ---------------------------------------------------------------------------------------------
    // Condition Evaluation (De Morgan + Short-Circuit Propagation)
    // ---------------------------------------------------------------------------------------------

    fn eval_cond_in(
        &mut self,
        base: &NarrowMap<'a, 's>,
        arena: &CondArena<'s>,
        cond: CondId,
        depth: u32,
        fuel: &mut usize,
    ) -> Result<(NarrowMap<'a, 's>, NarrowMap<'a, 's>), AllocFailure> {
        if depth >= MAX_COND_DEPTH || *fuel == 0 {
            return Ok((NarrowMap::new_in(self.alloc), NarrowMap::new_in(self.alloc)));
        }
        *fuel -= 1;
        match arena.get(cond) {
            CondNode::Unknown => Ok((NarrowMap::new_in(self.alloc), NarrowMap::new_in(self.alloc))),
            CondNode::Not(inner) => {
                let (t, f) = self.eval_cond_in(base, arena, inner, depth + 1, fuel)?;
                Ok((f, t))
            }
            CondNode::And(lhs, rhs) => {
                let (lt, lf) = self.eval_cond_in(base, arena, lhs, depth + 1, fuel)?;
                // Short-circuit: `rhs` runs only when `lhs` is true!
                let mut rhs_base = base.clone_in(self.alloc)?;
                Self::apply_delta_with(&self.places, &mut rhs_base, &lt)?;
                let (rt, rf) = self.eval_cond_in(&rhs_base, arena, rhs, depth + 1, fuel)?;

                // `when_true(a && b) = meet(lt, rt)`
                let mut both_true = lt;
                both_true.refine_with(&rt)?;

                // De Morgan: `!(a && b) == (!a || !b)` -> `when_false = join(lf, rf)`
                let either_false = self.join_maps(&lf, &rf)?;
                Ok((both_true, either_false))
            }
            CondNode::Or(lhs, rhs) => {
                let (lt, lf) = self.eval_cond_in(base, arena, lhs, depth + 1, fuel)?;
                // Short-circuit: `rhs` runs only when `lhs` is false!
                let mut rhs_base = base.clone_in(self.alloc)?;
                Self::apply_delta_with(&self.places, &mut rhs_base, &lf)?;
                let (rt, rf) = self.eval_cond_in(&rhs_base, arena, rhs, depth + 1, fuel)?;

                // `when_true(a || b) = join(lt, rt)`
                let either_true = self.join_maps(&lt, &rt)?;

                // De Morgan: `!(a || b) == (!a && !b)` -> `when_false = meet(lf, rf)`
                let mut both_false = lf;
                both_false.refine_with(&rf)?;
                Ok((either_true, both_false))
            }
            CondNode::IsType { place, target_ty } => {
                self.eval_is_type(base, place, target_ty)
            }
            CondNode::IsSome { place } => self.eval_is_option(base, place, true),
            CondNode::IsNone { place } => self.eval_is_option(base, place, false),
            CondNode::IsOk { place } => self.eval_is_result(base, place, true),
            CondNode::IsErr { place } => self.eval_is_result(base, place, false),
            CondNode::EqLiteral { place, atom } => self.eval_literal_cmp(base, place, atom, true),
            CondNode::NeLiteral { place, atom } => self.eval_literal_cmp(base, place, atom, false),
        }
    }

    fn check_eligible_place(&mut self, place: PlaceKey) -> Result<Option<&PlaceMeta<'a, 's>>, AllocFailure> {
        let Some(meta) = self.place_index(place).and_then(|idx| self.places.get(idx)) else {
            with alloc = self.alloc { self.refusals.try_push((place, NarrowRefusal::UnknownPlace)) }.map_err(|r| r.why)?;
            return Ok(None);
        };
        let eligibility = meta.eligibility;
        if let Err(refusal) = eligibility.check() {
            with alloc = self.alloc { self.refusals.try_push((place, refusal)) }.map_err(|r| r.why)?;
            return Ok(None);
        }
        Ok(Some(meta))
    }

    fn eval_is_type(
        &mut self,
        base: &NarrowMap<'a, 's>,
        place: PlaceKey,
        target_ty: Ty,
    ) -> Result<(NarrowMap<'a, 's>, NarrowMap<'a, 's>), AllocFailure> {
        let alloc = self.alloc;
        let mut when_true = NarrowMap::new_in(alloc);
        let mut when_false = NarrowMap::new_in(alloc);
        let Some(meta) = self.check_eligible_place(place)? else {
            return Ok((when_true, when_false));
        };

        // Determine current candidate member list from active narrowing or declared domain.
        let current: &[Ty] = match base.get(place) {
            Some(NarrowFact::UnionResidual(members)) => members.as_slice(),
            Some(NarrowFact::Exact(t)) => core::slice::from_ref(t),
            Some(NarrowFact::Never) => {
                when_true.set(place, NarrowFact::Never)?;
                when_false.set(place, NarrowFact::Never)?;
                return Ok((when_true, when_false));
            }
            Some(
                NarrowFact::OptionSome { .. }
                | NarrowFact::OptionNone { .. }
                | NarrowFact::ResultOk { .. }
                | NarrowFact::ResultErr { .. }
                | NarrowFact::LiteralUnion(_),
            )
            | None => match &meta.domain {
                PlaceDomain::Union(members) => members.as_slice(),
                PlaceDomain::Other(t) => core::slice::from_ref(t),
                PlaceDomain::Option { option_ty, .. } => core::slice::from_ref(option_ty),
                PlaceDomain::Result { result_ty, .. } => core::slice::from_ref(result_ty),
                PlaceDomain::LiteralUnion(_) => &[],
            },
        };

        if current.is_empty() {
            with alloc = self.alloc { self.refusals.try_push((place, NarrowRefusal::IncompatibleNarrowing)) }.map_err(|r| r.why)?;
            return Ok((when_true, when_false));
        }

        let contains_target = current.binary_search(&target_ty).is_ok();
        if contains_target {
            when_true.set(place, NarrowFact::Exact(target_ty))?;
        } else {
            when_true.set(place, NarrowFact::Never)?;
        }

        let mut residual = crate::scratch_vec::<Ty>(alloc);
        with alloc = alloc { residual.try_extend_from_iter(current.iter().copied().filter(|m| *m != target_ty)) }?;
        let complement = match residual.as_slice() {
            [] => NarrowFact::Never,
            [only] => NarrowFact::Exact(*only),
            [_, _, ..] => NarrowFact::UnionResidual(LinearGuard::dismiss(residual)),
        };
        let complement = guard_linear(complement, alloc);
        if !meta.domain.covers_whole_domain(&complement) {
            when_false.set(place, LinearGuard::dismiss(complement))?;
        }
        Ok((when_true, when_false))
    }

    fn eval_is_option(
        &mut self,
        _base: &NarrowMap<'a, 's>,
        place: PlaceKey,
        positive_is_some: bool,
    ) -> Result<(NarrowMap<'a, 's>, NarrowMap<'a, 's>), AllocFailure> {
        let alloc = self.alloc;
        let mut when_true = NarrowMap::new_in(alloc);
        let mut when_false = NarrowMap::new_in(alloc);
        let Some(meta) = self.check_eligible_place(place)? else {
            return Ok((when_true, when_false));
        };
        let PlaceDomain::Option { option_ty, inner_ty } = meta.domain else {
            with alloc = self.alloc { self.refusals.try_push((place, NarrowRefusal::IncompatibleNarrowing)) }.map_err(|r| r.why)?;
            return Ok((when_true, when_false));
        };
        let (some, none) = if positive_is_some {
            (&mut when_true, &mut when_false)
        } else {
            (&mut when_false, &mut when_true)
        };
        some.set(place, NarrowFact::OptionSome { option_ty, inner_ty })?;
        none.set(place, NarrowFact::OptionNone { option_ty })?;
        Ok((when_true, when_false))
    }

    fn eval_is_result(
        &mut self,
        _base: &NarrowMap<'a, 's>,
        place: PlaceKey,
        positive_is_ok: bool,
    ) -> Result<(NarrowMap<'a, 's>, NarrowMap<'a, 's>), AllocFailure> {
        let alloc = self.alloc;
        let mut when_true = NarrowMap::new_in(alloc);
        let mut when_false = NarrowMap::new_in(alloc);
        let Some(meta) = self.check_eligible_place(place)? else {
            return Ok((when_true, when_false));
        };
        let PlaceDomain::Result { result_ty, ok_ty, err_ty } = meta.domain else {
            with alloc = self.alloc { self.refusals.try_push((place, NarrowRefusal::IncompatibleNarrowing)) }.map_err(|r| r.why)?;
            return Ok((when_true, when_false));
        };
        let (ok, err) = if positive_is_ok {
            (&mut when_true, &mut when_false)
        } else {
            (&mut when_false, &mut when_true)
        };
        ok.set(place, NarrowFact::ResultOk { result_ty, ok_ty, err_ty })?;
        err.set(place, NarrowFact::ResultErr { result_ty, ok_ty, err_ty })?;
        Ok((when_true, when_false))
    }

    fn eval_literal_cmp(
        &mut self,
        base: &NarrowMap<'a, 's>,
        place: PlaceKey,
        atom: LiteralAtom<'s>,
        is_eq: bool,
    ) -> Result<(NarrowMap<'a, 's>, NarrowMap<'a, 's>), AllocFailure> {
        let alloc = self.alloc;
        let mut when_true = NarrowMap::new_in(alloc);
        let mut when_false = NarrowMap::new_in(alloc);
        let Some(meta) = self.check_eligible_place(place)? else {
            return Ok((when_true, when_false));
        };

        let current_set = match base.get(place) {
            Some(NarrowFact::LiteralUnion(set)) => set.clone_in(alloc),
            Some(NarrowFact::Never) => {
                when_true.set(place, NarrowFact::Never)?;
                when_false.set(place, NarrowFact::Never)?;
                return Ok((when_true, when_false));
            }
            Some(
                NarrowFact::Exact(_)
                | NarrowFact::UnionResidual(_)
                | NarrowFact::OptionSome { .. }
                | NarrowFact::OptionNone { .. }
                | NarrowFact::ResultOk { .. }
                | NarrowFact::ResultErr { .. },
            )
            | None => match &meta.domain {
                PlaceDomain::LiteralUnion(set) => set.clone_in(alloc),
                PlaceDomain::Union(_)
                | PlaceDomain::Option { .. }
                | PlaceDomain::Result { .. }
                | PlaceDomain::Other(_) => {
                    with alloc = self.alloc { self.refusals.try_push((place, NarrowRefusal::IncompatibleNarrowing)) }.map_err(|r| r.why)?;
                    return Ok((when_true, when_false));
                }
            },
        };

        let eq_fact = if current_set.contains(atom) {
            NarrowFact::LiteralUnion(LiteralUnionSet::singleton(atom, alloc))
        } else {
            NarrowFact::Never
        };
        let (equal, other) = if is_eq {
            (&mut when_true, &mut when_false)
        } else {
            (&mut when_false, &mut when_true)
        };
        equal.set(place, eq_fact)?;
        let remaining = current_set.subtract_atom(atom, alloc);
        let ne_fact = if remaining.is_empty() {
            NarrowFact::Never
        } else {
            NarrowFact::LiteralUnion(remaining)
        };

        let ne_fact = guard_linear(ne_fact, alloc);
        if !meta.domain.covers_whole_domain(&ne_fact) {
            other.set(place, LinearGuard::dismiss(ne_fact))?;
        }
        Ok((when_true, when_false))
    }

    fn apply_delta_with(
        places: &[PlaceMeta<'a, 's>],
        target: &mut NarrowMap<'a, 's>,
        delta: &NarrowMap<'a, 's>,
    ) -> Result<(), AllocFailure> {
        target.refine_with(delta)?;
        // Normalize away any fact that widened back to the place's entire declared domain in one O(E log P) pass.
        target.retain(|entry| {
            !places
                .binary_search_by_key(&entry.place, |m| m.place)
                .ok()
                .and_then(|idx| places.get(idx))
                .is_some_and(|meta| meta.domain.covers_whole_domain(&entry.fact))
        });
        Ok(())
    }

    /// Exact CFG join-point lattice intersection of two branch environments.
    ///
    /// A place survives in the joined environment ONLY if it is narrowed in BOTH `lhs` and `rhs`,
    /// and the lattice join `fact_lhs ∨ fact_rhs` stays strictly narrower than the place's
    /// declared domain. Runs in O(|lhs| + |rhs|) sorted merge.
    fn join_maps(&self, lhs: &NarrowMap<'a, 's>, rhs: &NarrowMap<'a, 's>) -> Result<NarrowMap<'a, 's>, AllocFailure> {
        let mut joined = NarrowMap::new_in(self.alloc);
        let (mut i, mut j) = (0usize, 0usize);
        while let (Some(le), Some(re)) = (lhs.entries.get(i), rhs.entries.get(j)) {
            match le.place.cmp(&re.place) {
                core::cmp::Ordering::Less => i += 1,
                core::cmp::Ordering::Greater => j += 1,
                core::cmp::Ordering::Equal => {
                    if let Some(merged) = join_facts(&le.fact, &re.fact, self.alloc)? {
                        let covers_all = self
                            .place_index(le.place)
                            .and_then(|idx| self.places.get(idx))
                            .is_some_and(|meta| meta.domain.covers_whole_domain(&merged));
                        if !covers_all {
                            joined.append(le.place, merged)?;
                        } else {
                            merged.drop_with(self.alloc);
                        }
                    }
                    i += 1;
                    j += 1;
                }
            }
        }
        Ok(joined)
    }
}

fn guard_linear<'a, T: DropWith<Alloc<'a>>>(#[blaze::consumes] value: T, alloc: Alloc<'a>) -> LinearGuard<T, impl FnOnce(T) + 'a> {
    LinearGuard::new(value, move |item: T| item.drop_with(alloc))
}

/// Lattice meet (`a ∧ b`, conjunction) of two [`NarrowFact`]s for the same place.
fn meet_facts<'a, 's>(
    a: &NarrowFact<'_, 's>,
    b: &NarrowFact<'_, 's>,
    alloc: Alloc<'a>,
) -> Result<NarrowFact<'a, 's>, AllocFailure> {
    Ok(match (a, b) {
        (
            NarrowFact::Never,
            NarrowFact::Exact(_)
            | NarrowFact::UnionResidual(_)
            | NarrowFact::OptionSome { .. }
            | NarrowFact::OptionNone { .. }
            | NarrowFact::ResultOk { .. }
            | NarrowFact::ResultErr { .. }
            | NarrowFact::LiteralUnion(_)
            | NarrowFact::Never,
        )
        | (
            NarrowFact::Exact(_)
            | NarrowFact::UnionResidual(_)
            | NarrowFact::OptionSome { .. }
            | NarrowFact::OptionNone { .. }
            | NarrowFact::ResultOk { .. }
            | NarrowFact::ResultErr { .. }
            | NarrowFact::LiteralUnion(_),
            NarrowFact::Never,
        ) => NarrowFact::Never,
        (NarrowFact::Exact(t1), NarrowFact::Exact(t2)) => {
            if *t1 == *t2 { NarrowFact::Exact(*t1) } else { NarrowFact::Never }
        }
        (NarrowFact::Exact(t), NarrowFact::UnionResidual(rem))
        | (NarrowFact::UnionResidual(rem), NarrowFact::Exact(t)) => {
            if rem.binary_search(t).is_ok() { NarrowFact::Exact(*t) } else { NarrowFact::Never }
        }
        (NarrowFact::UnionResidual(m1), NarrowFact::UnionResidual(m2)) => {
            let mut inter = crate::scratch_vec::<Ty>(alloc);
            let (mut i, mut j) = (0usize, 0usize);
            while let (Some(&t1), Some(&t2)) = (m1.get(i), m2.get(j)) {
                match t1.cmp(&t2) {
                    core::cmp::Ordering::Less => i += 1,
                    core::cmp::Ordering::Greater => j += 1,
                    core::cmp::Ordering::Equal => {
                        with alloc = alloc { inter.try_push(t1) }.map_err(|r| r.why)?;
                        i += 1;
                        j += 1;
                    }
                }
            }
            return Ok(match inter.as_slice() {
                [] => NarrowFact::Never,
                [only] => NarrowFact::Exact(*only),
                [_, _, ..] => NarrowFact::UnionResidual(LinearGuard::dismiss(inter)),
            });
        }
        (
            NarrowFact::OptionSome { option_ty: o1, inner_ty: i1 },
            NarrowFact::OptionSome { option_ty: o2, inner_ty: i2 },
        ) => {
            if *o1 == *o2 && *i1 == *i2 {
                NarrowFact::OptionSome { option_ty: *o1, inner_ty: *i1 }
            } else {
                NarrowFact::Never
            }
        }
        (NarrowFact::OptionNone { option_ty: o1 }, NarrowFact::OptionNone { option_ty: o2 }) => {
            if *o1 == *o2 { NarrowFact::OptionNone { option_ty: *o1 } } else { NarrowFact::Never }
        }
        (
            NarrowFact::ResultOk { result_ty: r1, ok_ty: o1, err_ty: e1 },
            NarrowFact::ResultOk { result_ty: r2, ok_ty: o2, err_ty: e2 },
        ) => {
            if *r1 == *r2 && *o1 == *o2 && *e1 == *e2 {
                NarrowFact::ResultOk { result_ty: *r1, ok_ty: *o1, err_ty: *e1 }
            } else {
                NarrowFact::Never
            }
        }
        (
            NarrowFact::ResultErr { result_ty: r1, ok_ty: o1, err_ty: e1 },
            NarrowFact::ResultErr { result_ty: r2, ok_ty: o2, err_ty: e2 },
        ) => {
            if *r1 == *r2 && *o1 == *o2 && *e1 == *e2 {
                NarrowFact::ResultErr { result_ty: *r1, ok_ty: *o1, err_ty: *e1 }
            } else {
                NarrowFact::Never
            }
        }
        (NarrowFact::LiteralUnion(s1), NarrowFact::LiteralUnion(s2)) => {
            let inter = s1.intersect(s2, alloc);
            return Ok(if inter.is_empty() { NarrowFact::Never } else { NarrowFact::LiteralUnion(inter) });
        }
        (
            NarrowFact::Exact(_)
            | NarrowFact::UnionResidual(_)
            | NarrowFact::OptionSome { .. }
            | NarrowFact::OptionNone { .. }
            | NarrowFact::ResultOk { .. }
            | NarrowFact::ResultErr { .. }
            | NarrowFact::LiteralUnion(_),
            NarrowFact::Exact(_)
            | NarrowFact::UnionResidual(_)
            | NarrowFact::OptionSome { .. }
            | NarrowFact::OptionNone { .. }
            | NarrowFact::ResultOk { .. }
            | NarrowFact::ResultErr { .. }
            | NarrowFact::LiteralUnion(_),
        ) => NarrowFact::Never,
    })
}

/// Lattice join (`a ∨ b`, disjunction / CFG merge) of two [`NarrowFact`]s for the same place.
///
/// Returns `None` when the join widens all the way back to the un-narrowed original type.
fn join_facts<'a, 'b, 's>(
    a: &NarrowFact<'b, 's>,
    b: &NarrowFact<'b, 's>,
    alloc: Alloc<'a>,
) -> Result<Option<NarrowFact<'a, 's>>, AllocFailure> {
    Ok(match (a, b) {
        (NarrowFact::Never, other) | (other, NarrowFact::Never) => return other.clone_in(alloc).map(Some),
        (NarrowFact::Exact(t1), NarrowFact::Exact(t2)) => {
            if *t1 == *t2 {
                Some(NarrowFact::Exact(*t1))
            } else {
                let mut merged = crate::scratch_vec::<Ty>(alloc);
                if *t1 < *t2 {
                    with alloc = alloc { merged.try_push(*t1) }.map_err(|r| r.why)?;
                    with alloc = alloc { merged.try_push(*t2) }.map_err(|r| r.why)?;
                } else {
                    with alloc = alloc { merged.try_push(*t2) }.map_err(|r| r.why)?;
                    with alloc = alloc { merged.try_push(*t1) }.map_err(|r| r.why)?;
                }
                Some(NarrowFact::UnionResidual(LinearGuard::dismiss(merged)))
            }
        }
        (NarrowFact::Exact(t), NarrowFact::UnionResidual(rem))
        | (NarrowFact::UnionResidual(rem), NarrowFact::Exact(t)) => {
            match rem.binary_search(t) {
                Ok(_) => {
                    let mut merged = crate::scratch_vec::<Ty>(alloc);
                    with alloc = alloc { merged.try_extend_from_slice(rem.as_slice()) }?;
                    Some(NarrowFact::UnionResidual(LinearGuard::dismiss(merged)))
                }
                Err(pos) => {
                    let mut merged = crate::scratch_vec::<Ty>(alloc);
                    if let Some(head) = rem.get(..pos) {
                        with alloc = alloc { merged.try_extend_from_slice(head) }?;
                    }
                    with alloc = alloc { merged.try_push(*t) }.map_err(|r| r.why)?;
                    if let Some(tail) = rem.get(pos..) {
                        with alloc = alloc { merged.try_extend_from_slice(tail) }?;
                    }
                    Some(NarrowFact::UnionResidual(LinearGuard::dismiss(merged)))
                }
            }
        }
        (NarrowFact::UnionResidual(m1), NarrowFact::UnionResidual(m2)) => {
            let mut merged = crate::scratch_vec::<Ty>(alloc);
            let (mut i, mut j) = (0usize, 0usize);
            while let (Some(&t1), Some(&t2)) = (m1.get(i), m2.get(j)) {
                match t1.cmp(&t2) {
                    core::cmp::Ordering::Less => {
                        with alloc = alloc { merged.try_push(t1) }.map_err(|r| r.why)?;
                        i += 1;
                    }
                    core::cmp::Ordering::Greater => {
                        with alloc = alloc { merged.try_push(t2) }.map_err(|r| r.why)?;
                        j += 1;
                    }
                    core::cmp::Ordering::Equal => {
                        with alloc = alloc { merged.try_push(t1) }.map_err(|r| r.why)?;
                        i += 1;
                        j += 1;
                    }
                }
            }
            if let Some(rest) = m1.get(i..) {
                with alloc = alloc { merged.try_extend_from_slice(rest) }?;
            }
            if let Some(rest) = m2.get(j..) {
                with alloc = alloc { merged.try_extend_from_slice(rest) }?;
            }
            Some(NarrowFact::UnionResidual(LinearGuard::dismiss(merged)))
        }
        (
            NarrowFact::OptionSome { option_ty: o1, inner_ty: i1 },
            NarrowFact::OptionSome { option_ty: o2, inner_ty: i2 },
        ) if *o1 == *o2 && *i1 == *i2 => {
            Some(NarrowFact::OptionSome { option_ty: *o1, inner_ty: *i1 })
        }
        (NarrowFact::OptionNone { option_ty: o1 }, NarrowFact::OptionNone { option_ty: o2 })
            if *o1 == *o2 =>
        {
            Some(NarrowFact::OptionNone { option_ty: *o1 })
        }
        (
            NarrowFact::ResultOk { result_ty: r1, ok_ty: o1, err_ty: e1 },
            NarrowFact::ResultOk { result_ty: r2, ok_ty: o2, err_ty: e2 },
        ) if *r1 == *r2 && *o1 == *o2 && *e1 == *e2 => {
            Some(NarrowFact::ResultOk { result_ty: *r1, ok_ty: *o1, err_ty: *e1 })
        }
        (
            NarrowFact::ResultErr { result_ty: r1, ok_ty: o1, err_ty: e1 },
            NarrowFact::ResultErr { result_ty: r2, ok_ty: o2, err_ty: e2 },
        ) if *r1 == *r2 && *o1 == *o2 && *e1 == *e2 => {
            Some(NarrowFact::ResultErr { result_ty: *r1, ok_ty: *o1, err_ty: *e1 })
        }
        (NarrowFact::LiteralUnion(s1), NarrowFact::LiteralUnion(s2)) => {
            s1.union(s2, alloc).ok().map(NarrowFact::LiteralUnion)
        }
        (
            NarrowFact::Exact(_)
            | NarrowFact::UnionResidual(_)
            | NarrowFact::OptionSome { .. }
            | NarrowFact::OptionNone { .. }
            | NarrowFact::ResultOk { .. }
            | NarrowFact::ResultErr { .. }
            | NarrowFact::LiteralUnion(_),
            NarrowFact::Exact(_)
            | NarrowFact::UnionResidual(_)
            | NarrowFact::OptionSome { .. }
            | NarrowFact::OptionNone { .. }
            | NarrowFact::ResultOk { .. }
            | NarrowFact::ResultErr { .. }
            | NarrowFact::LiteralUnion(_),
        ) => None,
    })
}

// =================================================================================================
// Live `Machine` Wiring (rules/control.rs, rules/op.rs, rules/block.rs, rules/method.rs)
// =================================================================================================

impl<'a, W: World, C: TypeCtx> Machine<'_, '_, '_, 'a, W, C> {
    /// Marks the start of evaluating an `if` condition or `&&`/`||` LHS (`rules/control.rs`, `rules/op.rs`).
    pub(crate) fn smartcast_begin_cond(&mut self) -> Result<(), Stop> {
        if self.body.blaze_edition.is_none() || self.mode != blaze_zir::FnMode::Exec {
            return Ok(());
        }
        self.smartcast_env.begin_cond().map_err(table_alloc)?;
        Ok(())
    }

    /// Enters the `then` branch of `if cond { then } [else { else_ }]` (`rules/control.rs`).
    pub(crate) fn smartcast_enter_if_then(&mut self, cond: ExprId) -> Result<(), Stop> {
        if self.body.blaze_edition.is_none() || self.mode != blaze_zir::FnMode::Exec {
            return Ok(());
        }
        let mut arena = crate::zir::Guarded::new(CondArena::new(), self.alloc);
        let root = self.extract_smartcast_cond(cond, arena.value_mut(), 0)?;
        self.smartcast_env.enter_if_then(&arena, root).map_err(table_alloc)?;
        Ok(())
    }

    /// Switches from `then` to the complement-narrowed `else` branch (`rules/control.rs`).
    pub(crate) fn smartcast_switch_to_else(&mut self, then_diverges: bool) {
        if self.body.blaze_edition.is_none() || self.mode != blaze_zir::FnMode::Exec {
            return;
        }
        self.smartcast_env.switch_to_else(then_diverges);
    }

    /// Completes an `if` with no `else`, propagating complement narrowings when `then` diverged
    /// (`rules/control.rs`).
    pub(crate) fn smartcast_finish_if_no_else(&mut self, then_diverges: bool) -> Result<(), Stop> {
        if self.body.blaze_edition.is_none() || self.mode != blaze_zir::FnMode::Exec {
            return Ok(());
        }
        self.smartcast_env.finish_if_no_else(then_diverges).map_err(table_alloc)?;
        Ok(())
    }

    /// Completes an `if/else` at the CFG join point (`rules/control.rs`).
    pub(crate) fn smartcast_finish_if_with_else(&mut self, else_diverges: bool) -> Result<(), Stop> {
        if self.body.blaze_edition.is_none() || self.mode != blaze_zir::FnMode::Exec {
            return Ok(());
        }
        self.smartcast_env.finish_if_with_else(else_diverges).map_err(table_alloc)?;
        Ok(())
    }

    /// Enters a loop body, clearing mutable-local narrowings and saving a loop-exit frame (`rules/control.rs`).
    pub(crate) fn smartcast_enter_loop(&mut self) -> Result<(), Stop> {
        if self.body.blaze_edition.is_none() || self.mode != blaze_zir::FnMode::Exec {
            return Ok(());
        }
        self.smartcast_env.enter_loop().map_err(table_alloc)?;
        Ok(())
    }

    /// Exits a loop body, restoring pre-loop narrowings minus loop kills when `may_break` (`rules/control.rs`).
    pub(crate) fn smartcast_exit_loop(&mut self, may_break: bool) -> Result<(), Stop> {
        if self.body.blaze_edition.is_none() || self.mode != blaze_zir::FnMode::Exec {
            return Ok(());
        }
        self.smartcast_env.exit_loop(may_break).map_err(table_alloc)?;
        Ok(())
    }

    /// Enters the RHS of a short-circuit `&&` or `||` (`rules/op.rs`).
    pub(crate) fn smartcast_enter_shortcircuit_rhs(&mut self, op: BinOp, lhs: ExprId) -> Result<(), Stop> {
        if self.body.blaze_edition.is_none() || self.mode != blaze_zir::FnMode::Exec {
            return Ok(());
        }
        let mut arena = crate::zir::Guarded::new(CondArena::new(), self.alloc);
        let lhs_cond = self.extract_smartcast_cond(lhs, arena.value_mut(), 0)?;
        self.smartcast_env.enter_shortcircuit_rhs(op, &arena, lhs_cond).map_err(table_alloc)?;
        Ok(())
    }

    /// Exits the RHS of a short-circuit `&&` or `||` (`rules/op.rs`).
    pub(crate) fn smartcast_exit_shortcircuit_rhs(&mut self) -> Result<(), Stop> {
        if self.body.blaze_edition.is_none() || self.mode != blaze_zir::FnMode::Exec {
            return Ok(());
        }
        self.smartcast_env.exit_shortcircuit_rhs().map_err(table_alloc)?;
        Ok(())
    }

    /// Saves smartcast scope before a block (`rules/block.rs`).
    pub(crate) fn smartcast_enter_block(&mut self) -> Result<(), Stop> {
        if self.body.blaze_edition.is_none() || self.mode != blaze_zir::FnMode::Exec {
            return Ok(());
        }
        self.smartcast_env.enter_block().map_err(table_alloc)?;
        Ok(())
    }

    /// Restores/joins smartcast scope on block exit (`rules/block.rs`).
    pub(crate) fn smartcast_exit_block(&mut self, may_break: bool) -> Result<(), Stop> {
        if self.body.blaze_edition.is_none() || self.mode != blaze_zir::FnMode::Exec {
            return Ok(());
        }
        self.smartcast_env.exit_block(may_break).map_err(table_alloc)?;
        Ok(())
    }

    /// Invalidates narrowings rooted at `lhs` on assignment or compound assignment (`rules/op.rs`).
    pub(crate) fn smartcast_on_assign(&mut self, lhs: ExprId) -> Result<(), Stop> {
        if self.body.blaze_edition.is_none() || self.mode != blaze_zir::FnMode::Exec {
            return Ok(());
        }
        if let Some(root) = self.extract_root_local(lhs)? {
            self.smartcast_env.invalidate_on_assign(root).map_err(table_alloc)?;
        } else if !matches!(self.body.expr(lhs)?, Expr::Underscore) {
            self.smartcast_env.invalidate_aliases();
        }
        Ok(())
    }

    /// Invalidates narrowings rooted at `operand` on `&mut` / `&raw mut` / `&out` borrow or `&mut self`
    /// method call (`rules/op.rs`, `rules/method.rs`).
    pub(crate) fn smartcast_on_borrow(&mut self, mutbl: Mutbl, operand: ExprId) -> Result<(), Stop> {
        if self.body.blaze_edition.is_none() || mutbl != Mutbl::Mut || self.mode != blaze_zir::FnMode::Exec {
            return Ok(());
        }
        if let Some(root) = self.extract_root_local(operand)? {
            self.smartcast_env.invalidate_on_mut_borrow(root).map_err(table_alloc)?;
        } else {
            self.smartcast_env.invalidate_aliases();
        }
        Ok(())
    }

    /// Invalidates narrowings rooted at `operand` on a by-value move (`rules/method.rs`).
    pub(crate) fn smartcast_on_move(&mut self, operand: ExprId) -> Result<(), Stop> {
        if self.body.blaze_edition.is_none() || self.mode != blaze_zir::FnMode::Exec {
            return Ok(());
        }
        if let Some(root) = self.extract_root_local(operand)? {
            self.smartcast_env.invalidate_on_move(root).map_err(table_alloc)?;
        } else {
            self.smartcast_env.invalidate_aliases();
        }
        Ok(())
    }

    fn extract_root_local(&self, mut expr: ExprId) -> Result<Option<LocalId>, Stop> {
        for _ in 0..MAX_PLACE_PEEL_DEPTH {
            match self.body.expr(expr)? {
                Expr::Local(p) => return Ok(Some(p)),
                Expr::Paren(inner) => expr = inner,
                Expr::Field { base, .. } | Expr::TupleField { base, .. } => {
                    if self.adjust.has(base) {
                        return Ok(None);
                    }
                    expr = base;
                }
                // The pointer's binding need not own the pointee. IndexMut may also
                // return a place rooted outside the indexed local.
                Expr::Index { .. }
                | Expr::Unary { op: UnOp::Deref, .. }
                | Expr::Missing
                | Expr::Lit(_)
                | Expr::Path(_)
                | Expr::Block { .. }
                | Expr::If { .. }
                | Expr::Let { .. }
                | Expr::Match { .. }
                | Expr::Loop { .. }
                | Expr::Break { .. }
                | Expr::Continue { .. }
                | Expr::Return { .. }
                | Expr::Become { .. }
                | Expr::Call { .. }
                | Expr::MethodCall { .. }
                | Expr::Unary { op: UnOp::Not | UnOp::Neg, .. }
                | Expr::Binary { .. }
                | Expr::Assign { .. }
                | Expr::AssignOp { .. }
                | Expr::Ref { .. }
                | Expr::Cast { .. }
                | Expr::Tuple { .. }
                | Expr::Array { .. }
                | Expr::Repeat { .. }
                | Expr::Struct { .. }
                | Expr::Record { .. }
                | Expr::Closure { .. }
                | Expr::FormatArgs { .. }
                | Expr::Await(_)
                | Expr::Do(_)
                | Expr::Defer(_)
                | Expr::AsyncBlock { .. }
                | Expr::Underscore
                | Expr::OffsetOf { .. }
                | Expr::RawRef { .. }
                | Expr::OutRef { .. }
                | Expr::ConstBlock { .. }
                | Expr::Asm { .. } => return Ok(None),
            }
        }
        Ok(None)
    }

    fn extract_place_key(&self, mut expr: ExprId) -> Result<Option<PlaceKey>, Stop> {
        for _ in 0..MAX_PLACE_PEEL_DEPTH {
            match self.body.expr(expr)? {
                Expr::Paren(inner) => expr = inner,
                Expr::Local(p) => return Ok(Some(PlaceKey::Local(p))),
                Expr::Field { base, name } => {
                    if self.adjust.has(base) {
                        return Ok(None);
                    }
                    let mut b = base;
                    for _ in 0..MAX_PLACE_PEEL_DEPTH {
                        if let Expr::Paren(inner) = self.body.expr(b)? {
                            b = inner;
                        } else {
                            break;
                        }
                    }
                    if let Expr::Local(root) = self.body.expr(b)? {
                        return Ok(Some(PlaceKey::Field { root, field: name }));
                    }
                    return Ok(None);
                }
                Expr::TupleField { base, index } => {
                    if self.adjust.has(base) {
                        return Ok(None);
                    }
                    let mut b = base;
                    for _ in 0..MAX_PLACE_PEEL_DEPTH {
                        if let Expr::Paren(inner) = self.body.expr(b)? {
                            b = inner;
                        } else {
                            break;
                        }
                    }
                    if let Expr::Local(root) = self.body.expr(b)? {
                        return Ok(Some(PlaceKey::TupleField { root, index }));
                    }
                    return Ok(None);
                }
                Expr::Missing
                | Expr::Lit(_)
                | Expr::Path(_)
                | Expr::Block { .. }
                | Expr::If { .. }
                | Expr::Let { .. }
                | Expr::Match { .. }
                | Expr::Loop { .. }
                | Expr::Break { .. }
                | Expr::Continue { .. }
                | Expr::Return { .. }
                | Expr::Become { .. }
                | Expr::Call { .. }
                | Expr::MethodCall { .. }
                | Expr::Unary { .. }
                | Expr::Binary { .. }
                | Expr::Assign { .. }
                | Expr::AssignOp { .. }
                | Expr::Ref { .. }
                | Expr::Cast { .. }
                | Expr::Tuple { .. }
                | Expr::Array { .. }
                | Expr::Repeat { .. }
                | Expr::Struct { .. }
                | Expr::Record { .. }
                | Expr::Index { .. }
                | Expr::Closure { .. }
                | Expr::FormatArgs { .. }
                | Expr::Await(_)
                | Expr::Do(_)
                | Expr::Defer(_)
                | Expr::AsyncBlock { .. }
                | Expr::Underscore
                | Expr::OffsetOf { .. }
                | Expr::RawRef { .. }
                | Expr::OutRef { .. }
                | Expr::ConstBlock { .. }
                | Expr::Asm { .. } => return Ok(None),
            }
        }
        Ok(None)
    }

    /// Parentheses pass the place context through. Inspect only the current
    /// continuation chain so another use of the same local remains a value read.
    fn smartcast_place_operand(&self, mut child: ExprId) -> Result<bool, Stop> {
        for frame in self.frames.iter().rev() {
            let Node::Expr(parent) = frame.node else { break };
            let expr = self.body.expr(parent)?;
            if matches!(expr, Expr::Paren(inner) if inner == child) {
                child = parent;
                continue;
            }
            return Ok(matches!(expr,
                Expr::Ref { operand, .. } | Expr::RawRef { operand, .. } | Expr::OutRef { operand }
                | Expr::Assign { lhs: operand, .. } | Expr::AssignOp { lhs: operand, .. }
                if operand == child
            ));
        }
        Ok(false)
    }

    /// Select a proven payload only at a read. Keep the storage type for
    /// explicit whole-value uses and ordinary enum operations.
    pub(super) fn smartcast_value_ty(
        &mut self,
        expr: ExprId,
        declared: Ty,
        expected: Option<Ty>,
    ) -> Result<Ty, Stop> {
        if self.smartcast_env.active.entries.is_empty() || !self.body.package_edition().allows_is_pattern_expr() {
            return Ok(declared);
        }
        let Some(place) = self.extract_place_key(expr)? else { return Ok(declared) };
        let selected = self.smartcast_env.active_narrowed_ty(place, declared);
        if selected == declared || self.smartcast_place_operand(expr)? {
            return Ok(declared);
        }
        let storage = self.ty.shallow_resolve(declared);
        let want = expected.map(|ty| self.ty.shallow_resolve(ty));
        if want == Some(storage) {
            return Ok(declared);
        }
        if matches!(self.view(storage), TyView::Union(_))
            || (want == Some(selected) && matches!(self.view(storage), TyView::Adt(..)))
        {
            return Ok(selected);
        }
        Ok(declared)
    }

    fn ensure_place_registered(&mut self, place: PlaceKey, expr: ExprId) -> Result<(), Stop> {
        if self.smartcast_env.is_registered(place) {
            return Ok(());
        }
        let root = place.root_local();
        let root_ty = self.local_ty.get(root.ix()).copied()
            .ok_or(CheckError::Malformed(Malformed::Pat(root)))?;
        let place_ty = match place {
            PlaceKey::Local(_) => root_ty,
            PlaceKey::Field { .. } | PlaceKey::TupleField { .. } => {
                self.expr_ty.get(expr.ix()).copied()
                    .ok_or(CheckError::Malformed(Malformed::Expr(expr)))?
            }
        };
        let eligibility = self.classify_place_eligibility(root, root_ty, place_ty)?;
        let domain = self.classify_place_domain(place_ty)?;
        self.smartcast_env.register_place(place, eligibility, domain).map_err(table_alloc)?;
        Ok(())
    }

    fn classify_ref_chain_eligibility(&mut self, ty: Ty) -> Result<Option<PlaceEligibility>, Stop> {
        let mut cur = ty;
        let mut saw_shared_ref = false;
        let mut terminated = false;
        for _ in 0..MAX_PLACE_PEEL_DEPTH {
            let resolved = self.try_structurally_resolve(cur)?;
            if let Some(kind) = self.ty_has_interior_mut(resolved)? {
                return Ok(Some(PlaceEligibility::InteriorMutable(kind)));
            }
            match self.view(resolved) {
                TyView::Ref(Mutbl::Mut, _) | TyView::Ptr(..) | TyView::OutRef(_) => {
                    return Ok(Some(PlaceEligibility::MutRefAliased));
                }
                TyView::Ref(Mutbl::Not, inner) => {
                    saw_shared_ref = true;
                    cur = inner;
                }
                TyView::Bool
                | TyView::Char
                | TyView::Int(_)
                | TyView::Uint(_)
                | TyView::Float(_)
                | TyView::Str
                | TyView::Never
                | TyView::Tuple(_)
                | TyView::Record(_, _)
                | TyView::Union(_)
                | TyView::Array(_, _)
                | TyView::Slice(_)
                | TyView::Pat(_, _)
                | TyView::Adt(_, _)
                | TyView::FnDef(_, _)
                | TyView::FnPtr(_, _)
                | TyView::Closure(_, _)
                | TyView::ClosureOf { .. }
                | TyView::CoroutineOf { .. }
                | TyView::Future(_, _, _)
                | TyView::Param(_)
                | TyView::Alias { .. }
                | TyView::Opaque(_, _)
                | TyView::Infer(_)
                | TyView::Error
                | TyView::ConstValue { .. }
                | TyView::ConstParam(_)
                | TyView::ConstInfer(_)
                | TyView::Dynamic(_)
                | TyView::ExTrait(_, _)
                | TyView::ExProj { .. }
                | TyView::ExAuto(_)
                | TyView::Foreign(_) => {
                    terminated = true;
                    break;
                }
            }
        }
        // Fail closed if `&`-chain exceeded `MAX_PLACE_PEEL_DEPTH` without reaching pointee.
        if !terminated {
            return Ok(Some(PlaceEligibility::MutRefAliased));
        }
        if saw_shared_ref {
            Ok(Some(PlaceEligibility::SharedRefNoInteriorMut))
        } else {
            Ok(None)
        }
    }

    fn classify_place_eligibility(
        &mut self,
        root: LocalId,
        root_ty: Ty,
        place_ty: Ty,
    ) -> Result<PlaceEligibility, Stop> {
        let root_ref = self.classify_ref_chain_eligibility(root_ty)?;
        if let Some(
            e @ (PlaceEligibility::InteriorMutable(_)
            | PlaceEligibility::MutRefAliased
            | PlaceEligibility::MutableStatic),
        ) = root_ref
        {
            return Ok(e);
        }
        let place_ref = self.classify_ref_chain_eligibility(place_ty)?;
        if let Some(
            e @ (PlaceEligibility::InteriorMutable(_)
            | PlaceEligibility::MutRefAliased
            | PlaceEligibility::MutableStatic),
        ) = place_ref
        {
            return Ok(e);
        }

        // Check binding mutability BEFORE returning `SharedRefNoInteriorMut`: a mutable local
        // holding `&Option<T>` (`let mut r: &Option<T>`) can be rebound inside a loop!
        match self.body.pat(root)? {
            Pat::Bind { ann, .. } => {
                if ann.by_ref == Some(Mutbl::Mut) {
                    return Ok(PlaceEligibility::MutRefAliased);
                }
                if ann.mutable {
                    return Ok(PlaceEligibility::UnmutatedOwnedLocal);
                }
            }
            Pat::Missing
            | Pat::Wild
            | Pat::Tuple { .. }
            | Pat::Ref { .. }
            | Pat::Lit(_)
            | Pat::NegLit(_)
            | Pat::Path(_)
            | Pat::TupleStruct { .. }
            | Pat::Struct { .. }
            | Pat::Record { .. }
            | Pat::Or { .. }
            | Pat::Slice { .. }
            | Pat::Range { .. }
            | Pat::Regex { .. } => {}
        }

        if let Some(e) = place_ref {
            return Ok(e);
        }
        if let Some(e) = root_ref {
            return Ok(e);
        }
        Ok(PlaceEligibility::ImmutableLocal)
    }

    fn classify_place_domain(&mut self, ty: Ty) -> Result<PlaceDomain<'a, 'static>, Stop> {
        let mut cur = self.try_structurally_resolve(ty)?;
        for _ in 0..MAX_PLACE_PEEL_DEPTH {
            if let TyView::Ref(Mutbl::Not, inner) = self.view(cur) {
                cur = self.try_structurally_resolve(inner)?;
            } else {
                break;
            }
        }
        match self.view(cur) {
            TyView::Union(list) => {
                let n = self.ty.list_len(list);
                let count = blaze_own::blaze_int::idx(n);
                if count > MAX_COND_STEPS {
                    return Err(CheckError::Limit(Limit::Steps).into());
                }
                let domain = with alloc = self.alloc {
                    PlaceDomain::union((0..n).map(|i| self.ty.list_get(list, i)))
                };
                Ok(domain.map_err(table_alloc)?)
            }
            TyView::Adt(k, args) => {
                let Some(adt) = self.reads.adt(k)? else {
                    return Ok(PlaceDomain::Other(cur));
                };
                if let (AdtKind::Enum, &[v0, v1]) = (adt.kind, adt.variants) {
                    if self.reads.attrs(k)?.0 & crate::world::TypeAttrs::NON_EXHAUSTIVE != 0
                        && !self.reads.same_crate(self.body.owner, k)?
                    {
                        return Ok(PlaceDomain::Other(cur));
                    }
                    let some_n = Name::of("Some");
                    let none_n = Name::of("None");
                    if (v0.name == some_n && v1.name == none_n)
                        || (v0.name == none_n && v1.name == some_n)
                    {
                        let (some_v, none_v) = if v0.name == some_n { (v0, v1) } else { (v1, v0) };
                        let some_fields = adt.checked_fields(&some_v)?;
                        let none_fields = adt.checked_fields(&none_v)?;
                        if let ([some], []) = (some_fields, none_fields) {
                            let inner_ty = self.lower(
                                adt.types,
                                some.ty,
                                Lower::Args(args),
                                Cause::Body,
                            )?;
                            return Ok(PlaceDomain::Option { option_ty: cur, inner_ty });
                        }
                    }
                    let ok_n = Name::of("Ok");
                    let err_n = Name::of("Err");
                    if (v0.name == ok_n && v1.name == err_n)
                        || (v0.name == err_n && v1.name == ok_n)
                    {
                        let (ok_v, err_v) = if v0.name == ok_n { (v0, v1) } else { (v1, v0) };
                        let ok_fields = adt.checked_fields(&ok_v)?;
                        let err_fields = adt.checked_fields(&err_v)?;
                        if let ([ok], [err]) = (ok_fields, err_fields) {
                            let ok_ty = self.lower(
                                adt.types,
                                ok.ty,
                                Lower::Args(args),
                                Cause::Body,
                            )?;
                            let err_ty = self.lower(
                                adt.types,
                                err.ty,
                                Lower::Args(args),
                                Cause::Body,
                            )?;
                            return Ok(PlaceDomain::Result { result_ty: cur, ok_ty, err_ty });
                        }
                    }
                }
                Ok(PlaceDomain::Other(cur))
            }
            TyView::Bool
            | TyView::Char
            | TyView::Int(_)
            | TyView::Uint(_)
            | TyView::Float(_)
            | TyView::Str
            | TyView::Never
            | TyView::Tuple(_)
            | TyView::Record(_, _)
            | TyView::Ref(_, _)
            | TyView::OutRef(_)
            | TyView::Ptr(_, _)
            | TyView::Array(_, _)
            | TyView::Slice(_)
            | TyView::Pat(_, _)
            | TyView::FnDef(_, _)
            | TyView::FnPtr(_, _)
            | TyView::Closure(_, _)
            | TyView::ClosureOf { .. }
            | TyView::CoroutineOf { .. }
            | TyView::Future(_, _, _)
            | TyView::Param(_)
            | TyView::Alias { .. }
            | TyView::Opaque(_, _)
            | TyView::Infer(_)
            | TyView::Error
            | TyView::ConstValue { .. }
            | TyView::ConstParam(_)
            | TyView::ConstInfer(_)
            | TyView::Dynamic(_)
            | TyView::ExTrait(_, _)
            | TyView::ExProj { .. }
            | TyView::ExAuto(_)
            | TyView::Foreign(_) => Ok(PlaceDomain::Other(cur)),
        }
    }

    /// Transitively checks whether `root_ty` contains an interior-mutability primitive
    /// (`TypeAttrs::is_interior_mut()`), failing CLOSED on unconstrained generics, opaques,
    /// trait objects, closures, foreign types, or missing ADT definitions (Rule 18).
    fn ty_has_interior_mut(&mut self, root_ty: Ty) -> Result<Option<InteriorMutKind>, Stop> {
        let mut work = crate::scratch_vec::<Ty>(self.alloc);
        // Key cycle/DAG deduplication by full instantiated `Ty` (including generic args), never
        // bare `ItemKey`, so `(Wrapper<u32>, Wrapper<Cell<u32>>)` never skips `Wrapper<Cell<u32>>`!
        let mut seen_tys = blaze_hash::HashSet::new_in(self.alloc);
        with alloc = self.alloc { work.try_push(root_ty) }.map_err(|r| table_alloc(r.why))?;
        let mut steps = 0u32;
        while let Some(cur) = work.pop() {
            steps += 1;
            if steps > MAX_INTERIOR_MUT_STEPS {
                return Ok(Some(InteriorMutKind::UnsafeCell));
            }
            let r = self.try_structurally_resolve(cur)?;
            match self.view(r) {
                TyView::Adt(k, args) => {
                    if self.reads.attrs(k)?.is_interior_mut() {
                        return Ok(Some(InteriorMutKind::UnsafeCell));
                    }
                    seen_tys.try_reserve(1).map_err(table_alloc)?;
                    if !seen_tys.insert(r) {
                        continue;
                    }
                    let Some(adt) = self.reads.adt(k)? else {
                        // Fail closed when ADT definition is unavailable.
                        return Ok(Some(InteriorMutKind::UnsafeCell));
                    };
                    let available = MAX_INTERIOR_MUT_STEPS - steps;
                    if adt.fields.len().saturating_add(work.len()) > usize::try_from(available).unwrap_or(0) {
                        return Ok(Some(InteriorMutKind::UnsafeCell));
                    }
                    for field in adt.fields {
                        let fty = self.lower(adt.types, field.ty, Lower::Args(args), Cause::Body)?;
                        with alloc = self.alloc { work.try_push(fty) }.map_err(|r| table_alloc(r.why))?;
                    }
                }
                TyView::Tuple(l) | TyView::Record(_, l) | TyView::Union(l) => {
                    let n = self.ty.list_len(l);
                    let available = MAX_INTERIOR_MUT_STEPS - steps;
                    if n.saturating_add(u32::try_from(work.len()).unwrap_or(u32::MAX)) > available {
                        return Ok(Some(InteriorMutKind::UnsafeCell));
                    }
                    for i in 0..n {
                        with alloc = self.alloc { work.try_push(self.ty.list_get(l, i)) }.map_err(|r| table_alloc(r.why))?;
                    }
                }
                TyView::Array(elem, _) | TyView::Slice(elem) | TyView::Pat(elem, _) => {
                    with alloc = self.alloc { work.try_push(elem) }.map_err(|r| table_alloc(r.why))?;
                }
                // Known-`Freeze` primitives, pointers/references (checked at ref-chain level), fn items/ptrs, consts.
                TyView::Bool
                | TyView::Char
                | TyView::Int(_)
                | TyView::Uint(_)
                | TyView::Float(_)
                | TyView::Str
                | TyView::Never
                | TyView::Ref(_, _)
                | TyView::OutRef(_)
                | TyView::Ptr(_, _)
                | TyView::FnDef(_, _)
                | TyView::FnPtr(_, _)
                | TyView::ConstValue { .. }
                | TyView::ConstParam(_)
                | TyView::ConstInfer(_)
                | TyView::ExTrait(_, _)
                | TyView::ExProj { .. }
                | TyView::ExAuto(_) => {}
                // Fail closed on unconstrained generics, aliases, opaques, closures, futures, dyn, foreign, infer, error.
                TyView::Param(_)
                | TyView::Alias { .. }
                | TyView::Opaque(_, _)
                | TyView::Dynamic(_)
                | TyView::Infer(_)
                | TyView::Closure(_, _)
                | TyView::ClosureOf { .. }
                | TyView::CoroutineOf { .. }
                | TyView::Future(_, _, _)
                | TyView::Foreign(_)
                | TyView::Error => {
                    return Ok(Some(InteriorMutKind::UnsafeCell));
                }
            }
        }
        Ok(None)
    }

    fn all_subpats_irrefutable(&self, elems: crate::ids::List) -> Result<bool, Stop> {
        let pats = self.body.pat_list(elems)?;
        for &p in pats {
            match self.body.pat(p)? {
                Pat::Wild | Pat::Bind { sub: None, ty: None, .. } => {}
                Pat::Missing
                | Pat::Bind { sub: Some(_), .. }
                | Pat::Bind { ty: Some(_), .. }
                | Pat::Tuple { .. }
                | Pat::Ref { .. }
                | Pat::Lit(_)
                | Pat::NegLit(_)
                | Pat::Path(_)
                | Pat::TupleStruct { .. }
                | Pat::Struct { .. }
                | Pat::Record { .. }
                | Pat::Or { .. }
                | Pat::Slice { .. }
                | Pat::Range { .. }
                | Pat::Regex { .. } => return Ok(false),
            }
        }
        Ok(true)
    }

    fn extract_smartcast_cond(
        &mut self,
        mut cond: ExprId,
        arena: &mut CondArena<'static>,
        depth: u32,
    ) -> Result<CondId, Stop> {
        if depth >= MAX_COND_DEPTH || arena.nodes.len() >= MAX_COND_STEPS {
            return Err(CheckError::Limit(Limit::Steps).into());
        }
        for _ in 0..MAX_PLACE_PEEL_DEPTH {
            if let Expr::Paren(inner) = self.body.expr(cond)? {
                cond = inner;
            } else {
                break;
            }
        }
        // ZIR proves both the provenance bit and canonical true/false arms.
        // Reuse the typed let predicate, never infer it from match shape alone.
        let expr = match self.body.is_pattern_expr(cond) {
            Some(origin) if self.body.package_edition().allows_is_pattern_expr() =>
                Expr::Let { pat: origin.pat, init: origin.scrutinee },
            Some(_) => return Ok(with alloc = self.alloc { arena.push(CondNode::Unknown) }?),
            None => self.body.expr(cond)?,
        };
        match expr {
            Expr::Unary { op: UnOp::Not, operand } => {
                let raw = self.expr_ty.get(operand.ix()).copied()
                    .ok_or(crate::error::CheckError::Malformed(crate::error::Malformed::Expr(operand)))?;
                let operand_ty = self.try_structurally_resolve(raw)?;
                if !matches!(self.view(operand_ty), TyView::Bool) {
                    return Ok(with alloc = self.alloc { arena.push(CondNode::Unknown) }?);
                }
                let inner = self.extract_smartcast_cond(operand, arena, depth + 1)?;
                Ok(with alloc = self.alloc { arena.push(CondNode::Not(inner)) }?)
            }
            Expr::Binary { op: BinOp::And, lhs, rhs } => {
                let l = self.extract_smartcast_cond(lhs, arena, depth + 1)?;
                let r = self.extract_smartcast_cond(rhs, arena, depth + 1)?;
                Ok(with alloc = self.alloc { arena.push(CondNode::And(l, r)) }?)
            }
            Expr::Binary { op: BinOp::Or, lhs, rhs } => {
                let l = self.extract_smartcast_cond(lhs, arena, depth + 1)?;
                let r = self.extract_smartcast_cond(rhs, arena, depth + 1)?;
                Ok(with alloc = self.alloc { arena.push(CondNode::Or(l, r)) }?)
            }
            // PartialEq, Not on non-bools, and methods named is_some / is_ok
            // can have arbitrary implementations. Only typed patterns prove a tag.
            Expr::Let { pat, init } => {
                let Some(place) = self.extract_place_key(init)? else {
                    return Ok(with alloc = self.alloc { arena.push(CondNode::Unknown) }?);
                };
                self.ensure_place_registered(place, init)?;
                match self.body.pat(pat)? {
                    Pat::Bind { ty: Some(_), sub: None, .. } => {
                        // pat_ty is the scrutinee, not the selected member. Use the same
                        // variant index that pattern checking proved unique, before sorting.
                        let tag = self.union_pats.iter().rev()
                            .find(|&&(p, _)| p == pat)
                            .map(|&(_, kind)| kind);
                        let Some(crate::columns::UnionPat::Variant(v)) = tag else {
                            return Ok(with alloc = self.alloc { arena.push(CondNode::Unknown) }?);
                        };
                        let Some(&raw) = self.pat_ty.get(pat.ix()) else {
                            return Ok(with alloc = self.alloc { arena.push(CondNode::Unknown) }?);
                        };
                        let mut ty = self.try_structurally_resolve(raw)?;
                        for _ in 0..MAX_PLACE_PEEL_DEPTH {
                            if let TyView::Ref(Mutbl::Not, inner) = self.view(ty) {
                                ty = self.try_structurally_resolve(inner)?;
                            } else {
                                break;
                            }
                        }
                        if let TyView::Union(members) = self.view(ty) {
                            if v < self.ty.list_len(members) {
                                let target_ty = self.ty.list_get(members, v);
                                return Ok(with alloc = self.alloc { arena.push(CondNode::IsType { place, target_ty }) }?);
                            }
                        }
                    }
                    Pat::Path(_) | Pat::TupleStruct { .. } => {
                        if let Pat::TupleStruct { elems, .. } = self.body.pat(pat)? {
                            if !self.all_subpats_irrefutable(elems)? {
                                return Ok(with alloc = self.alloc { arena.push(CondNode::Unknown) }?);
                            }
                        }
                        let ctor = self.defs.iter().rev()
                            .find(|&&(at, _)| at == crate::diag::At::Pat(pat))
                            .map(|&(_, def)| def);
                        let Some(Def::Ctor { adt: key, variant, .. }) = ctor else {
                            return Ok(with alloc = self.alloc { arena.push(CondNode::Unknown) }?);
                        };
                        // A same-named constructor from another enum proves nothing.
                        let Some(meta) = self.smartcast_env.place_index(place)
                            .and_then(|idx| self.smartcast_env.places.get(idx)) else {
                            return Ok(with alloc = self.alloc { arena.push(CondNode::Unknown) }?);
                        };
                        let declared = match &meta.domain {
                            PlaceDomain::Option { option_ty, .. } => *option_ty,
                            PlaceDomain::Result { result_ty, .. } => *result_ty,
                            PlaceDomain::Union(_) | PlaceDomain::LiteralUnion(_) | PlaceDomain::Other(_) => {
                                return Ok(with alloc = self.alloc { arena.push(CondNode::Unknown) }?);
                            }
                        };
                        if !matches!(self.view(declared), TyView::Adt(k, _) if k == key) {
                            return Ok(with alloc = self.alloc { arena.push(CondNode::Unknown) }?);
                        }
                        let Some(adt) = self.reads.adt(key)? else {
                            return Ok(with alloc = self.alloc { arena.push(CondNode::Unknown) }?);
                        };
                        let Ok(index) = usize::try_from(variant) else {
                            return Ok(with alloc = self.alloc { arena.push(CondNode::Unknown) }?);
                        };
                        let Some(v) = adt.variants.get(index) else {
                            return Ok(with alloc = self.alloc { arena.push(CondNode::Unknown) }?);
                        };
                        let node = if v.name == Name::of("Some") {
                            CondNode::IsSome { place }
                        } else if v.name == Name::of("None") {
                            CondNode::IsNone { place }
                        } else if v.name == Name::of("Ok") {
                            CondNode::IsOk { place }
                        } else if v.name == Name::of("Err") {
                            CondNode::IsErr { place }
                        } else {
                            CondNode::Unknown
                        };
                        return Ok(with alloc = self.alloc { arena.push(node) }?);
                    }
                    Pat::Missing
                    | Pat::Wild
                    | Pat::Bind { ty: None, .. }
                    | Pat::Bind { sub: Some(_), .. }
                    | Pat::Tuple { .. }
                    | Pat::Ref { .. }
                    | Pat::Lit(_)
                    | Pat::NegLit(_)
                    | Pat::Struct { .. }
                    | Pat::Record { .. }
                    | Pat::Or { .. }
                    | Pat::Slice { .. }
                    | Pat::Range { .. }
                    | Pat::Regex { .. } => {}
                }
                Ok(with alloc = self.alloc { arena.push(CondNode::Unknown) }?)
            }
            Expr::Missing
            | Expr::Lit(_)
            | Expr::Local(_)
            | Expr::Path(_)
            | Expr::Paren(_)
            | Expr::Block { .. }
            | Expr::If { .. }
            | Expr::Match { .. }
            | Expr::Loop { .. }
            | Expr::Break { .. }
            | Expr::Continue { .. }
            | Expr::Return { .. }
            | Expr::Become { .. }
            | Expr::Call { .. }
            | Expr::MethodCall { .. }
            | Expr::Field { .. }
            | Expr::TupleField { .. }
            | Expr::Unary { op: UnOp::Deref | UnOp::Neg, .. }
            | Expr::Binary {
                op: BinOp::Add
                    | BinOp::Sub
                    | BinOp::Mul
                    | BinOp::Div
                    | BinOp::Rem
                    | BinOp::BitXor
                    | BinOp::BitAnd
                    | BinOp::BitOr
                    | BinOp::Shl
                    | BinOp::Shr
                    | BinOp::Eq
                    | BinOp::Ne
                    | BinOp::Lt
                    | BinOp::Le
                    | BinOp::Gt
                    | BinOp::Ge,
                ..
            }
            | Expr::Assign { .. }
            | Expr::AssignOp { .. }
            | Expr::Ref { .. }
            | Expr::Cast { .. }
            | Expr::Tuple { .. }
            | Expr::Array { .. }
            | Expr::Repeat { .. }
            | Expr::Struct { .. }
            | Expr::Record { .. }
            | Expr::Index { .. }
            | Expr::Closure { .. }
            | Expr::FormatArgs { .. }
            | Expr::Await(_)
            | Expr::Do(_)
            | Expr::Defer(_)
            | Expr::AsyncBlock { .. }
            | Expr::Underscore
            | Expr::OffsetOf { .. }
            | Expr::RawRef { .. }
            | Expr::OutRef { .. }
            | Expr::ConstBlock { .. }
            | Expr::Asm { .. } => Ok(with alloc = self.alloc { arena.push(CondNode::Unknown) }?),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{
        BinOp, CheckError, CondArena, CondNode, DropWith, Expr, InteriorMutKind, LinearGuard,
        LiteralAtom, LiteralUnionSet, MAX_PLACE_PEEL_DEPTH, Machine, Mutbl, Name, NarrowEnv, NarrowFact,
        NarrowMap, NarrowRefusal, Pat, PatId, PlaceDomain, PlaceEligibility, PlaceKey, Stop, Ty,
        TyView, UnOp, classify_interior_mut_name, table_alloc,
    };

    const USER: Ty = Ty(10);
    const NOT_FOUND: Ty = Ty(11);
    const TIMEOUT: Ty = Ty(12);
    const OPT_USER: Ty = Ty(20);
    const RES_USER_ERR: Ty = Ty(30);
    const ERR_TY: Ty = Ty(31);

    #[test]
    fn union_narrowing_releases_partial_frames_on_allocation_failure() -> Result<(), CheckError> {
        use blaze_own::testing::{TestHeap, every_failure};
        let alloc = blaze_own::testing::heap().alloc();
        let x = PlaceKey::Local(PatId(1));
        let mut arena = crate::zir::Guarded::new(CondArena::new(), alloc);
        let cond = with alloc = alloc {
            arena.value_mut().push(CondNode::IsType { place: x, target_ty: TIMEOUT })
        }?;
        let events = every_failure(&TestHeap, |failing| {
            let erased = blaze_own::Erased::new(failing);
            let alloc = erased.handle();
            let mut env = NarrowEnv::new_in(alloc);
            let domain = with alloc = alloc { PlaceDomain::union([USER, NOT_FOUND, TIMEOUT]) }?;
            env.register_place(x, PlaceEligibility::ImmutableLocal, domain)?;
            env.enter_if_then(&arena, cond)?;
            env.finish_if_no_else(true)?;
            assert!(matches!(env.lookup(x), Some(NarrowFact::UnionResidual(m)) if m.as_slice() == [USER, NOT_FOUND]));
            env.enter_block()?;
            env.invalidate_on_assign(PatId(1))?;
            env.exit_block(true)
        });
        assert!(matches!(events, Ok(n) if n >= 3), "{events:?}");
        Ok(())
    }

    #[test]
    fn guard_clause_narrowing_steps_union_down_to_single_member() -> Result<(), CheckError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut env = NarrowEnv::new_in(alloc);
        let x = PlaceKey::Local(PatId(1));
        env.register_place(
            x,
            PlaceEligibility::ImmutableLocal,
            with alloc = alloc { PlaceDomain::union([USER, NOT_FOUND, TIMEOUT]) }.map_err(table_alloc)?,
        ).map_err(table_alloc)?;

        let mut arena = crate::zir::Guarded::new(CondArena::new(), alloc);
        let c_timeout = with alloc = alloc { arena.value_mut().push(CondNode::IsType { place: x, target_ty: TIMEOUT }) }?;
        let c_not_found = with alloc = alloc { arena.value_mut().push(CondNode::IsType { place: x, target_ty: NOT_FOUND }) }?;

        // `if x is Timeout { return retry(); }`
        env.enter_if_then(&arena, c_timeout).map_err(table_alloc)?;
        assert_eq!(env.lookup(x), Some(&NarrowFact::Exact(TIMEOUT)));
        env.finish_if_no_else(true).map_err(table_alloc)?; // then diverges -> complement persists!

        assert!(matches!(env.lookup(x), Some(NarrowFact::UnionResidual(m)) if m.as_slice() == [USER, NOT_FOUND]));

        // `if x is NotFound { return default_user(); }`
        env.enter_if_then(&arena, c_not_found).map_err(table_alloc)?;
        assert_eq!(env.lookup(x), Some(&NarrowFact::Exact(NOT_FOUND)));
        env.finish_if_no_else(true).map_err(table_alloc)?; // then diverges -> collapses to Exact(USER)!

        assert_eq!(env.lookup(x), Some(&NarrowFact::Exact(USER)));
        assert_eq!(env.active_narrowed_ty(x, TIMEOUT), USER);
        Ok(())
    }

    #[test]
    fn disjunctive_guard_clause_narrows_two_variants_in_one_step() -> Result<(), CheckError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut env = NarrowEnv::new_in(alloc);
        let x = PlaceKey::Local(PatId(2));
        env.register_place(
            x,
            PlaceEligibility::ImmutableLocal,
            with alloc = alloc { PlaceDomain::union([USER, NOT_FOUND, TIMEOUT]) }.map_err(table_alloc)?,
        ).map_err(table_alloc)?;

        // `if x is Timeout || x is NotFound { return; }`
        let mut arena = crate::zir::Guarded::new(CondArena::new(), alloc);
        let c_t = with alloc = alloc { arena.value_mut().push(CondNode::IsType { place: x, target_ty: TIMEOUT }) }?;
        let c_nf = with alloc = alloc { arena.value_mut().push(CondNode::IsType { place: x, target_ty: NOT_FOUND }) }?;
        let c_or = with alloc = alloc { arena.value_mut().push(CondNode::Or(c_t, c_nf)) }?;

        env.enter_if_then(&arena, c_or).map_err(table_alloc)?;
        assert!(matches!(env.lookup(x), Some(NarrowFact::UnionResidual(m)) if m.as_slice() == [NOT_FOUND, TIMEOUT]));
        env.finish_if_no_else(true).map_err(table_alloc)?;

        // After the guard clause, x is statically `User`!
        assert_eq!(env.lookup(x), Some(&NarrowFact::Exact(USER)));
        Ok(())
    }

    #[test]
    fn option_and_result_narrowing_with_logical_negation_and_conjunction() -> Result<(), CheckError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut env = NarrowEnv::new_in(alloc);
        let opt = PlaceKey::Local(PatId(3));
        let res = PlaceKey::Local(PatId(4));
        env.register_place(
            opt,
            PlaceEligibility::ImmutableLocal,
            PlaceDomain::Option { option_ty: OPT_USER, inner_ty: USER },
        ).map_err(table_alloc)?;
        env.register_place(
            res,
            PlaceEligibility::ImmutableLocal,
            PlaceDomain::Result { result_ty: RES_USER_ERR, ok_ty: USER, err_ty: ERR_TY },
        ).map_err(table_alloc)?;

        let mut arena = crate::zir::Guarded::new(CondArena::new(), alloc);
        // `if opt is None { return; }` -> opt is statically `User` after!
        let c_none = with alloc = alloc { arena.value_mut().push(CondNode::IsNone { place: opt }) }?;
        env.enter_if_then(&arena, c_none).map_err(table_alloc)?;
        assert_eq!(env.lookup(opt), Some(&NarrowFact::OptionNone { option_ty: OPT_USER }));
        env.finish_if_no_else(true).map_err(table_alloc)?;
        assert_eq!(
            env.lookup(opt),
            Some(&NarrowFact::OptionSome { option_ty: OPT_USER, inner_ty: USER })
        );
        assert_eq!(env.active_narrowed_ty(opt, OPT_USER), USER);

        // `if !(res is Err) { /* Ok(User) */ } else { /* Err(ERR_TY) */ }`
        let c_err = with alloc = alloc { arena.value_mut().push(CondNode::IsErr { place: res }) }?;
        let c_not_err = with alloc = alloc { arena.value_mut().push(CondNode::Not(c_err)) }?;
        env.enter_if_then(&arena, c_not_err).map_err(table_alloc)?;
        assert_eq!(
            env.lookup(res),
            Some(&NarrowFact::ResultOk { result_ty: RES_USER_ERR, ok_ty: USER, err_ty: ERR_TY })
        );
        assert_eq!(env.active_narrowed_ty(res, RES_USER_ERR), USER);

        env.switch_to_else(false);
        assert_eq!(
            env.lookup(res),
            Some(&NarrowFact::ResultErr { result_ty: RES_USER_ERR, ok_ty: USER, err_ty: ERR_TY })
        );
        assert_eq!(env.active_narrowed_ty(res, RES_USER_ERR), ERR_TY);

        env.finish_if_with_else(false).map_err(table_alloc)?;
        // After join of Ok and Err, `res` returns to un-narrowed `Result<User, Err>`!
        assert_eq!(env.lookup(res), None);

        // De Morgan soundness on `&&`: `if x is Some && unknown { ... } else { ... }`
        // MUST narrow `x` in `then`, and MUST NOT falsely narrow `x` to `None` in `else`.
        let opt2 = PlaceKey::Local(PatId(5));
        env.register_place(
            opt2,
            PlaceEligibility::ImmutableLocal,
            PlaceDomain::Option { option_ty: OPT_USER, inner_ty: USER },
        ).map_err(table_alloc)?;
        let c_some = with alloc = alloc { arena.value_mut().push(CondNode::IsSome { place: opt2 }) }?;
        let c_unk = with alloc = alloc { arena.value_mut().push(CondNode::Unknown) }?;
        let c_and = with alloc = alloc { arena.value_mut().push(CondNode::And(c_some, c_unk)) }?;
        env.enter_if_then(&arena, c_and).map_err(table_alloc)?;
        assert_eq!(env.active_narrowed_ty(opt2, OPT_USER), USER);
        env.switch_to_else(false);
        assert_eq!(env.lookup(opt2), None);
        env.finish_if_with_else(false).map_err(table_alloc)?;
        assert_eq!(env.lookup(opt2), None);
        Ok(())
    }

    #[test]
    fn soundness_kill_set_invalidation_on_assign_mut_borrow_move_and_interior_mut() -> Result<(), CheckError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut env = NarrowEnv::new_in(alloc);
        let local_x = PatId(10);
        let x = PlaceKey::Local(local_x);
        let x_field = PlaceKey::Field { root: local_x, field: Name::of("data") };
        env.register_place(
            x,
            PlaceEligibility::UnmutatedOwnedLocal,
            PlaceDomain::Option { option_ty: OPT_USER, inner_ty: USER },
        ).map_err(table_alloc)?;
        env.register_place(
            x_field,
            PlaceEligibility::UnmutatedOwnedLocal,
            PlaceDomain::Option { option_ty: OPT_USER, inner_ty: USER },
        ).map_err(table_alloc)?;

        let mut arena = crate::zir::Guarded::new(CondArena::new(), alloc);
        let c_none_x = with alloc = alloc { arena.value_mut().push(CondNode::IsNone { place: x }) }?;
        let c_none_f = with alloc = alloc { arena.value_mut().push(CondNode::IsNone { place: x_field }) }?;

        // Narrow both `x` and `x.data` via guard clauses.
        env.enter_if_then(&arena, c_none_x).map_err(table_alloc)?;
        env.finish_if_no_else(true).map_err(table_alloc)?;
        env.enter_if_then(&arena, c_none_f).map_err(table_alloc)?;
        env.finish_if_no_else(true).map_err(table_alloc)?;
        assert_eq!(env.active_narrowed_ty(x, OPT_USER), USER);
        assert_eq!(env.active_narrowed_ty(x_field, OPT_USER), USER);

        // Reassignment `x = other` MUST clear BOTH `x` and `x.data`!
        env.invalidate_on_assign(local_x).map_err(table_alloc)?;
        assert_eq!(env.lookup(x), None);
        assert_eq!(env.lookup(x_field), None);

        // Re-narrow, then `&mut x` MUST clear narrowing!
        env.enter_if_then(&arena, c_none_x).map_err(table_alloc)?;
        env.finish_if_no_else(true).map_err(table_alloc)?;
        assert_eq!(env.active_narrowed_ty(x, OPT_USER), USER);
        env.invalidate_on_mut_borrow(local_x).map_err(table_alloc)?;
        assert_eq!(env.lookup(x), None);

        // Re-narrow, then move of `x` MUST clear narrowing!
        env.enter_if_then(&arena, c_none_x).map_err(table_alloc)?;
        env.finish_if_no_else(true).map_err(table_alloc)?;
        env.invalidate_on_move(local_x).map_err(table_alloc)?;
        assert_eq!(env.lookup(x), None);

        // Interior mutability (`Cell` field) MUST be refused and NEVER narrowed!
        let cell_place = PlaceKey::Field { root: PatId(11), field: Name::of("cell") };
        assert_eq!(classify_interior_mut_name("Cell"), Some(InteriorMutKind::Cell));
        assert_eq!(classify_interior_mut_name("RefCell"), Some(InteriorMutKind::RefCell));
        assert_eq!(classify_interior_mut_name("UnsafeCell"), Some(InteriorMutKind::UnsafeCell));
        assert_eq!(classify_interior_mut_name("AtomicUsize"), Some(InteriorMutKind::Atomic));

        env.register_place(
            cell_place,
            PlaceEligibility::InteriorMutable(InteriorMutKind::Cell),
            PlaceDomain::Option { option_ty: OPT_USER, inner_ty: USER },
        ).map_err(table_alloc)?;
        let c_cell_some = with alloc = alloc { arena.value_mut().push(CondNode::IsSome { place: cell_place }) }?;
        env.enter_if_then(&arena, c_cell_some).map_err(table_alloc)?;
        assert_eq!(env.lookup(cell_place), None);
        env.finish_if_no_else(false).map_err(table_alloc)?;
        assert!(
            env.refusals()
                .contains(&(cell_place, NarrowRefusal::InteriorMutability(InteriorMutKind::Cell)))
        );
        Ok(())
    }

    #[test]
    fn cfg_join_point_lattice_intersection_never_leaks_one_branch() -> Result<(), CheckError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut env = NarrowEnv::new_in(alloc);
        let x = PlaceKey::Local(PatId(20));
        env.register_place(
            x,
            PlaceEligibility::UnmutatedOwnedLocal,
            with alloc = alloc { PlaceDomain::union([USER, NOT_FOUND, TIMEOUT]) }.map_err(table_alloc)?,
        ).map_err(table_alloc)?;

        let mut arena = crate::zir::Guarded::new(CondArena::new(), alloc);
        let c_unk = with alloc = alloc { arena.value_mut().push(CondNode::Unknown) }?;
        let c_user = with alloc = alloc { arena.value_mut().push(CondNode::IsType { place: x, target_ty: USER }) }?;

        // Outer `if flag { if x is User { ... } } else { /* no narrowing */ }`
        env.enter_if_then(&arena, c_unk).map_err(table_alloc)?;
        assert_eq!(env.try_narrow_place(x, NarrowFact::Exact(USER)), Ok(()));
        assert_eq!(env.lookup(x), Some(&NarrowFact::Exact(USER)));
        env.switch_to_else(false);
        assert_eq!(env.lookup(x), None);
        env.finish_if_with_else(false).map_err(table_alloc)?;
        // Narrowing only in `then` MUST NOT leak past the join!
        assert_eq!(env.lookup(x), None);

        // Narrowing to `User` in BOTH branches DOES survive the join!
        env.enter_if_then(&arena, c_unk).map_err(table_alloc)?;
        assert_eq!(env.try_narrow_place(x, NarrowFact::Exact(USER)), Ok(()));
        env.switch_to_else(false);
        assert_eq!(env.try_narrow_place(x, NarrowFact::Exact(USER)), Ok(()));
        env.finish_if_with_else(false).map_err(table_alloc)?;
        assert_eq!(env.lookup(x), Some(&NarrowFact::Exact(USER)));

        // Reassigning `x` inside only one branch of a subsequent `if flag { x = ...; }`
        // MUST invalidate the pre-`if` narrowing at the join!
        env.enter_if_then(&arena, c_unk).map_err(table_alloc)?;
        env.invalidate_on_assign(PatId(20)).map_err(table_alloc)?;
        env.finish_if_no_else(false).map_err(table_alloc)?;
        assert_eq!(env.lookup(x), None);

        // Narrowing via `if x is User { ... } else { return; }` (else diverges -> positive persists!)
        env.enter_if_then(&arena, c_user).map_err(table_alloc)?;
        env.switch_to_else(false);
        env.finish_if_with_else(true).map_err(table_alloc)?;
        assert_eq!(env.lookup(x), Some(&NarrowFact::Exact(USER)));
        Ok(())
    }

    #[test]
    fn literal_singleton_union_smartcast_narrowing_with_guard_clauses() -> Result<(), CheckError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut env = NarrowEnv::new_in(alloc);
        let method = PlaceKey::Local(PatId(30));
        let Ok(all_methods) = LiteralUnionSet::from_strs(&["GET", "POST", "DELETE"], alloc) else {
            panic!("failed to build methods");
        };
        env.register_place(
            method,
            PlaceEligibility::ImmutableLocal,
            PlaceDomain::LiteralUnion(all_methods),
        ).map_err(table_alloc)?;

        let mut arena = crate::zir::Guarded::new(CondArena::new(), alloc);
        let c_get = with alloc = alloc { arena.value_mut().push(CondNode::EqLiteral {
            place: method,
            atom: LiteralAtom::Str("GET"),
        }) }?;
        let c_post = with alloc = alloc { arena.value_mut().push(CondNode::EqLiteral {
            place: method,
            atom: LiteralAtom::Str("POST"),
        }) }?;

        // `if method == "GET" { return; }`
        env.enter_if_then(&arena, c_get).map_err(table_alloc)?;
        assert_eq!(
            env.lookup(method).and_then(NarrowFact::literal_union).and_then(LiteralUnionSet::sole_atom),
            Some(LiteralAtom::Str("GET"))
        );
        env.finish_if_no_else(true).map_err(table_alloc)?;

        // After guard: method is `"POST" | "DELETE"`!
        let Ok(post_or_delete) = LiteralUnionSet::from_strs(&["POST", "DELETE"], alloc) else {
            panic!("post_or_delete");
        };
        assert_eq!(
            env.lookup(method).and_then(NarrowFact::literal_union),
            Some(&post_or_delete)
        );

        // `if method == "POST" { return; }` -> collapses to singleton `"DELETE"`!
        env.enter_if_then(&arena, c_post).map_err(table_alloc)?;
        env.finish_if_no_else(true).map_err(table_alloc)?;
        assert_eq!(
            env.lookup(method).and_then(NarrowFact::literal_union).and_then(LiteralUnionSet::sole_atom),
            Some(LiteralAtom::Str("DELETE"))
        );

        // Incompatible `IsType` predicate on a `LiteralUnion` place MUST be refused!
        let c_bad = with alloc = alloc { arena.value_mut().push(CondNode::IsType { place: method, target_ty: USER }) }?;
        env.enter_if_then(&arena, c_bad).map_err(table_alloc)?;
        env.finish_if_no_else(false).map_err(table_alloc)?;
        assert!(env.refusals().contains(&(method, NarrowRefusal::IncompatibleNarrowing)));
        Ok(())
    }

    #[test]
    fn replacement_metadata_invalidates_both_if_paths() -> Result<(), CheckError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut env = NarrowEnv::new_in(alloc);
        let x = PlaceKey::Local(PatId(1));
        env.register_place(x, PlaceEligibility::ImmutableLocal,
            PlaceDomain::Option { option_ty: OPT_USER, inner_ty: USER }).map_err(table_alloc)?;
        let mut arena = crate::zir::Guarded::new(CondArena::new(), alloc);
        let cond = with alloc = alloc { arena.value_mut().push(CondNode::IsSome { place: x }) }?;
        env.enter_if_then(&arena, cond).map_err(table_alloc)?;
        env.switch_to_else(false);
        assert!(env.lookup(x).is_some());
        env.register_place(x, PlaceEligibility::MutRefAliased, PlaceDomain::Other(OPT_USER)).map_err(table_alloc)?;
        assert_eq!(env.lookup(x), None);
        env.finish_if_with_else(true).map_err(table_alloc)?;
        assert_eq!(env.lookup(x), None);

        // Replacing metadata in the then arm must also invalidate the implicit
        // else path, even if the then arm subsequently diverges.
        env.register_place(x, PlaceEligibility::ImmutableLocal,
            PlaceDomain::Option { option_ty: OPT_USER, inner_ty: USER }).map_err(table_alloc)?;
        env.enter_if_then(&arena, cond).map_err(table_alloc)?;
        assert!(env.lookup(x).is_some());
        env.register_place(x, PlaceEligibility::MutRefAliased, PlaceDomain::Other(OPT_USER)).map_err(table_alloc)?;
        env.finish_if_no_else(true).map_err(table_alloc)?;
        assert_eq!(env.lookup(x), None);
        Ok(())
    }

    #[test]
    fn alias_write_clears_saved_facts_and_condition_deltas() -> Result<(), CheckError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut env = NarrowEnv::new_in(alloc);
        let mut arena = crate::zir::Guarded::new(CondArena::new(), alloc);
        let x = PlaceKey::Local(PatId(20));
        let field = PlaceKey::TupleField { root: PatId(20), index: 0 };
        for place in [x, field] {
            env.register_place(place, PlaceEligibility::ImmutableLocal,
                PlaceDomain::Option { option_ty: OPT_USER, inner_ty: USER }).map_err(table_alloc)?;
        }
        let some = with alloc = alloc { arena.value_mut().push(CondNode::IsSome { place: x }) }?;
        let none = with alloc = alloc { arena.value_mut().push(CondNode::IsNone { place: field }) }?;
        env.enter_if_then(&arena, some).map_err(table_alloc)?;
        env.enter_loop().map_err(table_alloc)?;
        env.enter_block().map_err(table_alloc)?;
        env.begin_cond().map_err(table_alloc)?;
        env.begin_cond().map_err(table_alloc)?;
        env.enter_shortcircuit_rhs(BinOp::Or, &arena, none).map_err(table_alloc)?;
        assert_eq!(env.active_narrowed_ty(field, OPT_USER), USER);
        env.invalidate_aliases();
        env.exit_shortcircuit_rhs().map_err(table_alloc)?;
        env.enter_if_then(&arena, none).map_err(table_alloc)?;
        assert_eq!(env.lookup(field), None);
        env.finish_if_no_else(true).map_err(table_alloc)?;
        assert_eq!(env.lookup(field), None);
        env.exit_block(true).map_err(table_alloc)?;
        env.exit_loop(true).map_err(table_alloc)?;
        assert_eq!(env.lookup(x), None);
        env.finish_if_no_else(false).map_err(table_alloc)?;
        Ok(())
    }

    #[test]
    fn indirect_and_deep_writes_and_untrusted_discriminants() -> Result<(), Stop> {
        use crate::fixture::{Bb, Fx};
        use crate::ids::ItemKey;
        use crate::infer::InferCtx;
        use crate::machine::Plant;
        use crate::world::{Reads, TypeAttrs};

        let alloc = blaze_own::testing::heap().alloc();
        let mut fx = Fx::new();
        let byte = fx.u8();
        let (open, _) = fx.enum_("Open", 0, &[("Some", &[byte]), ("None", &[])]);
        fx.set_attrs(open, TypeAttrs(TypeAttrs::NON_EXHAUSTIVE));
        fx.set_foreign(open);
        fx.finish();
        let mut b = Bb::new();
        b.blaze_edition(Some(edition::BlazeEdition::Blaze2026_11));
        let x = b.param_mut("x");
        let p = b.param("p");
        let local = b.local(x);
        let ptr = b.local(p);
        let indirect = b.e(Expr::Unary { op: UnOp::Deref, operand: ptr });
        let mut deep = local;
        for _ in 0..MAX_PLACE_PEEL_DEPTH {
            deep = b.e(Expr::Paren(deep));
        }
        let fake = b.method(local, "is_some", &[]);
        let mut cx = InferCtx::new_in(alloc);
        let reads = Reads::new_in(&fx, alloc);
        let mut m = Machine::new_in(b.view(ItemKey(42), fake), reads, &mut cx, Plant::None, alloc)?;
        let empty = m.common.empty;
        let ty = m.mk(TyView::Adt(open, empty))?;
        let domain = m.classify_place_domain(ty)?;
        let domain = LinearGuard::new(domain, |domain: PlaceDomain<'_, '_>| domain.drop_with(alloc));
        assert!(matches!(&*domain, PlaceDomain::Other(_)));
        let field = PlaceKey::Field { root: x, field: Name::of("data") };
        m.smartcast_env.register_place(field, PlaceEligibility::UnmutatedOwnedLocal,
            with alloc = alloc { PlaceDomain::union([USER, TIMEOUT]) }.map_err(table_alloc)?).map_err(table_alloc)?;
        for target in [indirect, deep] {
            assert_eq!(m.smartcast_env.try_narrow_place(field, NarrowFact::Exact(USER)), Ok(()));
            m.smartcast_on_assign(target)?;
            assert_eq!(m.smartcast_env.lookup(field), None);
        }
        let mut arena = crate::zir::Guarded::new(CondArena::new(), alloc);
        let id = m.extract_smartcast_cond(fake, arena.value_mut(), 0)?;
        assert!(matches!(arena.get(id), CondNode::Unknown));
        Ok(())
    }

    #[test]
    fn typed_if_let_uses_the_selected_union_member_and_arm_facts_do_not_escape() -> Result<(), Stop> {
        use crate::fixture::{Bb, Fx};
        use crate::ids::ItemKey;
        use crate::infer::InferCtx;
        use crate::machine::Plant;
        use crate::world::Reads;

        let alloc = blaze_own::testing::heap().alloc();
        let mut fx = Fx::new();
        fx.finish();
        let mut body = Bb::new();
        body.blaze_edition(Some(edition::BlazeEdition::Blaze2026_11));
        let x = body.param("x");
        let init = body.local(x);
        let pat = body.bind("member");
        let annotation = body.ty(crate::portable::PNode::Bool);
        let cond = body.e(Expr::Let { pat, init });
        let mut view = body.view(ItemKey(42), cond);
        let pats = [view.pats[x.ix()], Pat::Bind {
            ann: crate::body::BindAnn { by_ref: None, mutable: false },
            name: Name::of("member"), sub: None, ty: Some(annotation),
        }];
        view.pats = &pats;
        let mut cx = InferCtx::new_in(alloc);
        let reads = Reads::new_in(&fx, alloc);
        let mut m = Machine::new_in(view, reads, &mut cx, Plant::None, alloc)?;
        let selected = m.common.bool_;
        let other = m.common.u8_;
        let list = m.mk_list(&[selected, other])?;
        let union = m.mk(TyView::Union(list))?;
        m.local_ty[x.ix()] = union;
        m.pat_ty[pat.ix()] = union;
        m.union_pats.push((pat, crate::columns::UnionPat::Variant(0)));
        let place = PlaceKey::Local(x);
        m.smartcast_enter_block()?;
        m.smartcast_begin_cond()?;
        m.smartcast_enter_if_then(cond)?;
        assert_eq!(m.smartcast_env.lookup(place), Some(&NarrowFact::Exact(selected)));
        assert_eq!(m.smartcast_value_ty(init, union, None)?, selected);
        assert_eq!(m.smartcast_value_ty(init, union, Some(union))?, union);
        m.smartcast_on_assign(init)?;
        assert_eq!(m.smartcast_value_ty(init, union, None)?, union);
        m.smartcast_finish_if_no_else(true)?;
        assert_eq!(m.smartcast_env.lookup(place), Some(&NarrowFact::Exact(other)));
        m.smartcast_exit_block(true)?;
        assert_eq!(m.smartcast_env.lookup(place), None);
        Ok(())
    }

    #[test]
    fn is_pattern_let_chain_narrows_rhs_binding_and_while_body() -> Result<(), Stop> {
        check_is_flow(true, false, true)
    }

    #[test]
    fn shared_and_raw_borrows_after_is_keep_storage_and_preserve_value_narrowing() -> Result<(), Stop> {
        check_is_flow(false, false, true)
    }

    #[test]
    fn canonical_is_match_narrows_if_and_negated_while_but_plain_match_does_not() -> Result<(), Stop> {
        check_is_flow(false, true, true)?;
        check_is_flow(false, false, false)
    }

    fn check_is_flow(chain: bool, negated: bool, marked: bool) -> Result<(), Stop> {
        use crate::body::{BindAnn, Lit};
        use crate::error::Malformed;
        use crate::fixture::{Bb, Fx};
        use crate::ids::ItemKey;
        use crate::infer::InferCtx;
        use crate::machine::{Expectation, Plant, Then};
        use crate::world::Reads;

        let alloc = blaze_own::testing::heap().alloc();
        let mut fx = Fx::new();
        fx.finish();
        let mut b = Bb::new();
        b.blaze_edition(Some(edition::BlazeEdition::Blaze2026_11));
        let x = b.param("x");
        let init = b.local(x);
        let pat = b.bind("member");
        let annotation = b.ty(crate::portable::PNode::Bool);
        let test = if chain {
            b.e(Expr::Let { pat, init })
        } else {
            let yes = b.bool();
            let no = b.e(Expr::Lit(Lit::Bool(false)));
            let wild = b.wild();
            b.match_(init, &[(pat, yes), (wild, no)])
        };
        let mut cond = test;
        if negated {
            let operand = b.e(Expr::Paren(test));
            cond = b.e(Expr::Unary { op: UnOp::Not, operand });
        }
        let rhs = if chain {
            let binding = b.local(pat);
            let read = b.local(x);
            cond = b.bin(BinOp::And, cond, binding);
            cond = b.bin(BinOp::And, cond, read);
            Some((binding, read))
        } else {
            None
        };
        let borrowed = b.local(x);
        let reference = b.e(Expr::Ref { mutbl: Mutbl::Not, operand: borrowed });
        let borrow_stmt = b.semi(reference);
        let addressed = b.local(x);
        let wrapped = b.e(Expr::Paren(addressed));
        let raw = b.e(Expr::RawRef { mutbl: Mutbl::Not, operand: wrapped });
        let raw_stmt = b.semi(raw);
        let read = b.local(x);
        let stmt = b.semi(read);
        let then = b.block(&[borrow_stmt, raw_stmt, stmt], None);
        let root = if chain || negated {
            // ZIR lowers while to loop { if cond { body } else { break } }.
            let target = b.e(Expr::Missing);
            let exit = b.break_(target);
            let body = b.if_(cond, then, Some(exit));
            *b.exprs.get_mut(target.ix()).ok_or(CheckError::Malformed(Malformed::Expr(target)))? = Expr::Loop { body };
            target
        } else {
            b.if_(cond, then, None)
        };
        let mut view = b.view(ItemKey(42), root);
        let mut pats = view.pats.to_vec();
        *pats.get_mut(pat.ix()).ok_or(CheckError::Malformed(Malformed::Pat(pat)))? = Pat::Bind {
            ann: BindAnn { by_ref: None, mutable: false },
            name: Name::of("member"), sub: None, ty: Some(annotation),
        };
        view.pats = &pats;
        let rows = [(test, blaze_zir::body::view::IsPatternExpr {
            scrutinee: init, pat, in_condition_chain: chain,
        })];
        if marked {
            view.types = view.types.with_is_patterns(&rows);
        }
        let mut cx = InferCtx::new_in(alloc);
        let reads = Reads::new_in(&fx, alloc);
        let mut m = Machine::new_in(view, reads, &mut cx, Plant::None, alloc)?;
        let selected = m.common.bool_;
        let other = m.common.u8_;
        let list = m.mk_list(&[selected, other])?;
        let union = m.mk(TyView::Union(list))?;
        *m.local_ty.get_mut(x.ix()).ok_or(CheckError::Malformed(Malformed::Pat(x)))? = union;
        m.push_expr(root, Expectation::None, Then::Nothing)?;
        m.run()?;
        assert!(m.diags.is_empty());
        assert_eq!(m.checked_expr_ty(test)?, selected);
        assert_eq!(m.checked_local_ty(pat)?, selected);
        if let Some((binding, value)) = rhs {
            assert_eq!(m.checked_expr_ty(binding)?, selected);
            assert_eq!(m.checked_expr_ty(value)?, selected);
        }
        let expected = if !marked { union } else if negated { other } else { selected };
        assert_eq!(m.checked_expr_ty(borrowed)?, union);
        assert_eq!(m.checked_expr_ty(addressed)?, union);
        let reference_ty = m.checked_expr_ty(reference)?;
        let raw_ty = m.checked_expr_ty(raw)?;
        assert_eq!(m.view(reference_ty), TyView::Ref(Mutbl::Not, union));
        assert_eq!(m.view(raw_ty), TyView::Ptr(Mutbl::Not, union));
        assert_eq!(m.checked_expr_ty(read)?, expected);
        assert_eq!(m.checked_local_ty(x)?, union);
        assert_eq!(m.smartcast_env.lookup(PlaceKey::Local(x)), None);
        Ok(())
    }

    #[test]
    fn repeated_condition_dag_has_a_total_work_bound() -> Result<(), CheckError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut env = NarrowEnv::new_in(alloc);
        let mut arena = crate::zir::Guarded::new(CondArena::new(), alloc);
        let mut root = with alloc = alloc { arena.value_mut().push(CondNode::Unknown) }?;
        for _ in 0..20 {
            root = with alloc = alloc { arena.value_mut().push(CondNode::Or(root, root)) }?;
        }
        let base = NarrowMap::new_in(alloc);
        let mut fuel = 24;
        let (yes, no) = env.eval_cond_in(&base, &arena, root, 0, &mut fuel).map_err(table_alloc)?;
        assert_eq!(fuel, 0);
        assert!(yes.entries.is_empty() && no.entries.is_empty());
        Ok(())
    }

    #[test]
    fn condition_side_mutation_and_loop_break_soundness() -> Result<(), CheckError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut env = NarrowEnv::new_in(alloc);
        let mut_x_id = PatId(40);
        let imm_y_id = PatId(41);
        let mut_x = PlaceKey::Local(mut_x_id);
        let imm_y = PlaceKey::Local(imm_y_id);
        env.register_place(
            mut_x,
            PlaceEligibility::UnmutatedOwnedLocal,
            PlaceDomain::Option { option_ty: OPT_USER, inner_ty: USER },
        ).map_err(table_alloc)?;
        env.register_place(
            imm_y,
            PlaceEligibility::ImmutableLocal,
            PlaceDomain::Option { option_ty: OPT_USER, inner_ty: USER },
        ).map_err(table_alloc)?;

        let mut arena = crate::zir::Guarded::new(CondArena::new(), alloc);
        let c_x_some = with alloc = alloc { arena.value_mut().push(CondNode::IsSome { place: mut_x }) }?;
        let c_x_none = with alloc = alloc { arena.value_mut().push(CondNode::IsNone { place: mut_x }) }?;
        let c_y_none = with alloc = alloc { arena.value_mut().push(CondNode::IsNone { place: imm_y }) }?;

        // `if x.is_some() && { x = None; true } { ... }`: mutation inside `cond` strips `x` from `then`!
        env.begin_cond().map_err(table_alloc)?;
        env.invalidate_on_assign(mut_x_id).map_err(table_alloc)?;
        env.enter_if_then(&arena, c_x_some).map_err(table_alloc)?;
        assert_eq!(env.lookup(mut_x), None);
        env.finish_if_no_else(false).map_err(table_alloc)?;

        // Pre-loop narrow both `mut_x` and `imm_y`:
        env.enter_if_then(&arena, c_x_none).map_err(table_alloc)?;
        env.finish_if_no_else(true).map_err(table_alloc)?;
        env.enter_if_then(&arena, c_y_none).map_err(table_alloc)?;
        env.finish_if_no_else(true).map_err(table_alloc)?;
        assert_eq!(env.active_narrowed_ty(mut_x, OPT_USER), USER);
        assert_eq!(env.active_narrowed_ty(imm_y, OPT_USER), USER);

        // Entering a loop drops `mut_x` (mutable), keeps `imm_y` (immutable).
        env.enter_loop().map_err(table_alloc)?;
        assert_eq!(env.lookup(mut_x), None);
        assert_eq!(env.active_narrowed_ty(imm_y, OPT_USER), USER);

        // Post-`break` guard inside loop narrows `mut_x` inside the loop body, but MUST NOT leak on `exit_loop(true)`!
        env.enter_if_then(&arena, c_x_none).map_err(table_alloc)?;
        env.finish_if_no_else(true).map_err(table_alloc)?;
        assert_eq!(env.active_narrowed_ty(mut_x, OPT_USER), USER);
        env.exit_loop(true).map_err(table_alloc)?;
        assert_eq!(env.lookup(mut_x), None);
        assert_eq!(env.active_narrowed_ty(imm_y, OPT_USER), USER);
        Ok(())
    }

    #[test]
    fn sorted_union_residual_meet_join_and_multi_place_merge() -> Result<(), CheckError> {
        let alloc = blaze_own::testing::heap().alloc();
        let a = Ty(10);
        let b = Ty(20);
        let c = Ty(30);
        let d = Ty(40);

        let mut env = NarrowEnv::new_in(alloc);
        let p2 = PlaceKey::Local(PatId(52));
        let p1 = PlaceKey::Local(PatId(51));
        env.register_place(p2, PlaceEligibility::ImmutableLocal, with alloc = alloc { PlaceDomain::union([d, b, c, a]) }.map_err(table_alloc)?).map_err(table_alloc)?;
        env.register_place(p1, PlaceEligibility::ImmutableLocal, with alloc = alloc { PlaceDomain::union([c, a, b]) }.map_err(table_alloc)?).map_err(table_alloc)?;

        let mut arena = crate::zir::Guarded::new(CondArena::new(), alloc);
        let c_p1_a = with alloc = alloc { arena.value_mut().push(CondNode::IsType { place: p1, target_ty: a }) }?;
        let c_p2_b = with alloc = alloc { arena.value_mut().push(CondNode::IsType { place: p2, target_ty: b }) }?;
        let c_p2_c = with alloc = alloc { arena.value_mut().push(CondNode::IsType { place: p2, target_ty: c }) }?;
        let c_not_a = with alloc = alloc { arena.value_mut().push(CondNode::Not(c_p1_a)) }?;

        // Out-of-order narrowing and branch join on sorted `NarrowMap` & `UnionResidual`.
        env.enter_if_then(&arena, c_not_a).map_err(table_alloc)?;
        assert!(matches!(
            env.lookup(p1),
            Some(NarrowFact::UnionResidual(ms)) if ms.as_slice() == [b, c]
        ));
        env.finish_if_no_else(false).map_err(table_alloc)?;
        // Joining `{b, c}` with `{a}` widens back to full domain `{a, b, c}` -> cleared!
        assert_eq!(env.lookup(p1), None);

        // `if p2 is b || p2 is c { ... }`: join produces sorted `[b, c]`, complement produces `[a, d]`.
        let c_b_or_c = with alloc = alloc { arena.value_mut().push(CondNode::Or(c_p2_b, c_p2_c)) }?;
        env.enter_if_then(&arena, c_b_or_c).map_err(table_alloc)?;
        assert!(matches!(
            env.lookup(p2),
            Some(NarrowFact::UnionResidual(ms)) if ms.as_slice() == [b, c]
        ));
        env.switch_to_else(false);
        assert!(matches!(
            env.lookup(p2),
            Some(NarrowFact::UnionResidual(ms)) if ms.as_slice() == [a, d]
        ));
        env.finish_if_with_else(false).map_err(table_alloc)?;
        // Full join `[b, c] ∪ [a, d] == [a, b, c, d]` covers whole domain -> cleared!
        assert_eq!(env.lookup(p2), None);
        Ok(())
    }
}
