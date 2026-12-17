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

use blaze_own::{Alloc, Vec};
use blaze_ty::lit_union::{LiteralAtom, LiteralUnionSet};

use crate::body::{BinOp, Expr, Pat, UnOp};
use crate::error::{CheckError, Limit, Malformed, Stop};
use crate::ids::{ExprId, Mutbl, Name, PatId};
use crate::machine::{Lower, Machine};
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
    InteriorMutability(InteriorMutKind),
    SharedMutableStatic,
    AliasedMutRef,
    UnknownPlace,
    IncompatibleNarrowing,
}

impl fmt::Display for NarrowRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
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
pub enum PlaceDomain<'a, 's> {
    /// Structural union `A | B | C` (canonicalized member list, `len >= 2`).
    Union(Vec<Ty, Alloc<'a>>),
    /// `Option<inner_ty>`.
    Option { option_ty: Ty, inner_ty: Ty },
    /// `Result<ok_ty, err_ty>`.
    Result { result_ty: Ty, ok_ty: Ty, err_ty: Ty },
    /// Literal singleton union (`"GET" | "POST" | "DELETE"`, `200 | 404 | 500`).
    LiteralUnion(LiteralUnionSet<'a, 's>),
    /// Any other single concrete type.
    Other(Ty),
}

impl<'a, 's> PlaceDomain<'a, 's> {
    /// Constructs a structural union domain, deduplicating members in deterministic ascending order.
    pub fn union(members: &[Ty], alloc: Alloc<'a>) -> Self {
        let mut out = Vec::with_capacity_in(members.len().min(MAX_COND_STEPS), alloc);
        out.extend_from_slice(members);
        out.sort_unstable();
        out.dedup();
        if let [only] = out.as_slice() {
            Self::Other(*only)
        } else {
            Self::Union(out)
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
pub enum NarrowFact<'a, 's> {
    /// Narrowed to one concrete [`Ty`] (e.g. `User` from `User | NotFound | Timeout`).
    Exact(Ty),
    /// Narrowed to a residual structural union of 2+ remaining members (sorted, deduplicated).
    UnionResidual(Vec<Ty, Alloc<'a>>),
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

impl<'a, 's> NarrowFact<'a, 's> {
    /// Clones this fact into allocator `alloc`.
    pub fn clone_in<'b>(&self, alloc: Alloc<'b>) -> NarrowFact<'b, 's> {
        match self {
            Self::Exact(t) => NarrowFact::Exact(*t),
            Self::UnionResidual(members) => {
                let mut out = Vec::with_capacity_in(members.len().min(MAX_COND_STEPS), alloc);
                out.extend_from_slice(members.as_slice());
                NarrowFact::UnionResidual(out)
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
        }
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
pub struct CondArena<'a, 's> {
    nodes: Vec<CondNode<'s>, Alloc<'a>>,
}

impl<'a, 's> CondArena<'a, 's> {
    /// Creates an empty condition arena backed by `alloc`.
    #[inline]
    pub fn new_in(alloc: Alloc<'a>) -> Self {
        Self { nodes: Vec::new_in(alloc) }
    }

    /// Pushes one [`CondNode`]. Beyond the budget the returned ID reads as unknown.
    #[inline]
    pub fn push(&mut self, node: CondNode<'s>) -> CondId {
        // Reserve an out-of-range ID for conditions beyond the evaluation budget.
        if self.nodes.len() >= MAX_COND_STEPS {
            return CondId(u32::MAX);
        }
        let Ok(idx) = u32::try_from(self.nodes.len()) else {
            return CondId(u32::MAX);
        };
        self.nodes.push(node);
        CondId(idx)
    }

    /// Reads the [`CondNode`] at `id`, returning [`CondNode::Unknown`] if out of range.
    #[inline]
    pub fn get(&self, id: CondId) -> CondNode<'s> {
        usize::try_from(id.0)
            .ok()
            .and_then(|i| self.nodes.get(i))
            .copied()
            .unwrap_or(CondNode::Unknown)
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
    entries: Vec<NarrowEntry<'a, 's>, Alloc<'a>>,
    alloc: Alloc<'a>,
}

impl<'a, 's> NarrowMap<'a, 's> {
    #[inline]
    fn new_in(alloc: Alloc<'a>) -> Self {
        Self { entries: Vec::new_in(alloc), alloc }
    }

    fn clone_in<'b>(&self, alloc: Alloc<'b>) -> NarrowMap<'b, 's> {
        let mut entries = Vec::with_capacity_in(self.entries.len().min(MAX_COND_STEPS), alloc);
        for entry in self.entries.iter() {
            entries.push(NarrowEntry {
                place: entry.place,
                fact: entry.fact.clone_in(alloc),
            });
        }
        NarrowMap { entries, alloc }
    }

    #[inline]
    fn get(&self, place: PlaceKey) -> Option<&NarrowFact<'a, 's>> {
        let idx = self.entries.binary_search_by_key(&place, |e| e.place).ok()?;
        self.entries.get(idx).map(|e| &e.fact)
    }

    fn set(&mut self, place: PlaceKey, fact: NarrowFact<'a, 's>) {
        match self.entries.binary_search_by_key(&place, |e| e.place) {
            Ok(idx) => {
                if let Some(entry) = self.entries.get_mut(idx) {
                    entry.fact = fact;
                }
            }
            Err(idx) => self.entries.insert_shift(idx, NarrowEntry { place, fact }),
        }
    }

    fn kill_root(&mut self, root: LocalId) {
        self.entries.retain(|e| e.place.root_local() != root);
    }

    #[blaze::max_complexity(O(N))]
    fn refine_with(&mut self, delta: &NarrowMap<'a, 's>) {
        if delta.entries.is_empty() {
            return;
        }
        if self.entries.is_empty() {
            self.entries = delta.clone_in(self.alloc).entries;
            return;
        }
        let old = core::mem::replace(&mut self.entries, Vec::new_in(self.alloc));
        let mut merged = Vec::with_capacity_in(old.len().saturating_add(delta.entries.len()).min(MAX_COND_STEPS), self.alloc);
        let mut old_iter = old.into_iter().peekable();
        let mut j = 0usize;
        while let Some(d) = delta.entries.get(j) {
            match old_iter.peek() {
                Some(o) if o.place < d.place => {
                    if let Some(o) = old_iter.next() {
                        merged.push(o);
                    }
                }
                Some(o) if o.place == d.place => {
                    if let Some(o) = old_iter.next() {
                        let fact = meet_facts(&o.fact, &d.fact, self.alloc);
                        merged.push(NarrowEntry { place: o.place, fact });
                    }
                    j += 1;
                }
                Some(_) | None => {
                    merged.push(NarrowEntry {
                        place: d.place,
                        fact: d.fact.clone_in(self.alloc),
                    });
                    j += 1;
                }
            }
        }
        for o in old_iter {
            merged.push(o);
        }
        self.entries = merged;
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
    places: Vec<PlaceMeta<'a, 's>, Alloc<'a>>,
    active: NarrowMap<'a, 's>,
    refusals: Vec<(PlaceKey, NarrowRefusal), Alloc<'a>>,
    kills: Vec<(LocalId, KillReason), Alloc<'a>>,
    if_stack: Vec<IfBranchFrame<'a, 's>, Alloc<'a>>,
    shortcircuit_stack: Vec<ShortCircuitFrame<'a, 's>, Alloc<'a>>,
    block_stack: Vec<BlockFrame<'a, 's>, Alloc<'a>>,
    loop_stack: Vec<BlockFrame<'a, 's>, Alloc<'a>>,
    cond_kills_stack: Vec<KillMark, Alloc<'a>>,
    alias_writes: u64,
}

impl<'a, 's> NarrowEnv<'a, 's> {
    /// Creates an empty narrowing environment backed by `alloc`.
    pub fn new_in(alloc: Alloc<'a>) -> Self {
        Self {
            alloc,
            places: Vec::new_in(alloc),
            active: NarrowMap::new_in(alloc),
            refusals: Vec::new_in(alloc),
            kills: Vec::new_in(alloc),
            if_stack: Vec::new_in(alloc),
            shortcircuit_stack: Vec::new_in(alloc),
            block_stack: Vec::new_in(alloc),
            loop_stack: Vec::new_in(alloc),
            cond_kills_stack: Vec::new_in(alloc),
            alias_writes: 0,
        }
    }

    #[inline]
    fn place_index(&self, place: PlaceKey) -> Option<usize> {
        self.places.binary_search_by_key(&place, |m| m.place).ok()
    }

    /// Registers (or updates) a place's borrowck eligibility and declared type domain.
    pub fn register_place(
        &mut self,
        place: PlaceKey,
        eligibility: PlaceEligibility,
        domain: PlaceDomain<'a, 's>,
    ) {
        match self.places.binary_search_by_key(&place, |m| m.place) {
            Ok(idx) => {
                // Registration metadata is shared by every branch. No snapshot may
                // restore a proof made under the old domain or eligibility.
                let root = place.root_local();
                self.invalidate_on_assign(root);
                for frame in self.if_stack.iter_mut() {
                    frame.else_entry.kill_root(root);
                    if let Some(exit) = frame.then_exit.as_mut() {
                        exit.kill_root(root);
                    }
                }
                if let Some(meta) = self.places.get_mut(idx) {
                    *meta = PlaceMeta { place, eligibility, domain };
                }
            }
            Err(idx) => {
                self.places.insert_shift(idx, PlaceMeta { place, eligibility, domain });
            }
        }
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
    pub fn try_narrow_place(
        &mut self,
        place: PlaceKey,
        fact: NarrowFact<'a, 's>,
    ) -> Result<(), NarrowRefusal> {
        let Some(meta) = self.place_index(place).and_then(|idx| self.places.get(idx)) else {
            self.refusals.push((place, NarrowRefusal::UnknownPlace));
            return Err(NarrowRefusal::UnknownPlace);
        };
        if let Err(refusal) = meta.eligibility.check() {
            self.refusals.push((place, refusal));
            return Err(refusal);
        }
        if !meta.domain.accepts(&fact) {
            self.refusals.push((place, NarrowRefusal::IncompatibleNarrowing));
            return Err(NarrowRefusal::IncompatibleNarrowing);
        }
        if meta.domain.covers_whole_domain(&fact) {
            return Ok(());
        }
        if let Some(existing) = self.active.get(place) {
            let merged = meet_facts(existing, &fact, self.alloc);
            self.active.set(place, merged);
        } else {
            self.active.set(place, fact);
        }
        Ok(())
    }

    /// Kill-set invalidation: immediately clears `local` AND all projections rooted at `local`.
    pub fn kill_local(&mut self, local: LocalId, reason: KillReason) {
        self.active.kill_root(local);
        self.kills.push((local, reason));
    }

    /// Invalidates all narrowings rooted at `local` due to reassignment (`x = ...`).
    #[inline]
    pub fn invalidate_on_assign(&mut self, local: LocalId) {
        self.kill_local(local, KillReason::Reassignment);
    }

    /// Invalidates all narrowings rooted at `local` due to `&mut x` / `&out x` borrow.
    #[inline]
    pub fn invalidate_on_mut_borrow(&mut self, local: LocalId) {
        self.kill_local(local, KillReason::MutBorrow);
    }

    /// Invalidates all narrowings rooted at `local` due to a move.
    #[inline]
    pub fn invalidate_on_move(&mut self, local: LocalId) {
        self.kill_local(local, KillReason::Move);
    }

    /// Records the kill-set watermark before evaluating an `if` condition or `&&`/`||` LHS so
    /// any mutation performed inside the condition (`if x.is_some() && { x = None; true }`)
    /// strips stale narrowings from the branch deltas.
    #[inline]
    pub fn begin_cond(&mut self) {
        let mark = self.kill_mark();
        self.cond_kills_stack.push(mark);
    }

    fn kill_mark(&self) -> KillMark {
        KillMark { locals: self.kills.len(), aliases: self.alias_writes }
    }

    pub(super) fn invalidate_aliases(&mut self) {
        self.active.entries.clear();
        self.alias_writes = self.alias_writes.saturating_add(1);
    }

    fn strip_kills(&self, mark: KillMark, map: &mut NarrowMap<'a, 's>) {
        if mark.aliases != self.alias_writes || mark.aliases == u64::MAX {
            map.entries.clear();
            return;
        }
        if map.entries.is_empty() || mark.locals == self.kills.len() {
            return;
        }
        let Some(killed) = self.kills.get(mark.locals..) else {
            map.entries.clear();
            return;
        };
        if let [(root, _)] = killed {
            map.kill_root(*root);
            return;
        }
        let mut roots = blaze_hash::HashSet::new_in(self.alloc);
        for &(local, _) in killed {
            roots.insert(local);
        }
        map.entries.retain(|e| !roots.contains(&e.place.root_local()));
    }

    /// Enters a loop body: drops narrowings on mutable owned locals (which could be reassigned on
    /// a later iteration) while soundly preserving immutable-local and freeze-`&T` narrowings,
    /// and saves a loop-exit frame for `break` joining.
    pub fn enter_loop(&mut self) {
        let mut to_kill: Vec<LocalId, Alloc<'a>> =
            Vec::with_capacity_in(self.active.entries.len().min(MAX_COND_STEPS), self.alloc);
        for entry in self.active.entries.iter() {
            let survives = self
                .place_index(entry.place)
                .and_then(|i| self.places.get(i))
                .is_some_and(|meta| meta.eligibility.survives_loop_backedge());
            if !survives {
                to_kill.push(entry.place.root_local());
            }
        }
        if !to_kill.is_empty() {
            to_kill.sort_unstable();
            to_kill.dedup();
            self.active.entries.retain(|e| to_kill.binary_search(&e.place.root_local()).is_err());
            for &local in to_kill.iter() {
                self.kills.push((local, KillReason::LoopBackedge));
            }
        }
        let pre_block = self.active.clone_in(self.alloc);
        let kills_mark = self.kill_mark();
        self.loop_stack.push(BlockFrame { pre_block, kills_mark });
    }

    /// Exits a loop body: when the loop can `break` (`may_break == true`), restores the pre-loop
    /// environment minus any locals killed inside the loop so post-`break` guard clauses inside
    /// the loop body never leak past the loop.
    pub fn exit_loop(&mut self, may_break: bool) {
        let Some(mut frame) = self.loop_stack.pop() else {
            return;
        };
        if !may_break {
            self.active = NarrowMap::new_in(self.alloc);
            return;
        }
        self.strip_kills(frame.kills_mark, &mut frame.pre_block);
        self.active = frame.pre_block;
    }

    /// Enters the `then` branch of `if cond { then } [else { else_ }]`.
    ///
    /// Applies positive narrowings (`when_true(cond)`) to `self.active` and saves complement
    /// narrowings (`when_false(cond)`) on the `if` stack for `else` or guard-clause exit.
    /// Any local killed during `cond` evaluation (since [`Self::begin_cond`]) is stripped from
    /// both `then` and `else` deltas.
    pub fn enter_if_then(&mut self, arena: &CondArena<'_, 's>, cond: CondId) {
        let cond_kills_mark = self.cond_kills_stack.pop();
        let base = self.active.clone_in(self.alloc);
        let mut fuel = MAX_COND_STEPS;
        let (mut then_delta, mut else_delta) = self.eval_cond_in(&base, arena, cond, 0, &mut fuel);
        if let Some(mark) = cond_kills_mark {
            self.strip_kills(mark, &mut then_delta);
            self.strip_kills(mark, &mut else_delta);
        }
        let mut else_entry = base;
        Self::apply_delta_with(&self.places, &mut else_entry, &else_delta);
        Self::apply_delta_with(&self.places, &mut self.active, &then_delta);
        self.if_stack.push(IfBranchFrame {
            else_entry,
            then_exit: None,
            then_diverges: false,
        });
    }

    /// Finishes the `then` branch and switches `self.active` to the complement-narrowed `else`
    /// branch.
    pub fn switch_to_else(&mut self, then_diverges: bool) {
        let Some(frame) = self.if_stack.last_mut() else {
            return;
        };
        let else_entry = frame.else_entry.clone_in(self.alloc);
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
    pub fn finish_if_no_else(&mut self, then_diverges: bool) {
        let Some(frame) = self.if_stack.pop() else {
            return;
        };
        let then_exit = core::mem::replace(&mut self.active, NarrowMap::new_in(self.alloc));
        if then_diverges {
            self.active = frame.else_entry;
        } else {
            self.active = self.join_maps(&then_exit, &frame.else_entry);
        }
    }

    /// Finishes an `if cond { then } else { else_ }` at the CFG join point.
    ///
    /// - If `then` diverged and `else` did not: `else`'s surviving narrowings persist.
    /// - If `else` diverged and `then` did not: `then`'s surviving narrowings persist.
    /// - If neither diverged: exact CFG lattice intersection of `then_exit` and `else_exit`.
    pub fn finish_if_with_else(&mut self, else_diverges: bool) {
        let Some(frame) = self.if_stack.pop() else {
            return;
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
                self.active = self.join_maps(&then_exit, &else_exit);
            }
        }
    }

    /// Enters the RHS of a short-circuit `lhs && rhs` (assuming `when_true(lhs)`) or
    /// `lhs || rhs` (assuming `when_false(lhs)`).
    pub fn enter_shortcircuit_rhs(&mut self, op: BinOp, arena: &CondArena<'_, 's>, lhs: CondId) {
        let lhs_kills_mark = self.cond_kills_stack.pop();
        let pre_rhs = self.active.clone_in(self.alloc);
        let kills_mark = self.kill_mark();
        let mut fuel = MAX_COND_STEPS;
        let (mut when_true, mut when_false) = self.eval_cond_in(&pre_rhs, arena, lhs, 0, &mut fuel);
        if let Some(mark) = lhs_kills_mark {
            self.strip_kills(mark, &mut when_true);
            self.strip_kills(mark, &mut when_false);
        }
        match op {
            BinOp::And => Self::apply_delta_with(&self.places, &mut self.active, &when_true),
            BinOp::Or => Self::apply_delta_with(&self.places, &mut self.active, &when_false),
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
        self.shortcircuit_stack
            .push(ShortCircuitFrame { pre_rhs, kills_mark });
    }

    /// Exits the RHS of `&&` / `||`, restoring the pre-RHS environment minus any locals killed
    /// while evaluating the RHS.
    pub fn exit_shortcircuit_rhs(&mut self) {
        let Some(mut frame) = self.shortcircuit_stack.pop() else {
            return;
        };
        self.strip_kills(frame.kills_mark, &mut frame.pre_rhs);
        self.active = frame.pre_rhs;
    }

    /// Saves the pre-block narrowing state before entering `{ stmts; tail }`.
    pub fn enter_block(&mut self) {
        let pre_block = self.active.clone_in(self.alloc);
        let kills_mark = self.kill_mark();
        self.block_stack.push(BlockFrame { pre_block, kills_mark });
    }

    /// Exits a block `{ stmts; tail }`.
    ///
    /// If the block had an early `break` (`may_break == true`), joins `self.active` with
    /// `pre_block` (minus any locals killed inside the block) so guard clauses occurring after a
    /// `break` never leak past the labeled block.
    pub fn exit_block(&mut self, may_break: bool) {
        let Some(mut frame) = self.block_stack.pop() else {
            return;
        };
        if may_break {
            self.strip_kills(frame.kills_mark, &mut frame.pre_block);
            let exit_env = core::mem::replace(&mut self.active, NarrowMap::new_in(self.alloc));
            self.active = self.join_maps(&exit_env, &frame.pre_block);
        }
    }

    // ---------------------------------------------------------------------------------------------
    // Condition Evaluation (De Morgan + Short-Circuit Propagation)
    // ---------------------------------------------------------------------------------------------

    fn eval_cond_in(
        &mut self,
        base: &NarrowMap<'a, 's>,
        arena: &CondArena<'_, 's>,
        cond: CondId,
        depth: u32,
        fuel: &mut usize,
    ) -> (NarrowMap<'a, 's>, NarrowMap<'a, 's>) {
        if depth >= MAX_COND_DEPTH || *fuel == 0 {
            return (NarrowMap::new_in(self.alloc), NarrowMap::new_in(self.alloc));
        }
        *fuel -= 1;
        match arena.get(cond) {
            CondNode::Unknown => (NarrowMap::new_in(self.alloc), NarrowMap::new_in(self.alloc)),
            CondNode::Not(inner) => {
                let (t, f) = self.eval_cond_in(base, arena, inner, depth + 1, fuel);
                (f, t)
            }
            CondNode::And(lhs, rhs) => {
                let (lt, lf) = self.eval_cond_in(base, arena, lhs, depth + 1, fuel);
                // Short-circuit: `rhs` runs only when `lhs` is true!
                let mut rhs_base = base.clone_in(self.alloc);
                Self::apply_delta_with(&self.places, &mut rhs_base, &lt);
                let (rt, rf) = self.eval_cond_in(&rhs_base, arena, rhs, depth + 1, fuel);

                // `when_true(a && b) = meet(lt, rt)`
                let mut both_true = lt;
                both_true.refine_with(&rt);

                // De Morgan: `!(a && b) == (!a || !b)` -> `when_false = join(lf, rf)`
                let either_false = self.join_maps(&lf, &rf);
                (both_true, either_false)
            }
            CondNode::Or(lhs, rhs) => {
                let (lt, lf) = self.eval_cond_in(base, arena, lhs, depth + 1, fuel);
                // Short-circuit: `rhs` runs only when `lhs` is false!
                let mut rhs_base = base.clone_in(self.alloc);
                Self::apply_delta_with(&self.places, &mut rhs_base, &lf);
                let (rt, rf) = self.eval_cond_in(&rhs_base, arena, rhs, depth + 1, fuel);

                // `when_true(a || b) = join(lt, rt)`
                let either_true = self.join_maps(&lt, &rt);

                // De Morgan: `!(a || b) == (!a && !b)` -> `when_false = meet(lf, rf)`
                let mut both_false = lf;
                both_false.refine_with(&rf);
                (either_true, both_false)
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

    fn check_eligible_place(&mut self, place: PlaceKey) -> Option<&PlaceMeta<'a, 's>> {
        let Some(meta) = self.place_index(place).and_then(|idx| self.places.get(idx)) else {
            self.refusals.push((place, NarrowRefusal::UnknownPlace));
            return None;
        };
        let eligibility = meta.eligibility;
        if let Err(refusal) = eligibility.check() {
            self.refusals.push((place, refusal));
            return None;
        }
        Some(meta)
    }

    fn eval_is_type(
        &mut self,
        base: &NarrowMap<'a, 's>,
        place: PlaceKey,
        target_ty: Ty,
    ) -> (NarrowMap<'a, 's>, NarrowMap<'a, 's>) {
        let alloc = self.alloc;
        let mut when_true = NarrowMap::new_in(alloc);
        let mut when_false = NarrowMap::new_in(alloc);
        let Some(meta) = self.check_eligible_place(place) else {
            return (when_true, when_false);
        };

        // Determine current candidate member list from active narrowing or declared domain.
        let mut current: Vec<Ty, Alloc<'a>> = Vec::new_in(alloc);
        match base.get(place) {
            Some(NarrowFact::UnionResidual(members)) => {
                current.extend_from_slice(members.as_slice());
            }
            Some(NarrowFact::Exact(t)) => {
                current.push(*t);
            }
            Some(NarrowFact::Never) => {
                when_true.set(place, NarrowFact::Never);
                when_false.set(place, NarrowFact::Never);
                return (when_true, when_false);
            }
            Some(
                NarrowFact::OptionSome { .. }
                | NarrowFact::OptionNone { .. }
                | NarrowFact::ResultOk { .. }
                | NarrowFact::ResultErr { .. }
                | NarrowFact::LiteralUnion(_),
            )
            | None => match &meta.domain {
                PlaceDomain::Union(members) => current.extend_from_slice(members.as_slice()),
                PlaceDomain::Other(t) => current.push(*t),
                PlaceDomain::Option { option_ty, .. } => current.push(*option_ty),
                PlaceDomain::Result { result_ty, .. } => current.push(*result_ty),
                PlaceDomain::LiteralUnion(_) => {}
            },
        }

        if current.is_empty() {
            self.refusals.push((place, NarrowRefusal::IncompatibleNarrowing));
            return (when_true, when_false);
        }

        let contains_target = current.binary_search(&target_ty).is_ok();
        if contains_target {
            when_true.set(place, NarrowFact::Exact(target_ty));
        } else {
            when_true.set(place, NarrowFact::Never);
        }

        let mut residual: Vec<Ty, Alloc<'a>> = Vec::with_capacity_in(current.len().min(MAX_COND_STEPS), alloc);
        for &m in current.iter() {
            if m != target_ty {
                residual.push(m);
            }
        }
        let complement = match residual.as_slice() {
            [] => NarrowFact::Never,
            [only] => NarrowFact::Exact(*only),
            [_, _, ..] => NarrowFact::UnionResidual(residual),
        };
        if !meta.domain.covers_whole_domain(&complement) {
            when_false.set(place, complement);
        }
        (when_true, when_false)
    }

    fn eval_is_option(
        &mut self,
        _base: &NarrowMap<'a, 's>,
        place: PlaceKey,
        positive_is_some: bool,
    ) -> (NarrowMap<'a, 's>, NarrowMap<'a, 's>) {
        let alloc = self.alloc;
        let mut when_true = NarrowMap::new_in(alloc);
        let mut when_false = NarrowMap::new_in(alloc);
        let Some(meta) = self.check_eligible_place(place) else {
            return (when_true, when_false);
        };
        let PlaceDomain::Option { option_ty, inner_ty } = meta.domain else {
            self.refusals.push((place, NarrowRefusal::IncompatibleNarrowing));
            return (when_true, when_false);
        };
        let some_fact = NarrowFact::OptionSome { option_ty, inner_ty };
        let none_fact = NarrowFact::OptionNone { option_ty };
        if positive_is_some {
            when_true.set(place, some_fact);
            when_false.set(place, none_fact);
        } else {
            when_true.set(place, none_fact);
            when_false.set(place, some_fact);
        }
        (when_true, when_false)
    }

    fn eval_is_result(
        &mut self,
        _base: &NarrowMap<'a, 's>,
        place: PlaceKey,
        positive_is_ok: bool,
    ) -> (NarrowMap<'a, 's>, NarrowMap<'a, 's>) {
        let alloc = self.alloc;
        let mut when_true = NarrowMap::new_in(alloc);
        let mut when_false = NarrowMap::new_in(alloc);
        let Some(meta) = self.check_eligible_place(place) else {
            return (when_true, when_false);
        };
        let PlaceDomain::Result { result_ty, ok_ty, err_ty } = meta.domain else {
            self.refusals.push((place, NarrowRefusal::IncompatibleNarrowing));
            return (when_true, when_false);
        };
        let ok_fact = NarrowFact::ResultOk { result_ty, ok_ty, err_ty };
        let err_fact = NarrowFact::ResultErr { result_ty, ok_ty, err_ty };
        if positive_is_ok {
            when_true.set(place, ok_fact);
            when_false.set(place, err_fact);
        } else {
            when_true.set(place, err_fact);
            when_false.set(place, ok_fact);
        }
        (when_true, when_false)
    }

    fn eval_literal_cmp(
        &mut self,
        base: &NarrowMap<'a, 's>,
        place: PlaceKey,
        atom: LiteralAtom<'s>,
        is_eq: bool,
    ) -> (NarrowMap<'a, 's>, NarrowMap<'a, 's>) {
        let alloc = self.alloc;
        let mut when_true = NarrowMap::new_in(alloc);
        let mut when_false = NarrowMap::new_in(alloc);
        let Some(meta) = self.check_eligible_place(place) else {
            return (when_true, when_false);
        };

        let current_set = match base.get(place) {
            Some(NarrowFact::LiteralUnion(set)) => set.clone_in(alloc),
            Some(NarrowFact::Never) => {
                when_true.set(place, NarrowFact::Never);
                when_false.set(place, NarrowFact::Never);
                return (when_true, when_false);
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
                    self.refusals.push((place, NarrowRefusal::IncompatibleNarrowing));
                    return (when_true, when_false);
                }
            },
        };

        let eq_fact = if current_set.contains(atom) {
            NarrowFact::LiteralUnion(LiteralUnionSet::singleton(atom, alloc))
        } else {
            NarrowFact::Never
        };
        let remaining = current_set.subtract_atom(atom, alloc);
        let ne_fact = if remaining.is_empty() {
            NarrowFact::Never
        } else {
            NarrowFact::LiteralUnion(remaining)
        };

        if is_eq {
            when_true.set(place, eq_fact);
            if !meta.domain.covers_whole_domain(&ne_fact) {
                when_false.set(place, ne_fact);
            }
        } else {
            if !meta.domain.covers_whole_domain(&ne_fact) {
                when_true.set(place, ne_fact);
            }
            when_false.set(place, eq_fact);
        }
        (when_true, when_false)
    }

    fn apply_delta_with(
        places: &[PlaceMeta<'a, 's>],
        target: &mut NarrowMap<'a, 's>,
        delta: &NarrowMap<'a, 's>,
    ) {
        target.refine_with(delta);
        // Normalize away any fact that widened back to the place's entire declared domain in one O(E log P) pass.
        target.entries.retain(|entry| {
            !places
                .binary_search_by_key(&entry.place, |m| m.place)
                .ok()
                .and_then(|idx| places.get(idx))
                .is_some_and(|meta| meta.domain.covers_whole_domain(&entry.fact))
        });
    }

    /// Exact CFG join-point lattice intersection of two branch environments.
    ///
    /// A place survives in the joined environment ONLY if it is narrowed in BOTH `lhs` and `rhs`,
    /// and the lattice join `fact_lhs ∨ fact_rhs` stays strictly narrower than the place's
    /// declared domain. Runs in O(|lhs| + |rhs|) sorted merge.
    fn join_maps(&self, lhs: &NarrowMap<'a, 's>, rhs: &NarrowMap<'a, 's>) -> NarrowMap<'a, 's> {
        let mut entries =
            Vec::with_capacity_in(lhs.entries.len().min(rhs.entries.len()).min(MAX_COND_STEPS), self.alloc);
        let (mut i, mut j) = (0usize, 0usize);
        while let (Some(le), Some(re)) = (lhs.entries.get(i), rhs.entries.get(j)) {
            match le.place.cmp(&re.place) {
                core::cmp::Ordering::Less => i += 1,
                core::cmp::Ordering::Greater => j += 1,
                core::cmp::Ordering::Equal => {
                    if let Some(merged) = join_facts(&le.fact, &re.fact, self.alloc) {
                        let covers_all = self
                            .place_index(le.place)
                            .and_then(|idx| self.places.get(idx))
                            .is_some_and(|meta| meta.domain.covers_whole_domain(&merged));
                        if !covers_all {
                            entries.push(NarrowEntry { place: le.place, fact: merged });
                        }
                    }
                    i += 1;
                    j += 1;
                }
            }
        }
        NarrowMap { entries, alloc: self.alloc }
    }
}

/// Lattice meet (`a ∧ b`, conjunction) of two [`NarrowFact`]s for the same place.
fn meet_facts<'a, 's>(
    a: &NarrowFact<'_, 's>,
    b: &NarrowFact<'_, 's>,
    alloc: Alloc<'a>,
) -> NarrowFact<'a, 's> {
    match (a, b) {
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
            let mut inter = Vec::with_capacity_in(m1.len().min(m2.len()).min(MAX_COND_STEPS), alloc);
            let (mut i, mut j) = (0usize, 0usize);
            while let (Some(&t1), Some(&t2)) = (m1.get(i), m2.get(j)) {
                match t1.cmp(&t2) {
                    core::cmp::Ordering::Less => i += 1,
                    core::cmp::Ordering::Greater => j += 1,
                    core::cmp::Ordering::Equal => {
                        inter.push(t1);
                        i += 1;
                        j += 1;
                    }
                }
            }
            match inter.as_slice() {
                [] => NarrowFact::Never,
                [only] => NarrowFact::Exact(*only),
                [_, _, ..] => NarrowFact::UnionResidual(inter),
            }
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
            if inter.is_empty() {
                NarrowFact::Never
            } else {
                NarrowFact::LiteralUnion(inter)
            }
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
    }
}

/// Lattice join (`a ∨ b`, disjunction / CFG merge) of two [`NarrowFact`]s for the same place.
///
/// Returns `None` when the join widens all the way back to the un-narrowed original type.
fn join_facts<'a, 'b, 's>(
    a: &NarrowFact<'b, 's>,
    b: &NarrowFact<'b, 's>,
    alloc: Alloc<'a>,
) -> Option<NarrowFact<'a, 's>> {
    match (a, b) {
        (NarrowFact::Never, other) | (other, NarrowFact::Never) => Some(other.clone_in(alloc)),
        (NarrowFact::Exact(t1), NarrowFact::Exact(t2)) => {
            if *t1 == *t2 {
                Some(NarrowFact::Exact(*t1))
            } else {
                let mut merged = Vec::with_capacity_in(2, alloc);
                if *t1 < *t2 {
                    merged.push(*t1);
                    merged.push(*t2);
                } else {
                    merged.push(*t2);
                    merged.push(*t1);
                }
                Some(NarrowFact::UnionResidual(merged))
            }
        }
        (NarrowFact::Exact(t), NarrowFact::UnionResidual(rem))
        | (NarrowFact::UnionResidual(rem), NarrowFact::Exact(t)) => {
            match rem.binary_search(t) {
                Ok(_) => {
                    let mut merged = Vec::with_capacity_in(rem.len().min(MAX_COND_STEPS), alloc);
                    merged.extend_from_slice(rem.as_slice());
                    Some(NarrowFact::UnionResidual(merged))
                }
                Err(pos) => {
                    let mut merged = Vec::with_capacity_in(rem.len().saturating_add(1).min(MAX_COND_STEPS), alloc);
                    if let Some(head) = rem.get(..pos) {
                        merged.extend_from_slice(head);
                    }
                    merged.push(*t);
                    if let Some(tail) = rem.get(pos..) {
                        merged.extend_from_slice(tail);
                    }
                    Some(NarrowFact::UnionResidual(merged))
                }
            }
        }
        (NarrowFact::UnionResidual(m1), NarrowFact::UnionResidual(m2)) => {
            let mut merged = Vec::with_capacity_in(m1.len().saturating_add(m2.len()).min(MAX_COND_STEPS), alloc);
            let (mut i, mut j) = (0usize, 0usize);
            while let (Some(&t1), Some(&t2)) = (m1.get(i), m2.get(j)) {
                match t1.cmp(&t2) {
                    core::cmp::Ordering::Less => {
                        merged.push(t1);
                        i += 1;
                    }
                    core::cmp::Ordering::Greater => {
                        merged.push(t2);
                        j += 1;
                    }
                    core::cmp::Ordering::Equal => {
                        merged.push(t1);
                        i += 1;
                        j += 1;
                    }
                }
            }
            if let Some(rest) = m1.get(i..) {
                merged.extend_from_slice(rest);
            }
            if let Some(rest) = m2.get(j..) {
                merged.extend_from_slice(rest);
            }
            Some(NarrowFact::UnionResidual(merged))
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
    }
}

// =================================================================================================
// Live `Machine` Wiring (rules/control.rs, rules/op.rs, rules/block.rs, rules/method.rs)
// =================================================================================================

impl<'a, W: World, C: TypeCtx> Machine<'_, '_, '_, 'a, W, C> {
    /// Marks the start of evaluating an `if` condition or `&&`/`||` LHS (`rules/control.rs`, `rules/op.rs`).
    pub(crate) fn smartcast_begin_cond(&mut self) {
        if self.body.blaze_edition.is_none() || self.mode != blaze_zir::FnMode::Exec {
            return;
        }
        self.smartcast_env.begin_cond();
    }

    /// Enters the `then` branch of `if cond { then } [else { else_ }]` (`rules/control.rs`).
    pub(crate) fn smartcast_enter_if_then(&mut self, cond: ExprId) -> Result<(), Stop> {
        if self.body.blaze_edition.is_none() || self.mode != blaze_zir::FnMode::Exec {
            return Ok(());
        }
        let mut arena = CondArena::new_in(self.alloc);
        let root = self.extract_smartcast_cond(cond, &mut arena, 0)?;
        self.smartcast_env.enter_if_then(&arena, root);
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
    pub(crate) fn smartcast_finish_if_no_else(&mut self, then_diverges: bool) {
        if self.body.blaze_edition.is_none() || self.mode != blaze_zir::FnMode::Exec {
            return;
        }
        self.smartcast_env.finish_if_no_else(then_diverges);
    }

    /// Completes an `if/else` at the CFG join point (`rules/control.rs`).
    pub(crate) fn smartcast_finish_if_with_else(&mut self, else_diverges: bool) {
        if self.body.blaze_edition.is_none() || self.mode != blaze_zir::FnMode::Exec {
            return;
        }
        self.smartcast_env.finish_if_with_else(else_diverges);
    }

    /// Enters a loop body, clearing mutable-local narrowings and saving a loop-exit frame (`rules/control.rs`).
    pub(crate) fn smartcast_enter_loop(&mut self) {
        if self.body.blaze_edition.is_none() || self.mode != blaze_zir::FnMode::Exec {
            return;
        }
        self.smartcast_env.enter_loop();
    }

    /// Exits a loop body, restoring pre-loop narrowings minus loop kills when `may_break` (`rules/control.rs`).
    pub(crate) fn smartcast_exit_loop(&mut self, may_break: bool) {
        if self.body.blaze_edition.is_none() || self.mode != blaze_zir::FnMode::Exec {
            return;
        }
        self.smartcast_env.exit_loop(may_break);
    }

    /// Enters the RHS of a short-circuit `&&` or `||` (`rules/op.rs`).
    pub(crate) fn smartcast_enter_shortcircuit_rhs(&mut self, op: BinOp, lhs: ExprId) -> Result<(), Stop> {
        if self.body.blaze_edition.is_none() || self.mode != blaze_zir::FnMode::Exec {
            return Ok(());
        }
        let mut arena = CondArena::new_in(self.alloc);
        let lhs_cond = self.extract_smartcast_cond(lhs, &mut arena, 0)?;
        self.smartcast_env.enter_shortcircuit_rhs(op, &arena, lhs_cond);
        Ok(())
    }

    /// Exits the RHS of a short-circuit `&&` or `||` (`rules/op.rs`).
    pub(crate) fn smartcast_exit_shortcircuit_rhs(&mut self) {
        if self.body.blaze_edition.is_none() || self.mode != blaze_zir::FnMode::Exec {
            return;
        }
        self.smartcast_env.exit_shortcircuit_rhs();
    }

    /// Saves smartcast scope before a block (`rules/block.rs`).
    pub(crate) fn smartcast_enter_block(&mut self) {
        if self.body.blaze_edition.is_none() || self.mode != blaze_zir::FnMode::Exec {
            return;
        }
        self.smartcast_env.enter_block();
    }

    /// Restores/joins smartcast scope on block exit (`rules/block.rs`).
    pub(crate) fn smartcast_exit_block(&mut self, may_break: bool) {
        if self.body.blaze_edition.is_none() || self.mode != blaze_zir::FnMode::Exec {
            return;
        }
        self.smartcast_env.exit_block(may_break);
    }

    /// Invalidates narrowings rooted at `lhs` on assignment or compound assignment (`rules/op.rs`).
    pub(crate) fn smartcast_on_assign(&mut self, lhs: ExprId) -> Result<(), Stop> {
        if self.body.blaze_edition.is_none() || self.mode != blaze_zir::FnMode::Exec {
            return Ok(());
        }
        if let Some(root) = self.extract_root_local(lhs)? {
            self.smartcast_env.invalidate_on_assign(root);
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
            self.smartcast_env.invalidate_on_mut_borrow(root);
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
            self.smartcast_env.invalidate_on_move(root);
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
        self.smartcast_env.register_place(place, eligibility, domain);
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
                let mut members = crate::scratch_vec::<Ty>(self.alloc);
                with alloc = self.alloc { members.try_extend_from_iter((0..n).map(|i| self.ty.list_get(list, i))) }
                    .map_err(crate::error::table_alloc)?;
                Ok(PlaceDomain::union(&members, self.alloc))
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
        let mut work: Vec<Ty, Alloc<'a>> = Vec::new_in(self.alloc);
        // Key cycle/DAG deduplication by full instantiated `Ty` (including generic args), never
        // bare `ItemKey`, so `(Wrapper<u32>, Wrapper<Cell<u32>>)` never skips `Wrapper<Cell<u32>>`!
        let mut seen_tys = blaze_hash::HashSet::new_in(self.alloc);
        work.push(root_ty);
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
                        work.push(fty);
                    }
                }
                TyView::Tuple(l) | TyView::Record(_, l) | TyView::Union(l) => {
                    let n = self.ty.list_len(l);
                    let available = MAX_INTERIOR_MUT_STEPS - steps;
                    if n.saturating_add(u32::try_from(work.len()).unwrap_or(u32::MAX)) > available {
                        return Ok(Some(InteriorMutKind::UnsafeCell));
                    }
                    for i in 0..n {
                        work.push(self.ty.list_get(l, i));
                    }
                }
                TyView::Array(elem, _) | TyView::Slice(elem) | TyView::Pat(elem, _) => {
                    work.push(elem);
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
        arena: &mut CondArena<'a, 'static>,
        depth: u32,
    ) -> Result<CondId, Stop> {
        if depth >= MAX_COND_DEPTH || arena.nodes.len() >= MAX_COND_STEPS {
            return Ok(arena.push(CondNode::Unknown));
        }
        for _ in 0..MAX_PLACE_PEEL_DEPTH {
            if let Expr::Paren(inner) = self.body.expr(cond)? {
                cond = inner;
            } else {
                break;
            }
        }
        match self.body.expr(cond)? {
            Expr::Unary { op: UnOp::Not, operand } => {
                let raw = self.expr_ty.get(operand.ix()).copied()
                    .ok_or(crate::error::CheckError::Malformed(crate::error::Malformed::Expr(operand)))?;
                let operand_ty = self.try_structurally_resolve(raw)?;
                if !matches!(self.view(operand_ty), TyView::Bool) {
                    return Ok(arena.push(CondNode::Unknown));
                }
                let inner = self.extract_smartcast_cond(operand, arena, depth + 1)?;
                Ok(arena.push(CondNode::Not(inner)))
            }
            Expr::Binary { op: BinOp::And, lhs, rhs } => {
                let l = self.extract_smartcast_cond(lhs, arena, depth + 1)?;
                let r = self.extract_smartcast_cond(rhs, arena, depth + 1)?;
                Ok(arena.push(CondNode::And(l, r)))
            }
            Expr::Binary { op: BinOp::Or, lhs, rhs } => {
                let l = self.extract_smartcast_cond(lhs, arena, depth + 1)?;
                let r = self.extract_smartcast_cond(rhs, arena, depth + 1)?;
                Ok(arena.push(CondNode::Or(l, r)))
            }
            // PartialEq, Not on non-bools, and methods named is_some / is_ok
            // can have arbitrary implementations. Only typed patterns prove a tag.
            Expr::Let { pat, init } => {
                let Some(place) = self.extract_place_key(init)? else {
                    return Ok(arena.push(CondNode::Unknown));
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
                            return Ok(arena.push(CondNode::Unknown));
                        };
                        let Some(&raw) = self.pat_ty.get(pat.ix()) else {
                            return Ok(arena.push(CondNode::Unknown));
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
                                return Ok(arena.push(CondNode::IsType { place, target_ty }));
                            }
                        }
                    }
                    Pat::Path(_) | Pat::TupleStruct { .. } => {
                        if let Pat::TupleStruct { elems, .. } = self.body.pat(pat)? {
                            if !self.all_subpats_irrefutable(elems)? {
                                return Ok(arena.push(CondNode::Unknown));
                            }
                        }
                        let ctor = self.defs.iter().rev()
                            .find(|&&(at, _)| at == crate::diag::At::Pat(pat))
                            .map(|&(_, def)| def);
                        let Some(Def::Ctor { adt: key, variant, .. }) = ctor else {
                            return Ok(arena.push(CondNode::Unknown));
                        };
                        // A same-named constructor from another enum proves nothing.
                        let Some(meta) = self.smartcast_env.place_index(place)
                            .and_then(|idx| self.smartcast_env.places.get(idx)) else {
                            return Ok(arena.push(CondNode::Unknown));
                        };
                        let declared = match &meta.domain {
                            PlaceDomain::Option { option_ty, .. } => *option_ty,
                            PlaceDomain::Result { result_ty, .. } => *result_ty,
                            PlaceDomain::Union(_) | PlaceDomain::LiteralUnion(_) | PlaceDomain::Other(_) => {
                                return Ok(arena.push(CondNode::Unknown));
                            }
                        };
                        if !matches!(self.view(declared), TyView::Adt(k, _) if k == key) {
                            return Ok(arena.push(CondNode::Unknown));
                        }
                        let Some(adt) = self.reads.adt(key)? else {
                            return Ok(arena.push(CondNode::Unknown));
                        };
                        let Ok(index) = usize::try_from(variant) else {
                            return Ok(arena.push(CondNode::Unknown));
                        };
                        let Some(v) = adt.variants.get(index) else {
                            return Ok(arena.push(CondNode::Unknown));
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
                        return Ok(arena.push(node));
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
                Ok(arena.push(CondNode::Unknown))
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
            | Expr::Asm { .. } => Ok(arena.push(CondNode::Unknown)),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const USER: Ty = Ty(10);
    const NOT_FOUND: Ty = Ty(11);
    const TIMEOUT: Ty = Ty(12);
    const OPT_USER: Ty = Ty(20);
    const RES_USER_ERR: Ty = Ty(30);
    const ERR_TY: Ty = Ty(31);

    #[test]
    fn guard_clause_narrowing_steps_union_down_to_single_member() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut env = NarrowEnv::new_in(alloc);
        let x = PlaceKey::Local(PatId(1));
        env.register_place(
            x,
            PlaceEligibility::ImmutableLocal,
            PlaceDomain::union(&[USER, NOT_FOUND, TIMEOUT], alloc),
        );

        let mut arena = CondArena::new_in(alloc);
        let c_timeout = arena.push(CondNode::IsType { place: x, target_ty: TIMEOUT });
        let c_not_found = arena.push(CondNode::IsType { place: x, target_ty: NOT_FOUND });

        // `if x is Timeout { return retry(); }`
        env.enter_if_then(&arena, c_timeout);
        assert_eq!(env.lookup(x), Some(&NarrowFact::Exact(TIMEOUT)));
        env.finish_if_no_else(true); // then diverges -> complement persists!

        let mut expected_rem = Vec::with_capacity_in(2, alloc);
        expected_rem.push(USER);
        expected_rem.push(NOT_FOUND);
        assert_eq!(env.lookup(x), Some(&NarrowFact::UnionResidual(expected_rem)));

        // `if x is NotFound { return default_user(); }`
        env.enter_if_then(&arena, c_not_found);
        assert_eq!(env.lookup(x), Some(&NarrowFact::Exact(NOT_FOUND)));
        env.finish_if_no_else(true); // then diverges -> collapses to Exact(USER)!

        assert_eq!(env.lookup(x), Some(&NarrowFact::Exact(USER)));
        assert_eq!(env.active_narrowed_ty(x, TIMEOUT), USER);
    }

    #[test]
    fn disjunctive_guard_clause_narrows_two_variants_in_one_step() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut env = NarrowEnv::new_in(alloc);
        let x = PlaceKey::Local(PatId(2));
        env.register_place(
            x,
            PlaceEligibility::ImmutableLocal,
            PlaceDomain::union(&[USER, NOT_FOUND, TIMEOUT], alloc),
        );

        // `if x is Timeout || x is NotFound { return; }`
        let mut arena = CondArena::new_in(alloc);
        let c_t = arena.push(CondNode::IsType { place: x, target_ty: TIMEOUT });
        let c_nf = arena.push(CondNode::IsType { place: x, target_ty: NOT_FOUND });
        let c_or = arena.push(CondNode::Or(c_t, c_nf));

        env.enter_if_then(&arena, c_or);
        let mut expected_err = Vec::with_capacity_in(2, alloc);
        expected_err.push(NOT_FOUND);
        expected_err.push(TIMEOUT);
        assert_eq!(env.lookup(x), Some(&NarrowFact::UnionResidual(expected_err)));
        env.finish_if_no_else(true);

        // After the guard clause, x is statically `User`!
        assert_eq!(env.lookup(x), Some(&NarrowFact::Exact(USER)));
    }

    #[test]
    fn option_and_result_narrowing_with_logical_negation_and_conjunction() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut env = NarrowEnv::new_in(alloc);
        let opt = PlaceKey::Local(PatId(3));
        let res = PlaceKey::Local(PatId(4));
        env.register_place(
            opt,
            PlaceEligibility::ImmutableLocal,
            PlaceDomain::Option { option_ty: OPT_USER, inner_ty: USER },
        );
        env.register_place(
            res,
            PlaceEligibility::ImmutableLocal,
            PlaceDomain::Result { result_ty: RES_USER_ERR, ok_ty: USER, err_ty: ERR_TY },
        );

        let mut arena = CondArena::new_in(alloc);
        // `if opt is None { return; }` -> opt is statically `User` after!
        let c_none = arena.push(CondNode::IsNone { place: opt });
        env.enter_if_then(&arena, c_none);
        assert_eq!(env.lookup(opt), Some(&NarrowFact::OptionNone { option_ty: OPT_USER }));
        env.finish_if_no_else(true);
        assert_eq!(
            env.lookup(opt),
            Some(&NarrowFact::OptionSome { option_ty: OPT_USER, inner_ty: USER })
        );
        assert_eq!(env.active_narrowed_ty(opt, OPT_USER), USER);

        // `if !(res is Err) { /* Ok(User) */ } else { /* Err(ERR_TY) */ }`
        let c_err = arena.push(CondNode::IsErr { place: res });
        let c_not_err = arena.push(CondNode::Not(c_err));
        env.enter_if_then(&arena, c_not_err);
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

        env.finish_if_with_else(false);
        // After join of Ok and Err, `res` returns to un-narrowed `Result<User, Err>`!
        assert_eq!(env.lookup(res), None);

        // De Morgan soundness on `&&`: `if x is Some && unknown { ... } else { ... }`
        // MUST narrow `x` in `then`, and MUST NOT falsely narrow `x` to `None` in `else`.
        let opt2 = PlaceKey::Local(PatId(5));
        env.register_place(
            opt2,
            PlaceEligibility::ImmutableLocal,
            PlaceDomain::Option { option_ty: OPT_USER, inner_ty: USER },
        );
        let c_some = arena.push(CondNode::IsSome { place: opt2 });
        let c_unk = arena.push(CondNode::Unknown);
        let c_and = arena.push(CondNode::And(c_some, c_unk));
        env.enter_if_then(&arena, c_and);
        assert_eq!(env.active_narrowed_ty(opt2, OPT_USER), USER);
        env.switch_to_else(false);
        assert_eq!(env.lookup(opt2), None);
        env.finish_if_with_else(false);
        assert_eq!(env.lookup(opt2), None);
    }

    #[test]
    fn soundness_kill_set_invalidation_on_assign_mut_borrow_move_and_interior_mut() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut env = NarrowEnv::new_in(alloc);
        let local_x = PatId(10);
        let x = PlaceKey::Local(local_x);
        let x_field = PlaceKey::Field { root: local_x, field: Name::of("data") };
        env.register_place(
            x,
            PlaceEligibility::UnmutatedOwnedLocal,
            PlaceDomain::Option { option_ty: OPT_USER, inner_ty: USER },
        );
        env.register_place(
            x_field,
            PlaceEligibility::UnmutatedOwnedLocal,
            PlaceDomain::Option { option_ty: OPT_USER, inner_ty: USER },
        );

        let mut arena = CondArena::new_in(alloc);
        let c_none_x = arena.push(CondNode::IsNone { place: x });
        let c_none_f = arena.push(CondNode::IsNone { place: x_field });

        // Narrow both `x` and `x.data` via guard clauses.
        env.enter_if_then(&arena, c_none_x);
        env.finish_if_no_else(true);
        env.enter_if_then(&arena, c_none_f);
        env.finish_if_no_else(true);
        assert_eq!(env.active_narrowed_ty(x, OPT_USER), USER);
        assert_eq!(env.active_narrowed_ty(x_field, OPT_USER), USER);

        // Reassignment `x = other` MUST clear BOTH `x` and `x.data`!
        env.invalidate_on_assign(local_x);
        assert_eq!(env.lookup(x), None);
        assert_eq!(env.lookup(x_field), None);

        // Re-narrow, then `&mut x` MUST clear narrowing!
        env.enter_if_then(&arena, c_none_x);
        env.finish_if_no_else(true);
        assert_eq!(env.active_narrowed_ty(x, OPT_USER), USER);
        env.invalidate_on_mut_borrow(local_x);
        assert_eq!(env.lookup(x), None);

        // Re-narrow, then move of `x` MUST clear narrowing!
        env.enter_if_then(&arena, c_none_x);
        env.finish_if_no_else(true);
        env.invalidate_on_move(local_x);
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
        );
        let c_cell_some = arena.push(CondNode::IsSome { place: cell_place });
        env.enter_if_then(&arena, c_cell_some);
        assert_eq!(env.lookup(cell_place), None);
        env.finish_if_no_else(false);
        assert!(
            env.refusals()
                .contains(&(cell_place, NarrowRefusal::InteriorMutability(InteriorMutKind::Cell)))
        );
    }

    #[test]
    fn cfg_join_point_lattice_intersection_never_leaks_one_branch() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut env = NarrowEnv::new_in(alloc);
        let x = PlaceKey::Local(PatId(20));
        env.register_place(
            x,
            PlaceEligibility::UnmutatedOwnedLocal,
            PlaceDomain::union(&[USER, NOT_FOUND, TIMEOUT], alloc),
        );

        let mut arena = CondArena::new_in(alloc);
        let c_unk = arena.push(CondNode::Unknown);
        let c_user = arena.push(CondNode::IsType { place: x, target_ty: USER });

        // Outer `if flag { if x is User { ... } } else { /* no narrowing */ }`
        env.enter_if_then(&arena, c_unk);
        assert_eq!(env.try_narrow_place(x, NarrowFact::Exact(USER)), Ok(()));
        assert_eq!(env.lookup(x), Some(&NarrowFact::Exact(USER)));
        env.switch_to_else(false);
        assert_eq!(env.lookup(x), None);
        env.finish_if_with_else(false);
        // Narrowing only in `then` MUST NOT leak past the join!
        assert_eq!(env.lookup(x), None);

        // Narrowing to `User` in BOTH branches DOES survive the join!
        env.enter_if_then(&arena, c_unk);
        assert_eq!(env.try_narrow_place(x, NarrowFact::Exact(USER)), Ok(()));
        env.switch_to_else(false);
        assert_eq!(env.try_narrow_place(x, NarrowFact::Exact(USER)), Ok(()));
        env.finish_if_with_else(false);
        assert_eq!(env.lookup(x), Some(&NarrowFact::Exact(USER)));

        // Reassigning `x` inside only one branch of a subsequent `if flag { x = ...; }`
        // MUST invalidate the pre-`if` narrowing at the join!
        env.enter_if_then(&arena, c_unk);
        env.invalidate_on_assign(PatId(20));
        env.finish_if_no_else(false);
        assert_eq!(env.lookup(x), None);

        // Narrowing via `if x is User { ... } else { return; }` (else diverges -> positive persists!)
        env.enter_if_then(&arena, c_user);
        env.switch_to_else(false);
        env.finish_if_with_else(true);
        assert_eq!(env.lookup(x), Some(&NarrowFact::Exact(USER)));
    }

    #[test]
    fn literal_singleton_union_smartcast_narrowing_with_guard_clauses() {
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
        );

        let mut arena = CondArena::new_in(alloc);
        let c_get = arena.push(CondNode::EqLiteral {
            place: method,
            atom: LiteralAtom::Str("GET"),
        });
        let c_post = arena.push(CondNode::EqLiteral {
            place: method,
            atom: LiteralAtom::Str("POST"),
        });

        // `if method == "GET" { return; }`
        env.enter_if_then(&arena, c_get);
        assert_eq!(
            env.lookup(method).and_then(NarrowFact::literal_union).and_then(LiteralUnionSet::sole_atom),
            Some(LiteralAtom::Str("GET"))
        );
        env.finish_if_no_else(true);

        // After guard: method is `"POST" | "DELETE"`!
        let Ok(post_or_delete) = LiteralUnionSet::from_strs(&["POST", "DELETE"], alloc) else {
            panic!("post_or_delete");
        };
        assert_eq!(
            env.lookup(method).and_then(NarrowFact::literal_union),
            Some(&post_or_delete)
        );

        // `if method == "POST" { return; }` -> collapses to singleton `"DELETE"`!
        env.enter_if_then(&arena, c_post);
        env.finish_if_no_else(true);
        assert_eq!(
            env.lookup(method).and_then(NarrowFact::literal_union).and_then(LiteralUnionSet::sole_atom),
            Some(LiteralAtom::Str("DELETE"))
        );

        // Incompatible `IsType` predicate on a `LiteralUnion` place MUST be refused!
        let c_bad = arena.push(CondNode::IsType { place: method, target_ty: USER });
        env.enter_if_then(&arena, c_bad);
        env.finish_if_no_else(false);
        assert!(env.refusals().contains(&(method, NarrowRefusal::IncompatibleNarrowing)));
    }

    #[test]
    fn replacement_metadata_invalidates_both_if_paths() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut env = NarrowEnv::new_in(alloc);
        let x = PlaceKey::Local(PatId(1));
        env.register_place(x, PlaceEligibility::ImmutableLocal,
            PlaceDomain::Option { option_ty: OPT_USER, inner_ty: USER });
        let mut arena = CondArena::new_in(alloc);
        let cond = arena.push(CondNode::IsSome { place: x });
        env.enter_if_then(&arena, cond);
        env.switch_to_else(false);
        assert!(env.lookup(x).is_some());
        env.register_place(x, PlaceEligibility::MutRefAliased, PlaceDomain::Other(OPT_USER));
        assert_eq!(env.lookup(x), None);
        env.finish_if_with_else(true);
        assert_eq!(env.lookup(x), None);

        // Replacing metadata in the then arm must also invalidate the implicit
        // else path, even if the then arm subsequently diverges.
        env.register_place(x, PlaceEligibility::ImmutableLocal,
            PlaceDomain::Option { option_ty: OPT_USER, inner_ty: USER });
        env.enter_if_then(&arena, cond);
        assert!(env.lookup(x).is_some());
        env.register_place(x, PlaceEligibility::MutRefAliased, PlaceDomain::Other(OPT_USER));
        env.finish_if_no_else(true);
        assert_eq!(env.lookup(x), None);
    }

    #[test]
    fn alias_write_clears_saved_facts_and_condition_deltas() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut env = NarrowEnv::new_in(alloc);
        let mut arena = CondArena::new_in(alloc);
        let x = PlaceKey::Local(PatId(20));
        let field = PlaceKey::TupleField { root: PatId(20), index: 0 };
        for place in [x, field] {
            env.register_place(place, PlaceEligibility::ImmutableLocal,
                PlaceDomain::Option { option_ty: OPT_USER, inner_ty: USER });
        }
        let some = arena.push(CondNode::IsSome { place: x });
        let none = arena.push(CondNode::IsNone { place: field });
        env.enter_if_then(&arena, some);
        env.enter_loop();
        env.enter_block();
        env.begin_cond();
        env.begin_cond();
        env.enter_shortcircuit_rhs(BinOp::Or, &arena, none);
        assert_eq!(env.active_narrowed_ty(field, OPT_USER), USER);
        env.invalidate_aliases();
        env.exit_shortcircuit_rhs();
        env.enter_if_then(&arena, none);
        assert_eq!(env.lookup(field), None);
        env.finish_if_no_else(true);
        assert_eq!(env.lookup(field), None);
        env.exit_block(true);
        env.exit_loop(true);
        assert_eq!(env.lookup(x), None);
        env.finish_if_no_else(false);
    }

    #[test]
    fn indirect_and_deep_writes_and_untrusted_discriminants() {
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
        let mut m = Machine::new_in(b.view(ItemKey(42), fake), reads, &mut cx, Plant::None, alloc)
            .expect("checker");
        let empty = m.common.empty;
        let ty = m.mk(TyView::Adt(open, empty)).expect("enum");
        assert!(matches!(m.classify_place_domain(ty), Ok(PlaceDomain::Other(_))));
        let field = PlaceKey::Field { root: x, field: Name::of("data") };
        m.smartcast_env.register_place(field, PlaceEligibility::UnmutatedOwnedLocal,
            PlaceDomain::union(&[USER, TIMEOUT], alloc));
        for target in [indirect, deep] {
            m.smartcast_env.try_narrow_place(field, NarrowFact::Exact(USER)).expect("narrow");
            m.smartcast_on_assign(target).expect("write");
            assert_eq!(m.smartcast_env.lookup(field), None);
        }
        let mut arena = CondArena::new_in(alloc);
        let id = m.extract_smartcast_cond(fake, &mut arena, 0).expect("condition");
        assert!(matches!(arena.get(id), CondNode::Unknown));
    }

    #[test]
    fn typed_if_let_uses_the_selected_union_member_and_arm_facts_do_not_escape() {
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
        let mut m = Machine::new_in(view, reads, &mut cx, Plant::None, alloc).expect("checker");
        let selected = m.common.bool_;
        let other = m.common.u8_;
        let list = m.mk_list(&[selected, other]).expect("members");
        let union = m.mk(TyView::Union(list)).expect("union");
        m.local_ty[x.ix()] = union;
        m.pat_ty[pat.ix()] = union;
        m.union_pats.push((pat, crate::columns::UnionPat::Variant(0)));
        let place = PlaceKey::Local(x);
        m.smartcast_enter_block();
        m.smartcast_begin_cond();
        m.smartcast_enter_if_then(cond).expect("pattern guard");
        assert_eq!(m.smartcast_env.lookup(place), Some(&NarrowFact::Exact(selected)));
        m.smartcast_finish_if_no_else(true);
        assert_eq!(m.smartcast_env.lookup(place), Some(&NarrowFact::Exact(other)));
        m.smartcast_exit_block(true);
        assert_eq!(m.smartcast_env.lookup(place), None);
    }

    #[test]
    fn repeated_condition_dag_has_a_total_work_bound() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut env = NarrowEnv::new_in(alloc);
        let mut arena = CondArena::new_in(alloc);
        let mut root = arena.push(CondNode::Unknown);
        for _ in 0..20 {
            root = arena.push(CondNode::Or(root, root));
        }
        let base = NarrowMap::new_in(alloc);
        let mut fuel = 24;
        let (yes, no) = env.eval_cond_in(&base, &arena, root, 0, &mut fuel);
        assert_eq!(fuel, 0);
        assert!(yes.entries.is_empty() && no.entries.is_empty());
    }

    #[test]
    fn condition_side_mutation_and_loop_break_soundness() {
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
        );
        env.register_place(
            imm_y,
            PlaceEligibility::ImmutableLocal,
            PlaceDomain::Option { option_ty: OPT_USER, inner_ty: USER },
        );

        let mut arena = CondArena::new_in(alloc);
        let c_x_some = arena.push(CondNode::IsSome { place: mut_x });
        let c_x_none = arena.push(CondNode::IsNone { place: mut_x });
        let c_y_none = arena.push(CondNode::IsNone { place: imm_y });

        // `if x.is_some() && { x = None; true } { ... }`: mutation inside `cond` strips `x` from `then`!
        env.begin_cond();
        env.invalidate_on_assign(mut_x_id);
        env.enter_if_then(&arena, c_x_some);
        assert_eq!(env.lookup(mut_x), None);
        env.finish_if_no_else(false);

        // Pre-loop narrow both `mut_x` and `imm_y`:
        env.enter_if_then(&arena, c_x_none);
        env.finish_if_no_else(true);
        env.enter_if_then(&arena, c_y_none);
        env.finish_if_no_else(true);
        assert_eq!(env.active_narrowed_ty(mut_x, OPT_USER), USER);
        assert_eq!(env.active_narrowed_ty(imm_y, OPT_USER), USER);

        // Entering a loop drops `mut_x` (mutable), keeps `imm_y` (immutable).
        env.enter_loop();
        assert_eq!(env.lookup(mut_x), None);
        assert_eq!(env.active_narrowed_ty(imm_y, OPT_USER), USER);

        // Post-`break` guard inside loop narrows `mut_x` inside the loop body, but MUST NOT leak on `exit_loop(true)`!
        env.enter_if_then(&arena, c_x_none);
        env.finish_if_no_else(true);
        assert_eq!(env.active_narrowed_ty(mut_x, OPT_USER), USER);
        env.exit_loop(true);
        assert_eq!(env.lookup(mut_x), None);
        assert_eq!(env.active_narrowed_ty(imm_y, OPT_USER), USER);
    }

    #[test]
    fn sorted_union_residual_meet_join_and_multi_place_merge() {
        let alloc = blaze_own::testing::heap().alloc();
        let a = Ty(10);
        let b = Ty(20);
        let c = Ty(30);
        let d = Ty(40);

        let mut env = NarrowEnv::new_in(alloc);
        let p2 = PlaceKey::Local(PatId(52));
        let p1 = PlaceKey::Local(PatId(51));
        env.register_place(p2, PlaceEligibility::ImmutableLocal, PlaceDomain::union(&[d, b, c, a], alloc));
        env.register_place(p1, PlaceEligibility::ImmutableLocal, PlaceDomain::union(&[c, a, b], alloc));

        let mut arena = CondArena::new_in(alloc);
        let c_p1_a = arena.push(CondNode::IsType { place: p1, target_ty: a });
        let c_p2_b = arena.push(CondNode::IsType { place: p2, target_ty: b });
        let c_p2_c = arena.push(CondNode::IsType { place: p2, target_ty: c });
        let c_not_a = arena.push(CondNode::Not(c_p1_a));

        // Out-of-order narrowing and branch join on sorted `NarrowMap` & `UnionResidual`.
        env.enter_if_then(&arena, c_not_a);
        assert!(matches!(
            env.lookup(p1),
            Some(NarrowFact::UnionResidual(ms)) if ms.as_slice() == [b, c]
        ));
        env.finish_if_no_else(false);
        // Joining `{b, c}` with `{a}` widens back to full domain `{a, b, c}` -> cleared!
        assert_eq!(env.lookup(p1), None);

        // `if p2 is b || p2 is c { ... }`: join produces sorted `[b, c]`, complement produces `[a, d]`.
        let c_b_or_c = arena.push(CondNode::Or(c_p2_b, c_p2_c));
        env.enter_if_then(&arena, c_b_or_c);
        assert!(matches!(
            env.lookup(p2),
            Some(NarrowFact::UnionResidual(ms)) if ms.as_slice() == [b, c]
        ));
        env.switch_to_else(false);
        assert!(matches!(
            env.lookup(p2),
            Some(NarrowFact::UnionResidual(ms)) if ms.as_slice() == [a, d]
        ));
        env.finish_if_with_else(false);
        // Full join `[b, c] ∪ [a, d] == [a, b, c, d]` covers whole domain -> cleared!
        assert_eq!(env.lookup(p2), None);
    }
}
