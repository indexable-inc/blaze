//! Two types related by variance, and clauses turned into outlives (end-state.md D156; the
//! audit's C5).
//!
//! THE WALK. `relate(a, b, v)` says "a value of `a` flows where `b` is wanted" (`a <: b` when
//! `v` is covariant). The two types are walked IN STEP: the same head (one variant, one item,
//! one mutability, one arity), each own slot paired with the other's, each child walked under
//! its position's variance composed with the parent's. A region pair under covariance emits
//! `a_r: b_r` (the subtype's region outlives the supertype's), under contravariance the
//! reverse, under invariance both. Two heads that differ are [`Refused::Shape`]: the type
//! checker accepted the program, so a shape mismatch is a missing normalization or a bug, never
//! guessed around.
//!
//! WHAT A SIDE IS. A caller's value has its slots in the caller's origin column; a signature's
//! type has its declared column, read through an environment (inst.rs): a callee's `Param(i)`
//! is the call's region for it, a callee's type parameter goes on in the caller's type, an
//! impl's parameters are bound by walking its header against what it was selected for (each
//! first meeting binds, a second meeting relates invariantly: `impl<'a> T<'a> for &'a U` ties
//! the two).
//!
//! CLAUSES. `T: 'r` holds when every component of `T` outlives `'r` (RFC 1214): each region
//! slot, except a region a binder inside `T` binds; for `dyn Tr + 'o` only `'o`; for the
//! caller's own type parameter `P`, its origin `ρ_P` (whose known edges are the caller's bounds
//! on `P`: param_outlives.rs's rule), so the requirement lands against the caller's bounds;
//! for an alias, its selected impl's value, or else its arguments. `'a: 'b` is one subset.
//! `S: Trait<'x..>` ties `'x` to the impl that proves it (selected at this call) or to the
//! caller's own bound when `S` is the caller's parameter.
#![blaze::sans_io]

use core::alloc::Allocator;
use core::cell::Cell;
use core::hash::{Hash, Hasher};

use blaze_flow::flow::Origin;
use blaze_own::Vec;
use blaze_typeck::region_facts::Outlives;
use blaze_typeck::regions::Region;
use blaze_typeck::{IntTy, ItemKey, PNode, PTy, UintTy};

use crate::inst::SmallBuf;
use crate::inst::{Arg, Ask, AskArgs, Clause, EnvId, Envs, ImplValue, Inst, Keyed, RegAt, RpititTarget, Selected, Selection, Side, Slots, TypeAt, Typed};
use crate::types::{Kids, Pos, RegionTypes, SlotCount, Unknown};
use crate::{Bad, Head, NotSelected, Refused, Reg, ShapeWhy, Variance};

/// Bounds for supertrait elaboration in `elaborate_outlives_from_trait`, `elaborate_for_trait`,
/// and `elaborate_for_proj`: large trait hierarchies (e.g. reth's `FullProvider`) exceed 64
/// transitive supertraits.
const MAX_ELAB_VISITED: usize = 256;
const MAX_ELAB_STACK: usize = 512;
const MAX_ELAB_DEPTH: u32 = 24;
const MOST_IMPL_SEEN: usize = 4096;
type ElabKey = (ItemKey, u64, u64, bool);
const ELAB_KEY_ZERO: ElabKey = (ItemKey(0), 0, 0, false);

/// What a fresh origin is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// An inference origin of this body (every region a call instantiates).
    Existential,
    /// A universal one (a placeholder; not made by the call rule today).
    Placeholder,
}

/// THE EMIT SEAM: all the call rule says to the flow. `subset(a, b)` is `'a: 'b` (`a`'s loans
/// flow into `b`: blaze-flow's `subset_base(from, into)`).
pub trait Constraints {
    fn subset(&mut self, a: Origin, b: Origin);
    /// `'a: 'static`.
    fn outlives_static(&mut self, a: Origin);
    fn fresh(&mut self, kind: Kind) -> Origin;
    /// A canonical rigid placeholder for the `ordinal`-th distinct higher-ranked binder variable
    /// (`0, 1, ...` by first appearance inside a `dyn for<..>` trait object at invariant position).
    /// Sharing by `ordinal` across calls in one body lets a local `dyn for<'a> Tr<'a>` be passed
    /// by `&mut` to multiple calls while still rejecting caller universals, `'static`, local
    /// borrows, and mismatched binder arity (`for<'a, 'b>` vs `for<'a>`).
    fn dyn_placeholder(&mut self, _ordinal: u32) -> Origin {
        self.fresh(Kind::Placeholder)
    }
}

/// A closure of the caller body's signature, laid over its `PNode::FnPtr([in.., out])` in the
/// caller's type table (`Cx::types`): `ncap` capture slots precede `nsig` owner signature slots
/// in the closure value's own slots, and `col` maps each slot of `sig_ty` to
/// `Region::Param(j)` (for `j < nsig`, the `(ncap + j)`-th slot of the closure value),
/// `Region::Static`, or `Region::Late { binder: 0, var }` (bound per call).
#[derive(Clone, Copy, Debug)]
pub struct ClosureSig<'c> {
    pub sig_ty: PTy,
    pub ncap: u32,
    pub nsig: u32,
    pub col: &'c [Region],
}

/// The caller: the body whose flow is being built.
pub trait Owner {
    fn item(&self) -> ItemKey;
    /// The universal origin of the caller's own region `r` (its lifetime parameter, in its
    /// numbering); `None` if it has none.
    fn universal(&self, r: Region) -> Option<Origin>;
    /// `ρ_P`: the origin standing for the caller's type parameter `p` (its `PNode::Param`
    /// index), whose known edges are the caller's `P: 'x` bounds.
    fn param(&self, p: u32) -> Option<Origin>;
    /// The caller's bound `P: trait_<..>` on its parameter `p`: the `ExTrait` node and its
    /// column in the caller's numbering.
    fn bound(&self, p: u32, trait_: ItemKey) -> Option<Typed<'_>>;
    /// The caller's projection bound `P: trait_<.., name = U>` on its parameter `p`: the `ExProj`
    /// node and its column in the caller's numbering.
    fn proj_bound(&self, p: u32, trait_: ItemKey, name: blaze_typeck::Name) -> Option<Typed<'_>> {
        let _ = (p, trait_, name);
        None
    }
    /// All declared `ExTrait` / `ExProj` clauses of the caller (`regions.clauses(owner)`),
    /// in the caller's numbering (`owner_env`), for compound subjects and supertrait elaboration.
    fn clauses(&self) -> &[blaze_typeck::region_facts::ClauseView<'_>] {
        &[]
    }
    /// The caller's own signature column (`FnPtr([inputs.., output])`), in the caller's
    /// numbering (`owner_env`), for RFC 1214 implied outlives bounds (`&'a T::Assoc` in the
    /// signature implies `T::Assoc: 'a`).
    fn sig(&self) -> Option<Typed<'_>> {
        None
    }
    /// Signature of closure `ordinal` of this body (`owner == self.item()`), when known.
    fn closure_sig(&self, ordinal: u32) -> Option<ClosureSig<'_>> {
        let _ = ordinal;
        None
    }
    /// The caller's type parameters that `body`, a body type of the caller in its own table
    /// (a closure, an async block's future), holds by its captures at any depth; `None`: not
    /// given, and a components walk reaching it is refused ([`Bad::BodyParamsUnread`]). Its
    /// own slots (the captures' regions) are the walk's as any node's; a captured `P` has no
    /// slot, so `body: 'r` asks `ρ_P: 'r` through this (rustc: a closure's outlives
    /// components are its upvar types).
    fn body_params(&self, body: PTy) -> Option<&[u32]>;
}

/// What the call rule reads and where it writes.
///
/// TWO TABLES. A caller's value ([`Slots::Caller`]) is a type of the body's table (`types`);
/// a declared type ([`Slots::Sig`]: a signature's, a clause's, an impl header's or value's, the
/// caller's own bound) is a type of the heads' table (`sig_types`). Each side is read in its
/// own table and only there: a `PTy` of one is never a node of the other. Where both are one
/// table, both fields are the same answer.
pub struct Cx<'c, 'x> {
    pub types: &'c dyn RegionTypes,
    pub sig_types: &'c dyn RegionTypes,
    pub selected: &'c dyn Selected,
    pub owner: &'c dyn Owner,
    /// The caller's origin column: `Reg::Slot(s)` is `origins[s]`.
    pub origins: &'x [Origin],
    pub out: &'x mut dyn Constraints,
}

/// The most steps one call's walks take (rule 18).
pub const MOST_WALK_STEPS: u32 = 1 << 20;
/// How deep one walk goes, normalizations included.
pub const MOST_WALK_DEPTH: u32 = 256;

/// The most bound-variable pairs one relation keeps (rule 18): past it, refused by name.
pub const MOST_BOUND_PAIRS: usize = 32;
/// How deep impls' where-clauses nest (an impl's clause tied through another impl ..; rule 18).
pub const MOST_IMPL_NESTING: u32 = 32;

/// A region ready to emit.
#[derive(Clone, Copy, PartialEq, Eq)]
enum At {
    O(Origin),
    Static,
}

/// A bound region as one side of a relation reads it: the binder's index in its laid column's
/// pre-order (blaze-typeck regions.rs `Region::Late`), keyed by the environment the column is
/// read in, so two columns' binders numbered alike stay apart.
#[derive(Clone, Copy, PartialEq, Eq)]
struct BoundAt {
    env: Option<EnvId>,
    binder: u32,
    var: u32,
}

const WALK_STACK_CAP: usize = 512;
const COMP_STACK_CAP: usize = 512;
const MOST_FN_IMPLIED_EDGES: usize = 128;

/// How [`Walk::outlives`] records or emits constraints (used by [`Walk::builtin_fn_trait`] /
/// [`Walk::relate_fn_ptr_sig`] to enforce `rust-lang/rust#25860` implied bounds without
/// polluting the enclosing body's global `known` graph).
#[derive(Clone, Copy, PartialEq, Eq)]
enum OutlivesMode {
    /// Emit directly into `self.out`.
    Emit,
    /// Emit into `self.out` AND log `(long, short)` into `outlives_log`.
    EmitAndRecord,
    /// Log `(long, short)` into `outlives_log` without emitting into `self.out`.
    RecordOnly,
}

/// Higher-ranked binder Skolemization context for the current walk.
#[derive(Clone, Copy, PartialEq, Eq)]
enum BinderCtx {
    None,
    /// Inside `PNode::FnPtr`: `Co`/`Contra` Skolemizes, `In` refuses (`HigherRanked`).
    FnPtr(Variance),
    /// Inside `PNode::Dynamic`: `Co`/`Contra` Skolemizes; at `In`, when one side is
    /// `Slots::Caller` (which carries caller-erased `Origin` slots for `dyn`'s `for<..>`),
    /// Skolemizes the `Slots::Sig` binder to a rigid `Kind::Placeholder`.
    Dynamic(Variance),
    /// Proving a goal (`b`) from a proven `for<..>` clause (`a`): `a`'s bound vars are
    /// `Kind::Existential`, `b`'s are `Kind::Placeholder`.
    Clause,
}

#[derive(Clone, Copy)]
struct WalkFrame<'c> {
    a_ty: PTy,
    b_ty: PTy,
    ra: Slots<'c>,
    rb: Slots<'c>,
    v: Variance,
    binder_v: BinderCtx,
    next_k: u32,
    depth: u32,
}

#[derive(Clone, Copy)]
struct CompFrame<'c> {
    ty: PTy,
    rest: Slots<'c>,
    next_k: u32,
    depth: u32,
}

struct Walk<'w, 'c, A: Allocator + Copy> {
    types: &'c dyn RegionTypes,
    sig_types: &'c dyn RegionTypes,
    selected: &'c dyn Selected,
    owner: &'c dyn Owner,
    origins: &'w [Origin],
    out: &'w mut dyn Constraints,
    envs: &'w mut Envs<'c, A>,
    item: ItemKey,
    budget: u32,
    /// ALPHA RENAMING: the bound variables met in step in this relation, paired one to one
    /// ([`Walk::bound_pair`]). Cleared where a relation starts (a walk at depth 0).
    bound: [Option<(BoundAt, BoundAt)>; MOST_BOUND_PAIRS],
    bound_len: usize,
    /// HIGHER-RANKED SKOLEMIZATION: bound variables instantiated to fresh `Existential`
    /// (subtype) or `Placeholder` (supertype) origins within the current relation.
    hr: [Option<(BoundAt, Origin, Kind)>; MOST_BOUND_PAIRS],
    hr_len: usize,
    /// Context of the innermost enclosing `FnPtr`, `Dynamic`, or `for<..>` clause binder.
    binder_v: BinderCtx,
    /// Constraint emission/recording mode for `Fn*` signature implied-bounds checking.
    outlives_mode: OutlivesMode,
    /// When true, `wf` and `components` resolve `Reg::Bound` via `self.hr` instead of skipping.
    resolve_hr_in_wf: bool,
    /// When true (`builtin_fn_trait` / `relate_fn_ptr_sig`), `pair` skips `bound_pair`
    /// alpha-renaming so callable binders always become `Existential` and goal binders become
    /// `Placeholder`.
    no_bound_pair: bool,
    outlives_log: [(At, At); MOST_FN_IMPLIED_EDGES],
    outlives_log_len: usize,
    outlives_log_overflow: bool,
    /// How many impls' where-clauses are being related around this point ([`Walk::impl_where`]).
    nested: u32,
    /// Re-entrancy depth inside [`Walk::erased_sides_norm`], capped at `MAX_ERASED_NORM_DEPTH`
    /// so multi-step normalization (e.g. `Map<I, Opaque>::Item` checking `Opaque: FnMut<(I::Item,)>`)
    /// can normalize inner aliases while remaining strictly bounded.
    erased_norm_depth: u8,
    /// Active and already-proven `(imp, env)` pairs whose impl parameters are all bound,
    /// preventing coinductive self-referential `impl_where` cycles and redundant re-proofs
    /// across giant trait stacks.
    impl_seen: &'w mut Vec<(ItemKey, EnvId), A>,
    walk_stack: [Option<WalkFrame<'c>>; WALK_STACK_CAP],
    walk_sp: usize,
    comp_stack: [Option<CompFrame<'c>>; COMP_STACK_CAP],
    comp_sp: usize,
}

/// Maximum re-entrancy depth for [`Walk::erased_sides_norm`].
const MAX_ERASED_NORM_DEPTH: u8 = 4;

/// Maximum number of trait/projection arguments cached in normalized form for [`AskAt`].
const MAX_NORM_ARGS: usize = 8;

/// The ask's arguments `[Self, trait args..]`, where a side holds them.
#[derive(Clone, Copy)]
enum AskAt<'c> {
    /// An alias, or a bound laid subject-first (`ExTrait(Tr, [T, A..])`): its children.
    Kids(Side<'c>),
    /// A bound with its subject apart (`ExTrait(Tr, [A..])`): the subject, then the children
    /// (with any alias argument `1..MAX_NORM_ARGS` normalized into `norm[k]` when `Some`).
    Subject { subject: Side<'c>, of: Side<'c>, norm: [Option<Side<'c>>; MAX_NORM_ARGS] },
    /// Subject-first node (`ExTrait`, `Alias`, or `ExProj` of `len` args) whose child 0 has
    /// already been normalized to `subject`, with remaining arguments `1..len` from `of`
    /// (with any alias argument `1..MAX_NORM_ARGS` normalized into `norm[k]` when `Some`).
    SubjectKids { subject: Side<'c>, of: Side<'c>, len: u32, norm: [Option<Side<'c>>; MAX_NORM_ARGS] },
}

/// [`AskArgs`] over a walk: each argument followed through its environment and compared with a
/// row's type erased (`Walk::erased`), within one step budget per candidate.
struct Keyer<'k, 'w, 'c, A: Allocator + Copy> {
    walk: &'k Walk<'w, 'c, A>,
    at: AskAt<'c>,
    budget: Cell<u32>,
    /// The first malformed input a comparison met (`Walk::erased`). [`AskArgs::compare`]
    /// answers `Keyed` alone, so the comparison says `Unknown` and records why here; the asker
    /// reads it with [`Keyer::checked`] before taking the selection, so a malformed input is
    /// refused by name and never matches a row loosely.
    fault: Cell<Option<Refused>>,
}

impl<'k, 'w, 'c, A: Allocator + Copy> Keyer<'k, 'w, 'c, A> {
    fn new(walk: &'k Walk<'w, 'c, A>, at: AskAt<'c>) -> Self {
        Keyer { walk, at, budget: Cell::new(MOST_WALK_STEPS), fault: Cell::new(None) }
    }

    /// `answer` (what an ask with this key gave), or the malformed input a comparison met.
    fn checked<T>(&self, answer: T) -> Result<T, Refused> {
        match self.fault.get() {
            Some(fault) => Err(fault),
            None => Ok(answer),
        }
    }
}

impl<'c, A: Allocator + Copy> Keyer<'_, '_, 'c, A> {
    /// The `k`-th argument.
    fn arg(&self, k: u32) -> Option<Side<'c>> {
        match self.at {
            AskAt::Kids(s) => self.walk.erased_kid(s, k),
            AskAt::Subject { subject, .. } if k == 0 => Some(subject),
            AskAt::Subject { of, norm, .. } => {
                if let Some(Some(s)) = norm.get(k as usize).copied() {
                    Some(s)
                } else {
                    self.walk.erased_kid(of, k - 1)
                }
            }
            AskAt::SubjectKids { subject, .. } if k == 0 => Some(subject),
            AskAt::SubjectKids { of, len, norm, .. } if k < len => {
                if let Some(Some(s)) = norm.get(k as usize).copied() {
                    Some(s)
                } else {
                    self.walk.erased_kid(of, k)
                }
            }
            AskAt::SubjectKids { .. } => None,
        }
    }
}

/// Deterministic FNV-1a over table-independent node shapes. A hash only
/// selects a bucket. The relation still verifies every candidate in it.
#[derive(Clone, Copy)]
pub(crate) struct StructuralHash(u64);

impl StructuralHash {
    pub(crate) fn new() -> Self {
        Self(0xcbf29ce484222325)
    }
}

impl Hasher for StructuralHash {
    fn write(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            self.0 = (self.0 ^ u64::from(byte)).wrapping_mul(0x100000001b3);
        }
    }

    fn finish(&self) -> u64 {
        self.0
    }
}

/// Incremental prefix key shared by selection rows and substituted asks.
/// Mirror Walk::erased, including the const children absent from region
/// walks. Open structures can match loosely outside their exact bucket.
pub(crate) struct SelectionKey {
    hash: StructuralHash,
    open: bool,
    left: u32,
}

impl SelectionKey {
    pub(crate) fn new() -> Self {
        Self { hash: StructuralHash::new(), open: false, left: MOST_WALK_STEPS }
    }

    pub(crate) fn prefix(&self) -> (u64, bool) {
        (self.hash.finish(), self.open)
    }

    pub(crate) fn push_row(&mut self, ty: PTy, types: &dyn RegionTypes) -> Option<()> {
        let side = Side { ty, slots: Slots::Caller(crate::SlotRange::EMPTY) };
        self.push(side, |s| Some((s, types)))
    }

    fn push<'c>(&mut self, root: Side<'c>, resolve: impl Fn(Side<'c>) -> Option<(Side<'c>, &'c dyn RegionTypes)>) -> Option<()> {
        // One pending parent per level. A deeper tree stays unindexed so
        // Walk::erased can report Unknown at its normal depth bound.
        let mut stack = [None; 256];
        let mut depth = 0usize;
        let mut next = Some(root);
        loop {
            if let Some(side) = next.take() {
                self.left = self.left.checked_sub(1)?;
                let (s, types) = resolve(side)?;
                let Ok(node) = types.node(s.ty) else { return None };
                self.open |= matches!(node, PNode::Alias { .. } | PNode::Infer | PNode::Error | PNode::Pat(..))
                    || (matches!(s.slots, Slots::Sig { .. }) && matches!(node, PNode::ConstParam(_)));
                // BodyTypes compares local closures and coroutines by owner
                // and ordinal alone. Their capture slots have no children.
                let mut shape = blaze_typeck::node_shape(node);
                if let PNode::Closure { args, .. } | PNode::Coroutine { args, .. } = &mut shape {
                    args.len = 0;
                }
                let kids = match node {
                    PNode::ConstValue { ty, .. } => Kids::One(ty),
                    PNode::Closure { .. } | PNode::Coroutine { .. } | PNode::Future(..) => {
                        self.open = true;
                        Kids::None
                    }
                    PNode::Infer | PNode::Error => Kids::None,
                    PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_) | PNode::Str
                    | PNode::Never | PNode::Tuple(_) | PNode::Record(..) | PNode::Union(_) | PNode::Ref(..)
                    | PNode::OutRef(_) | PNode::Ptr(..) | PNode::Array(..) | PNode::Slice(_) | PNode::Pat(..)
                    | PNode::Adt(..) | PNode::FnDef(..) | PNode::FnPtr(..) | PNode::Param(_) | PNode::Alias { .. }
                    | PNode::Opaque(..) | PNode::ConstParam(_) | PNode::Dynamic(_) | PNode::ExTrait(..)
                    | PNode::ExProj { .. } | PNode::ExAuto(_) | PNode::Foreign(_) => {
                        let Ok(kids) = types.kids(s.ty) else { return None };
                        kids
                    }
                };
                // ExtendedTypes can supply a substituted projection's kids.
                if let PNode::ExProj { args, .. } = &mut shape {
                    args.len = kids.len().checked_sub(1)?;
                }
                // A pattern only compares Same inside the caller table
                // with the very same canonical range list (Walk::erased).
                if let PNode::Pat(_, ranges) = node {
                    ranges.hash(&mut self.hash);
                }
                shape.hash(&mut self.hash);
                if kids.len() != 0 {
                    *stack.get_mut(depth)? = Some((s.slots, kids, 0u32));
                    depth += 1;
                    if let PNode::Array(_, len) = node {
                        next = Some(Side { ty: len, slots: s.slots });
                    }
                }
            }
            while next.is_none() {
                let Some(top) = depth.checked_sub(1) else { return Some(()) };
                let (slots, kids, k) = stack[top].as_mut()?;
                if *k == kids.len() {
                    depth = top;
                } else {
                    next = Some(Side { ty: kids.get(*k)?, slots: *slots });
                    *k += 1;
                }
            }
        }
    }
}

impl<A: Allocator + Copy> AskArgs for Keyer<'_, '_, '_, A> {
    fn prefix_key(&self, n: u32) -> Option<(u64, bool)> {
        let mut key = SelectionKey::new();
        for k in 0..n {
            key.push(self.arg(k)?, |s| match self.walk.resolve(s) {
                Ok(Resolved::Side(side)) => Some((side, self.walk.tab(side.slots))),
                Ok(Resolved::Unbound { .. }) | Err(_) => None,
            })?;
        }
        Some(key.prefix())
    }

    fn count(&self) -> Option<u32> {
        match self.at {
            AskAt::Kids(s) => self.walk.kids_of(s).ok().map(|k| k.len()),
            AskAt::Subject { of, .. } => self.walk.kids_of(of).ok().and_then(|k| k.len().checked_add(1)),
            AskAt::SubjectKids { len, .. } => Some(len),
        }
    }

    fn begin_row(&self) {
        self.budget.set(MOST_WALK_STEPS);
    }

    fn compare(&self, k: u32, ty: PTy) -> Keyed {
        match self.arg(k) {
            Some(side) => self.walk.erased(side, ty, 0, &self.budget, &self.fault),
            None => Keyed::Unknown,
        }
    }

    fn self_shape(&self) -> Option<crate::inst::SelfShape> {
        let side = self.arg(0)?;
        let Ok(Resolved::Side(s)) = self.walk.resolve(side) else { return None };
        match self.walk.node(s) {
            Ok(PNode::Adt(k, _)) => Some(crate::inst::SelfShape::Adt(k)),
            Ok(PNode::Ref(m, _)) => Some(crate::inst::SelfShape::Ref(m)),
            Ok(PNode::Ptr(m, _)) => Some(crate::inst::SelfShape::Ptr(m)),
            Ok(PNode::Tuple(_)) => self.walk.kids_of(s).ok().map(|k| crate::inst::SelfShape::Tuple(k.len())),
            Ok(PNode::Bool) => Some(crate::inst::SelfShape::Bool),
            Ok(PNode::Char) => Some(crate::inst::SelfShape::Char),
            Ok(PNode::Int(i)) => Some(crate::inst::SelfShape::Int(i)),
            Ok(PNode::Uint(u)) => Some(crate::inst::SelfShape::Uint(u)),
            Ok(PNode::Float(f)) => Some(crate::inst::SelfShape::Float(f)),
            Ok(PNode::Str) => Some(crate::inst::SelfShape::Str),
            Ok(PNode::Slice(_)) => Some(crate::inst::SelfShape::Slice),
            Ok(PNode::Array(..)) => Some(crate::inst::SelfShape::Array),
            Ok(PNode::Never | PNode::Record(..) | PNode::Union(_) | PNode::OutRef(_) | PNode::Pat(..)
                | PNode::FnDef(..) | PNode::FnPtr(..) | PNode::Closure { .. } | PNode::Future(..)
                | PNode::Coroutine { .. } | PNode::Param(_) | PNode::Alias { .. } | PNode::Opaque(..)
                | PNode::Infer | PNode::Error | PNode::ConstValue { .. } | PNode::ConstParam(_)
                | PNode::Dynamic(_) | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(_) | PNode::Foreign(_))
            | Err(_) => None,
        }
    }
}

/// Outcome of attempting to normalize a trait fn's RPITIT opaque ([`Walk::normalize_rpitit`]).
enum RpititStep<'c> {
    /// Not an RPITIT opaque or no concrete impl was selected.
    None,
    /// Provided default (`rpitit::Twin`): the other side is `Opaque(twin, ..)` with identical
    /// captured lifetimes and type arguments.
    Twin,
    /// Concrete impl fn's return subtree at the opaque's place, in the impl fn's environment.
    Normalized(Side<'c>),
}

/// Where subject-specific trait and projection evidence can come from.
enum SubjectBounds {
    Dynamic,
    Opaque(ItemKey),
    Alias(ItemKey, blaze_typeck::Name),
    None,
}

impl SubjectBounds {
    fn of(node: PNode) -> Self {
        match node {
            PNode::Dynamic(_) => Self::Dynamic,
            PNode::Opaque(key, _) => Self::Opaque(key),
            PNode::Alias { trait_, name, .. } => Self::Alias(trait_, name),
            PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_) | PNode::Str | PNode::Never
            | PNode::Tuple(_) | PNode::Record(..) | PNode::Union(_) | PNode::Ref(..) | PNode::OutRef(_) | PNode::Ptr(..)
            | PNode::Array(..) | PNode::Slice(_) | PNode::Pat(..) | PNode::Adt(..) | PNode::FnDef(..) | PNode::FnPtr(..)
            | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. } | PNode::Param(_) | PNode::Infer | PNode::Error
            | PNode::ConstValue { .. } | PNode::ConstParam(_) | PNode::ExTrait(..) | PNode::ExProj { .. }
            | PNode::ExAuto(_) | PNode::Foreign(_) => Self::None,
        }
    }
}

/// A side after its type parameters are followed.
#[derive(Clone, Copy)]
enum Resolved<'c> {
    Side(Side<'c>),
    /// An impl's type parameter not bound yet.
    Unbound { env: crate::inst::EnvId, param: u32 },
}

impl<'w, 'c, A: Allocator + Copy> Walk<'w, 'c, A> {
    fn malformed(&self, node: PTy, what: Bad) -> Refused {
        Refused::Malformed { item: self.item, node, what }
    }

    fn count_err(&self, unknown: Unknown) -> Refused {
        Refused::Count { item: self.item, unknown }
    }

    fn step(&mut self, node: PTy, depth: u32) -> Result<(), Refused> {
        if self.budget == 0 || depth > MOST_WALK_DEPTH {
            return Err(self.malformed(node, Bad::StepBound));
        }
        self.budget -= 1;
        Ok(())
    }

    /// The table a side's type is a node of ([`Cx`], "TWO TABLES").
    fn tab(&self, s: Slots<'c>) -> &'c dyn RegionTypes {
        match s {
            Slots::Caller(_) | Slots::CallerEnv { .. } | Slots::CallerFresh { .. } => self.types,
            Slots::Sig { .. } => self.sig_types,
        }
    }

    fn node(&self, s: Side<'c>) -> Result<PNode, Refused> {
        self.tab(s.slots).node(s.ty).map_err(|u| self.count_err(u))
    }

    fn own(&self, s: Side<'c>) -> Result<SlotCount, Refused> {
        self.tab(s.slots).own(s.ty).map_err(|u| self.count_err(u))
    }

    fn kids_of(&self, s: Side<'c>) -> Result<Kids<'c>, Refused> {
        self.tab(s.slots).kids(s.ty).map_err(|u| self.count_err(u))
    }

    /// Follow a signature side's type parameter to what the call or a header walk bound it to.
    fn resolve(&self, mut s: Side<'c>) -> Result<Resolved<'c>, Refused> {
        for _ in 0..MOST_WALK_DEPTH {
            let Slots::Sig { env, .. } = s.slots else { return Ok(Resolved::Side(s)) };
            let PNode::Param(t) = self.node(s)? else { return Ok(Resolved::Side(s)) };
            match self.envs.type_of(env, t).map_err(|w| self.malformed(s.ty, w))? {
                TypeAt::Bound(next) => s = next,
                TypeAt::Rigid => return Ok(Resolved::Side(s)),
                TypeAt::Unbound { env, param } => return Ok(Resolved::Unbound { env, param }),
            }
        }
        Err(self.malformed(s.ty, Bad::StepBound))
    }

    /// The `k`-th slot of a side, through its environment.
    fn slot(&self, s: Side<'c>, k: u32) -> Result<RegAt, Refused> {
        match s.slots {
            Slots::Caller(r) => {
                let slot = r.nth(k).ok_or(self.malformed(s.ty, Bad::StepBound))?;
                Ok(RegAt::Known(Reg::Slot(slot)))
            }
            Slots::Sig { col, env } | Slots::CallerEnv { col, env } => {
                let r = *usize::try_from(k).ok().and_then(|i| col.get(i)).ok_or(self.malformed(s.ty, Bad::StepBound))?;
                self.envs.reg(env, r).map_err(|w| self.malformed(s.ty, w))
            }
            Slots::CallerFresh { env, start, len } => {
                if k >= len.get() {
                    return Err(self.malformed(s.ty, Bad::StepBound));
                }
                let idx = start.checked_add(k).ok_or(self.malformed(s.ty, Bad::StepBound))?;
                self.envs.reg(env, Region::Param(idx)).map_err(|w| self.malformed(s.ty, w))
            }
        }
    }

    /// A region as emitted.
    fn at(&self, node: PTy, r: Reg) -> Result<At, Refused> {
        match r {
            Reg::Static | Reg::Owner(Region::Static) => Ok(At::Static),
            Reg::Origin(o) => Ok(At::O(o)),
            Reg::Slot(s) => self.origins.get(s.index()).map(|&o| At::O(o)).ok_or(self.malformed(node, Bad::SlotPast { slot: s })),
            Reg::Owner(region) => self.owner.universal(region).map(At::O).ok_or(self.malformed(node, Bad::NoUniversal { region })),
            Reg::Bound { binder, .. } => Err(Refused::HigherRanked { item: self.item, node, binder }),
        }
    }

    fn emit_at_outlives(&mut self, long: At, short: At) {
        match (long, short) {
            (At::Static, _) => {}
            (At::O(a), At::Static) => self.out.outlives_static(a),
            (At::O(a), At::O(b)) => {
                if a != b {
                    self.out.subset(a, b);
                }
            }
        }
    }

    /// `long: short`.
    fn outlives(&mut self, node: PTy, long: Reg, short: Reg) -> Result<(), Refused> {
        if long == short {
            return Ok(());
        }
        let (la, sa) = (self.at(node, long)?, self.at(node, short)?);
        if la == sa || la == At::Static {
            return Ok(());
        }
        if self.outlives_mode != OutlivesMode::Emit {
            if self.outlives_log_len < self.outlives_log.len() {
                self.outlives_log[self.outlives_log_len] = (la, sa);
                self.outlives_log_len += 1;
            } else {
                self.outlives_log_overflow = true;
            }
        }
        if self.outlives_mode != OutlivesMode::RecordOnly {
            self.emit_at_outlives(la, sa);
        }
        Ok(())
    }

    /// Look up or instantiate a higher-ranked bound variable as an existential (subtype) or
    /// placeholder (supertype) origin within the current relation.
    fn hr_origin(&mut self, node: PTy, key: BoundAt, kind: Kind) -> Result<Origin, Refused> {
        if let Some(o) = self.lookup_hr(key) {
            return Ok(o);
        }
        let Some(slot) = self.hr.get_mut(self.hr_len) else {
            return Err(self.malformed(node, Bad::StepBound));
        };
        let o = self.out.fresh(kind);
        *slot = Some((key, o, kind));
        self.hr_len += 1;
        Ok(o)
    }

    fn hr_dyn_origin(&mut self, node: PTy, key: BoundAt) -> Result<Origin, Refused> {
        let mut ordinal = 0u32;
        if let Some(used) = self.hr.get(..self.hr_len) {
            for &(k, o, _) in used.iter().flatten() {
                if k == key {
                    return Ok(o);
                }
                if k.env == key.env && k.binder == key.binder {
                    ordinal += 1;
                }
            }
        }
        let Some(slot) = self.hr.get_mut(self.hr_len) else {
            return Err(self.malformed(node, Bad::StepBound));
        };
        let o = self.out.dyn_placeholder(ordinal);
        *slot = Some((key, o, Kind::Placeholder));
        self.hr_len += 1;
        Ok(o)
    }

    fn lookup_hr(&self, key: BoundAt) -> Option<Origin> {
        self.hr.get(..self.hr_len)?.iter().flatten().find_map(|&(k, o, _)| (k == key).then_some(o))
    }

    /// One slot pair under `v`: `a` the subtype's region, `b` the supertype's, read in the
    /// environments `ea` and `eb` (`None`: the caller's slots). A first meeting of an impl's
    /// parameter binds it; two bound regions are paired by [`Walk::bound_pair`]; a bound region
    /// meeting a free/existential region under a `Co`/`Contra` binder is Skolemized (subtype
    /// binder -> `Existential`, supertype binder -> `Placeholder`).
    fn pair(&mut self, node: PTy, a: RegAt, b: RegAt, v: Variance, ea: Option<EnvId>, eb: Option<EnvId>) -> Result<(), Refused> {
        let (mut a, mut b) = match (a, b) {
            (RegAt::Known(a), RegAt::Known(b)) => (a, b),
            // A late variable belongs to its defining binder. Storing it in the
            // impl environment would re-key it there and lose its quantifier.
            (RegAt::Unbound { env, param }, RegAt::Known(b @ Reg::Bound { .. })) => {
                let a = Reg::Origin(self.out.fresh(Kind::Existential));
                self.envs.bind_reg(env, param, a).map_err(|w| self.malformed(node, w))?;
                (a, b)
            }
            (RegAt::Known(a @ Reg::Bound { .. }), RegAt::Unbound { env, param }) => {
                let b = Reg::Origin(self.out.fresh(Kind::Existential));
                self.envs.bind_reg(env, param, b).map_err(|w| self.malformed(node, w))?;
                (a, b)
            }
            (RegAt::Unbound { env, param }, RegAt::Known(b)) => {
                return self.envs.bind_reg(env, param, b).map_err(|w| self.malformed(node, w));
            }
            (RegAt::Known(a), RegAt::Unbound { env, param }) => {
                return self.envs.bind_reg(env, param, a).map_err(|w| self.malformed(node, w));
            }
            (RegAt::Unbound { env: env_a, param: pa }, RegAt::Unbound { env: env_b, param: pb }) => {
                if v == Variance::In || (env_a == env_b && pa == pb) {
                    let o = self.out.fresh(Kind::Existential);
                    self.envs.bind_reg(env_a, pa, Reg::Origin(o)).map_err(|w| self.malformed(node, w))?;
                    if env_a != env_b || pa != pb {
                        self.envs.bind_reg(env_b, pb, Reg::Origin(o)).map_err(|w| self.malformed(node, w))?;
                    }
                    return Ok(());
                }
                let oa = self.out.fresh(Kind::Existential);
                let ob = self.out.fresh(Kind::Existential);
                self.envs.bind_reg(env_a, pa, Reg::Origin(oa)).map_err(|w| self.malformed(node, w))?;
                self.envs.bind_reg(env_b, pb, Reg::Origin(ob)).map_err(|w| self.malformed(node, w))?;
                (Reg::Origin(oa), Reg::Origin(ob))
            }
        };
        let allow_bound_pair = !self.no_bound_pair
            || matches!(self.binder_v, BinderCtx::FnPtr(Variance::In) | BinderCtx::Dynamic(Variance::In));
        if let (true, Reg::Bound { binder: x, var: y }, Reg::Bound { binder: p, var: q }) = (allow_bound_pair, a, b) {
            let ka = BoundAt { env: ea, binder: x, var: y };
            let kb = BoundAt { env: eb, binder: p, var: q };
            if self.lookup_hr(ka).is_none() && self.lookup_hr(kb).is_none() {
                return self.bound_pair(node, ka, kb);
            }
        }
        // A renaming emitted no constraint at earlier occurrences. Instantiating
        // just the later ones would let for<'a> fn(&'a T) -> &'a T produce
        // &'static T. A mixed relation needs a full replay with placeholders.
        if let Reg::Bound { binder, var } = a {
            let key = BoundAt { env: ea, binder, var };
            if self.bound.iter().take(self.bound_len).flatten().any(|&(x, _)| x == key) {
                return Err(Refused::HigherRanked { item: self.item, node, binder });
            }
            let o = match self.binder_v {
                BinderCtx::FnPtr(Variance::Co) | BinderCtx::Dynamic(Variance::Co) | BinderCtx::Clause => self.hr_origin(node, key, Kind::Existential)?,
                BinderCtx::FnPtr(Variance::Contra) => self.hr_origin(node, key, Kind::Placeholder)?,
                BinderCtx::Dynamic(Variance::Contra | Variance::In) if eb.is_none() => self.hr_dyn_origin(node, key)?,
                BinderCtx::Dynamic(Variance::Contra) => self.hr_origin(node, key, Kind::Placeholder)?,
                BinderCtx::None | BinderCtx::FnPtr(Variance::In) | BinderCtx::Dynamic(Variance::In) => {
                    return Err(Refused::HigherRanked { item: self.item, node, binder });
                }
            };
            a = Reg::Origin(o);
        }
        if let Reg::Bound { binder, var } = b {
            let key = BoundAt { env: eb, binder, var };
            if self.bound.iter().take(self.bound_len).flatten().any(|&(_, y)| y == key) {
                return Err(Refused::HigherRanked { item: self.item, node, binder });
            }
            let o = match self.binder_v {
                BinderCtx::FnPtr(Variance::Co) | BinderCtx::Clause => self.hr_origin(node, key, Kind::Placeholder)?,
                BinderCtx::Dynamic(Variance::Co | Variance::In) if ea.is_none() => self.hr_dyn_origin(node, key)?,
                BinderCtx::Dynamic(Variance::Co) => self.hr_origin(node, key, Kind::Placeholder)?,
                BinderCtx::FnPtr(Variance::Contra) | BinderCtx::Dynamic(Variance::Contra) => self.hr_origin(node, key, Kind::Existential)?,
                BinderCtx::None | BinderCtx::FnPtr(Variance::In) | BinderCtx::Dynamic(Variance::In) => {
                    return Err(Refused::HigherRanked { item: self.item, node, binder });
                }
            };
            b = Reg::Origin(o);
        }
        match v {
            Variance::Co => self.outlives(node, a, b),
            Variance::Contra => self.outlives(node, b, a),
            Variance::In => {
                self.outlives(node, a, b)?;
                self.outlives(node, b, a)
            }
        }
    }

    /// Two bound regions met in step. ALPHA RENAMING (the Reference, "Subtyping and Variance":
    /// `for<'a> fn(&'a u8)` and `for<'b> fn(&'b u8)` are one type, whatever each binder's index
    /// in its own column): each side's variable is paired with the other's at its first meeting,
    /// and every later meeting must name the same partner on BOTH sides. A bijection relates
    /// nothing outside the binders (a bound region never escapes them), so it emits nothing. A
    /// variable met with a second partner is not a renaming (`for<'a> fn(&'a u8, &'a u8)`
    /// against `for<'b, 'c> fn(&'b u8, &'c u8)`): deciding it needs placeholders, so it is
    /// refused by name ([`Refused::HigherRanked`]), never related as if renamed.
    fn bound_pair(&mut self, node: PTy, a: BoundAt, b: BoundAt) -> Result<(), Refused> {
        if let Some(used) = self.bound.get(..self.bound_len) {
            for &(x, y) in used.iter().flatten() {
                match (x == a, y == b) {
                    (true, true) => return Ok(()),
                    (false, false) => {}
                    (true, false) | (false, true) => return Err(Refused::HigherRanked { item: self.item, node, binder: a.binder }),
                }
            }
        }
        let Some(slot) = self.bound.get_mut(self.bound_len) else {
            return Err(self.malformed(node, Bad::StepBound));
        };
        *slot = Some((a, b));
        self.bound_len += 1;
        Ok(())
    }

    /// The environment a side's slots are read in (`None`: the caller's own slots).
    fn env_of(s: Side<'c>) -> Option<EnvId> {
        match s.slots {
            Slots::Caller(_) | Slots::CallerFresh { .. } => None,
            Slots::Sig { env, .. } | Slots::CallerEnv { env, .. } => Some(env),
        }
    }

    /// Structural erased equality between two resolved sides (including `Alias`, `Opaque`,
    /// `Param` heads): used to match caller/trait/opaque where-clauses against an asked subject
    /// and trait arguments. When the fast syntactic check returns `false` and either side holds
    /// an alias (e.g. a forwarding inner alias like `<<TempoEthApi<N> as RpcNodeCore>::Evm as
    /// ConfigureEvm>::BlockExecutorFactory` vs `<<N as RpcNodeCore>::Evm as ConfigureEvm>::BlockExecutorFactory`),
    /// retries with inner-alias normalization (`d > 0`, preserving `walk_loop`'s `same_alias`).
    fn erased_sides(&mut self, a: Side<'c>, b: Side<'c>) -> bool {
        if self.erased_sides_raw(a, b) {
            return true;
        }
        if self.erased_norm_depth >= MAX_ERASED_NORM_DEPTH {
            return false;
        }
        self.erased_sides_norm(a, b, false, false)
    }

    /// Match a non-self clause argument `clause_arg` against a goal argument `goal_arg`:
    /// tries fast syntactic equality first, then alias-normalizing equality including top-level
    /// (`d >= 0`) aliases; when `allow_alias` is true, permits an unnormalized `PNode::Alias`
    /// only where `walk_loop` under `BinderCtx::Clause` soundly relates it without failing
    /// ([`Walk::unnorm_alias_matches`]).
    fn match_clause_arg(&mut self, clause_arg: Side<'c>, goal_arg: Side<'c>, allow_alias: bool) -> bool {
        if self.erased_sides_raw(clause_arg, goal_arg) {
            return true;
        }
        if self.erased_norm_depth >= MAX_ERASED_NORM_DEPTH {
            return false;
        }
        self.erased_sides_norm(clause_arg, goal_arg, allow_alias, true)
    }

    /// Whether an unnormalized `PNode::Alias` on one side may match the other side during the
    /// `allow_alias = true` pass of clause-argument matching. Mirrors the exact cases where
    /// `walk_loop` under `BinderCtx::Clause` succeeds without normalizing the alias:
    /// - `a` (clause side) is `Alias` and `b` (goal side) is inert or `a` is a zero-slot builtin
    ///   associated type (`Pointee::Metadata`, `DiscriminantKind::Discriminant`);
    /// - `b` (goal side) is `Alias` and both `a` and `b` are inert or `b` is a zero-slot builtin
    ///   associated type.
    ///
    /// A rigid non-inert goal alias like `<S as ClosureSource>::Error` MUST NOT match a concrete
    /// clause argument like `CheckError` (which would falsely commit to `S::Error: From<CheckError>`
    /// when proving `S::Error: From<S::Error>`, aborting before blanket `impl<T> From<T> for T`).
    fn unnorm_alias_matches(&self, a: Side<'c>, na: PNode, b: Side<'c>, nb: PNode) -> bool {
        if let PNode::Alias { trait_, name, .. } = na {
            if self.selected.is_zero_slot_builtin_assoc(trait_, name) {
                return true;
            }
            let mut budget = MOST_WALK_STEPS;
            if matches!(self.inert(b, 0, &mut budget), Ok(true)) {
                return true;
            }
        }
        if let PNode::Alias { trait_, name, .. } = nb {
            if self.selected.is_zero_slot_builtin_assoc(trait_, name) {
                return true;
            }
            let mut ba = MOST_WALK_STEPS;
            let mut bb = MOST_WALK_STEPS;
            if matches!(self.inert(a, 0, &mut ba), Ok(true)) && matches!(self.inert(b, 0, &mut bb), Ok(true)) {
                return true;
            }
        }
        false
    }

    /// Erasing regions does not erase const arguments. Array lengths are
    /// absent from the region children, and a pattern list is table-local.
    fn erased_head_eq(&self, a: Side<'c>, na: PNode, b: Side<'c>, nb: PNode) -> bool {
        let (x, y) = if is_const(na) && is_const(nb) {
            (a.ty, b.ty)
        } else if let (PNode::Array(_, x), PNode::Array(_, y)) = (na, nb) {
            (x, y)
        } else if let (PNode::Pat(_, x), PNode::Pat(_, y)) = (na, nb) {
            return x == y && matches!(a.slots, Slots::Sig { .. }) == matches!(b.slots, Slots::Sig { .. });
        } else {
            return head_eq(na, nb);
        };
        let (Some((ra, _)), Some((rb, _))) = (a.slots.split(SlotCount::ZERO), b.slots.split(SlotCount::ZERO)) else {
            return false;
        };
        self.alias_side_eq(Side { ty: x, slots: ra }, Side { ty: y, slots: rb })
    }

    fn erased_sides_raw(&self, a: Side<'c>, b: Side<'c>) -> bool {
        const MAX_FRAMES: usize = 257;
        #[derive(Clone, Copy)]
        struct Frame<'c> {
            a: Side<'c>,
            b: Side<'c>,
            next_k: u32,
            depth: u32,
        }
        let mut stack: [Option<Frame<'c>>; MAX_FRAMES] = [None; MAX_FRAMES];
        let mut sp = 0usize;
        let mut budget = MOST_WALK_STEPS;
        let mut enter = Some((a, b, 0u32));
        loop {
            if let Some((a, b, d)) = enter.take() {
                if d > MOST_WALK_DEPTH || budget == 0 {
                    return false;
                }
                budget -= 1;
                let (Ok(Resolved::Side(a)), Ok(Resolved::Side(b))) = (self.resolve(a), self.resolve(b)) else {
                    return false;
                };
                let (Ok(na), Ok(nb)) = (self.node(a), self.node(b)) else {
                    return false;
                };
                if !self.erased_head_eq(a, na, b, nb) {
                    return false;
                }
                let (Ok(ka), Ok(kb)) = (self.kids_of(a), self.kids_of(b)) else {
                    return false;
                };
                if ka.len() != kb.len() {
                    return false;
                }
                if ka.len() > 0 {
                    let Some(slot) = stack.get_mut(sp) else { return false };
                    *slot = Some(Frame { a, b, next_k: 0, depth: d });
                    sp += 1;
                }
                continue;
            }
            let Some(top_idx) = sp.checked_sub(1) else {
                return true;
            };
            let Some(Some(mut frame)) = stack.get(top_idx).copied() else {
                return false;
            };
            let (Ok(ka), Ok(kb)) = (self.kids_of(frame.a), self.kids_of(frame.b)) else {
                return false;
            };
            if frame.next_k < ka.len() {
                let k = frame.next_k;
                frame.next_k = k + 1;
                if let Some(slot) = stack.get_mut(top_idx) {
                    *slot = Some(frame);
                }
                let (Some(x), Some(y)) = (ka.get(k), kb.get(k)) else { return false };
                enter = Some((Side { ty: x, slots: frame.a.slots }, Side { ty: y, slots: frame.b.slots }, frame.depth + 1));
            } else {
                sp = top_idx;
            }
        }
    }

    /// Alias-normalizing erased structural equality: descends with split slots where available and
    /// normalizes `PNode::Alias` nodes before failing `head_eq` or recursing on differing alias
    /// arguments. Reclaims any temporary environments created during normalization.
    fn erased_sides_norm(&mut self, a: Side<'c>, b: Side<'c>, allow_alias: bool, allow_top_norm: bool) -> bool {
        const MAX_FRAMES: usize = 64;
        #[derive(Clone, Copy)]
        struct NormFrame<'c> {
            a: Side<'c>,
            b: Side<'c>,
            a_rest: Option<Slots<'c>>,
            b_rest: Option<Slots<'c>>,
            next_k: u32,
            depth: u32,
        }
        let saved = (self.bound, self.bound_len, self.hr, self.hr_len, self.binder_v);
        let saved_budget = self.budget;
        self.budget = self.budget.min(4096);
        let env_mark = self.envs.len();
        let seen_mark = self.impl_seen.len();
        self.erased_norm_depth = self.erased_norm_depth.saturating_add(1);
        let mut stack: [Option<NormFrame<'c>>; MAX_FRAMES] = [None; MAX_FRAMES];
        let mut sp = 0usize;
        let mut budget = 1024u32;
        let mut enter = Some((a, b, 0u32));
        let res;
        loop {
            if let Some((a, b, d)) = enter.take() {
                if d >= 32 || budget == 0 {
                    res = false;
                    break;
                }
                budget -= 1;
                let (Ok(Resolved::Side(a)), Ok(Resolved::Side(b))) = (self.resolve(a), self.resolve(b)) else {
                    res = false;
                    break;
                };
                if self.erased_sides_raw(a, b) {
                    continue;
                }
                let (Ok(na), Ok(nb)) = (self.node(a), self.node(b)) else {
                    res = false;
                    break;
                };
                if (d > 0 || allow_top_norm) && (matches!(na, PNode::Alias { .. }) || matches!(nb, PNode::Alias { .. })) {
                    // A refusal normalizing either side is "not proven the same", this probe's
                    // answer for every refusal (as `node`, `kids_of` above): each caller then
                    // does not take the clause or row as matching, the stricter reading.
                    let (a2, da) = if matches!(na, PNode::Alias { .. }) && self.fits(a).is_ok() {
                        let Ok(r) = self.try_normalize_subject_flag(a, d) else {
                            res = false;
                            break;
                        };
                        r
                    } else {
                        (a, false)
                    };
                    let (b2, db) = if matches!(nb, PNode::Alias { .. }) && self.fits(b).is_ok() {
                        let Ok(r) = self.try_normalize_subject_flag(b, d) else {
                            res = false;
                            break;
                        };
                        r
                    } else {
                        (b, false)
                    };
                    if da || db {
                        enter = Some((a2, b2, d + 1));
                        continue;
                    }
                }
                if allow_alias && self.unnorm_alias_matches(a, na, b, nb) {
                    continue;
                }
                if !self.erased_head_eq(a, na, b, nb) {
                    res = false;
                    break;
                }
                let (Ok(ka), Ok(kb)) = (self.kids_of(a), self.kids_of(b)) else {
                    res = false;
                    break;
                };
                if ka.len() != kb.len() {
                    res = false;
                    break;
                }
                if ka.len() > 0 {
                    let a_rest = if self.fits(a).is_ok() {
                        self.own(a).ok().and_then(|o| a.slots.split(o)).map(|(_, r)| r)
                    } else {
                        None
                    };
                    let b_rest = if self.fits(b).is_ok() {
                        self.own(b).ok().and_then(|o| b.slots.split(o)).map(|(_, r)| r)
                    } else {
                        None
                    };
                    let Some(slot) = stack.get_mut(sp) else {
                        res = false;
                        break;
                    };
                    *slot = Some(NormFrame { a, b, a_rest, b_rest, next_k: 0, depth: d });
                    sp += 1;
                }
                continue;
            }
            let Some(top_idx) = sp.checked_sub(1) else {
                res = true;
                break;
            };
            let Some(Some(mut frame)) = stack.get(top_idx).copied() else {
                res = false;
                break;
            };
            let (Ok(ka), Ok(kb)) = (self.kids_of(frame.a), self.kids_of(frame.b)) else {
                res = false;
                break;
            };
            if frame.next_k < ka.len() {
                let k = frame.next_k;
                frame.next_k = k + 1;
                // A kid whose slots could not be counted is compared erased (its type, the
                // parent's slots kept only for the table and environment: `erased_kid`), as a
                // side that does not fit is above. A malformed split is "not proven the same".
                let a_kid = if let Some(ar) = frame.a_rest {
                    match self.kid(frame.a, &ka, ar, k) {
                        Ok((kid, next_r)) => {
                            frame.a_rest = Some(next_r);
                            kid
                        }
                        Err(Refused::Malformed { .. }) => {
                            res = false;
                            break;
                        }
                        Err(_) => {
                            frame.a_rest = None;
                            let Some(x) = ka.get(k) else { res = false; break };
                            Side { ty: x, slots: frame.a.slots }
                        }
                    }
                } else {
                    let Some(x) = ka.get(k) else { res = false; break };
                    Side { ty: x, slots: frame.a.slots }
                };
                let b_kid = if let Some(br) = frame.b_rest {
                    match self.kid(frame.b, &kb, br, k) {
                        Ok((kid, next_r)) => {
                            frame.b_rest = Some(next_r);
                            kid
                        }
                        Err(Refused::Malformed { .. }) => {
                            res = false;
                            break;
                        }
                        Err(_) => {
                            frame.b_rest = None;
                            let Some(y) = kb.get(k) else { res = false; break };
                            Side { ty: y, slots: frame.b.slots }
                        }
                    }
                } else {
                    let Some(y) = kb.get(k) else { res = false; break };
                    Side { ty: y, slots: frame.b.slots }
                };
                if let Some(slot) = stack.get_mut(top_idx) {
                    *slot = Some(frame);
                }
                enter = Some((a_kid, b_kid, frame.depth + 1));
            } else {
                sp = top_idx;
            }
        }
        self.erased_norm_depth = self.erased_norm_depth.saturating_sub(1);
        self.impl_seen.truncate(seen_mark);
        self.truncate_envs(env_mark);
        self.budget = saved_budget.saturating_sub(1);
        (self.bound, self.bound_len, self.hr, self.hr_len, self.binder_v) = saved;
        res
    }

    /// The `k`-th child of `s` FOR AN ERASED COMPARISON: its type, and `s`'s slots kept only
    /// for the table and the environment they name ([`Walk::resolve`], [`Walk::node`],
    /// [`Walk::kids_of`] read nothing else). Never a side whose slots are read as regions.
    fn erased_kid(&self, s: Side<'c>, k: u32) -> Option<Side<'c>> {
        let ty = self.kids_of(s).ok()?.get(k)?;
        Some(Side { ty, slots: s.slots })
    }

    /// `a` (a side, followed through its environment) against `b` (a type of the caller's
    /// table), every region erased: the key a selection row is matched by ([`AskArgs`]).
    /// `Unknown` where structure does not decide (an impl parameter not bound yet, a count not
    /// read, the step bound: [`Keyed::Unknown`]'s contract). A malformed input is recorded in
    /// `fault` (the first one) and answered `Unknown`, for the asker to refuse
    /// ([`Keyer::checked`]).
    fn erased(&self, a: Side<'c>, b: PTy, depth: u32, budget: &Cell<u32>, fault: &Cell<Option<Refused>>) -> Keyed {
        const MAX_FRAMES: usize = 257; // MOST_WALK_DEPTH (256) + 1
        #[derive(Clone, Copy)]
        struct ErasedFrame<'c> {
            a: Side<'c>,
            b: PTy,
            next_k: u32,
            depth: u32,
            /// Inside a matched `Alias` pair, a child mismatch means `Unknown` (the two aliases
            /// may still normalize to the same type), never `Differ`.
            in_alias: bool,
        }
        let open = |n: PNode| matches!(n, PNode::Infer | PNode::Error | PNode::Alias { .. });
        let mut stack: [Option<ErasedFrame<'c>>; MAX_FRAMES] = [None; MAX_FRAMES];
        let mut sp: usize = 0;
        let mut out = Keyed::Same;
        let mut enter = Some((a, b, depth, false));
        loop {
            if let Some((a, b, d, in_alias)) = enter.take() {
                if d > MOST_WALK_DEPTH || budget.get() == 0 {
                    out = Keyed::Unknown;
                    continue;
                }
                budget.set(budget.get() - 1);
                let a = match self.resolve(a) {
                    Ok(Resolved::Side(s)) => s,
                    Ok(Resolved::Unbound { .. }) | Err(Refused::Count { .. }) => {
                        out = Keyed::Unknown;
                        continue;
                    }
                    Err(err) => {
                        if fault.get().is_none() {
                            fault.set(Some(err));
                        }
                        out = Keyed::Unknown;
                        continue;
                    }
                };
                // One table: a node is its type (regions live in columns, never in nodes).
                if matches!(a.slots, Slots::Caller(_) | Slots::CallerFresh { .. })
                    && a.ty == b
                {
                    continue;
                }
                let (Ok(na), Ok(nb)) = (self.node(a), self.types.node(b)) else {
                    out = Keyed::Unknown;
                    continue;
                };
                // Two syntactically identical aliases (`<T as Tr>::A` vs `<T as Tr>::A`, e.g.
                // inside `NodeTypesWithDBAdapter<Node::Types, Node::DB>`) match `Keyed::Same` when
                // all their arguments match `Keyed::Same`; any mismatch inside an alias downgrades
                // to `Keyed::Unknown` (never `Differ`, since distinct aliases can normalize equal).
                let same_alias_head = matches!(
                    (na, nb),
                    (PNode::Alias { trait_: t1, name: n1, .. }, PNode::Alias { trait_: t2, name: n2, .. })
                        if t1 == t2 && n1 == n2
                );
                // What structure does not decide: a hole, an error, or an alias not normalized here.
                // Distinct `Opaque(x)` / `Opaque(y)` and `Opaque` vs concrete types are distinct
                // nominal types in callers (`head_eq` returns `Keyed::Differ`).
                if !same_alias_head && (open(na) || open(nb)) {
                    out = Keyed::Unknown;
                    continue;
                }
                // A const's type is a node of its own table: compare its bits, then its type.
                if let (PNode::ConstValue { ty: ta, bits: x }, PNode::ConstValue { ty: tb, bits: y }) = (na, nb) {
                    if x != y {
                        if in_alias {
                            out = Keyed::Unknown;
                            continue;
                        }
                        return Keyed::Differ;
                    }
                    enter = Some((Side { ty: ta, slots: a.slots }, tb, d + 1, in_alias));
                    continue;
                }
                // An impl's or callee's const parameter (never bound by `blaze-borrow`, since
                // consts carry no region slots) matches a
                // typeck row's const argument loosely (`Keyed::Unknown`), never `Differ`.
                if matches!(a.slots, Slots::Sig { .. }) && matches!(na, PNode::ConstParam(_)) && is_const(nb) {
                    out = Keyed::Unknown;
                    continue;
                }
                if !same_alias_head && !head_eq(na, nb) {
                    if in_alias {
                        out = Keyed::Unknown;
                        continue;
                    }
                    return Keyed::Differ;
                }
                if let (PNode::Pat(_, x), PNode::Pat(_, y)) = (na, nb) {
                    if matches!(a.slots, Slots::Sig { .. }) || x != y {
                        out = Keyed::Unknown;
                    }
                }
                let (Ok(ka), Ok(kb)) = (self.kids_of(a), self.types.kids(b)) else {
                    out = Keyed::Unknown;
                    continue;
                };
                if ka.len() != kb.len() {
                    if in_alias || same_alias_head {
                        out = Keyed::Unknown;
                        continue;
                    }
                    return Keyed::Differ;
                }
                if ka.len() > 0 {
                    let Some(slot) = stack.get_mut(sp) else {
                        out = Keyed::Unknown;
                        continue;
                    };
                    *slot = Some(ErasedFrame { a, b, next_k: 0, depth: d, in_alias: in_alias || same_alias_head });
                    sp += 1;
                }
                // The region walk visits only the element. Selection also
                // distinguishes impls for [T; 1] and [T; 2].
                if let (PNode::Array(_, x), PNode::Array(_, y)) = (na, nb) {
                    enter = Some((Side { ty: x, slots: a.slots }, y, d + 1, in_alias));
                }
                continue;
            }
            let Some(top_idx) = sp.checked_sub(1) else {
                return out;
            };
            let Some(Some(mut frame)) = stack.get(top_idx).copied() else {
                return Keyed::Unknown;
            };
            let (Ok(ka), Ok(kb)) = (self.kids_of(frame.a), self.types.kids(frame.b)) else {
                out = Keyed::Unknown;
                sp = top_idx;
                continue;
            };
            if frame.next_k < ka.len() {
                let k = frame.next_k;
                frame.next_k = k + 1;
                if let Some(slot) = stack.get_mut(top_idx) {
                    *slot = Some(frame);
                }
                let (Some(x), Some(y)) = (ka.get(k), kb.get(k)) else {
                    out = Keyed::Unknown;
                    sp = top_idx;
                    continue;
                };
                enter = Some((Side { ty: x, slots: frame.a.slots }, y, frame.depth + 1, frame.in_alias));
            } else {
                sp = top_idx;
            }
        }
    }

    fn len(&self, s: Side<'c>) -> Result<SlotCount, Refused> {
        s.slots.len().ok_or(self.malformed(s.ty, Bad::StepBound))
    }

    /// `s`'s slots are exactly its type's count.
    fn fits(&self, s: Side<'c>) -> Result<SlotCount, Refused> {
        let want = self.tab(s.slots).count(s.ty).map_err(|u| self.count_err(u))?;
        let got = self.len(s)?;
        if want != got {
            return Err(self.malformed(s.ty, Bad::ColumnLength { want, got }));
        }
        Ok(want)
    }

    /// The `k`-th child of `s` and its slots.
    fn kid(&self, s: Side<'c>, kids: &Kids<'_>, rest: Slots<'c>, k: u32) -> Result<(Side<'c>, Slots<'c>), Refused> {
        let ty = kids.get(k).ok_or(self.malformed(s.ty, Bad::NotOfKind))?;
        let n = self.tab(s.slots).count(ty).map_err(|u| self.count_err(u))?;
        let (here, rest) = rest.split(n).ok_or(self.malformed(s.ty, Bad::ColumnLength { want: n, got: rest.len().unwrap_or(SlotCount::ZERO) }))?;
        Ok((Side { ty, slots: here }, rest))
    }

    /// `a` flows where `b` is wanted, under `v`.
    fn walk(&mut self, a: Side<'c>, b: Side<'c>, v: Variance, depth: u32) -> Result<(), Refused> {
        let base_sp = self.walk_sp;
        let saved_bv = self.binder_v;
        if depth == 0 {
            self.binder_v = BinderCtx::None;
        }
        let res = self.walk_loop(a, b, v, depth, base_sp);
        self.walk_sp = base_sp;
        self.binder_v = saved_bv;
        res
    }

    /// `walk` with an explicit enclosing binder context (e.g. builtin `Fn*` calls where the
    /// callable's binder is subtype and the clause's binder is supertype, or `for<..>` clauses).
    fn walk_with_binder(&mut self, a: Side<'c>, b: Side<'c>, v: Variance, bv: BinderCtx, depth: u32) -> Result<(), Refused> {
        let base_sp = self.walk_sp;
        let saved_bv = self.binder_v;
        self.binder_v = bv;
        let res = self.walk_loop(a, b, v, depth, base_sp);
        self.walk_sp = base_sp;
        self.binder_v = saved_bv;
        res
    }

    fn walk_loop(&mut self, a: Side<'c>, b: Side<'c>, v: Variance, depth: u32, base_sp: usize) -> Result<(), Refused> {
        let mut enter = Some((a, b, v, self.binder_v, depth));
        loop {
            if let Some((a, b, v, bv, d)) = enter.take() {
                self.binder_v = bv;
                self.step(a.ty, d)?;
                if d == 0 {
                    // A new relation: its binders are its own.
                    self.bound_len = 0;
                    self.hr_len = 0;
                }
                let (a, b) = match (self.resolve(a)?, self.resolve(b)?) {
                    (Resolved::Side(a), Resolved::Side(b)) => (a, b),
                    (Resolved::Unbound { env, param }, Resolved::Side(other)) | (Resolved::Side(other), Resolved::Unbound { env, param }) => {
                        self.envs.bind_type(env, param, other).map_err(|w| self.malformed(other.ty, w))?;
                        continue;
                    }
                    (Resolved::Unbound { param, .. }, Resolved::Unbound { .. }) => return Err(self.malformed(a.ty, Bad::Unconstrained { index: param })),
                };
                let (na, nb) = (self.node(a)?, self.node(b)?);
                // Two CONST arguments (a value or a const parameter each: `[T; 32]` against `[T; N]`,
                // `Foo<3>` against `Foo<{ N }>` as the callee's head and the caller's instance write
                // them) carry no region (types.rs: no own slot, no child), and the type checker has
                // already proved them equal: the region relation has nothing to say and no shape to
                // check. A const against a TYPE is still `Shape` below (relate tests
                // `a_const_argument_relates_nothing` and its twin).
                if is_const(na) && is_const(nb) {
                    continue;
                }
                // An alias meets something other than the SAME alias (same trait, name, AND erased
                // arguments): normalize it through the impl or bound that proves it at this call.
                // Two aliases for the same trait and name on DIFFERENT subjects (e.g.
                // `<Once as Iterator>::Item` vs `<Iter as Iterator>::Item` in `Iterator::chain`)
                // must normalize rather than equating `Once` with `Iter`.
                let both_alias = matches!((na, nb), (PNode::Alias { .. }, PNode::Alias { .. }));
                let same_alias = matches!((na, nb), (PNode::Alias { trait_: t, name: n, .. }, PNode::Alias { trait_: u, name: m, .. }) if t == u && n == m)
                    && self.erased_sides(a, b);
                // A trait fn's RPITIT return type appears as `Opaque(op, args)` in the trait
                // signature and as its synthetic `Alias { trait_, name, args }` in the caller's
                // typed body. When delegating through a caller where-clause (no concrete impl
                // selected), both sides denote the same abstract future and equate directly.
                let same_rpitit = matches!(
                    (na, nb),
                    (PNode::Opaque(op, _), PNode::Alias { trait_, name, .. })
                    | (PNode::Alias { trait_, name, .. }, PNode::Opaque(op, _)) if self.selected.is_rpitit_alias(op, trait_, name)
                );
                if !same_alias && !same_rpitit {
                    if matches!(na, PNode::Alias { .. }) || matches!(nb, PNode::Alias { .. }) {
                        let mut ba = MOST_WALK_STEPS;
                        let mut bb = MOST_WALK_STEPS;
                        if self.inert(a, 0, &mut ba)? && self.inert(b, 0, &mut bb)? {
                            continue;
                        }
                        if self.fits(a)? == SlotCount::ZERO && self.fits(b)? == SlotCount::ZERO {
                            let mut ba = MOST_WALK_STEPS;
                            let mut bb = MOST_WALK_STEPS;
                            if self.inert_norm(a, 0, &mut ba)? && self.inert_norm(b, 0, &mut bb)? {
                                continue;
                            }
                        }
                    }
                    if let PNode::Alias { trait_, name, .. } = na {
                        if self.selected.is_zero_slot_builtin_assoc(trait_, name) {
                            let mut budget = MOST_WALK_STEPS;
                            if self.inert(b, 0, &mut budget)? {
                                continue;
                            }
                            if self.pointee_dyn_metadata(a, b, trait_, name, true, v, bv, d)? {
                                continue;
                            }
                        }
                        if both_alias {
                            // `a` with no impl selected: `b` is normalized first below (and
                            // `a` is asked again against its value). Any other refusal (a
                            // count, a malformed input, the budget) is the walk's: passed up.
                            let saved = (self.bound, self.bound_len, self.hr, self.hr_len, self.binder_v);
                            match self.normalize(a, na, d) {
                                Ok(a_norm) => {
                                    enter = Some((a_norm, b, v, bv, d + 1));
                                    continue;
                                }
                                Err(Refused::Unselected { .. }) => {
                                    (self.bound, self.bound_len, self.hr, self.hr_len, self.binder_v) = saved;
                                }
                                Err(err) => return Err(err),
                            }
                        } else if bv == BinderCtx::Clause {
                            // Inside `BinderCtx::Clause`, `a` comes from a caller's already-assumed
                            // clause (or its supertrait elaboration), whose impl well-formedness is
                            // guaranteed by the caller's environment. If its impl was not recorded
                            // at this call site and `b` is completely region- and param-free (`inert`),
                            // equating `a` with `b` cannot constrain any region.
                            let saved = (self.bound, self.bound_len, self.hr, self.hr_len, self.binder_v);
                            match self.normalize(a, na, d) {
                                Ok(a_norm) => {
                                    enter = Some((a_norm, b, v, bv, d + 1));
                                    continue;
                                }
                                Err(Refused::Unselected { .. }) => {
                                    (self.bound, self.bound_len, self.hr, self.hr_len, self.binder_v) = saved;
                                    let mut bb = MOST_WALK_STEPS;
                                    if self.inert(b, 0, &mut bb)? {
                                        continue;
                                    }
                                    return self.normalize(a, na, d).map(|_| ());
                                }
                                Err(err) => return Err(err),
                            }
                        } else {
                            // A ground trait bound proves no associated-value equation.
                            // Even a sole output slot could be 'static instead of the
                            // GAT argument. Require a projection clause or impl value.
                            let a_norm = self.normalize(a, na, d)?;
                            enter = Some((a_norm, b, v, bv, d + 1));
                            continue;
                        }
                    }
                    if let PNode::Alias { trait_, name, .. } = nb {
                        if self.selected.is_zero_slot_builtin_assoc(trait_, name) {
                            let mut budget = MOST_WALK_STEPS;
                            if self.inert(a, 0, &mut budget)? {
                                continue;
                            }
                            if self.pointee_dyn_metadata(b, a, trait_, name, false, v, bv, d)? {
                                continue;
                            }
                        }
                        let b = self.normalize(b, nb, d)?;
                        enter = Some((a, b, v, bv, d + 1));
                        continue;
                    }
                }
                let mut heads_match = head_eq(na, nb) || same_rpitit;
                if !heads_match {
                    if let PNode::Opaque(op_key, _) = na {
                        match self.normalize_rpitit(a, op_key, nb, d)? {
                            RpititStep::Twin => heads_match = true,
                            RpititStep::Normalized(a_norm) => {
                                enter = Some((a_norm, b, v, bv, d + 1));
                                continue;
                            }
                            RpititStep::None => {}
                        }
                    }
                    if !heads_match
                        && let PNode::Opaque(op_key, _) = nb
                    {
                        match self.normalize_rpitit(b, op_key, na, d)? {
                            RpititStep::Twin => heads_match = true,
                            RpititStep::Normalized(b_norm) => {
                                enter = Some((a, b_norm, v, bv, d + 1));
                                continue;
                            }
                            RpititStep::None => {}
                        }
                    }
                }
                if !heads_match {
                    return Err(Refused::Shape { item: self.item, a: a.ty, b: b.ty, why: ShapeWhy::Heads { a: Head::of(na), b: Head::of(nb) } });
                }
                self.fits(a)?;
                self.fits(b)?;
                let own = self.own(a)?;
                if self.own(b)? != own {
                    return Err(Refused::Shape { item: self.item, a: a.ty, b: b.ty, why: ShapeWhy::OwnCount });
                }
                let ta = self.tab(a.slots);
                for k in 0..own.get() {
                    let vk = v.then(ta.variance(a.ty, Pos::Own(k)).map_err(|u| self.count_err(u))?);
                    let (ra, rb) = (self.slot(a, k)?, self.slot(b, k)?);
                    self.pair(a.ty, ra, rb, vk, Self::env_of(a), Self::env_of(b))?;
                }
                let (ka, kb) = (self.kids_of(a)?, self.kids_of(b)?);
                if ka.len() != kb.len() {
                    return Err(Refused::Shape { item: self.item, a: a.ty, b: b.ty, why: ShapeWhy::KidCount });
                }
                let (_, ra) = a.slots.split(own).ok_or(self.malformed(a.ty, Bad::StepBound))?;
                let (_, rb) = b.slots.split(own).ok_or(self.malformed(b.ty, Bad::StepBound))?;
                let child_bv = if let PNode::FnPtr(..) = na {
                    BinderCtx::FnPtr(v)
                } else if let PNode::Dynamic(_) = na {
                    BinderCtx::Dynamic(v)
                } else {
                    bv
                };
                if ka.len() > 0 {
                    let Some(slot) = self.walk_stack.get_mut(self.walk_sp) else {
                        return Err(self.malformed(a.ty, Bad::StepBound));
                    };
                    *slot = Some(WalkFrame { a_ty: a.ty, b_ty: b.ty, ra, rb, v, binder_v: child_bv, next_k: 0, depth: d });
                    self.walk_sp += 1;
                }
                continue;
            }
            if self.walk_sp <= base_sp {
                return Ok(());
            }
            let top_idx = self.walk_sp - 1;
            let Some(Some(mut frame)) = self.walk_stack.get(top_idx).copied() else {
                return Err(self.malformed(a.ty, Bad::StepBound));
            };
            let fa = Side { ty: frame.a_ty, slots: frame.ra };
            let fb = Side { ty: frame.b_ty, slots: frame.rb };
            let (ka, kb) = (self.kids_of(fa)?, self.kids_of(fb)?);
            if frame.next_k < ka.len() {
                let k = frame.next_k;
                let ta = self.tab(fa.slots);
                let vk = frame.v.then(ta.variance(fa.ty, Pos::Kid(k)).map_err(|u| self.count_err(u))?);
                let (ca, na_) = self.kid(fa, &ka, frame.ra, k)?;
                let (cb, nb_) = self.kid(fb, &kb, frame.rb, k)?;
                frame.ra = na_;
                frame.rb = nb_;
                frame.next_k = k + 1;
                if let Some(slot) = self.walk_stack.get_mut(top_idx) {
                    *slot = Some(frame);
                }
                enter = Some((ca, cb, vk, frame.binder_v, frame.depth + 1));
            } else {
                self.walk_sp = top_idx;
            }
        }
    }

    /// Normalize an outer `PNode::Alias` subject when possible (e.g. `<<I as Iterator>::Item as
    /// IntoIterator>::IntoIter` -> `option::IterMut`), keeping `s` unchanged if it is rigid.
    fn try_normalize_subject(&mut self, s: Side<'c>, depth: u32) -> Result<Side<'c>, Refused> {
        Ok(self.try_normalize_subject_flag(s, depth)?.0)
    }

    /// Normalizes alias `s` through selected impls/bounds, also returning whether at least one
    /// normalization step occurred. Tracking this flag (rather than comparing `PTy` alone) is
    /// required because `<P as Tr>::Assoc` in a callee env (`P -> &Client`) and `<T as Tr>::Assoc`
    /// in `impl<T: Tr> Tr for &T` (`T -> Client`) share the same interned `PTy` index in `sig_types`
    /// while carrying different `EnvId`s.
    ///
    /// Rigid is exactly [`Refused::Unselected`] (no impl or bound selected: the alias stays, its
    /// state rolled back) or an impl's type parameter not bound yet. Any other refusal (a count
    /// not known, a malformed input, the step bound) is passed up, never read as "rigid".
    fn try_normalize_subject_flag(&mut self, mut s: Side<'c>, depth: u32) -> Result<(Side<'c>, bool), Refused> {
        if depth >= MOST_WALK_DEPTH / 2 {
            return Err(self.malformed(s.ty, Bad::StepBound));
        }
        let mut normalized = false;
        let mut seen: [Option<Side<'c>>; 8] = [None; 8];
        let mut seen_len = 0usize;
        for step in 0..8u32 {
            let Resolved::Side(cur) = self.resolve(s)? else { break };
            s = cur;
            let n @ PNode::Alias { .. } = self.node(s)? else { break };
            if let Some(slot) = seen.get_mut(seen_len) {
                *slot = Some(s);
                seen_len += 1;
            }
            let saved = (self.bound, self.bound_len, self.hr, self.hr_len, self.binder_v);
            let env_mark = self.envs.len();
            let seen_mark = self.impl_seen.len();
            match self.normalize(s, n, depth + step + 1) {
                Ok(next) => {
                    (self.bound, self.bound_len, self.hr, self.hr_len, self.binder_v) = saved;
                    if seen.iter().take(seen_len).flatten().any(|&prev| self.erased_sides_raw(prev, next)) {
                        self.impl_seen.truncate(seen_mark);
                        self.truncate_envs(env_mark);
                        break;
                    }
                    s = next;
                    normalized = true;
                }
                Err(err) => {
                    (self.bound, self.bound_len, self.hr, self.hr_len, self.binder_v) = saved;
                    self.impl_seen.truncate(seen_mark);
                    self.truncate_envs(env_mark);
                    match err {
                        Refused::Unselected { .. } => break,
                        other => return Err(other),
                    }
                }
            }
        }
        Ok((s, normalized))
    }

    /// Steps through alias normalizations of `s`, probing `try_prove_trait_non_impl` at every
    /// intermediate alias before advancing so a cyclic alias pair (`BlockSize` <-> `_BlockSize`
    /// under `SmallBlockSizeUser` + blanket impl) or an intermediate bounded associated type
    /// proves the trait immediately. Returns the resolved subject only when impl selection
    /// is still needed.
    fn try_prove_or_normalize_subject(
        &mut self,
        mut s: Side<'c>,
        trait_ref: Side<'c>,
        has_subject: bool,
        trait_: ItemKey,
    ) -> Result<Option<Side<'c>>, Refused> {
        let mut seen: [Option<Side<'c>>; 8] = [None; 8];
        let mut seen_len = 0usize;
        loop {
            // A blanket impl may write `type IntoIter = I`. Probe the bounds on the
            // instantiated I (e.g. a GAT or an opaque iterator), including its slots,
            // both on entry and after every projection, even the last one.
            s = match self.resolve(s)? {
                Resolved::Side(instantiated) => instantiated,
                Resolved::Unbound { param, .. } => return Err(self.malformed(s.ty, Bad::Unconstrained { index: param })),
            };
            if self.try_prove_trait_non_impl(s, trait_ref, has_subject, trait_)? {
                return Ok(None);
            }
            let n @ PNode::Alias { .. } = self.node(s)? else { break };
            let Some(slot) = seen.get_mut(seen_len) else { break };
            *slot = Some(s);
            seen_len += 1;
            let saved = (self.bound, self.bound_len, self.hr, self.hr_len, self.binder_v);
            let env_mark = self.envs.len();
            let seen_mark = self.impl_seen.len();
            match self.normalize(s, n, seen_len as u32) {
                Ok(next) => {
                    (self.bound, self.bound_len, self.hr, self.hr_len, self.binder_v) = saved;
                    if seen.iter().take(seen_len).flatten().any(|&prev| self.erased_sides_raw(prev, next)) {
                        self.impl_seen.truncate(seen_mark);
                        self.truncate_envs(env_mark);
                        break;
                    }
                    s = next;
                }
                Err(err) => {
                    (self.bound, self.bound_len, self.hr, self.hr_len, self.binder_v) = saved;
                    self.impl_seen.truncate(seen_mark);
                    self.truncate_envs(env_mark);
                    match err {
                        Refused::Unselected { .. } => break,
                        other => return Err(other),
                    }
                }
            }
        }
        Ok(Some(s))
    }

    /// Coherent reflexive blanket `impl<T> core::convert::From<T> for T`: when no caller
    /// `where`-clause matched and `select_keyed` returned `GenericSelf`/`Unanswered`, if
    /// `trait_` is `core::convert::From` and `subject` and its argument share the same erased
    /// type (after normalization), relate them invariantly (`T == T`).
    fn try_prove_reflexive_from(
        &mut self,
        subject: Side<'c>,
        trait_ref: Side<'c>,
        has_subject: bool,
        trait_: ItemKey,
    ) -> Result<bool, Refused> {
        if !self.selected.is_from_trait(trait_) {
            return Ok(false);
        }
        self.fits(trait_ref)?;
        let own = self.own(trait_ref)?;
        let kids = self.kids_of(trait_ref)?;
        let arg_idx = u32::from(has_subject);
        if own != SlotCount::ZERO || kids.len() != arg_idx + 1 {
            return Ok(false);
        }
        let (_, mut rest) = trait_ref.slots.split(own).ok_or(self.malformed(trait_ref.ty, Bad::StepBound))?;
        if has_subject {
            let (_, r0) = self.kid(trait_ref, &kids, rest, 0)?;
            rest = r0;
        }
        let (raw_arg, _) = self.kid(trait_ref, &kids, rest, arg_idx)?;
        let Resolved::Side(arg_s) = self.resolve(raw_arg)? else { return Ok(false) };
        let arg_norm = self.try_normalize_subject(arg_s, 0)?;
        if !self.erased_sides(subject, arg_norm) {
            return Ok(false);
        }
        self.walk(subject, arg_norm, Variance::In, 1)?;
        Ok(true)
    }

    /// The selected impl's (or bound's / builtin callable's) value for the alias `s` (its node `n`).
    fn normalize(&mut self, s: Side<'c>, n: PNode, depth: u32) -> Result<Side<'c>, Refused> {
        let PNode::Alias { trait_, name, .. } = n else { return Err(self.malformed(s.ty, Bad::NotOfKind)) };
        self.fits(s)?;
        let own = self.own(s)?;
        let kids = self.kids_of(s)?;
        let (_, args_rest) = s.slots.split(own).ok_or(self.malformed(s.ty, Bad::StepBound))?;
        let mut norm_subject = None;
        let mut raw_fallback = None;
        let mut norm_args = [None; MAX_NORM_ARGS];
        if kids.len() > 0 {
            let (raw_sub, mut rem) = self.kid(s, &kids, args_rest, 0)?;
            if let Resolved::Side(raw_sub) = self.resolve(raw_sub)? {
                let (subject, changed) = self.try_normalize_subject_flag(raw_sub, depth)?;
                norm_subject = Some(subject);
                if let Some(val) = self.try_normalize_non_impl(s, kids.len(), subject, trait_, name)? {
                    return Ok(val);
                }
                if changed || subject.ty != raw_sub.ty {
                    raw_fallback = Some(raw_sub);
                }
            }
            for k in 1..kids.len() {
                let (arg, r) = self.kid(s, &kids, rem, k)?;
                rem = r;
                if let Some(slot) = norm_args.get_mut(k as usize)
                    && let Resolved::Side(arg_s) = self.resolve(arg)?
                {
                    let (n, changed) = self.try_normalize_subject_flag(arg_s, depth)?;
                    if changed {
                        *slot = Some(n);
                    }
                }
            }
        }
        let selected: &'c dyn Selected = self.selected;
        let at = match norm_subject {
            Some(subject) => AskAt::SubjectKids { subject, of: s, len: kids.len(), norm: norm_args },
            None => AskAt::Kids(s),
        };
        let key = Keyer::new(&*self, at);
        let (head, value) = match key.checked(selected.select_keyed(Ask { trait_, name: Some(name), written: s.ty }, &key))? {
            Selection::Impl { head, value: Some(value) } => (head, value),
            Selection::Impl { value: None, .. } => return Err(self.malformed(s.ty, Bad::NoValue)),
            Selection::Not(why) => {
                // Only fall back to non-impl bounds on the unnormalized raw subject when no
                // concrete impl was selected for the normalized subject. Checking raw-subject
                // trait bounds before `select_keyed` would prefer a cyclic trait bound like
                // `SolCall::Parameters<'a>: SolType<Token<'a> = Self::Token<'a>>` over the
                // concrete `impl SolType for (Address, Uint<256>)`, looping forever until
                // `MOST_WALK_DEPTH`.
                if let Some(raw_sub) = raw_fallback
                    && let Some(val) = self.try_normalize_non_impl(s, kids.len(), raw_sub, trait_, name)?
                {
                    return Ok(val);
                }
                return Err(Refused::Unselected { item: self.item, node: s.ty, trait_, name: Some(name), why });
            }
        };
        let ImplValue { value, gat_lifetimes } = value;
        let env = self.envs.impl_env_gat(head.lifetimes, gat_lifetimes, head.types).ok_or(self.malformed(s.ty, Bad::StepBound))?;
        // The header subject-first ([`ImplHead::trait_ref`]), as the alias is: `<S as Tr<A..>>`'s
        // children `[S, A..]` meet the header's `[SelfTy, A'..]` one for one.
        let header = Side { ty: head.trait_ref.ty, slots: Slots::Sig { col: head.trait_ref.col, env } };
        let tl = self.own(header)?;
        if tl > own || own.get() - tl.get() != gat_lifetimes {
            return Err(self.malformed(s.ty, Bad::ColumnLength { want: own, got: tl }));
        }
        self.fits(header)?;
        // The trait's lifetime arguments: the alias's first own slots against the header's.
        for k in 0..tl.get() {
            let (x, y) = (self.slot(header, k)?, self.slot(s, k)?);
            self.pair(s.ty, x, y, Variance::In, Self::env_of(header), Self::env_of(s))?;
        }
        // A GAT's own lifetimes: numbered after the impl's.
        for j in 0..gat_lifetimes {
            let r = match self.slot(s, tl.get() + j)? {
                RegAt::Known(r) => r,
                RegAt::Unbound { env: se, param } => {
                    let o = self.out.fresh(Kind::Existential);
                    self.envs.bind_reg(se, param, Reg::Origin(o)).map_err(|w| self.malformed(s.ty, w))?;
                    Reg::Origin(o)
                }
            };
            self.envs.bind_reg(env, head.lifetimes + j, r).map_err(|w| self.malformed(s.ty, w))?;
        }
        // `Self`, then the trait's type arguments: the header's children against the alias's.
        let kids = self.kids_of(s)?;
        let hkids = self.kids_of(header)?;
        if kids.len() != hkids.len() {
            return Err(self.malformed(s.ty, Bad::HeaderKids { alias: kids.len(), header: hkids.len() }));
        }
        let (_, rest) = s.slots.split(own).ok_or(self.malformed(s.ty, Bad::StepBound))?;
        let (_, hrest) = header.slots.split(tl).ok_or(self.malformed(s.ty, Bad::StepBound))?;
        self.walk_header_kids(header, &hkids, hrest, s, &kids, rest, None, true, depth + 1)?;
        self.impl_where(head.imp, trait_, s.ty, env, head.lifetimes, Some(value.ty))?;
        Ok(Side { ty: value.ty, slots: Slots::Sig { col: value.col, env } })
    }

    /// Walk syntactic occurrences, without normalization. Only exhaustion
    /// establishes absence. Charge children before growing the work stack.
    fn any_node(&self, tab: &dyn RegionTypes, root: PTy, mut visit: impl FnMut(PNode) -> bool) -> Result<bool, Refused> {
        let mut stack = crate::lower::SmallStack::<PTy, 64, A>::new_in(self.envs.alloc());
        stack.push(root);
        let mut budget = crate::types::MOST_COUNT_STEPS - 1;
        while let Some(ty) = stack.pop() {
            if visit(tab.node(ty).map_err(|u| self.count_err(u))?) {
                return Ok(true);
            }
            let kids = tab.kids(ty).map_err(|u| self.count_err(u))?;
            budget = budget.checked_sub(kids.len()).ok_or(self.malformed(ty, Bad::StepBound))?;
            for k in 0..kids.len() {
                stack.push(kids.get(k).ok_or(self.malformed(ty, Bad::NotOfKind))?);
            }
        }
        Ok(false)
    }

    fn has_alias(&self, s: Side<'c>) -> Result<bool, Refused> {
        self.any_node(self.tab(s.slots), s.ty, |n| matches!(n, PNode::Alias { .. }))
    }

    /// Relate an impl header's type arguments `[SelfTy, A..]` against the goal's arguments
    /// invariantly, walking alias-free header arguments before alias-containing ones so impl
    /// parameters appearing after a projection (e.g. `impl<'a, T: AsContextMut> From<&'a mut T>
    /// for StoreContextMut<'a, T::Data>`) are bound before the projection normalizes.
    fn walk_header_kids(
        &mut self,
        header: Side<'c>,
        hkids: &Kids<'c>,
        hrest0: Slots<'c>,
        other: Side<'c>,
        okids: &Kids<'c>,
        orest0: Slots<'c>,
        subject: Option<Side<'c>>,
        other_has_subject: bool,
        depth: u32,
    ) -> Result<(), Refused> {
        let passes: &[Option<bool>] = if hkids.len() > 1 { &[Some(false), Some(true)] } else { &[None] };
        for &want_alias in passes {
            let mut hrest = hrest0;
            let mut orest = orest0;
            for k in 0..hkids.len() {
                let (h, hr) = self.kid(header, hkids, hrest, k)?;
                hrest = hr;
                let rhs = if let (0, Some(subj)) = (k, subject) {
                    if other_has_subject {
                        let (_, r) = self.kid(other, okids, orest, 0)?;
                        orest = r;
                    }
                    subj
                } else {
                    let ok = if other_has_subject { k } else { k.checked_sub(1).ok_or(self.malformed(other.ty, Bad::NotOfKind))? };
                    let (x, r) = self.kid(other, okids, orest, ok)?;
                    orest = r;
                    x
                };
                if want_alias.is_none() || Some(self.has_alias(h)?) == want_alias {
                    self.walk(h, rhs, Variance::In, depth)?;
                }
            }
        }
        Ok(())
    }

    /// Builtin `<dyn Trait + 'a as Pointee>::Metadata` <-> `DynMetadata<dyn Trait + 'b>`:
    /// `DynMetadata<Dyn>` is covariant in `Dyn` (`PhantomData<Dyn>`), so relating the
    /// projection against `DynMetadata<D>` under variance `v` relates `subject` against `D`
    /// under `v` (subtype/supertype order preserved by `alias_is_sub`).
    fn pointee_dyn_metadata(
        &mut self,
        alias: Side<'c>,
        other: Side<'c>,
        trait_: ItemKey,
        name: blaze_typeck::Name,
        alias_is_sub: bool,
        v: Variance,
        bv: BinderCtx,
        depth: u32,
    ) -> Result<bool, Refused> {
        if !self.selected.is_zero_slot_builtin_assoc(trait_, name) || name != blaze_typeck::Name::of("Metadata") {
            return Ok(false);
        }
        if self.fits(alias).is_err() || self.fits(other).is_err() {
            return Ok(false);
        }
        let a_own = self.own(alias)?;
        let akids = self.kids_of(alias)?;
        if akids.len() == 0 {
            return Ok(false);
        }
        let Some((_, arest)) = alias.slots.split(a_own) else { return Ok(false) };
        let (subj, _) = self.kid(alias, &akids, arest, 0)?;
        let Resolved::Side(subj) = self.resolve(subj)? else { return Ok(false) };
        if !matches!(self.node(subj)?, PNode::Dynamic(_)) {
            return Ok(false);
        }
        if !matches!(self.node(other)?, PNode::Adt(..)) {
            return Ok(false);
        }
        let o_own = self.own(other)?;
        let okids = self.kids_of(other)?;
        if o_own != SlotCount::ZERO || okids.len() != 1 {
            return Ok(false);
        }
        let (dyn_arg, _) = self.kid(other, &okids, other.slots, 0)?;
        let Resolved::Side(dyn_arg) = self.resolve(dyn_arg)? else { return Ok(false) };
        if !matches!(self.node(dyn_arg)?, PNode::Dynamic(_)) {
            return Ok(false);
        }
        let (sub, sup) = if alias_is_sub { (subj, dyn_arg) } else { (dyn_arg, subj) };
        self.walk_with_binder(sub, sup, v, bv, depth + 1)?;
        Ok(true)
    }

    /// Normalize a trait fn's RPITIT opaque (`Opaque(op_key, ..)`, RFC 3425) at a concrete call
    /// site to either its provided default `Twin` or the selected impl fn's return subtree.
    fn normalize_rpitit(&mut self, s: Side<'c>, op_key: ItemKey, other: PNode, depth: u32) -> Result<RpititStep<'c>, Refused> {
        let Slots::Sig { env: call_env, .. } = s.slots else { return Ok(RpititStep::None) };
        let selected: &'c dyn Selected = self.selected;
        let key = Keyer::new(&*self, AskAt::Kids(s));
        // The keyer's fault, then the fact's error, then its need: each passed up; `None` is a
        // true absence (no RPITIT opaque, no impl selected for its trait here). On a keyer fault,
        // consume any held `Answer` via `outranked_by` rather than dropping a linear `Needed`.
        let asked = selected.rpitit_target(op_key, &key);
        if let Some(fault) = key.fault.get() {
            return Err(match asked {
                Ok(answer) => answer.outranked_by(fault),
                Err(_) => fault,
            });
        }
        let Some(target) = asked?? else {
            return Ok(RpititStep::None);
        };
        match target {
            RpititTarget::Twin { twin } => {
                if matches!(other, PNode::Opaque(k, _) if k == twin) {
                    Ok(RpititStep::Twin)
                } else {
                    Ok(RpititStep::None)
                }
            }
            RpititTarget::ImplFn { trait_, head, trait_types, impl_fn: _, impl_params, impl_col, trait_col } => {
                self.fits(s)?;
                let own = self.own(s)?;
                let s_kids = self.kids_of(s)?;
                let Some(fn_types) = s_kids.len().checked_sub(trait_types) else {
                    return Ok(RpititStep::None);
                };
                let Some(total_types) = head.types.checked_add(fn_types) else {
                    return Ok(RpititStep::None);
                };
                let impl_env = self.envs.impl_env(impl_params.count(), total_types).ok_or(self.malformed(s.ty, Bad::StepBound))?;
                let saved = (self.bound, self.bound_len, self.hr, self.hr_len, self.binder_v);
                self.bound_len = 0;
                self.hr_len = 0;
                self.binder_v = BinderCtx::None;
                let res = self.bind_rpitit_impl(s, own, &s_kids, call_env, impl_env, trait_, head, trait_types, fn_types, impl_params, impl_col, trait_col, op_key, depth);
                (self.bound, self.bound_len, self.hr, self.hr_len, self.binder_v) = saved;
                match res? {
                    Some(side) => Ok(RpititStep::Normalized(side)),
                    None => Ok(RpititStep::None),
                }
            }
        }
    }

    fn bind_rpitit_impl(
        &mut self,
        s: Side<'c>,
        own: SlotCount,
        s_kids: &Kids<'c>,
        call_env: EnvId,
        impl_env: EnvId,
        trait_: ItemKey,
        head: crate::inst::ImplHead<'c>,
        trait_types: u32,
        fn_types: u32,
        impl_params: blaze_typeck::region_facts::ParamsView<'c>,
        impl_col: blaze_typeck::region_facts::ColView<'c>,
        trait_col: blaze_typeck::region_facts::ColView<'c>,
        op_key: ItemKey,
        depth: u32,
    ) -> Result<Option<Side<'c>>, Refused> {
        let header = Side { ty: head.trait_ref.ty, slots: Slots::Sig { col: head.trait_ref.col, env: impl_env } };
        self.fits(header)?;
        let tl = self.own(header)?;
        for k in 0..tl.get() {
            let x = self.slot(header, k)?;
            let y = self.envs.reg(call_env, Region::Param(k)).map_err(|w| self.malformed(s.ty, w))?;
            self.pair(s.ty, x, y, Variance::In, Self::env_of(header), Some(call_env))?;
        }
        let hkids = self.kids_of(header)?;
        if hkids.len() != trait_types {
            return Err(self.malformed(s.ty, Bad::HeaderKids { alias: trait_types, header: hkids.len() }));
        }
        let (_, mut srest) = s.slots.split(own).ok_or(self.malformed(s.ty, Bad::StepBound))?;
        let (_, mut hrest) = header.slots.split(tl).ok_or(self.malformed(header.ty, Bad::StepBound))?;
        for k in 0..trait_types {
            let (h, hr) = self.kid(header, &hkids, hrest, k)?;
            let (x, sr) = self.kid(s, s_kids, srest, k)?;
            hrest = hr;
            srest = sr;
            self.walk(h, x, Variance::In, depth + 1)?;
        }
        for k in 0..fn_types {
            let (x, sr) = self.kid(s, s_kids, srest, trait_types + k)?;
            srest = sr;
            self.envs.bind_type(impl_env, head.types + k, x).map_err(|w| self.malformed(s.ty, w))?;
        }
        let impl_sig_kids = self.sig_types.kids(impl_col.ty()).map_err(|u| self.count_err(u))?;
        let trait_sig_kids = self.sig_types.kids(trait_col.ty()).map_err(|u| self.count_err(u))?;
        let Some(n_in) = impl_sig_kids.len().checked_sub(1) else {
            return Ok(None);
        };
        if trait_sig_kids.len() != impl_sig_kids.len() {
            return Ok(None);
        }
        for k in 0..n_in {
            let (Some(i_ty), Some(t_ty), Some(i_sl), Some(t_sl)) = (impl_sig_kids.get(k), trait_sig_kids.get(k), impl_col.child(k), trait_col.child(k)) else {
                return Ok(None);
            };
            let i_side = Side { ty: i_ty, slots: Slots::Sig { col: i_sl, env: impl_env } };
            let t_side = Side { ty: t_ty, slots: Slots::Sig { col: t_sl, env: call_env } };
            self.walk(i_side, t_side, Variance::In, depth + 1)?;
        }
        self.impl_where(head.imp, trait_, s.ty, impl_env, head.lifetimes, impl_sig_kids.get(n_in))?;
        for i in head.lifetimes..impl_params.count() {
            if let RegAt::Unbound { param, .. } = self.envs.reg(impl_env, Region::Param(i)).map_err(|w| self.malformed(s.ty, w))? {
                let o = self.out.fresh(Kind::Existential);
                self.envs.bind_reg(impl_env, param, Reg::Origin(o)).map_err(|w| self.malformed(s.ty, w))?;
            }
        }
        for &(long, short) in impl_params.outlives() {
            let (l, sh) = (self.known_in(impl_env, long, s.ty)?, self.known_in(impl_env, short, s.ty)?);
            self.outlives(s.ty, l, sh)?;
        }
        let (Some(i_out_ty), Some(t_out_ty), Some(i_out_sl)) = (impl_sig_kids.get(n_in), trait_sig_kids.get(n_in), impl_col.child(n_in)) else {
            return Ok(None);
        };
        let Some((val_ty, val_col)) = self.rpitit_place(t_out_ty, i_out_ty, i_out_sl, op_key)? else {
            return Ok(None);
        };
        Ok(Some(Side { ty: val_ty, slots: Slots::Sig { col: val_col, env: impl_env } }))
    }

    /// Find the subtree `(impl_ty, impl_col)` at the exact position `PNode::Opaque(op_key, _)`
    /// occupies in `trait_ty`, slicing `impl_col` in pre-order (iterative, bounded).
    fn rpitit_place(&self, trait_ty: PTy, impl_ty: PTy, impl_col: &'c [Region], op_key: ItemKey) -> Result<Option<(PTy, &'c [Region])>, Refused> {
        const CAP: usize = 64;
        let mut stack: [Option<(PTy, PTy, &'c [Region])>; CAP] = [None; CAP];
        let mut sp = 0usize;
        if let Some(slot) = stack.get_mut(sp) {
            *slot = Some((trait_ty, impl_ty, impl_col));
            sp += 1;
        }
        let mut steps = 0u32;
        while let Some(top_idx) = sp.checked_sub(1) {
            sp = top_idx;
            let Some(Some((t, i, col))) = stack.get(top_idx).copied() else {
                return Ok(None);
            };
            steps += 1;
            if steps > MOST_WALK_STEPS {
                return Err(self.malformed(t, Bad::StepBound));
            }
            let nt = self.sig_types.node(t).map_err(|u| self.count_err(u))?;
            if matches!(nt, PNode::Opaque(k, _) if k == op_key) {
                return Ok(Some((i, col)));
            }
            let ni = self.sig_types.node(i).map_err(|u| self.count_err(u))?;
            if !head_eq(nt, ni) {
                continue;
            }
            let tkids = self.sig_types.kids(t).map_err(|u| self.count_err(u))?;
            let ikids = self.sig_types.kids(i).map_err(|u| self.count_err(u))?;
            if tkids.len() != ikids.len() {
                continue;
            }
            let i_own = self.sig_types.own(i).map_err(|u| self.count_err(u))?;
            let Some((_, mut rest)) = col.split_at_checked(i_own.len()) else {
                return Ok(None);
            };
            for k in 0..tkids.len() {
                let (Some(tk), Some(ik)) = (tkids.get(k), ikids.get(k)) else {
                    return Ok(None);
                };
                let kc = self.sig_types.count(ik).map_err(|u| self.count_err(u))?;
                let Some((kcol, next_rest)) = rest.split_at_checked(kc.len()) else {
                    return Ok(None);
                };
                rest = next_rest;
                let Some(slot) = stack.get_mut(sp) else {
                    return Err(self.malformed(t, Bad::StepBound));
                };
                *slot = Some((tk, ik, kcol));
                sp += 1;
            }
        }
        Ok(None)
    }

    /// Whether two `Reg`s name the same universal/static/origin region (normalizing `Reg::Owner`
    /// and `Reg::Static` through `self.owner.universal` so a caller signature slot matches a body
    /// universal slot).
    fn reg_eq(&self, a: Reg, b: Reg) -> bool {
        if a == b {
            return true;
        }
        let to_orig = |r: Reg| match r {
            Reg::Origin(o) => Some(o),
            Reg::Owner(reg) => self.owner.universal(reg),
            Reg::Static => self.owner.universal(Region::Static),
            Reg::Slot(slot) => self.origins.get(slot.index()).copied(),
            Reg::Bound { .. } => None,
        };
        matches!((to_orig(a), to_orig(b)), (Some(oa), Some(ob)) if oa == ob)
    }

    /// Lockstep resolved-tree match between two substituted `Side`s (`cand` and `cur`),
    /// resolving `PNode::Param` nodes through their environments at every step instead of
    /// assuming flat `slots.len()` equality (so `<I as SliceIndex<[Spanned<DeValue<'i>>]>>::Output`
    /// with 1 syntactic slot matches `<I as SliceIndex<[T]>>::Output` with 0 syntactic slots when
    /// `T` is bound in `impl_env` to `Spanned<DeValue<'?x>>`).
    ///
    /// When `fallback` is `Some((out, len))`, mismatched slots `(sr, cr)` where `sr` is a
    /// universal/static region (`Reg::Owner(_) | Reg::Static`) and `cr` is an inference
    /// origin/slot (`Reg::Origin(_) | Reg::Slot(_)`) are recorded into `out[..*len]` so the
    /// caller can equate them invariantly by type congruence. Returns `Some(true)` if every
    /// resolved slot already satisfied `reg_eq`, `Some(false)` if fallback pairs were recorded,
    /// and `None` if the two sides do not match.
    fn match_resolved_alias_sides(
        &self,
        cand: Side<'c>,
        cur: Side<'c>,
        mut fallback: Option<(&mut [(Reg, Reg); 16], &mut usize)>,
    ) -> Option<bool> {
        const MAX_FRAMES: usize = 64;
        let mut stack: [Option<(Side<'c>, Side<'c>, u32)>; MAX_FRAMES] = [None; MAX_FRAMES];
        let mut sp = 1usize;
        if let Some(slot) = stack.get_mut(0) {
            *slot = Some((cand, cur, 0));
        }
        let mut budget = MOST_WALK_STEPS;
        let mut all_eq = true;
        if let Some((_, len)) = fallback.as_mut() {
            **len = 0;
        }
        while let Some(top) = sp.checked_sub(1) {
            sp = top;
            let Some((sa, sb, d)) = stack.get(top).copied().flatten() else {
                return None;
            };
            if d > MOST_WALK_DEPTH || budget == 0 {
                return None;
            }
            budget -= 1;
            let (Ok(Resolved::Side(sa)), Ok(Resolved::Side(sb))) = (self.resolve(sa), self.resolve(sb)) else {
                return None;
            };
            let (Ok(na), Ok(nb)) = (self.node(sa), self.node(sb)) else {
                return None;
            };
            // RegionTypes exposes a pattern's base, but not its ranges.
            // List IDs prove equality only within the same portable table.
            if let (PNode::Pat(_, a), PNode::Pat(_, b)) = (na, nb)
                && (a != b || matches!(sa.slots, Slots::Sig { .. }) != matches!(sb.slots, Slots::Sig { .. }))
            {
                return None;
            }
            // A bound on Tr<1> cannot prove Tr<2>. Array lengths are not
            // children of the region tree. Const types use table-local IDs.
            if let (PNode::Array(_, a), PNode::Array(_, b)) = (na, nb) {
                let (ra, _) = sa.slots.split(SlotCount::ZERO)?;
                let (rb, _) = sb.slots.split(SlotCount::ZERO)?;
                *stack.get_mut(sp)? = Some((Side { ty: a, slots: ra }, Side { ty: b, slots: rb }, d + 1));
                sp += 1;
            }
            if let (PNode::ConstValue { ty: a, bits: x }, PNode::ConstValue { ty: b, bits: y }) = (na, nb) {
                if x != y {
                    return None;
                }
                *stack.get_mut(sp)? = Some((Side { ty: a, ..sa }, Side { ty: b, ..sb }, d + 1));
                sp += 1;
                continue;
            }
            if is_const(na) || is_const(nb) {
                let resolve_const = |s: Side<'c>, n| {
                    let (Slots::Sig { env, .. }, PNode::ConstParam(p)) = (s.slots, n) else {
                        return Some(None);
                    };
                    match self.envs.type_of(env, p) {
                        Ok(TypeAt::Bound(bound)) => Some(Some(bound)),
                        Ok(TypeAt::Rigid) => Some(None),
                        Ok(TypeAt::Unbound { .. }) | Err(_) => None,
                    }
                };
                let a = resolve_const(sa, na)?;
                let b = resolve_const(sb, nb)?;
                if a.is_some() || b.is_some() {
                    *stack.get_mut(sp)? = Some((a.unwrap_or(sa), b.unwrap_or(sb), d + 1));
                    sp += 1;
                    continue;
                }
            }
            if matches!(na, PNode::Error | PNode::Infer) || !head_eq(na, nb) {
                return None;
            }
            if self.fits(sa).is_err() || self.fits(sb).is_err() {
                return None;
            }
            let (Ok(oa), Ok(ob)) = (self.own(sa), self.own(sb)) else {
                return None;
            };
            if oa != ob {
                return None;
            }
            for k in 0..oa.get() {
                let (Ok(RegAt::Known(ra)), Ok(RegAt::Known(rb))) = (self.slot(sa, k), self.slot(sb, k)) else {
                    return None;
                };
                if self.reg_eq(ra, rb)
                    && (!matches!(ra, Reg::Bound { .. }) || Self::env_of(sa) == Self::env_of(sb))
                {
                    continue;
                }
                let Some((pairs, len)) = fallback.as_mut() else {
                    return None;
                };
                if !matches!(ra, Reg::Owner(_) | Reg::Static) || !matches!(rb, Reg::Origin(_) | Reg::Slot(_)) {
                    return None;
                }
                let Some(slot) = pairs.get_mut(**len) else {
                    return None;
                };
                *slot = (ra, rb);
                **len += 1;
                all_eq = false;
            }
            let (Ok(ka), Ok(kb)) = (self.kids_of(sa), self.kids_of(sb)) else {
                return None;
            };
            if ka.len() != kb.len() {
                return None;
            }
            if ka.len() > 0 {
                let (Some((_, mut a_rest)), Some((_, mut b_rest))) = (sa.slots.split(oa), sb.slots.split(ob)) else {
                    return None;
                };
                for k in 0..ka.len() {
                    let Ok((ca, na_rest)) = self.kid(sa, &ka, a_rest, k) else {
                        return None;
                    };
                    let Ok((cb, nb_rest)) = self.kid(sb, &kb, b_rest, k) else {
                        return None;
                    };
                    a_rest = na_rest;
                    b_rest = nb_rest;
                    let Some(slot) = stack.get_mut(sp) else {
                        return None;
                    };
                    *slot = Some((ca, cb, d + 1));
                    sp += 1;
                }
            }
        }
        Some(all_eq)
    }

    /// An assumed outlives bound applies only to this exact resolved subject. Comparing
    /// flat columns after erasure misses lifetimes hidden in substituted type parameters.
    fn alias_side_eq(&self, a: Side<'c>, b: Side<'c>) -> bool {
        self.match_resolved_alias_sides(a, b, None) == Some(true)
    }

    /// Whether `cur` contains any caller `PNode::Param(p)` that has no direct `P: 'static` clause
    /// in `clauses` (so componentwise outlives would fail with `ParamOutlivesUnread` unless an
    /// assumed alias bound proves `cur: region`).
    fn cur_has_non_static_caller_param(&self, cur: Side<'c>, clauses: &[blaze_typeck::region_facts::ClauseView<'c>]) -> bool {
        let mut stack: [Option<Side<'c>>; 64] = [None; 64];
        if let Some(slot) = stack.get_mut(0) {
            *slot = Some(cur);
        }
        let mut sp = 1usize;
        let mut steps = 0u32;
        while let Some(top) = sp.checked_sub(1) {
            sp = top;
            steps += 1;
            if steps > 128 {
                return false;
            }
            let Some(s) = stack.get(top).copied().flatten() else { continue };
            let Ok(Resolved::Side(s)) = self.resolve(s) else { continue };
            match self.node(s) {
                Ok(PNode::Param(p)) => {
                    let is_static = clauses.iter().any(|cv| {
                        cv.binders == 0
                            && cv.outlives == Some(Region::Static)
                            && matches!(self.sig_types.node(cv.col.ty()), Ok(PNode::Param(q)) if q == p)
                    });
                    if !is_static {
                        return true;
                    }
                }
                Ok(_) if self.fits(s).is_ok() => {
                    let (Ok(own), Ok(kids)) = (self.own(s), self.kids_of(s)) else { continue };
                    let Some((_, mut rest)) = s.slots.split(own) else { continue };
                    for k in 0..kids.len() {
                        let Ok((child, rem)) = self.kid(s, &kids, rest, k) else { break };
                        rest = rem;
                        if let Some(slot) = stack.get_mut(sp) {
                            *slot = Some(child);
                            sp += 1;
                        }
                    }
                }
                Ok(_) | Err(_) => {}
            }
        }
        false
    }

    /// Extract a slot-equating fallback candidate `(rhs_reg, resolved_pairs, npairs)` when `cand`
    /// (from `owner.clauses()` or `owner.sig()`) matches `cur` through resolved `Param`s, carries
    /// universal/static slots, and every mismatched slot of `cur` is an inference origin/slot
    /// that can be equated invariantly with `cand`'s resolved slot by type congruence.
    fn alias_slot_fallback_cand(&self, cand: Side<'c>, cur: Side<'c>, rhs_reg: Reg) -> Option<(Reg, [(Reg, Reg); 16], usize)> {
        let mut pairs = [(Reg::Static, Reg::Static); 16];
        let mut len = 0usize;
        match self.match_resolved_alias_sides(cand, cur, Some((&mut pairs, &mut len))) {
            Some(false) if len > 0 => Some((rhs_reg, pairs, len)),
            Some(_) | None => None,
        }
    }

    /// Whether `cur` (an unselected alias) is already assumed to outlive some region `rhs_reg`
    /// — from the associated type's own item bounds (`type Error: 'static`), the trait's clauses,
    /// an explicit caller `where <Alias>: 'rhs` clause (`owner.clauses()`), or an RFC 1214 implied
    /// bound (`&'rhs <Alias>` in `owner.sig()`) — that can prove `cur: region`. When satisfied,
    /// emits `rhs_reg: region` and returns `Ok(true)`.
    fn alias_assumed_outlives(&mut self, cur: Side<'c>, region: Reg) -> Result<bool, Refused> {
        let mut unique_rhs: Option<Option<Reg>> = None;
        let record_rhs = |unique: &mut Option<Option<Reg>>, r: Reg| match *unique {
            None => *unique = Some(Some(r)),
            Some(Some(prev)) if prev == r => {}
            Some(_) => *unique = Some(None),
        };
        let mut unique_fallback: Option<Option<(Reg, [(Reg, Reg); 16], usize)>> = None;
        let record_fallback = |unique: &mut Option<Option<(Reg, [(Reg, Reg); 16], usize)>>, cand: (Reg, [(Reg, Reg); 16], usize)| match *unique {
            None => *unique = Some(Some(cand)),
            Some(Some(prev)) if prev.0 == cand.0 && prev.2 == cand.2 && prev.1.get(..prev.2) == cand.1.get(..cand.2) => {}
            Some(_) => *unique = Some(None),
        };
        // 1. Associated type item bounds (`type Error: Error + Send + Sync + 'static`, `type ULE: ULE`)
        //    and the trait's own clauses (`selected.assoc_clauses` / `selected.trait_clauses`).
        if let Ok(PNode::Alias { trait_: at, name, .. }) = self.node(cur)
            && self.fits(cur).is_ok()
        {
            let selected: &'c dyn Selected = self.selected;
            for source in [selected.assoc_clauses(at, name)??, selected.trait_clauses(at)??] {
                let Some((at_lts, views)) = source else { continue };
                if views.is_empty()
                    || !views.iter().any(|cv| {
                        (cv.outlives.is_some() && cv.binders == 0)
                            || matches!(self.sig_types.node(cv.col.ty()), Ok(PNode::ExTrait(..)))
                    })
                {
                    continue;
                }
                let env_mark = self.envs.len();
                let Some(aenv) = self.bind_trait_seed(at_lts, cur, cur, true)? else { continue };
                for cv in views {
                    let Some(rhs) = cv.outlives else { continue };
                    if cv.binders != 0 {
                        continue;
                    }
                    let c = Side { ty: cv.col.ty(), slots: Slots::Sig { col: cv.col.as_slice(), env: aenv } };
                    if !self.alias_side_eq(c, cur) {
                        continue;
                    }
                    let Ok(RegAt::Known(rhs_reg)) = self.envs.reg(aenv, rhs) else { continue };
                    if rhs_reg == Reg::Static || rhs_reg == region {
                        self.outlives(cur.ty, rhs_reg, region)?;
                        self.truncate_envs(env_mark);
                        return Ok(true);
                    }
                    record_rhs(&mut unique_rhs, rhs_reg);
                }
                // Also elaborate supertrait outlives bounds (`type Convert: ConvertTx<...>` where
                // `trait ConvertTx: 'static`, `type ULE: ULE` where `trait ULE: 'static`).
                for cv in views {
                    if cv.outlives.is_some() {
                        continue;
                    }
                    let c = Side { ty: cv.col.ty(), slots: Slots::Sig { col: cv.col.as_slice(), env: aenv } };
                    if let Ok(PNode::ExTrait(ct, _)) = self.node(c)
                        && self.fits(c).is_ok()
                        && let Ok(c_own) = self.own(c)
                        && let Ok(ckids) = self.kids_of(c)
                        && ckids.len() > 0
                    {
                        let c = self.instantiate_clause_side(c, cv.binders)?;
                        let (_, crest) = c.slots.split(c_own).ok_or(self.malformed(c.ty, Bad::StepBound))?;
                        let (c_self, _) = self.kid(c, &ckids, crest, 0)?;
                        if self.alias_side_eq(c_self, cur)
                            && self.elaborate_outlives_from_trait(ct, c_self, c, true, cur, region, &mut unique_rhs)?
                        {
                            self.truncate_envs(env_mark);
                            return Ok(true);
                        }
                    }
                }
                self.truncate_envs(env_mark);
            }
        }
        let owner: &'c dyn Owner = self.owner;
        let clauses = owner.clauses();
        let sig = owner.sig();
        if !clauses.is_empty() || sig.is_some() {
            if let Some(oenv) = self.envs.owner_env() {
                for cv in clauses {
                    let Some(rhs) = cv.outlives else { continue };
                    if cv.binders != 0 {
                        continue;
                    }
                    let rhs_reg = if rhs == Region::Static { Reg::Static } else { Reg::Owner(rhs) };
                    let c = Side { ty: cv.col.ty(), slots: Slots::Sig { col: cv.col.as_slice(), env: oenv } };
                    if self.alias_side_eq(c, cur) {
                        if rhs_reg == Reg::Static || self.reg_eq(rhs_reg, region) {
                            self.outlives(cur.ty, rhs_reg, region)?;
                            return Ok(true);
                        }
                        record_rhs(&mut unique_rhs, rhs_reg);
                    } else if let Some(cand) = self.alias_slot_fallback_cand(c, cur, rhs_reg) {
                        record_fallback(&mut unique_fallback, cand);
                    }
                }
                // Elaborate supertrait outlives bounds from caller's `where <Alias>: Trait` clauses
                // (e.g. `where <T as ValueParserFactory>::Parser: TypedValueParser` where
                // `trait TypedValueParser: 'static`). Require `alias_side_eq` when `binders == 0`
                // so `<T as Tr<'a>>::A: StaticTrait` never proves `<T as Tr<'b>>::A: 'static`.
                let elab_env_mark = self.envs.len();
                for cv in clauses {
                    if cv.outlives.is_some() || cv.binders != 0 {
                        continue;
                    }
                    let c = Side { ty: cv.col.ty(), slots: Slots::Sig { col: cv.col.as_slice(), env: oenv } };
                    if let Ok(PNode::ExTrait(ct, _)) = self.node(c)
                        && self.fits(c).is_ok()
                        && let Ok(c_own) = self.own(c)
                        && let Ok(ckids) = self.kids_of(c)
                        && ckids.len() > 0
                        && let Some((_, crest)) = c.slots.split(c_own)
                        && let Ok((c_self, _)) = self.kid(c, &ckids, crest, 0)
                        && self.alias_side_eq(c_self, cur)
                    {
                        if self.elaborate_outlives_from_trait(ct, c_self, c, true, cur, region, &mut unique_rhs)? {
                            self.truncate_envs(elab_env_mark);
                            return Ok(true);
                        }
                    }
                }
                self.truncate_envs(elab_env_mark);
                if let Some(sig) = sig {
                    // Walk the caller's signature (`FnPtr([inputs.., output])`) to collect RFC 1214
                    // implied bounds `&'rhs T` -> `T: 'rhs` where `T` contains an unselected alias.
                    let sig_env_mark = self.envs.len();
                    let sig_seen_mark = self.impl_seen.len();
                    let sig_budget = self.budget;
                    let mut stack: [Option<(Side<'c>, Option<Reg>)>; 64] = [None; 64];
                    let mut sp = 1usize;
                    if let Some(slot) = stack.get_mut(0) {
                        *slot = Some((Side { ty: sig.ty, slots: Slots::Sig { col: sig.col, env: oenv } }, None));
                    }
                    let mut steps = 0u32;
                    let mut direct_hit: Option<Reg> = None;
                    while let Some(top_idx) = sp.checked_sub(1) {
                        sp = top_idx;
                        steps += 1;
                        if steps > 256 {
                            break;
                        }
                        let Some((s, under)) = stack.get(top_idx).copied().flatten() else { continue };
                        let Ok(n) = self.node(s) else { continue };
                        if matches!(n, PNode::Alias { .. }) {
                            if let Some(rhs_reg) = under {
                                if self.alias_side_eq(s, cur) {
                                    if rhs_reg == Reg::Static || self.reg_eq(rhs_reg, region) {
                                        direct_hit = Some(rhs_reg);
                                        break;
                                    }
                                    record_rhs(&mut unique_rhs, rhs_reg);
                                    continue;
                                }
                                if let Some(cand) = self.alias_slot_fallback_cand(s, cur, rhs_reg) {
                                    record_fallback(&mut unique_fallback, cand);
                                    continue;
                                }
                                // RFC 1214 implied bound under `&'rhs <T as Trait>::Assoc`: if the
                                // projection normalizes (e.g. `<blaze_own::cap::Vec<T> as Index<Idx>>::Output`
                                // -> `<Idx as SliceIndex<[T]>>::Output`), the normalized alias/type
                                // carries the same implied bound `: 'rhs`.
                                if self.fits(s).is_ok() {
                                    let (norm, changed) = self.try_normalize_subject_flag(s, 0)?;
                                    if changed && let Some(slot) = stack.get_mut(sp) {
                                        *slot = Some((norm, under));
                                        sp += 1;
                                    }
                                }
                            }
                            continue;
                        }
                        let descend = matches!(
                            n,
                            PNode::FnPtr(..)
                                | PNode::Ref(..)
                                | PNode::OutRef(_)
                                | PNode::Ptr(..)
                                | PNode::Slice(_)
                                | PNode::Array(..)
                                | PNode::Pat(..)
                                | PNode::Tuple(_)
                                | PNode::Record(..)
                                | PNode::Union(_)
                                | PNode::Adt(..)
                        );
                        if !descend || self.fits(s).is_err() {
                            continue;
                        }
                        // A reference to a callback does not confer its lifetime
                        // on projections in the callback's inputs or result.
                        let next_under = if matches!(n, PNode::FnPtr(..)) {
                            None
                        } else if matches!(n, PNode::Ref(..) | PNode::OutRef(_)) {
                            match self.slot(s, 0) {
                                Ok(RegAt::Known(r @ (Reg::Static | Reg::Owner(_)))) => Some(r),
                                Ok(RegAt::Known(Reg::Origin(_) | Reg::Slot(_) | Reg::Bound { .. }) | RegAt::Unbound { .. }) | Err(_) => None,
                            }
                        } else {
                            under
                        };
                        let (Ok(own), Ok(kids)) = (self.own(s), self.kids_of(s)) else { continue };
                        let Some((_, mut rest)) = s.slots.split(own) else { continue };
                        for k in 0..kids.len() {
                            let Ok((child, rem)) = self.kid(s, &kids, rest, k) else { break };
                            rest = rem;
                            if let Some(slot) = stack.get_mut(sp) {
                                *slot = Some((child, next_under));
                                sp += 1;
                            }
                        }
                    }
                    self.impl_seen.truncate(sig_seen_mark);
                    self.truncate_envs(sig_env_mark);
                    self.budget = sig_budget;
                    if let Some(rhs_reg) = direct_hit {
                        self.outlives(cur.ty, rhs_reg, region)?;
                        return Ok(true);
                    }
                }
            }
        }
        if matches!(region, Reg::Origin(_) | Reg::Slot(_))
            && let Some(Some(rhs_reg)) = unique_rhs
        {
            self.outlives(cur.ty, rhs_reg, region)?;
            return Ok(true);
        }
        if unique_rhs.is_none()
            && let Some(Some((cand_rhs, cand_pairs, npairs))) = unique_fallback
            && (matches!(region, Reg::Origin(_) | Reg::Slot(_)) || cand_rhs == Reg::Static || self.reg_eq(cand_rhs, region))
            && self.cur_has_non_static_caller_param(cur, clauses)
        {
            for &(sr, cr) in cand_pairs.get(..npairs).unwrap_or(&[]) {
                self.outlives(cur.ty, sr, cr)?;
                self.outlives(cur.ty, cr, sr)?;
            }
            self.outlives(cur.ty, cand_rhs, region)?;
            return Ok(true);
        }
        Ok(false)
    }

    /// Elaborates transitive supertrait outlives bounds (`Self: 'rhs`) starting from a proven
    /// trait bound `seed_self: seed_tr` for subject `cur`. Returns `Ok(true)` if an outlives bound
    /// immediately proves `cur: region` (`'static` or `== region`), and records other bounds into
    /// `unique_rhs`.
    fn elaborate_outlives_from_trait(
        &mut self,
        seed_tr: ItemKey,
        seed_self: Side<'c>,
        seed_trait: Side<'c>,
        seed_has_self: bool,
        cur: Side<'c>,
        region: Reg,
        unique_rhs: &mut Option<Option<Reg>>,
    ) -> Result<bool, Refused> {
        let mut stack: [Option<(ItemKey, Side<'c>, Side<'c>, bool, u32)>; MAX_ELAB_STACK] = [None; MAX_ELAB_STACK];
        let mut sp = 0usize;
        if let Some(slot) = stack.get_mut(sp) {
            *slot = Some((seed_tr, seed_self, seed_trait, seed_has_self, 0));
            sp += 1;
        }
        while sp > 0 {
            sp -= 1;
            let Some((cur_tr, cur_self, cur_trait, cur_has_self, cur_depth)) = stack.get_mut(sp).and_then(Option::take) else {
                continue;
            };
            // Distinct paths to Trait<'a> and Trait<'b> supply different
            // evidence even though they end at the same trait item.
            self.step(cur_trait.ty, cur_depth)?;
            let Some((tenv, views)) = self.trait_env_from_seed(cur_tr, cur_self, cur_trait, cur_has_self)? else {
                continue;
            };
            for cv in views {
                if let Some(rhs) = cv.outlives {
                    if cv.binders != 0 {
                        continue;
                    }
                    let tc = Side { ty: cv.col.ty(), slots: Slots::Sig { col: cv.col.as_slice(), env: tenv } };
                    let matches_self = matches!(self.node(tc), Ok(PNode::Param(0)))
                        || matches!(self.resolve(tc), Ok(Resolved::Side(res)) if self.alias_side_eq(res, cur));
                    if !matches_self {
                        continue;
                    }
                    let Ok(RegAt::Known(rhs_reg)) = self.envs.reg(tenv, rhs) else { continue };
                    if rhs_reg == Reg::Static || rhs_reg == region {
                        self.outlives(cur.ty, rhs_reg, region)?;
                        return Ok(true);
                    }
                    match *unique_rhs {
                        None => *unique_rhs = Some(Some(rhs_reg)),
                        Some(Some(prev)) if prev == rhs_reg => {}
                        Some(_) => *unique_rhs = Some(None),
                    }
                } else {
                    let tc = Side { ty: cv.col.ty(), slots: Slots::Sig { col: cv.col.as_slice(), env: tenv } };
                    if let Ok(PNode::ExTrait(super_ct, _)) = self.node(tc)
                        && self.fits(tc).is_ok()
                        && let Ok(c_own) = self.own(tc)
                        && let Ok(ckids) = self.kids_of(tc)
                        && ckids.len() > 0
                    {
                        let tc = self.instantiate_clause_side(tc, cv.binders)?;
                        let (_, crest) = tc.slots.split(c_own).ok_or(self.malformed(tc.ty, Bad::StepBound))?;
                        let (c_self, _) = self.kid(tc, &ckids, crest, 0)?;
                        if self.alias_side_eq(c_self, cur) {
                            if cur_depth + 1 >= MAX_ELAB_DEPTH {
                                return Err(self.malformed(tc.ty, Bad::StepBound));
                            }
                            let Some(slot) = stack.get_mut(sp) else {
                                return Err(self.malformed(tc.ty, Bad::StepBound));
                            };
                            *slot = Some((super_ct, c_self, tc, true, cur_depth + 1));
                            sp += 1;
                        }
                    }
                }
            }
        }
        Ok(false)
    }

    /// Whether `cur` (`PNode::Opaque(op_key, ..)`) is already proven to outlive `region` by its
    /// own opaque item bounds (`+ 'static`, `+ 'r`) or any supertrait of its opaque trait bounds
    /// (e.g. `impl ExecutableTxIterator<Self>` where `ExecutableTxTuple: Send + 'static`).
    fn opaque_assumed_outlives(&mut self, op_key: ItemKey, cur: Side<'c>, region: Reg) -> Result<bool, Refused> {
        let selected: &'c dyn Selected = self.selected;
        let Some((op_lts, views)) = selected.opaque_clauses(op_key)?? else {
            return Ok(false);
        };
        if views.is_empty() || self.fits(cur).is_err() {
            return Ok(false);
        }
        let mut unique_rhs: Option<Option<Reg>> = None;
        let sub_kids = self.kids_of(cur)?;
        for cv in views {
            let Some(rhs) = cv.outlives else { continue };
            if cv.binders != 0 {
                continue;
            }
            if !matches!(self.sig_types.node(cv.col.ty()), Ok(PNode::Opaque(k, _)) if k == op_key) {
                continue;
            }
            let env_mark = self.envs.len();
            let Some(oenv) = self.envs.impl_env(op_lts, sub_kids.len()) else { continue };
            let c = Side { ty: cv.col.ty(), slots: Slots::Sig { col: cv.col.as_slice(), env: oenv } };
            if self.fits(c).is_err() || self.walk(c, cur, Variance::In, 1).is_err() {
                self.truncate_envs(env_mark);
                continue;
            }
            for i in 0..op_lts {
                if let Ok(RegAt::Unbound { param, .. }) = self.envs.reg(oenv, Region::Param(i)) {
                    let o = self.out.fresh(Kind::Existential);
                    let _ = self.envs.bind_reg(oenv, param, Reg::Origin(o));
                }
            }
            let Ok(RegAt::Known(rhs_reg)) = self.envs.reg(oenv, rhs) else {
                self.truncate_envs(env_mark);
                continue;
            };
            self.truncate_envs(env_mark);
            if rhs_reg == Reg::Static || rhs_reg == region {
                self.outlives(cur.ty, rhs_reg, region)?;
                return Ok(true);
            }
            match unique_rhs {
                None => unique_rhs = Some(Some(rhs_reg)),
                Some(Some(prev)) if prev == rhs_reg => {}
                Some(_) => unique_rhs = Some(None),
            }
        }
        for cv in views {
            if cv.outlives.is_some() {
                continue;
            }
            let Ok(PNode::ExTrait(ct, _)) = self.sig_types.node(cv.col.ty()) else { continue };
            let env_mark = self.envs.len();
            let Some(c) = self.opaque_clause_side(cv, op_lts, cur, op_key)? else { continue };
            let Ok(c_own) = self.own(c) else {
                self.truncate_envs(env_mark);
                continue;
            };
            let Ok(ckids) = self.kids_of(c) else {
                self.truncate_envs(env_mark);
                continue;
            };
            if ckids.len() == 0 {
                self.truncate_envs(env_mark);
                continue;
            }
            let Some((_, crest)) = c.slots.split(c_own) else {
                self.truncate_envs(env_mark);
                continue;
            };
            let Ok((c_self, _)) = self.kid(c, &ckids, crest, 0) else {
                self.truncate_envs(env_mark);
                continue;
            };
            if !self.alias_side_eq(c_self, cur) {
                self.truncate_envs(env_mark);
                continue;
            }
            let hit = self.elaborate_outlives_from_trait(ct, c_self, c, true, cur, region, &mut unique_rhs)?;
            self.truncate_envs(env_mark);
            if hit {
                return Ok(true);
            }
        }
        if matches!(region, Reg::Origin(_) | Reg::Slot(_))
            && let Some(Some(rhs_reg)) = unique_rhs
        {
            self.outlives(cur.ty, rhs_reg, region)?;
            return Ok(true);
        }
        Ok(false)
    }

    fn components(&mut self, s: Side<'c>, region: Reg, depth: u32) -> Result<(), Refused> {
        let base_sp = self.comp_sp;
        let res = self.components_loop(s, region, depth, base_sp);
        self.comp_sp = base_sp;
        res
    }

    fn components_loop(&mut self, s: Side<'c>, region: Reg, depth: u32, base_sp: usize) -> Result<(), Refused> {
        let mut enter = Some((s, depth));
        loop {
            if let Some((cur, d)) = enter.take() {
                self.step(cur.ty, d)?;
                let cur = match self.resolve(cur)? {
                    Resolved::Side(s) => s,
                    Resolved::Unbound { param, .. } => return Err(self.malformed(cur.ty, Bad::Unconstrained { index: param })),
                };
                let n = self.node(cur)?;
                match n {
                    PNode::Param(p) => {
                        // The caller's own type parameter: `ρ_P: 'r`, checked against the caller's bounds.
                        let rho = self.owner.param(p).ok_or(self.malformed(cur.ty, Bad::NoParamOrigin { param: p }))?;
                        self.outlives(cur.ty, Reg::Origin(rho), region)?;
                        continue;
                    }
                    PNode::Alias { trait_, name, .. } => {
                        let selected: &'c dyn Selected = self.selected;
                        let key = Keyer::new(&*self, AskAt::Kids(cur));
                        match key.checked(selected.select_keyed(Ask { trait_, name: Some(name), written: cur.ty }, &key))? {
                            Selection::Impl { value: Some(_), .. } => {
                                let value = self.normalize(cur, n, d)?;
                                enter = Some((value, d + 1));
                                continue;
                            }
                            Selection::Not(_) => {
                                // Caller's own `where <Alias>: 'rhs` clause or RFC 1214 implied
                                // bound (`&'rhs <Alias>` in the caller's signature): if the
                                // caller already assumes `cur: 'rhs` and `'rhs` can prove
                                // `region`, no further outlives requirement on `cur`'s arguments
                                // is needed.
                                if self.alias_assumed_outlives(cur, region)? {
                                    continue;
                                }
                                // Normalize through non-impl sources (caller `ExProj` bounds such
                                // as `R: SliceIndex<[u8], Output = [u8]>`, associated-type item
                                // bounds, opaque/dyn projections, builtin `FnOnce::Output` and
                                // `<async { .. } as Future/IntoFuture>::Output`) before falling
                                // back to requiring the alias's own arguments to outlive `region`
                                // (which would spuriously demand `R: 'a` -> `ParamOutlivesUnread`).
                                if self.fits(cur).is_ok()
                                    && let Ok(own) = self.own(cur)
                                    && let Ok(kids) = self.kids_of(cur)
                                    && kids.len() != 0
                                    && let Some((_, rest)) = cur.slots.split(own)
                                    && let Ok((raw_subj, _)) = self.kid(cur, &kids, rest, 0)
                                    && let Ok(Resolved::Side(raw_subj)) = self.resolve(raw_subj)
                                {
                                    let subj = match self.try_normalize_subject(raw_subj, d) {
                                        Ok(s) => s,
                                        Err(Refused::Unselected { .. }) => raw_subj,
                                        Err(e) => return Err(e),
                                    };
                                    match self.try_normalize_non_impl(cur, kids.len(), subj, trait_, name) {
                                        Ok(Some(val)) => {
                                            enter = Some((val, d + 1));
                                            continue;
                                        }
                                        Ok(None) | Err(Refused::Unselected { .. }) => {}
                                        Err(e) => return Err(e),
                                    }
                                }
                            }
                            Selection::Impl { value: None, .. } => {}
                        }
                        // Not selected: the alias outlives `'r` if its arguments do (RFC 1214's
                        // projection rule, its sufficient half).
                    }
                    PNode::Opaque(op_key, _) => {
                        if self.opaque_assumed_outlives(op_key, cur, region)? {
                            continue;
                        }
                    }
                    PNode::Closure { .. } | PNode::Future(..) if matches!(cur.slots, Slots::Caller(_)) => {
                        // A body type of the caller: every type parameter its captures hold outlives
                        // `'r` (the Reference, "Closure types"; `spawn(|| use_p(p))` with `F: 'static`
                        // asks `P: 'static`, E0310 where the caller has no such bound). Its own slots
                        // below. Census wave-1119 (b): `(Param(1), Uni(Static))` at `spawn_blocking`.
                        let owner: &'c dyn Owner = self.owner;
                        let params = owner.body_params(cur.ty).ok_or(self.malformed(cur.ty, Bad::BodyParamsUnread))?;
                        for &p in params {
                            let rho = owner.param(p).ok_or(self.malformed(cur.ty, Bad::NoParamOrigin { param: p }))?;
                            self.outlives(cur.ty, Reg::Origin(rho), region)?;
                        }
                    }
                    PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_) | PNode::Str | PNode::Never
                    | PNode::Tuple(_) | PNode::Record(..) | PNode::Union(_) | PNode::Ref(..) | PNode::OutRef(_) | PNode::Ptr(..)
                    | PNode::Array(..) | PNode::Slice(_) | PNode::Pat(..) | PNode::Adt(..) | PNode::FnDef(..) | PNode::FnPtr(..)
                    | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. } | PNode::Infer | PNode::Error
                    | PNode::ConstValue { .. } | PNode::ConstParam(_) | PNode::Dynamic(_) | PNode::ExTrait(..)
                    | PNode::ExProj { .. } | PNode::ExAuto(_) | PNode::Foreign(_) => {}
                }
                self.fits(cur)?;
                let own = self.own(cur)?;
                for k in 0..own.get() {
                    match self.slot(cur, k)? {
                        RegAt::Known(Reg::Bound { binder, var }) => {
                            if self.resolve_hr_in_wf
                                && let Some(o) = self.lookup_hr(BoundAt { env: Self::env_of(cur), binder, var })
                            {
                                self.outlives(cur.ty, Reg::Origin(o), region)?;
                            }
                        }
                        RegAt::Known(r) => self.outlives(cur.ty, r, region)?,
                        RegAt::Unbound { param, .. } => return Err(self.malformed(cur.ty, Bad::Unconstrained { index: param })),
                    }
                }
                if let PNode::Dynamic(_) = n {
                    // `dyn Tr + 'o: 'r` iff `'o: 'r`.
                    continue;
                }
                let kids = self.kids_of(cur)?;
                let (_, rest) = cur.slots.split(own).ok_or(self.malformed(cur.ty, Bad::StepBound))?;
                if kids.len() > 0 {
                    let Some(slot) = self.comp_stack.get_mut(self.comp_sp) else {
                        return Err(self.malformed(cur.ty, Bad::StepBound));
                    };
                    *slot = Some(CompFrame { ty: cur.ty, rest, next_k: 0, depth: d });
                    self.comp_sp += 1;
                }
                continue;
            }
            if self.comp_sp <= base_sp {
                return Ok(());
            }
            let top_idx = self.comp_sp - 1;
            let Some(Some(mut frame)) = self.comp_stack.get(top_idx).copied() else {
                return Err(self.malformed(s.ty, Bad::StepBound));
            };
            let fs = Side { ty: frame.ty, slots: frame.rest };
            let kids = self.kids_of(fs)?;
            if frame.next_k < kids.len() {
                let k = frame.next_k;
                let (c, r) = self.kid(fs, &kids, frame.rest, k)?;
                frame.rest = r;
                frame.next_k = k + 1;
                if let Some(slot) = self.comp_stack.get_mut(top_idx) {
                    *slot = Some(frame);
                }
                enter = Some((c, frame.depth + 1));
            } else {
                self.comp_sp = top_idx;
            }
        }
    }

    /// ADT heads use the same item-numbered parameters and where columns as impl heads.
    /// Bind every argument from the instance before checking any declaration, including
    /// zero-slot parameters whose outlives components live in the caller's environment.
    fn wf_adt(&mut self, cur: Side<'c>, adt: ItemKey, own: SlotCount, kids: &Kids<'c>, mut rest: Slots<'c>) -> Result<(), Refused> {
        let selected: &'c dyn Selected = self.selected;
        let w = match selected.impl_where(adt) {
            Ok(w) => w,
            Err(why) => {
                // A ground, region-free instance has no call region for a bound to constrain.
                let mut budget = MOST_WALK_STEPS;
                if self.inert(cur, 0, &mut budget)? {
                    return Ok(());
                }
                return Err(Refused::Unselected { item: self.item, node: cur.ty, trait_: adt, name: None, why });
            }
        };
        if w.params.is_empty() && w.outlives.is_empty() && w.views.is_empty() {
            return Ok(());
        }
        let mark = self.envs.len();
        let env = self.envs.impl_env(own.get(), kids.len()).ok_or(self.malformed(cur.ty, Bad::StepBound))?;
        for k in 0..own.get() {
            let reg = match self.slot(cur, k)? {
                RegAt::Known(Reg::Bound { binder, var }) => {
                    let key = BoundAt { env: Self::env_of(cur), binder, var };
                    Reg::Origin(self.hr_origin(cur.ty, key, Kind::Placeholder)?)
                }
                RegAt::Known(r) => r,
                RegAt::Unbound { param, .. } => return Err(self.malformed(cur.ty, Bad::Unconstrained { index: param })),
            };
            self.envs.bind_reg(env, k, reg).map_err(|why| self.malformed(cur.ty, why))?;
        }
        for k in 0..kids.len() {
            let (arg, next) = self.kid(cur, kids, rest, k)?;
            self.envs.bind_type(env, k, arg).map_err(|why| self.malformed(cur.ty, why))?;
            rest = next;
        }
        let result = self.scoped_where(w, adt, cur.ty, env, None);
        self.truncate_envs(mark);
        result
    }

    /// RFC 1214: `WF(&'r T)` requires `T: 'r`. Free regions inside function signatures
    /// and object predicates still participate. A nested binder's own reference region
    /// contributes only when the enclosing relation has instantiated it.
    fn wf(&mut self, s: Side<'c>, depth: u32) -> Result<(), Refused> {
        const MAX_FRAMES: usize = 257; // MOST_WALK_DEPTH (256) + 1
        #[derive(Clone, Copy)]
        struct WfFrame<'c> {
            s: Side<'c>,
            is_ref: bool,
            rest: Slots<'c>,
            next_k: u32,
            depth: u32,
        }
        let mut stack: [Option<WfFrame<'c>>; MAX_FRAMES] = [None; MAX_FRAMES];
        let mut sp: usize = 0;
        let mut enter = Some((s, depth));
        loop {
            if let Some((cur, d)) = enter.take() {
                self.step(cur.ty, d)?;
                let cur = match self.resolve(cur)? {
                    Resolved::Side(s) => s,
                    Resolved::Unbound { param, .. } => return Err(self.malformed(cur.ty, Bad::Unconstrained { index: param })),
                };
                let n = self.node(cur)?;
                let descend = matches!(
                    n,
                    PNode::Ref(..) | PNode::OutRef(_) | PNode::Ptr(..) | PNode::Slice(_) | PNode::Array(..)
                        | PNode::Pat(..) | PNode::Tuple(_) | PNode::Record(..) | PNode::Union(_) | PNode::Adt(..)
                        | PNode::FnPtr(..) | PNode::Dynamic(_) | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(_)
                );
                if !descend {
                    continue;
                }
                self.fits(cur)?;
                let own = self.own(cur)?;
                let kids = self.kids_of(cur)?;
                let (_, rest) = cur.slots.split(own).ok_or(self.malformed(cur.ty, Bad::StepBound))?;
                if let PNode::Adt(adt, _) = n {
                    self.wf_adt(cur, adt, own, &kids, rest)?;
                }
                if kids.len() > 0 {
                    let Some(slot) = stack.get_mut(sp) else {
                        return Err(self.malformed(cur.ty, Bad::StepBound));
                    };
                    *slot = Some(WfFrame { s: cur, is_ref: matches!(n, PNode::Ref(..) | PNode::OutRef(_)), rest, next_k: 0, depth: d });
                    sp += 1;
                }
                continue;
            }
            let Some(top_idx) = sp.checked_sub(1) else {
                return Ok(());
            };
            let Some(Some(mut frame)) = stack.get(top_idx).copied() else {
                return Err(self.malformed(s.ty, Bad::StepBound));
            };
            let kids = self.kids_of(frame.s)?;
            if frame.next_k < kids.len() {
                let k = frame.next_k;
                let (c, r) = self.kid(frame.s, &kids, frame.rest, k)?;
                frame.rest = r;
                frame.next_k = k + 1;
                if let Some(slot) = stack.get_mut(top_idx) {
                    *slot = Some(frame);
                }
                if frame.is_ref {
                    match self.slot(frame.s, 0)? {
                        RegAt::Known(Reg::Bound { binder, var }) => {
                            if self.resolve_hr_in_wf
                                && let Some(o) = self.lookup_hr(BoundAt { env: Self::env_of(frame.s), binder, var })
                            {
                                self.components(c, Reg::Origin(o), frame.depth + 1)?;
                            }
                        }
                        RegAt::Known(region) => self.components(c, region, frame.depth + 1)?,
                        RegAt::Unbound { param, .. } => return Err(self.malformed(frame.s.ty, Bad::Unconstrained { index: param })),
                    }
                }
                enter = Some((c, frame.depth + 1));
            } else {
                sp = top_idx;
            }
        }
    }

    /// `subject: trait_ref`: its regions tied to what proves it.
    ///
    /// ONE relation (as [`Walk::tie_of`]): its walks share the alpha pairs of the clause's
    /// binder, so each runs at depth 1 after one reset here.
    fn tie(&mut self, subject: Side<'c>, trait_ref: Side<'c>) -> Result<(), Refused> {
        let (PNode::ExTrait(trait_, _) | PNode::ExAuto(trait_)) = self.node(trait_ref)? else {
            return Err(self.malformed(trait_ref.ty, Bad::NotOfKind));
        };
        self.fits(trait_ref)?;
        self.bound_len = 0;
        self.hr_len = 0;
        // Object predicates omit Self. Even a builtin selection with no trait arguments
        // can require Self: 'static, independently of the object's own lifetime.
        self.object_outlives(trait_, subject, trait_ref, false, 0)?;
        let Some(subject) = self.try_prove_or_normalize_subject(subject, trait_ref, false, trait_)? else {
            return Ok(());
        };
        let param_miss = matches!(self.node(subject)?, PNode::Param(_));
        let mut norm_args = [None; MAX_NORM_ARGS];
        if self.fits(trait_ref).is_ok()
            && let Ok(own) = self.own(trait_ref)
            && let Ok(kids) = self.kids_of(trait_ref)
            && let Some((_, mut rem)) = trait_ref.slots.split(own)
        {
            for k in 0..kids.len() {
                if let Ok((arg, r)) = self.kid(trait_ref, &kids, rem, k) {
                    rem = r;
                    if let Some(slot) = norm_args.get_mut((k + 1) as usize)
                        && let Ok(Resolved::Side(arg_s)) = self.resolve(arg)
                    {
                        let (n, changed) = self.try_normalize_subject_flag(arg_s, 0)?;
                        if changed {
                            *slot = Some(n);
                        }
                    }
                } else {
                    break;
                }
            }
        }
        let selected: &'c dyn Selected = self.selected;
        let key = Keyer::new(&*self, AskAt::Subject { subject, of: trait_ref, norm: norm_args });
        let mut budget = MOST_WALK_STEPS;
        match key.checked(selected.select_keyed(Ask { trait_, name: None, written: trait_ref.ty }, &key))? {
            Selection::Impl { head, .. } => {
                let env = self.envs.impl_env(head.lifetimes, head.types).ok_or(self.malformed(trait_ref.ty, Bad::StepBound))?;
                // The header subject-first ([`ImplHead::trait_ref`]); `trait_ref` here holds no
                // subject: the header's first child meets `subject`, the rest `trait_ref`'s.
                let header = Side { ty: head.trait_ref.ty, slots: Slots::Sig { col: head.trait_ref.col, env } };
                self.fits(header)?;
                self.fits(trait_ref)?;
                let (tl, own) = (self.own(header)?, self.own(trait_ref)?);
                let (hkids, kids) = (self.kids_of(header)?, self.kids_of(trait_ref)?);
                if tl != own || hkids.len() != kids.len() + 1 {
                    return Err(Refused::Shape { item: self.item, a: header.ty, b: trait_ref.ty, why: ShapeWhy::ImplHeader });
                }
                for k in 0..own.get() {
                    let (x, y) = (self.slot(header, k)?, self.slot(trait_ref, k)?);
                    self.pair(trait_ref.ty, x, y, Variance::In, Self::env_of(header), Self::env_of(trait_ref))?;
                }
                let (_, hrest) = header.slots.split(tl).ok_or(self.malformed(header.ty, Bad::StepBound))?;
                let (_, rest) = trait_ref.slots.split(own).ok_or(self.malformed(trait_ref.ty, Bad::StepBound))?;
                self.walk_header_kids(header, &hkids, hrest, trait_ref, &kids, rest, Some(subject), false, 1)?;
                self.impl_where(head.imp, trait_, trait_ref.ty, env, head.lifetimes, None)
            }
            Selection::Not(NotSelected::Builtin) if self.nothing_to_tie(trait_ref, 0)? => Ok(()),
            // typeck's unsize_rows omits region-free goals. Check both sides,
            // including nested parameters, and always walk an available impl.
            Selection::Not(NotSelected::Unanswered)
                if self.inert(subject, 0, &mut budget)? && self.inert(trait_ref, 0, &mut budget)? =>
            {
                Ok(())
            }
            Selection::Not(NotSelected::Unanswered | NotSelected::Generic | NotSelected::GenericSelf(_))
                if self.try_prove_reflexive_from(subject, trait_ref, false, trait_)? =>
            {
                Ok(())
            }
            Selection::Not(NotSelected::Unanswered | NotSelected::Generic | NotSelected::GenericSelf(_)) if param_miss => {
                Err(Refused::Unselected { item: self.item, node: trait_ref.ty, trait_, name: None, why: NotSelected::NoBound })
            }
            Selection::Not(why) => Err(Refused::Unselected { item: self.item, node: trait_ref.ty, trait_, name: None, why }),
        }
    }

    /// Index parameter bounds separately so duplicate probes never reorder emission.
    fn param_index(&self, params: &[(Region, Region)]) -> SmallBuf<(Region, Region), 4, A> {
        let mut index = SmallBuf::new_in(self.envs.alloc());
        index.reserve(params.len());
        for &pair in params {
            index.push(pair);
        }
        index.as_mut_slice().sort_unstable();
        index
    }

    /// Require the declared type-outlives predicates at each instantiated supertrait.
    /// Keep separate paths through a diamond: their lifetime arguments can differ.
    fn object_outlives(
        &mut self,
        trait_: ItemKey,
        subject: Side<'c>,
        predicate: Side<'c>,
        has_self: bool,
        depth: u32,
    ) -> Result<(), Refused> {
        self.step(predicate.ty, depth)?;
        if depth >= MAX_ELAB_DEPTH {
            return Err(self.malformed(predicate.ty, Bad::StepBound));
        }
        let selected: &'c dyn Selected = self.selected;
        let Some((lts, views)) = selected.trait_clauses(trait_)?? else { return Ok(()) };
        if lts != self.own(predicate)?.get() {
            return Err(self.malformed(predicate.ty, Bad::StepBound));
        }
        if views.is_empty() && lts == 0 {
            return Ok(());
        }
        let env = self.bind_trait_seed(lts, subject, predicate, has_self)?.ok_or(self.malformed(predicate.ty, Bad::StepBound))?;
        // Lifetime-to-lifetime bounds have no ClauseView. The same item-head
        // reader used for impls exposes the trait's declared parameter bounds.
        if lts != 0 {
            let head = selected.impl_where(trait_).map_err(|why| Refused::Unselected {
                item: self.item, node: predicate.ty, trait_, name: None, why,
            })?;
            let params = self.param_index(head.params);
            let explicit = head.outlives.iter().filter_map(|o| match *o {
                Outlives::Region { long, short } if params.as_slice().binary_search(&(long, short)).is_err() => Some((long, short)),
                Outlives::Region { .. } | Outlives::Type { .. } => None,
            });
            for (long, short) in head.params.iter().copied().chain(explicit) {
                let long = self.known_in(env, long, predicate.ty)?;
                let short = self.known_in(env, short, predicate.ty)?;
                self.outlives(predicate.ty, long, short)?;
            }
        }
        for cv in views {
            let side = Side { ty: cv.col.ty(), slots: Slots::Sig { col: cv.col.as_slice(), env } };
            let side = self.skolemize_side(side, cv.binders)?;
            if let Some(rhs) = cv.outlives {
                let env = Self::env_of(side).ok_or(self.malformed(side.ty, Bad::NotOfKind))?;
                let target = self.known_in(env, rhs, side.ty)?;
                self.components(side, target, 0)?;
            } else if let PNode::ExTrait(super_trait, _) = self.node(side)? {
                if selected.relates_nothing(super_trait) {
                    continue;
                }
                self.fits(side)?;
                let kids = self.kids_of(side)?;
                let (_, rest) = side.slots.split(self.own(side)?).ok_or(self.malformed(side.ty, Bad::StepBound))?;
                let (child, _) = self.kid(side, &kids, rest, 0)?;
                if matches!(self.node(child)?, PNode::Param(0)) {
                    self.object_outlives(super_trait, child, side, true, depth + 1)?;
                }
            }
        }
        Ok(())
    }

    /// Whether the trait reference `trait_ref` names no region and no type past its first
    /// `subjects` children (its subject, when laid subject-first): a builtin rule's proof of it
    /// then has nothing to tie. A builtin rule (`Sized`; `Copy` and `Clone` of a tuple, an
    /// array, a fn pointer, a closure) puts no region requirement on its subject (the
    /// Reference, "Special types and traits"), and a trait without parameters has no lifetime
    /// for a proof to bind. A trait with a parameter (the `Fn` family's arguments, `Unsize<U>`)
    /// is still refused by name.
    fn nothing_to_tie(&self, trait_ref: Side<'c>, subjects: u32) -> Result<bool, Refused> {
        let own = self.own(trait_ref)?;
        let kids = self.kids_of(trait_ref)?;
        Ok(own == SlotCount::ZERO && kids.len() == subjects)
    }

    /// Region `r` of a column read in `env`, every parameter bound.
    fn known_in(&self, env: EnvId, r: Region, node: PTy) -> Result<Reg, Refused> {
        match self.envs.reg(env, r).map_err(|w| self.malformed(node, w))? {
            RegAt::Known(reg) => Ok(reg),
            RegAt::Unbound { param, .. } => Err(self.malformed(node, Bad::Unconstrained { index: param })),
        }
    }

    /// THE IMPL'S PROOF. The selected impl `imp` (of `trait_`, `lifetimes` lifetime
    /// parameters) proves what it was selected for only where its where-clauses hold (the
    /// Reference, "Implementations": an impl's where-clauses must hold where it is used; RFC
    /// 1214 for `T: 'r`), so they are related at the call like a callee's clauses, read in the
    /// impl's environment `env` once its header walk bound what the header names: each `'a: 'b`
    /// a subset, each `T: 'r` the components rule, each `T: Tr<..>` tied ([`Walk::tie_of`],
    /// nesting bounded by [`MOST_IMPL_NESTING`]). An impl lifetime the header does not name
    /// (`impl<'a, T: Tr<'a>> Other for T`) is the proof's choice: a fresh existential origin.
    /// A projection-equality clause has no rule yet: refused by name
    /// ([`NotSelected::WhereProjection`]). The relation's alpha pairs are kept across.
    fn truncate_envs(&mut self, mark: usize) {
        self.envs.truncate(mark);
        self.impl_seen.retain(|&(_, e)| e.index() < mark);
    }

    /// Region-preserving structural equality between two resolved sides (no normalization).
    /// `false` on any unbound parameter, budget exhaustion, or error: its one use
    /// ([`Walk::impl_env_eq`]) only skips relating an impl's where-clauses a second time
    /// (`impl_where`'s `impl_seen` dedup), so `false` relates them again. That costs work and
    /// changes no answer; it is never "not equal, so take another route".
    fn exact_side_eq(&self, a: Side<'c>, b: Side<'c>) -> bool {
        const MAX_FRAMES: usize = 64;
        #[derive(Clone, Copy)]
        struct EqFrame<'c> {
            a: Side<'c>,
            b: Side<'c>,
            ra: Slots<'c>,
            rb: Slots<'c>,
            next_k: u32,
            depth: u32,
        }
        let mut stack: [Option<EqFrame<'c>>; MAX_FRAMES] = [None; MAX_FRAMES];
        let mut sp = 0usize;
        let mut budget = 256u32;
        let mut enter = Some((a, b, 0u32));
        loop {
            if let Some((a, b, d)) = enter.take() {
                if d >= 64 || budget == 0 {
                    return false;
                }
                budget -= 1;
                let (Ok(Resolved::Side(a)), Ok(Resolved::Side(b))) = (self.resolve(a), self.resolve(b)) else {
                    return false;
                };
                if a.ty == b.ty {
                    let same_slots = match (a.slots, b.slots) {
                        (Slots::Caller(ra), Slots::Caller(rb)) => ra == rb,
                        (Slots::Sig { col: ca, env: ea }, Slots::Sig { col: cb, env: eb })
                        | (Slots::CallerEnv { col: ca, env: ea }, Slots::CallerEnv { col: cb, env: eb }) => {
                            ea == eb && core::ptr::eq(ca.as_ptr(), cb.as_ptr()) && ca.len() == cb.len()
                        }
                        (
                            Slots::CallerFresh { env: ea, start: sa, len: la },
                            Slots::CallerFresh { env: eb, start: sb, len: lb },
                        ) => ea == eb && sa == sb && la == lb,
                        (Slots::Caller(_), Slots::Sig { .. } | Slots::CallerEnv { .. } | Slots::CallerFresh { .. })
                        | (Slots::Sig { .. }, Slots::Caller(_) | Slots::CallerEnv { .. } | Slots::CallerFresh { .. })
                        | (Slots::CallerEnv { .. }, Slots::Caller(_) | Slots::Sig { .. } | Slots::CallerFresh { .. })
                        | (Slots::CallerFresh { .. }, Slots::Caller(_) | Slots::Sig { .. } | Slots::CallerEnv { .. }) => false,
                    };
                    if same_slots {
                        continue;
                    }
                }
                let (Ok(na), Ok(nb)) = (self.node(a), self.node(b)) else {
                    return false;
                };
                if is_const(na) || is_const(nb) || matches!(na, PNode::Array(..) | PNode::Pat(..)) {
                    if !self.alias_side_eq(a, b) {
                        return false;
                    }
                    continue;
                }
                if !head_eq(na, nb) {
                    return false;
                }
                let (Ok(oa), Ok(ob)) = (self.own(a), self.own(b)) else {
                    return false;
                };
                if oa != ob {
                    return false;
                }
                for k in 0..oa.get() {
                    let (Ok(RegAt::Known(ra)), Ok(RegAt::Known(rb))) = (self.slot(a, k), self.slot(b, k)) else {
                        return false;
                    };
                    if ra != rb {
                        return false;
                    }
                }
                let (Ok(ka), Ok(kb)) = (self.kids_of(a), self.kids_of(b)) else {
                    return false;
                };
                if ka.len() != kb.len() {
                    return false;
                }
                if ka.len() > 0 {
                    let (Some((_, ra)), Some((_, rb))) = (a.slots.split(oa), b.slots.split(ob)) else {
                        return false;
                    };
                    let Some(slot) = stack.get_mut(sp) else {
                        return false;
                    };
                    *slot = Some(EqFrame { a, b, ra, rb, next_k: 0, depth: d });
                    sp += 1;
                }
                continue;
            }
            let Some(top_idx) = sp.checked_sub(1) else {
                return true;
            };
            let Some(Some(mut frame)) = stack.get(top_idx).copied() else {
                return false;
            };
            let (Ok(ka), Ok(kb)) = (self.kids_of(frame.a), self.kids_of(frame.b)) else {
                return false;
            };
            if frame.next_k < ka.len() {
                let k = frame.next_k;
                let (Ok((ca, nra)), Ok((cb, nrb))) = (self.kid(frame.a, &ka, frame.ra, k), self.kid(frame.b, &kb, frame.rb, k)) else {
                    return false;
                };
                frame.ra = nra;
                frame.rb = nrb;
                frame.next_k = k + 1;
                if let Some(slot) = stack.get_mut(top_idx) {
                    *slot = Some(frame);
                }
                enter = Some((ca, cb, frame.depth + 1));
            } else {
                sp = top_idx;
            }
        }
    }

    fn impl_env_eq(&self, a: EnvId, b: EnvId) -> bool {
        let (Some(ra), Some(rb)) = (self.envs.env_regs(a), self.envs.env_regs(b)) else {
            return false;
        };
        if ra != rb {
            return false;
        }
        let (Some(ta), Some(tb)) = (self.envs.env_types(a), self.envs.env_types(b)) else {
            return false;
        };
        if ta.len() != tb.len() {
            return false;
        }
        ta.iter().zip(tb.iter()).all(|(xa, xb)| match (*xa, *xb) {
            (Some(sa), Some(sb)) => self.exact_side_eq(sa, sb),
            (None, None) => true,
            (None, Some(_)) | (Some(_), None) => false,
        })
    }

    /// Count occurrences, including the projection term itself. A partial walk
    /// cannot establish that the term is the only use of an impl parameter.
    fn index_param_uses(&self, root: PTy, uses: &mut Vec<u32, A>) -> Result<(), Refused> {
        self.any_node(self.sig_types, root, |node| {
            if let PNode::Param(p) = node {
                uses.push(p);
            }
            false
        })?;
        Ok(())
    }

    fn impl_where(&mut self, imp: ItemKey, trait_: ItemKey, node: PTy, env: EnvId, lifetimes: u32, extra_ty: Option<PTy>) -> Result<(), Refused> {
        let selected: &'c dyn Selected = self.selected;
        let w = selected.impl_where(imp).map_err(|why| Refused::Unselected { item: self.item, node, trait_, name: None, why })?;
        if w.params.is_empty() && w.outlives.is_empty() && w.views.is_empty() {
            return Ok(());
        }
        // Speculative erased-equality normalization only reads the impl's associated type head;
        // when all impl type parameters are already bound by the header walk, running `impl_where`
        // cannot bind any type parameter and would emit redundant speculative work/constraints.
        if self.erased_norm_depth > 0 && self.envs.all_types_bound(env) {
            return Ok(());
        }
        let cacheable = self.envs.all_impl_bound(env, lifetimes);
        if cacheable && self.impl_seen.iter().any(|&(k, prev)| k == imp && self.impl_env_eq(prev, env)) {
            return Ok(());
        }
        for i in 0..lifetimes {
            if let RegAt::Unbound { param, .. } = self.envs.reg(env, Region::Param(i)).map_err(|w| self.malformed(node, w))? {
                let o = self.out.fresh(Kind::Existential);
                self.envs.bind_reg(env, param, Reg::Origin(o)).map_err(|w| self.malformed(node, w))?;
            }
        }
        let seen_mark = self.impl_seen.len();
        if cacheable && self.impl_seen.len() < MOST_IMPL_SEEN {
            self.impl_seen.push((imp, env));
        }
        let res = self.scoped_where(w, trait_, node, env, extra_ty);
        if res.is_err() || self.outlives_mode == OutlivesMode::RecordOnly {
            self.impl_seen.truncate(seen_mark);
        }
        res
    }

    fn scoped_where(&mut self, w: crate::inst::ImplWhere<'c>, item: ItemKey, node: PTy, env: EnvId, extra_ty: Option<PTy>) -> Result<(), Refused> {
        if self.nested >= MOST_IMPL_NESTING {
            return Err(self.malformed(node, Bad::StepBound));
        }
        let saved = (self.bound, self.bound_len, self.hr, self.hr_len, self.binder_v);
        self.nested += 1;
        let result = self.impl_where_in(w, item, node, env, extra_ty);
        self.nested -= 1;
        (self.bound, self.bound_len, self.hr, self.hr_len, self.binder_v) = saved;
        result
    }

    fn impl_where_in(&mut self, w: crate::inst::ImplWhere<'c>, trait_: ItemKey, node: PTy, env: EnvId, extra_ty: Option<PTy>) -> Result<(), Refused> {
        // Clause ordinals can be sparse and views need not be in ordinal order.
        // Join once, keeping the original order of every pass over the clauses.
        let mut views = SmallBuf::<(u32, usize), 8, A>::new_in(self.envs.alloc());
        let mut subjects = SmallBuf::<u32, 8, A>::new_in(self.envs.alloc());
        for o in w.outlives {
            if let Outlives::Type { clause, .. } = *o {
                subjects.push(clause);
            }
        }
        if subjects.len() != 0 {
            subjects.as_mut_slice().sort_unstable();
            views.reserve(w.views.len());
            for (i, cv) in w.views.iter().enumerate() {
                views.push((cv.nth, i));
            }
            views.as_mut_slice().sort_unstable();
            if views.as_slice().windows(2).any(|pair| pair[0].0 == pair[1].0) {
                return Err(Refused::Unselected { item: self.item, node, trait_, name: None, why: NotSelected::HeadUnread });
            }
        }
        // Projection clauses FIRST: an impl type parameter that only appears in a projection
        // where-clause (`impl<'a, I, T: 'a + Clone> Iterator for Cloned<I> where I: Iterator<Item = &'a T>`)
        // is bound by `proj_of` before `T: 'a` and `T: Clone` read `T`.
        let mut param_uses = None;
        for cv in w.views {
            if subjects.as_slice().binary_search(&cv.nth).is_ok() {
                continue;
            }
            let side = Side { ty: cv.col.ty(), slots: Slots::Sig { col: cv.col.as_slice(), env } };
            if matches!(self.node(side)?, PNode::ExProj { .. }) {
                if let Err(err) = self.proj_of(side, cv.binders) {
                    // Tautological existential projection witness:
                    // `impl<S, T: Iterator<Item = S>> ProgressIterator for T {}` where `T` is a
                    // rigid caller generic and `S` (`Param(p)`) is unbound after the header walk,
                    // never appears in `extra_ty` (e.g. an associated type `value`), never appears
                    // in any other clause of `w.views`, and never appears in the projection's own
                    // subject/args. Once the sibling `ExTrait` clause (`T: Iterator`) is proved
                    // below, `exists S. <T as Iterator>::Item == S` holds with zero region
                    // constraints.
                    if cv.binders != 0 || !matches!(err, Refused::Unselected { why: NotSelected::GenericSelf(_), .. }) {
                        return Err(err);
                    }
                    let kids = self.kids_of(side)?;
                    let Some(term_ty) = kids.len().checked_sub(1).and_then(|last| kids.get(last)) else { return Err(err) };
                    let Ok(PNode::Param(p)) = self.sig_types.node(term_ty) else { return Err(err) };
                    if !matches!(self.envs.type_of(env, p), Ok(TypeAt::Unbound { .. })) {
                        return Err(err);
                    }
                    if param_uses.is_none() {
                        let mut uses = Vec::new_in(self.envs.alloc());
                        for other in w.views {
                            self.index_param_uses(other.col.ty(), &mut uses)?;
                        }
                        if let Some(ty) = extra_ty {
                            self.index_param_uses(ty, &mut uses)?;
                        }
                        uses.sort_unstable();
                        param_uses = Some(uses);
                    }
                    let Some(uses) = param_uses.as_ref() else { return Err(err) };
                    if uses.partition_point(|&x| x <= p) - uses.partition_point(|&x| x < p) != 1 {
                        return Err(err);
                    }
                }
            }
        }
        for &(long, short) in w.params {
            let (l, s) = (self.known_in(env, long, node)?, self.known_in(env, short, node)?);
            self.outlives(node, l, s)?;
        }
        let params = self.param_index(w.params);
        for o in w.outlives {
            match *o {
                Outlives::Region { long, short } => {
                    if params.as_slice().binary_search(&(long, short)).is_ok() {
                        continue;
                    }
                    let (l, s) = (self.known_in(env, long, node)?, self.known_in(env, short, node)?);
                    self.outlives(node, l, s)?;
                }
                Outlives::Type { clause, region } => {
                    let Ok(i) = views.as_slice().binary_search_by_key(&clause, |&(nth, _)| nth) else {
                        return Err(Refused::Unselected { item: self.item, node, trait_, name: None, why: NotSelected::HeadUnread });
                    };
                    let cv = &w.views[views.as_slice()[i].1];
                    let r = self.known_in(env, region, node)?;
                    self.components(Side { ty: cv.col.ty(), slots: Slots::Sig { col: cv.col.as_slice(), env } }, r, 0)?;
                }
            }
        }
        // Every trait clause, its column empty or not: one that names no region of
        // the call relates nothing ([`Walk::inert`], asked by `tie_of`), any other
        // is tied or refused by name. Skipping a clause for its EMPTY COLUMN alone was looser
        // than Rust: `impl<T: Marker> Other for Wrap<T>` (`T: Marker` writes no region) with
        // `impl Marker for &'static u8` proves `Wrap<&'x u8>: Other` only where `'x: 'static`
        // (tests.rs `an_impls_empty_column_clause_is_tied_where_it_names_a_region`).
        for cv in w.views {
            if subjects.as_slice().binary_search(&cv.nth).is_ok() {
                continue;
            }
            let side = Side { ty: cv.col.ty(), slots: Slots::Sig { col: cv.col.as_slice(), env } };
            if matches!(self.node(side)?, PNode::ExTrait(..)) {
                self.tie_of(side, cv.binders)?;
            }
        }
        Ok(())
    }

    /// THE EMPTY-COLUMN RULE: whether `s` (a clause, or a part of one, followed through its
    /// environment) names NO region of the call: no slot anywhere under it, no type parameter of
    /// the caller (its `ρ_P`), no body type of the caller holding one, no impl parameter left to
    /// the proof's choice.
    ///
    /// Rust's rule (the Reference, "Trait and lifetime bounds", "Implementations": a where-clause
    /// must hold for the instance the use makes; rustc confirms the selected impl by equating its
    /// header with that instance and proves its where-clauses there): the proof of `T: Tr<A..>`
    /// (an impl, a builtin rule, the caller's bound) can relate only the regions its instance
    /// names (each region of `T` and `A..`, each `ρ_P` of a caller parameter they hold, a body
    /// type's captures). A clause naming none relates nothing: skipped EXACTLY. Every other
    /// clause is tied or refused by name, never skipped, whatever its column holds: a column is
    /// empty where the clause WRITES no region (`T: Marker`, `I: Iterator<Item = T>`, `F:
    /// FnOnce(T) -> U`), while the instance of `T` may hold any.
    /// Like [`Walk::inert`], but normalizes nested `PNode::Alias` projections (e.g.
    /// `Recovered<<<Evm::BlockExecutorFactory as BlockExecutorFactory>::EvmTypes as
    /// EvmTypesHost>::Tx>` -> `Recovered<TempoTxEnv>`) while checking whether a type carries zero
    /// lifetimes and zero caller type parameters.
    fn inert_norm(&mut self, s: Side<'c>, depth: u32, budget: &mut u32) -> Result<bool, Refused> {
        let mut fast_b = *budget;
        if self.inert(s, depth, &mut fast_b)? {
            *budget = fast_b;
            return Ok(true);
        }
        if self.fits(s)? != SlotCount::ZERO {
            return Ok(false);
        }
        const MAX_FRAMES: usize = 257;
        #[derive(Clone, Copy)]
        struct InertFrame<'c> {
            s: Side<'c>,
            rest: Slots<'c>,
            next_k: u32,
            depth: u32,
        }
        let env_mark = self.envs.len();
        let saved_budget = self.budget;
        let seen_mark = self.impl_seen.len();
        let mut stack: [Option<InertFrame<'c>>; MAX_FRAMES] = [None; MAX_FRAMES];
        let mut sp: usize = 0;
        let mut enter = Some((s, depth));
        let res = loop {
            if let Some((cur, d)) = enter.take() {
                if d > MOST_WALK_DEPTH || *budget == 0 {
                    break Ok(false);
                }
                *budget -= 1;
                let cur = match self.resolve(cur) {
                    Ok(Resolved::Side(s)) => s,
                    Ok(Resolved::Unbound { .. }) => break Ok(false),
                    Err(e) => break Err(e),
                };
                match self.fits(cur) {
                    Ok(n) if n == SlotCount::ZERO => {}
                    Ok(_) => break Ok(false),
                    Err(e) => break Err(e),
                }
                let node = match self.node(cur) {
                    Ok(n) => n,
                    Err(e) => break Err(e),
                };
                let cur = if matches!(node, PNode::Alias { .. }) {
                    let mut kb = *budget;
                    match self.inert(cur, d, &mut kb) {
                        Ok(true) => {
                            *budget = kb;
                            continue;
                        }
                        Ok(false) => {}
                        Err(e) => break Err(e),
                    }
                    match self.try_normalize_subject(cur, d) {
                        Ok(norm) => norm,
                        Err(e) => break Err(e),
                    }
                } else {
                    cur
                };
                match self.fits(cur) {
                    Ok(n) if n == SlotCount::ZERO => {}
                    Ok(_) => break Ok(false),
                    Err(e) => break Err(e),
                }
                match self.node(cur) {
                    Ok(PNode::Param(_) | PNode::Infer | PNode::Error) => break Ok(false),
                    Ok(PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. }) => {
                        let Slots::Caller(_) = cur.slots else { break Ok(false) };
                        let owner: &'c dyn Owner = self.owner;
                        if !matches!(owner.body_params(cur.ty), Some(p) if p.is_empty()) {
                            break Ok(false);
                        }
                        continue;
                    }
                    Ok(_) => {}
                    Err(e) => break Err(e),
                }
                let kids = match self.kids_of(cur) {
                    Ok(k) => k,
                    Err(e) => break Err(e),
                };
                if kids.len() > 0 {
                    let Some(slot) = stack.get_mut(sp) else {
                        break Ok(false);
                    };
                    *slot = Some(InertFrame { s: cur, rest: cur.slots, next_k: 0, depth: d });
                    sp += 1;
                }
                continue;
            }
            let Some(top_idx) = sp.checked_sub(1) else {
                break Ok(true);
            };
            let Some(Some(mut frame)) = stack.get(top_idx).copied() else {
                break Ok(false);
            };
            let kids = match self.kids_of(frame.s) {
                Ok(k) => k,
                Err(e) => break Err(e),
            };
            if frame.next_k < kids.len() {
                let k = frame.next_k;
                let (c, r) = match self.kid(frame.s, &kids, frame.rest, k) {
                    Ok(cr) => cr,
                    Err(e) => break Err(e),
                };
                frame.rest = r;
                frame.next_k = k + 1;
                if let Some(slot) = stack.get_mut(top_idx) {
                    *slot = Some(frame);
                }
                enter = Some((c, frame.depth + 1));
            } else {
                sp = top_idx;
            }
        };
        self.impl_seen.truncate(seen_mark);
        self.truncate_envs(env_mark);
        self.budget = saved_budget.saturating_sub(1);
        res
    }

    fn inert(&self, s: Side<'c>, depth: u32, budget: &mut u32) -> Result<bool, Refused> {
        const MAX_FRAMES: usize = 257; // MOST_WALK_DEPTH (256) + 1
        #[derive(Clone, Copy)]
        struct InertFrame<'c> {
            s: Side<'c>,
            rest: Slots<'c>,
            next_k: u32,
            depth: u32,
        }
        let mut stack: [Option<InertFrame<'c>>; MAX_FRAMES] = [None; MAX_FRAMES];
        let mut sp: usize = 0;
        let mut enter = Some((s, depth));
        loop {
            if let Some((cur, d)) = enter.take() {
                if d > MOST_WALK_DEPTH || *budget == 0 {
                    return Err(self.malformed(cur.ty, Bad::StepBound));
                }
                *budget -= 1;
                let cur = match self.resolve(cur)? {
                    Resolved::Side(s) => s,
                    // An impl parameter no header walk bound: the proof's choice, which may be anything.
                    Resolved::Unbound { .. } => return Ok(false),
                };
                if self.fits(cur)? != SlotCount::ZERO {
                    return Ok(false);
                }
                match self.node(cur)? {
                    // The caller's own parameter (its `ρ_P`), or a type not decided.
                    PNode::Param(_) | PNode::Infer | PNode::Error => return Ok(false),
                    PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. } => {
                        // A body type of the caller with no slot: inert only where its captures hold no
                        // caller parameter (`Owner::body_params`, the components rule's answer). A body
                        // type in a declared column is never laid there: not inert.
                        let Slots::Caller(_) = cur.slots else { return Ok(false) };
                        let owner: &'c dyn Owner = self.owner;
                        if !matches!(owner.body_params(cur.ty), Some(p) if p.is_empty()) {
                            return Ok(false);
                        }
                        continue;
                    }
                    PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_) | PNode::Str | PNode::Never
                    | PNode::Tuple(_) | PNode::Record(..) | PNode::Union(_) | PNode::Ref(..) | PNode::OutRef(_) | PNode::Ptr(..)
                    | PNode::Array(..) | PNode::Slice(_) | PNode::Pat(..) | PNode::Adt(..) | PNode::FnDef(..) | PNode::FnPtr(..)
                    | PNode::Alias { .. } | PNode::Opaque(..) | PNode::ConstValue { .. } | PNode::ConstParam(_)
                    | PNode::Dynamic(_) | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(_) | PNode::Foreign(_) => {}
                }
                // No slot under `cur` (`fits` above): each child takes none of `rest`.
                let kids = self.kids_of(cur)?;
                if kids.len() > 0 {
                    let Some(slot) = stack.get_mut(sp) else {
                        return Err(self.malformed(cur.ty, Bad::StepBound));
                    };
                    *slot = Some(InertFrame { s: cur, rest: cur.slots, next_k: 0, depth: d });
                    sp += 1;
                }
                continue;
            }
            let Some(top_idx) = sp.checked_sub(1) else {
                return Ok(true);
            };
            let Some(Some(mut frame)) = stack.get(top_idx).copied() else {
                return Err(self.malformed(s.ty, Bad::StepBound));
            };
            let kids = self.kids_of(frame.s)?;
            if frame.next_k < kids.len() {
                let k = frame.next_k;
                let (c, r) = self.kid(frame.s, &kids, frame.rest, k)?;
                frame.rest = r;
                frame.next_k = k + 1;
                if let Some(slot) = stack.get_mut(top_idx) {
                    *slot = Some(frame);
                }
                enter = Some((c, frame.depth + 1));
            } else {
                sp = top_idx;
            }
        }
    }

    /// Whether `s` (`ExTrait` or `ExProj`) has a subject that peels references down to a
    /// `PNode::Dynamic` trait object (`&dyn for<'a> Fn(..)`, `dyn for<'a> Tr<'a>`).
    fn is_dyn_subject(&self, s: Side<'c>) -> bool {
        let Ok(own) = self.own(s) else { return false };
        let Ok(kids) = self.kids_of(s) else { return false };
        if kids.len() == 0 {
            return false;
        }
        let Some((_, rest)) = s.slots.split(own) else { return false };
        let Ok((mut cur, _)) = self.kid(s, &kids, rest, 0) else { return false };
        for _ in 0..8 {
            let Ok(Resolved::Side(res)) = self.resolve(cur) else { return false };
            cur = res;
            let node = self.node(cur);
            if let Ok(PNode::Dynamic(_)) = node {
                return true;
            }
            let Ok(PNode::Ref(..)) = node else { return false };
            let Ok(co) = self.own(cur) else { return false };
            let Ok(ck) = self.kids_of(cur) else { return false };
            let Some((_, cr)) = cur.slots.split(co) else { return false };
            let Ok((inner, _)) = self.kid(cur, &ck, cr, 0) else { return false };
            cur = inner;
        }
        false
    }

    /// Skolemizes a clause's own `for<..>` binder (`binder: 0`, `0..binders`) to universal
    /// placeholder origins so higher-ranked trait and projection goals (e.g.
    /// `for<'a> <Self::SolType as SolType>::Token<'a>: TokenSeq<'a>`) normalize and tie through
    /// impls and where-clauses soundly without leaving raw `Reg::Bound { binder: 0, .. }`
    /// outside a binder context. When the subject is a `dyn` object (`&dyn Fn(..)`), reuses
    /// canonical `dyn_placeholder(var)` ordinals so passing the same `&dyn` to multiple calls
    /// does not create conflicting placeholders across calls.
    fn skolemize_side(&mut self, s: Side<'c>, binders: u32) -> Result<Side<'c>, Refused> {
        if binders == 0 {
            return Ok(s);
        }
        let Slots::Sig { col, env } = s.slots else {
            return Ok(s);
        };
        if !col.iter().any(|r| matches!(r, Region::Late { binder: 0, .. })) {
            return Ok(s);
        }
        let use_dyn_ph = self.is_dyn_subject(s);
        let mut ord = 0u32;
        let out = &mut *self.out;
        let new_env = self
            .envs
            .skolemize_clause(env, binders, || {
                let o = if use_dyn_ph { out.dyn_placeholder(ord) } else { out.fresh(Kind::Placeholder) };
                ord += 1;
                o
            })
            .ok_or(self.malformed(s.ty, Bad::StepBound))?;
        Ok(Side { ty: s.ty, slots: Slots::Sig { col, env: new_env } })
    }

    /// Instantiates an assumed higher-ranked clause's own `for<..>` binder (`binder: 0`,
    /// `0..binders`) to fresh existential origins so matching its LHS against a goal binds those
    /// origins and returning its RHS (`ExProj` term) or seeding its supertraits leaves no raw
    /// `Reg::Bound { binder: 0, .. }` outside a binder context.
    fn instantiate_clause_side(&mut self, s: Side<'c>, binders: u32) -> Result<Side<'c>, Refused> {
        if binders == 0 {
            return Ok(s);
        }
        let Slots::Sig { col, env } = s.slots else {
            return Ok(s);
        };
        if !col.iter().any(|r| matches!(r, Region::Late { binder: 0, .. })) {
            return Ok(s);
        }
        let out = &mut *self.out;
        let new_env = self
            .envs
            .skolemize_clause(env, binders, || out.fresh(Kind::Existential))
            .ok_or(self.malformed(s.ty, Bad::StepBound))?;
        Ok(Side { ty: s.ty, slots: Slots::Sig { col, env: new_env } })
    }

    fn proj_of(&mut self, proj: Side<'c>, binders: u32) -> Result<(), Refused> {
        let orig_env = Self::env_of(proj);
        let proj = self.skolemize_side(proj, binders)?;
        let skolem_env = Self::env_of(proj);
        let res = self.proj_of_in(proj);
        if res.is_ok()
            && let (Some(from), Some(to)) = (skolem_env, orig_env)
        {
            self.envs.propagate_bindings(from, to);
        }
        res
    }

    fn proj_of_in(&mut self, proj: Side<'c>) -> Result<(), Refused> {
        let PNode::ExProj { trait_, name, .. } = self.node(proj)? else { return Err(self.malformed(proj.ty, Bad::NotOfKind)) };
        self.fits(proj)?;
        let own = self.own(proj)?;
        let kids = self.kids_of(proj)?;
        let Some(last) = kids.len().checked_sub(1) else { return Err(self.malformed(proj.ty, Bad::NotOfKind)) };
        let (_, args_rest) = proj.slots.split(own).ok_or(self.malformed(proj.ty, Bad::StepBound))?;
        let mut rest = args_rest;
        let mut subject = None;
        let mut term = None;
        for k in 0..kids.len() {
            let (c, r) = self.kid(proj, &kids, rest, k)?;
            rest = r;
            if k == 0 {
                subject = Some(c);
            }
            if k == last {
                term = Some(c);
            }
        }
        let subject = subject.ok_or(self.malformed(proj.ty, Bad::NotOfKind))?;
        let term = term.ok_or(self.malformed(proj.ty, Bad::NotOfKind))?;
        let mut budget = MOST_WALK_STEPS;
        // A ground result alone cannot discharge a projection: its subject
        // or arguments may still require an impl with a 'static header.
        if self.inert(proj, 0, &mut budget)? {
            return Ok(());
        }
        if self.selected.is_zero_slot_builtin_assoc(trait_, name) {
            if self.fits(term)? == SlotCount::ZERO {
                return Ok(());
            }
            if name == blaze_typeck::Name::of("Metadata")
                && let Resolved::Side(subj_res) = self.resolve(subject)?
                && matches!(self.node(subj_res)?, PNode::Dynamic(_))
                && let Resolved::Side(term_res) = self.resolve(term)?
                && matches!(self.node(term_res)?, PNode::Adt(..))
                && self.own(term_res)? == SlotCount::ZERO
                && let Ok(tkids) = self.kids_of(term_res)
                && tkids.len() == 1
                && let Ok((dyn_arg, _)) = self.kid(term_res, &tkids, term_res.slots, 0)
                && let Resolved::Side(dyn_arg) = self.resolve(dyn_arg)?
                && matches!(self.node(dyn_arg)?, PNode::Dynamic(_))
            {
                return self.walk(subj_res, dyn_arg, Variance::In, 1);
            }
        }
        let raw_subject = match self.resolve(subject)? {
            Resolved::Side(s) => s,
            Resolved::Unbound { param, .. } => return Err(self.malformed(subject.ty, Bad::Unconstrained { index: param })),
        };
        let (subject, sub_changed) = self.try_normalize_subject_flag(raw_subject, 0)?;
        self.bound_len = 0;
        self.hr_len = 0;
        // Builtin `FnOnce::Output` on `FnDef`, `FnPtr`, or caller `Closure`.
        if self.selected.is_fn_trait(trait_) && last == 2 {
            let (_, mut prest) = proj.slots.split(own).ok_or(self.malformed(proj.ty, Bad::StepBound))?;
            let (_, r0) = self.kid(proj, &kids, prest, 0)?;
            prest = r0;
            let (args_tuple, _) = self.kid(proj, &kids, prest, 1)?;
            if self.builtin_fn_trait(subject, args_tuple, Some(term), trait_, proj.ty)?.is_some() {
                return Ok(());
            }
        }
        if let Some(norm) = self.try_normalize_non_impl(proj, last, subject, trait_, name)? {
            return self.walk(norm, term, Variance::In, 1);
        }
        if (sub_changed || subject.ty != raw_subject.ty)
            && let Some(norm) = self.try_normalize_non_impl(proj, last, raw_subject, trait_, name)?
        {
            return self.walk(norm, term, Variance::In, 1);
        }
        // Reflexive projection equality (`<T as Tr<A..>>::N == <T as Tr<A..>>::N`, e.g.
        // `P: WriterIn<Buffer = B>` instantiated with `B = P::Buffer`, or
        // `Pool::Transaction::Pooled == <BasicNetworkPrimitives<_, Pool::Transaction::Pooled> as NetworkPrimitives>::PooledTransaction`):
        // normalize `term` first so projections that reduce to the same alias match reflexively,
        // then relate own lifetime slots and `[Self, A..]` invariantly, just as `walk_loop`'s
        // `same_alias` does.
        let term = if let Resolved::Side(term_res) = self.resolve(term)? {
            self.try_normalize_subject(term_res, 0)?
        } else {
            term
        };
        if let Resolved::Side(term_res) = self.resolve(term)?
            && let PNode::Alias { trait_: t2, name: n2, .. } = self.node(term_res)?
            && t2 == trait_
            && n2 == name
            && self.fits(term_res).is_ok()
        {
            let t_own = self.own(term_res)?;
            let tkids = self.kids_of(term_res)?;
            if t_own == own && tkids.len() == last {
                let mut same_args = true;
                for k in 0..last {
                    let p_arg = if k == 0 { Some(subject) } else { self.erased_kid(proj, k) };
                    let t_arg = self.erased_kid(term_res, k);
                    if !matches!((p_arg, t_arg), (Some(pa), Some(ta)) if self.erased_sides(pa, ta)) {
                        same_args = false;
                        break;
                    }
                }
                if same_args {
                    for k in 0..own.get() {
                        let (x, y) = (self.slot(proj, k)?, self.slot(term_res, k)?);
                        self.pair(proj.ty, x, y, Variance::In, Self::env_of(proj), Self::env_of(term_res))?;
                    }
                    let (_, mut prest) = proj.slots.split(own).ok_or(self.malformed(proj.ty, Bad::StepBound))?;
                    let (_, mut trest) = term_res.slots.split(t_own).ok_or(self.malformed(term_res.ty, Bad::StepBound))?;
                    for k in 0..last {
                        let (p_kid, pr) = self.kid(proj, &kids, prest, k)?;
                        let (t_kid, tr) = self.kid(term_res, &tkids, trest, k)?;
                        prest = pr;
                        trest = tr;
                        let p_side = if k == 0 { subject } else { p_kid };
                        self.walk(p_side, t_kid, Variance::In, 1)?;
                    }
                    return Ok(());
                }
            }
        }
        let mut norm_args = [None; MAX_NORM_ARGS];
        if last > 1 {
            let (_, mut rem) = self.kid(proj, &kids, args_rest, 0)?;
            for k in 1..last {
                let (arg, r) = self.kid(proj, &kids, rem, k)?;
                rem = r;
                if let Some(slot) = norm_args.get_mut(k as usize)
                    && let Resolved::Side(arg_s) = self.resolve(arg)?
                {
                    let (n, changed) = self.try_normalize_subject_flag(arg_s, 0)?;
                    if changed {
                        *slot = Some(n);
                    }
                }
            }
        }
        let selected: &'c dyn Selected = self.selected;
        let key = Keyer::new(&*self, AskAt::SubjectKids { subject, of: proj, len: last, norm: norm_args });
        let (head, value) = match key.checked(selected.select_keyed(Ask { trait_, name: Some(name), written: proj.ty }, &key))? {
            Selection::Impl { head, value: Some(value) } => (head, value),
            Selection::Impl { value: None, .. } => return Err(self.malformed(proj.ty, Bad::NoValue)),
            Selection::Not(why) => return Err(Refused::Unselected { item: self.item, node: proj.ty, trait_, name: Some(name), why }),
        };
        let ImplValue { value, gat_lifetimes } = value;
        let env = self.envs.impl_env_gat(head.lifetimes, gat_lifetimes, head.types).ok_or(self.malformed(proj.ty, Bad::StepBound))?;
        let header = Side { ty: head.trait_ref.ty, slots: Slots::Sig { col: head.trait_ref.col, env } };
        let tl = self.own(header)?;
        if tl > own || own.get() - tl.get() != gat_lifetimes {
            return Err(self.malformed(proj.ty, Bad::ColumnLength { want: own, got: tl }));
        }
        self.fits(header)?;
        self.bound_len = 0;
        self.hr_len = 0;
        for k in 0..tl.get() {
            let (x, y) = (self.slot(header, k)?, self.slot(proj, k)?);
            self.pair(proj.ty, x, y, Variance::In, Self::env_of(header), Self::env_of(proj))?;
        }
        for j in 0..gat_lifetimes {
            let r = match self.slot(proj, tl.get() + j)? {
                RegAt::Known(r) => r,
                RegAt::Unbound { env: pe, param } => {
                    let o = self.out.fresh(Kind::Existential);
                    self.envs.bind_reg(pe, param, Reg::Origin(o)).map_err(|w| self.malformed(proj.ty, w))?;
                    Reg::Origin(o)
                }
            };
            self.envs.bind_reg(env, head.lifetimes + j, r).map_err(|w| self.malformed(proj.ty, w))?;
        }
        let hkids = self.kids_of(header)?;
        if last != hkids.len() {
            return Err(self.malformed(proj.ty, Bad::HeaderKids { alias: last, header: hkids.len() }));
        }
        let (_, hrest) = header.slots.split(tl).ok_or(self.malformed(header.ty, Bad::StepBound))?;
        self.walk_header_kids(header, &hkids, hrest, proj, &kids, args_rest, None, true, 1)?;
        self.impl_where(head.imp, trait_, proj.ty, env, head.lifetimes, Some(value.ty))?;
        let norm = Side { ty: value.ty, slots: Slots::Sig { col: value.col, env } };
        self.walk(norm, term, Variance::In, 1)
    }

    /// `T: Trait<A..>` laid subject-first (`ExTrait(Trait, [T, A..])`, a clause column's form):
    /// as [`Walk::tie`], with the subject read off the node.
    fn tie_of(&mut self, trait_ref: Side<'c>, binders: u32) -> Result<(), Refused> {
        let orig_env = Self::env_of(trait_ref);
        let trait_ref = self.skolemize_side(trait_ref, binders)?;
        let skolem_env = Self::env_of(trait_ref);
        let res = self.tie_of_in(trait_ref);
        if res.is_ok()
            && let (Some(from), Some(to)) = (skolem_env, orig_env)
        {
            self.envs.propagate_bindings(from, to);
        }
        res
    }

    fn tie_of_in(&mut self, trait_ref: Side<'c>) -> Result<(), Refused> {
        let PNode::ExTrait(trait_, _) = self.node(trait_ref)? else { return Err(self.malformed(trait_ref.ty, Bad::NotOfKind)) };
        let mut budget = MOST_WALK_STEPS;
        if self.inert(trait_ref, 0, &mut budget)? {
            return Ok(());
        }
        // `F: [const] Destruct`, `T: Sized`: no proof of it relates a region (no impl can be
        // written; the builtin rule reads none), whatever the instance holds.
        let selected: &'c dyn Selected = self.selected;
        if selected.relates_nothing(trait_) {
            return Ok(());
        }
        self.bound_len = 0;
        self.hr_len = 0;
        self.fits(trait_ref)?;
        let own = self.own(trait_ref)?;
        let kids = self.kids_of(trait_ref)?;
        let (_, args_rest) = trait_ref.slots.split(own).ok_or(self.malformed(trait_ref.ty, Bad::StepBound))?;
        let (subject, rest) = self.kid(trait_ref, &kids, args_rest, 0)?;
        let Some(subject) = self.try_prove_or_normalize_subject(subject, trait_ref, true, trait_)? else {
            return Ok(());
        };
        // Normalize any alias trait arguments (`k in 1..kids.len()`) so both the all-inert check
        // and `select_keyed` see concrete normalized types (e.g. `EthApiError: From<M::Err> +
        // From<H::Err>` distinguishes `From<ErrA>` from `From<ErrB>` instead of colliding as
        // `TwoSources`).
        let mut norm_args = [None; MAX_NORM_ARGS];
        let mut norm_ok = true;
        {
            let mut nrest = rest;
            for k in 1..kids.len() {
                let (arg, r) = self.kid(trait_ref, &kids, nrest, k)?;
                nrest = r;
                match self.resolve(arg)? {
                    Resolved::Side(s) => {
                        let (n, changed) = self.try_normalize_subject_flag(s, 0)?;
                        if changed && let Some(slot) = norm_args.get_mut(k as usize) {
                            *slot = Some(n);
                        }
                    }
                    Resolved::Unbound { .. } => norm_ok = false,
                }
            }
        }
        // If normalizing the subject or any alias trait argument yields an all-inert goal
        // (e.g. `usize: Sum<<Map<Iter<'a, _>, C> as Iterator>::Item>` -> `usize: Sum<usize>`),
        // the normalized impls' own where-clauses have already been checked and the goal itself
        // relates no region (so `selected_rows` rightly skipped filing a row for it).
        if own == SlotCount::ZERO && norm_ok {
            let mut b = MOST_WALK_STEPS;
            if self.inert_norm(subject, 0, &mut b)? {
                let mut all_inert = true;
                let mut irest = rest;
                for k in 1..kids.len() {
                    let (raw_arg, r) = self.kid(trait_ref, &kids, irest, k)?;
                    irest = r;
                    let arg = match norm_args.get(k as usize).copied().flatten() {
                        Some(n) => n,
                        None => match self.resolve(raw_arg)? {
                            Resolved::Side(s) => self.try_normalize_subject(s, 0)?,
                            Resolved::Unbound { .. } => {
                                all_inert = false;
                                break;
                            }
                        },
                    };
                    let mut kb = MOST_WALK_STEPS;
                    if !self.inert_norm(arg, 0, &mut kb)? {
                        all_inert = false;
                        break;
                    }
                }
                if all_inert {
                    return Ok(());
                }
            }
        }
        let param_miss = matches!(self.node(subject)?, PNode::Param(_));
        let key = Keyer::new(&*self, AskAt::SubjectKids { subject, of: trait_ref, len: kids.len(), norm: norm_args });
        let head = match key.checked(selected.select_keyed(Ask { trait_, name: None, written: trait_ref.ty }, &key))? {
            Selection::Impl { head, .. } => head,
            Selection::Not(NotSelected::Builtin) if self.nothing_to_tie(trait_ref, 1)? => return Ok(()),
            // GenericSelf also represents an unresolved goal. Only a positive builtin
            // answer or an actual bound (checked above) proves an auto trait.
            Selection::Not(NotSelected::Unanswered | NotSelected::Generic | NotSelected::GenericSelf(_))
                if self.try_prove_reflexive_from(subject, trait_ref, true, trait_)? =>
            {
                return Ok(());
            }
            Selection::Not(NotSelected::Unanswered | NotSelected::Generic | NotSelected::GenericSelf(_)) if param_miss => {
                return Err(Refused::Unselected { item: self.item, node: trait_ref.ty, trait_, name: None, why: NotSelected::NoBound });
            }
            Selection::Not(why) => return Err(Refused::Unselected { item: self.item, node: trait_ref.ty, trait_, name: None, why }),
        };
        let env = self.envs.impl_env(head.lifetimes, head.types).ok_or(self.malformed(trait_ref.ty, Bad::StepBound))?;
        // The header in the clause's own form, subject-first ([`ImplHead::trait_ref`]): child
        // for child, the header's `SelfTy` against the subject.
        let header = Side { ty: head.trait_ref.ty, slots: Slots::Sig { col: head.trait_ref.col, env } };
        self.fits(header)?;
        let tl = self.own(header)?;
        let hkids = self.kids_of(header)?;
        if tl != own || kids.len() != hkids.len() {
            return Err(Refused::Shape { item: self.item, a: header.ty, b: trait_ref.ty, why: ShapeWhy::ImplHeader });
        }
        // The trait's lifetime arguments, invariantly.
        for k in 0..own.get() {
            let (x, y) = (self.slot(header, k)?, self.slot(trait_ref, k)?);
            self.pair(trait_ref.ty, x, y, Variance::In, Self::env_of(header), Self::env_of(trait_ref))?;
        }
        let (_, hrest) = header.slots.split(tl).ok_or(self.malformed(header.ty, Bad::StepBound))?;
        self.walk_header_kids(header, &hkids, hrest, trait_ref, &kids, args_rest, Some(subject), true, 1)?;
        self.impl_where(head.imp, trait_, trait_ref.ty, env, head.lifetimes, None)
    }

    // ---- Non-impl proofs: builtin Fn*, owner bounds + supertraits, Dynamic, Opaque, Alias ----

    /// Prove the item's own predicates in the same environment as its signature.
    fn fn_def_where(
        &mut self,
        where_: crate::inst::ImplWhere<'c>,
        params: &[(Region, Region)],
        item: ItemKey,
        node: PTy,
        env: EnvId,
    ) -> Result<(), Refused> {
        let declared = self.param_index(where_.params);
        for &(long, short) in params {
            if declared.as_slice().binary_search(&(long, short)).is_err() {
                let l = self.known_in(env, long, node)?;
                let s = self.known_in(env, short, node)?;
                self.outlives(node, l, s)?;
            }
        }
        self.scoped_where(where_, item, node, env, None)
    }

    /// Builtin `Fn` / `FnMut` / `FnOnce` proof for a `FnPtr`, caller `Closure`, or `FnDef`
    /// (including through `&` / `&mut` reference wrappers per `core::ops::function`'s blanket
    /// impls for `&F` and `&mut F`). Relates `args_tuple` against the callable's inputs (and
    /// `want_output` against its output, when called from `proj_of`), returning the callable's
    /// output side on match.
    fn builtin_fn_trait(
        &mut self,
        subject: Side<'c>,
        args_tuple: Side<'c>,
        want_output: Option<Side<'c>>,
        trait_: ItemKey,
        node: PTy,
    ) -> Result<Option<Side<'c>>, Refused> {
        let args_tuple = match self.resolve(args_tuple)? {
            Resolved::Side(s) => s,
            Resolved::Unbound { param, .. } => return Err(self.malformed(args_tuple.ty, Bad::Unconstrained { index: param })),
        };
        let PNode::Tuple(_) = self.node(args_tuple)? else { return Ok(None) };
        self.fits(args_tuple)?;
        let akids = self.kids_of(args_tuple)?;
        // Peel `&` / `&mut` layers (`impl FnOnce/FnMut/Fn for &F`, `impl FnOnce/FnMut for &mut F`
        // forward `Output = F::Output` with no extra lifetime constraint on the reference itself;
        // well-formedness of `&'r F` is enforced by `wf` and outlives by `components`).
        let mut subject = subject;
        let mut depth = 0;
        loop {
            self.step(subject.ty, depth)?;
            subject = match self.resolve(subject)? {
                Resolved::Side(s) => s,
                Resolved::Unbound { param, .. } => return Err(self.malformed(subject.ty, Bad::Unconstrained { index: param })),
            };
            let PNode::Ref(_, _) = self.node(subject)? else { break };
            self.fits(subject)?;
            let own = self.own(subject)?;
            let kids = self.kids_of(subject)?;
            if kids.len() != 1 {
                return Err(self.malformed(subject.ty, Bad::NotOfKind));
            }
            let (_, rest) = subject.slots.split(own).ok_or(self.malformed(subject.ty, Bad::StepBound))?;
            let (inner, _) = self.kid(subject, &kids, rest, 0)?;
            subject = inner;
            depth += 1;
        }
        match self.node(subject)? {
            PNode::FnPtr(..) => self.relate_fn_ptr_sig(subject, args_tuple, &akids, want_output, Variance::Co),
            PNode::Closure { owner, ordinal, .. } if owner == self.owner.item() => {
                let owner_ref: &'c dyn Owner = self.owner;
                let Some(csig) = owner_ref.closure_sig(ordinal) else { return Ok(None) };
                let cenv = self.envs.impl_env(csig.nsig, 0).ok_or(self.malformed(node, Bad::StepBound))?;
                for j in 0..csig.nsig {
                    match self.slot(subject, csig.ncap + j)? {
                        RegAt::Known(r) => self.envs.bind_reg(cenv, j, r).map_err(|w| self.malformed(node, w))?,
                        RegAt::Unbound { param, .. } => return Err(self.malformed(node, Bad::Unconstrained { index: param })),
                    }
                }
                let sig_side = Side { ty: csig.sig_ty, slots: Slots::CallerEnv { col: csig.col, env: cenv } };
                // The closure implements Fn<Args> for its inferred argument tuple.
                // Equate that tuple with the trait argument. For &'s T this lets
                // the goal's T: 's discharge the corresponding requirement on
                // the closure input, even when T itself has covariant slots.
                self.relate_fn_ptr_sig(sig_side, args_tuple, &akids, want_output, Variance::In)
            }
            PNode::FnDef(fn_item, _) => {
                let selected: &'c dyn Selected = self.selected;
                // `Builtin`: the selector offers no fn item signatures (the trait's provided
                // body), and another route proves the bound or refuses it. Any other answer is
                // the signature or its where-clauses not read: refused by name, never proven
                // without the fn's own outlives bounds.
                let (params, sig_col, where_) = match selected.fn_def_sig(fn_item) {
                    Ok(sig) => sig,
                    Err(NotSelected::Builtin) => return Ok(None),
                    Err(why) => return Err(Refused::Unselected { item: self.item, node, trait_, name: None, why }),
                };
                self.fits(subject)?;
                let sub_own = self.own(subject)?;
                let sub_kids = self.kids_of(subject)?;
                let (_, mut srest) = subject.slots.split(sub_own).ok_or(self.malformed(subject.ty, Bad::StepBound))?;
                let fn_env = self.envs.impl_env(params.count(), sub_kids.len()).ok_or(self.malformed(node, Bad::StepBound))?;
                for k in 0..sub_kids.len() {
                    let (kid, r) = self.kid(subject, &sub_kids, srest, k)?;
                    srest = r;
                    self.envs.bind_type(fn_env, k, kid).map_err(|w| self.malformed(node, w))?;
                }
                let mut fn_existentials = [Origin(0); MOST_BOUND_PAIRS];
                let mut fn_ex_len = 0usize;
                let mut early = 0u32;
                for i in 0..params.count() {
                    let is_late = params.is_late(i).map_err(|_| self.malformed(node, Bad::LifetimePast { index: i }))?;
                    // Portable FnDef columns have zero own slots (region_arity).
                    // A body column can supply early arguments; otherwise this
                    // instantiation must solve them together with the predicates.
                    if !is_late && sub_own != SlotCount::ZERO {
                        match self.slot(subject, early)? {
                            RegAt::Known(r) => self.envs.bind_reg(fn_env, i, r).map_err(|w| self.malformed(node, w))?,
                            RegAt::Unbound { param, .. } => return Err(self.malformed(node, Bad::Unconstrained { index: param })),
                        }
                        early += 1;
                    } else {
                        let o = self.out.fresh(Kind::Existential);
                        if fn_ex_len < fn_existentials.len() {
                            fn_existentials[fn_ex_len] = o;
                            fn_ex_len += 1;
                        }
                        self.envs.bind_reg(fn_env, i, Reg::Origin(o)).map_err(|w| self.malformed(node, w))?;
                    }
                }
                if early != sub_own.get() {
                    return Err(self.malformed(node, Bad::LifetimeArgs { want: early, got: sub_own.get() }));
                }
                let sig_root = sig_col.ty();
                let sig_side = Side { ty: sig_root, slots: Slots::Sig { col: sig_col.as_slice(), env: fn_env } };
                if !matches!(self.node(sig_side)?, PNode::FnPtr(..)) {
                    return Err(self.malformed(sig_root, Bad::NotOfKind));
                }
                self.fits(sig_side)?;
                let skids = self.kids_of(sig_side)?;
                let Some(n_in) = skids.len().checked_sub(1) else { return Ok(None) };
                if n_in != akids.len() {
                    return Ok(None);
                }
                let saved_log = (
                    self.outlives_mode,
                    self.resolve_hr_in_wf,
                    self.no_bound_pair,
                    self.outlives_log,
                    self.outlives_log_len,
                    self.outlives_log_overflow,
                );
                let result = (|| -> Result<Option<Side<'c>>, Refused> {
                    self.outlives_mode = OutlivesMode::EmitAndRecord;
                    self.no_bound_pair = true;
                    self.outlives_log_len = 0;
                    self.outlives_log_overflow = false;
                    let mut arest = args_tuple.slots;
                    let mut fn_rest = sig_side.slots;
                    for k in 0..n_in {
                        let (arg, ar) = self.kid(args_tuple, &akids, arest, k)?;
                        let (fin, fr) = self.kid(sig_side, &skids, fn_rest, k)?;
                        arest = ar;
                        fn_rest = fr;
                        self.walk_with_binder(arg, fin, Variance::Co, BinderCtx::FnPtr(Variance::Contra), 1)?;
                    }
                    let (fn_out, _) = self.kid(sig_side, &skids, fn_rest, n_in)?;
                    if let Some(term) = want_output {
                        // Associated-type equality `<F as FnOnce<Args>>::Output == term` is
                        // invariant, matching `proj_of`: `Co` would drop `term: fn_out` and let
                        // callers write a shorter reference through `&mut F::Output`.
                        self.walk_with_binder(fn_out, term, Variance::In, BinderCtx::FnPtr(Variance::Co), 1)?;
                    }
                    let e_arg = self.outlives_log;
                    let e_arg_len = self.outlives_log_len;

                    // Only the inputs are supplied by the caller. Assuming the requested
                    // output is well formed would let a result justify its own bounds.
                    self.outlives_mode = OutlivesMode::RecordOnly;
                    self.resolve_hr_in_wf = true;
                    self.outlives_log_len = 0;
                    self.outlives_log_overflow = false;
                    self.wf(args_tuple, 1)?;
                    let a_goal = self.outlives_log;
                    let a_goal_len = self.outlives_log_len;

                    // Collect the required implied bounds of the item's signature.
                    self.outlives_log_len = 0;
                    self.outlives_log_overflow = false;
                    let mut fn_wf_rest = sig_side.slots;
                    for k in 0..n_in {
                        let (fin, fr) = self.kid(sig_side, &skids, fn_wf_rest, k)?;
                        fn_wf_rest = fr;
                        self.wf(fin, 1)?;
                    }
                    self.wf(fn_out, 1)?;
                    let r_fn = self.outlives_log;
                    let r_fn_len = self.outlives_log_len;
                    let r_fn_overflow = self.outlives_log_overflow;

                    self.outlives_mode = OutlivesMode::Emit;
                    if r_fn_overflow {
                        // Overflow fallback: conservatively emit all required bounds directly.
                        let mut fn_wf_rest2 = sig_side.slots;
                        for k in 0..n_in {
                            let (fin, fr) = self.kid(sig_side, &skids, fn_wf_rest2, k)?;
                            fn_wf_rest2 = fr;
                            self.wf(fin, 1)?;
                        }
                        self.wf(fn_out, 1)?;
                    } else {
                        self.emit_undischarged_fn_bounds(
                            &r_fn[..r_fn_len],
                            &fn_existentials[..fn_ex_len],
                            &e_arg[..e_arg_len],
                            &a_goal[..a_goal_len],
                            false,
                        );
                    }
                    // The item's explicit predicates are obligations. Check them once,
                    // after leaving RecordOnly and consuming the signature's WF log.
                    self.resolve_hr_in_wf = false;
                    self.no_bound_pair = false;
                    self.fn_def_where(where_, params.outlives(), fn_item, node, fn_env)?;
                    Ok(Some(fn_out))
                })();
                (
                    self.outlives_mode,
                    self.resolve_hr_in_wf,
                    self.no_bound_pair,
                    self.outlives_log,
                    self.outlives_log_len,
                    self.outlives_log_overflow,
                ) = saved_log;
                result
            }
            PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_) | PNode::Str | PNode::Never
            | PNode::Tuple(_) | PNode::Record(..) | PNode::Union(_) | PNode::Ref(..) | PNode::OutRef(_) | PNode::Ptr(..)
            | PNode::Array(..) | PNode::Slice(_) | PNode::Pat(..) | PNode::Adt(..) | PNode::Closure { .. } | PNode::Future(..)
            | PNode::Coroutine { .. } | PNode::Param(_) | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer | PNode::Error
            | PNode::ConstValue { .. } | PNode::ConstParam(_) | PNode::Dynamic(_) | PNode::ExTrait(..)
            | PNode::ExProj { .. } | PNode::ExAuto(_) | PNode::Foreign(_) => Ok(None),
        }
    }

    fn relate_fn_ptr_sig(
        &mut self,
        fn_ptr: Side<'c>,
        args_tuple: Side<'c>,
        akids: &Kids<'c>,
        want_output: Option<Side<'c>>,
        input_variance: Variance,
    ) -> Result<Option<Side<'c>>, Refused> {
        self.fits(fn_ptr)?;
        let fkids = self.kids_of(fn_ptr)?;
        let Some(n_in) = fkids.len().checked_sub(1) else { return Ok(None) };
        if n_in != akids.len() {
            return Ok(None);
        }
        let saved_log = (
            self.outlives_mode,
            self.resolve_hr_in_wf,
            self.no_bound_pair,
            self.outlives_log,
            self.outlives_log_len,
            self.outlives_log_overflow,
        );
        let hr_before = self.hr_len;
        let result = (|| -> Result<Option<Side<'c>>, Refused> {
            self.outlives_mode = OutlivesMode::EmitAndRecord;
            self.no_bound_pair = true;
            self.outlives_log_len = 0;
            self.outlives_log_overflow = false;
            let mut arest = args_tuple.slots;
            let mut frest = fn_ptr.slots;
            for k in 0..n_in {
                let (arg, ar) = self.kid(args_tuple, akids, arest, k)?;
                let (fin, fr) = self.kid(fn_ptr, &fkids, frest, k)?;
                arest = ar;
                frest = fr;
                self.walk_with_binder(arg, fin, input_variance, BinderCtx::FnPtr(Variance::Contra), 1)?;
            }
            let (fn_out, _) = self.kid(fn_ptr, &fkids, frest, n_in)?;
            if let Some(term) = want_output {
                // Associated-type equality `<F as FnOnce<Args>>::Output == term` is invariant.
                self.walk_with_binder(fn_out, term, Variance::In, BinderCtx::FnPtr(Variance::Co), 1)?;
            }
            let e_arg = self.outlives_log;
            let e_arg_len = self.outlives_log_len;

            let mut fn_existentials = [Origin(0); MOST_BOUND_PAIRS];
            let mut fn_ex_len = 0usize;
            if let Some(added) = self.hr.get(hr_before..self.hr_len) {
                for &(_, o, kind) in added.iter().flatten() {
                    if kind == Kind::Existential && fn_ex_len < fn_existentials.len() {
                        fn_existentials[fn_ex_len] = o;
                        fn_ex_len += 1;
                    }
                }
            }

            // As for FnDef, only the inputs supply assumptions.
            self.outlives_mode = OutlivesMode::RecordOnly;
            self.resolve_hr_in_wf = true;
            self.outlives_log_len = 0;
            self.outlives_log_overflow = false;
            self.wf(args_tuple, 1)?;
            let a_goal = self.outlives_log;
            let a_goal_len = self.outlives_log_len;

            // Collect required implied bounds from `fn_ptr`'s own inputs and output.
            self.outlives_log_len = 0;
            self.outlives_log_overflow = false;
            let mut f_wf_rest = fn_ptr.slots;
            for k in 0..n_in {
                let (fin, fr) = self.kid(fn_ptr, &fkids, f_wf_rest, k)?;
                f_wf_rest = fr;
                self.wf(fin, 1)?;
            }
            self.wf(fn_out, 1)?;
            let r_fn = self.outlives_log;
            let r_fn_len = self.outlives_log_len;
            let r_fn_overflow = self.outlives_log_overflow;

            self.outlives_mode = OutlivesMode::Emit;
            if r_fn_overflow {
                let mut f_wf_rest2 = fn_ptr.slots;
                for k in 0..n_in {
                    let (fin, fr) = self.kid(fn_ptr, &fkids, f_wf_rest2, k)?;
                    f_wf_rest2 = fr;
                    self.wf(fin, 1)?;
                }
                self.wf(fn_out, 1)?;
            } else {
                self.emit_undischarged_fn_bounds(
                    &r_fn[..r_fn_len],
                    &fn_existentials[..fn_ex_len],
                    &e_arg[..e_arg_len],
                    &a_goal[..a_goal_len],
                    input_variance == Variance::In,
                );
            }
            Ok(Some(fn_out))
        })();
        (
            self.outlives_mode,
            self.resolve_hr_in_wf,
            self.no_bound_pair,
            self.outlives_log,
            self.outlives_log_len,
            self.outlives_log_overflow,
        ) = saved_log;
        result
    }

    /// Emits each required `Fn*` signature outlives bound `(long, short)` in `required` that is
    /// not already implied by the goal's own well-formedness (`a_goal`) composed with the
    /// argument/return subtyping constraints (`e_arg`). Prevents `rust-lang/rust#25860` without
    /// polluting the enclosing body's global `known` table.
    fn emit_undischarged_fn_bounds(
        &mut self,
        required: &[(At, At)],
        fn_existentials: &[Origin],
        e_arg: &[(At, At)],
        a_goal: &[(At, At)],
        closure: bool,
    ) {
        for &(long, short) in required {
            if Self::reaches_in_graph(long, short, e_arg, a_goal) {
                continue;
            }
            // Supply a real witness instead of assuming an existential can be
            // enlarged to the meet of its incoming edges. For a fresh lifetime
            // with a unique upper bound, commit to equality by emitting the
            // missing reverse edge. Every other requirement on the variable
            // (including lower bounds and where clauses) sees that choice.
            let fresh = |r| matches!(r, At::O(o) if fn_existentials.contains(&o));
            let mut witness = None;
            if fresh(long) {
                for &(upper, target) in e_arg {
                    if target == long && upper != long {
                        if witness.is_some_and(|prev| prev != upper) {
                            witness = None;
                            break;
                        }
                        witness = Some(upper);
                    }
                }
            } else if closure && fresh(short) {
                // A closure may have separate input/output slots for T in
                // Fn(&'s mut T) -> &'s mut T. Given input: call (goal WF)
                // and call == short (emitted), output: input suffices.
                for &(upper, call) in a_goal {
                    if e_arg.contains(&(call, short)) && e_arg.contains(&(short, call)) {
                        if witness.is_some_and(|prev| prev != upper) {
                            witness = None;
                            break;
                        }
                        witness = Some(upper);
                    }
                }
            }
            // Rewrite only with a path from the chosen witness to the
            // original target. No required edge participates in this proof.
            let target = witness.filter(|&u| Self::reaches_in_graph(u, short, e_arg, a_goal)).unwrap_or(short);
            self.emit_at_outlives(long, target);
        }
    }

    /// Reachability uses only emitted edges and the input's local assumptions.
    /// At most one new vertex per edge, plus the start. Enqueue each once.
    fn reaches_in_graph(src: At, dst: At, e_arg: &[(At, At)], a_goal: &[(At, At)]) -> bool {
        let mut queue = [At::Static; 2 * MOST_FN_IMPLIED_EDGES + 1];
        queue[0] = src;
        let mut len = 1;
        let mut pos = 0;
        while pos < len {
            let cur = queue[pos];
            if cur == dst || cur == At::Static {
                return true;
            }
            pos += 1;
            for &(u, v) in e_arg.iter().chain(a_goal.iter()) {
                if u == cur && !queue[..len].contains(&v) {
                    queue[len] = v;
                    len += 1;
                }
            }
        }
        false
    }

    /// Match a subject-first `ExTrait(ct, [c_self, c_args..])` clause against `subject: trait_ref`
    /// (`has_subject`: whether `trait_ref` includes `subject` as child 0).
    /// Whether a clause's `Self` argument (`kid 0`) matches `subject` erased, allowing a
    /// top-level forwarding alias on `clause` (e.g. `<RpcNodeCoreFor<N> as RpcNodeCore>::Evm`
    /// normalized via caller's `where RpcNodeCoreFor<N>: RpcNodeCore<Evm = N::Evm>`) to match
    /// `subject` (`<N as FullNodeComponents>::Evm`) without relaxing `erased_sides_norm`'s `d > 0`
    /// guard for `walk_loop`'s `same_alias`.
    fn match_clause_self(&mut self, clause: Side<'c>, c_own: SlotCount, ckids: &Kids<'c>, subject: Side<'c>) -> Result<bool, Refused> {
        let Some(c_self) = self.erased_kid(clause, 0) else { return Ok(false) };
        if self.erased_sides(c_self, subject) {
            return Ok(true);
        }
        if self.erased_norm_depth == 0
            && let Some((_, crest)) = clause.slots.split(c_own)
            && let Ok((c0, _)) = self.kid(clause, ckids, crest, 0)
            && let Ok(Resolved::Side(c0)) = self.resolve(c0)
            && matches!(self.node(c0), Ok(PNode::Alias { .. }))
            && self.fits(c0).is_ok()
        {
            let env_mark = self.envs.len();
            let saved_budget = self.budget;
            let seen_mark = self.impl_seen.len();
            let norm = self.try_normalize_subject_flag(c0, 0);
            let matched = matches!(norm, Ok((c_norm, true)) if self.erased_sides(c_norm, subject));
            self.impl_seen.truncate(seen_mark);
            self.truncate_envs(env_mark);
            self.budget = saved_budget.saturating_sub(1);
            // A clause's alias that is not rigid and still could not be normalized: refused
            // by name, never taken as "this clause is not about the subject".
            norm?;
            if matched {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn match_trait_clause(&mut self, clause: Side<'c>, binders: u32, subject: Side<'c>, trait_ref: Side<'c>, has_subject: bool, allow_alias: bool) -> Result<bool, Refused> {
        let (Ok(PNode::ExTrait(ct, _)), Ok(PNode::ExTrait(wt, _) | PNode::ExAuto(wt))) = (self.node(clause), self.node(trait_ref)) else {
            return Ok(false);
        };
        if ct != wt {
            return Ok(false);
        }
        if self.fits(clause).is_err() {
            return Ok(false);
        }
        let (c_own, w_own) = (self.own(clause)?, self.own(trait_ref)?);
        let (ckids, wkids) = (self.kids_of(clause)?, self.kids_of(trait_ref)?);
        let non_self = if has_subject { wkids.len().saturating_sub(1) } else { wkids.len() };
        if c_own != w_own || ckids.len() != non_self + 1 {
            return Ok(false);
        }
        if !self.match_clause_self(clause, c_own, &ckids, subject)? {
            return Ok(false);
        }
        let w_off = u32::from(has_subject);
        if non_self > 0 {
            let Some((_, crest0)) = clause.slots.split(c_own) else { return Ok(false) };
            let Ok((_, mut crest)) = self.kid(clause, &ckids, crest0, 0) else { return Ok(false) };
            let Some((_, mut wrest)) = trait_ref.slots.split(w_own) else { return Ok(false) };
            if has_subject {
                let Ok((_, wr)) = self.kid(trait_ref, &wkids, wrest, 0) else { return Ok(false) };
                wrest = wr;
            }
            for k in 0..non_self {
                let (Ok((ca, cr)), Ok((wa, wr))) = (
                    self.kid(clause, &ckids, crest, k + 1),
                    self.kid(trait_ref, &wkids, wrest, k + w_off),
                ) else {
                    return Ok(false);
                };
                crest = cr;
                wrest = wr;
                if !self.match_clause_arg(ca, wa, allow_alias) {
                    return Ok(false);
                }
            }
        }
        let clause = self.instantiate_clause_side(clause, binders)?;
        let saved_bv = self.binder_v;
        self.binder_v = BinderCtx::Clause;
        for k in 0..w_own.get() {
            let (x, y) = (self.slot(clause, k)?, self.slot(trait_ref, k)?);
            if let Err(e) = self.pair(trait_ref.ty, x, y, Variance::In, Self::env_of(clause), Self::env_of(trait_ref)) {
                self.binder_v = saved_bv;
                return Err(e);
            }
        }
        self.binder_v = saved_bv;
        let (_, crest) = clause.slots.split(c_own).ok_or(self.malformed(clause.ty, Bad::StepBound))?;
        let (c0, mut crest) = self.kid(clause, &ckids, crest, 0)?;
        self.walk_with_binder(c0, subject, Variance::In, BinderCtx::Clause, 1)?;
        let (_, mut wrest) = trait_ref.slots.split(w_own).ok_or(self.malformed(trait_ref.ty, Bad::StepBound))?;
        if has_subject {
            let (_, wr) = self.kid(trait_ref, &wkids, wrest, 0)?;
            wrest = wr;
        }
        for k in 0..non_self {
            let (c, cr) = self.kid(clause, &ckids, crest, k + 1)?;
            let (w, wr) = self.kid(trait_ref, &wkids, wrest, k + w_off)?;
            crest = cr;
            wrest = wr;
            self.walk_with_binder(c, w, Variance::In, BinderCtx::Clause, 1)?;
        }
        Ok(true)
    }

    /// Match a subject-less `ExTrait(ct, [c_args..])` (from `PNode::Dynamic`) against `trait_ref`.
    fn match_trait_no_self(&mut self, pred: Side<'c>, trait_ref: Side<'c>, has_subject: bool, allow_alias: bool) -> Result<bool, Refused> {
        let (Ok(PNode::ExTrait(ct, _)), Ok(PNode::ExTrait(wt, _) | PNode::ExAuto(wt))) = (self.node(pred), self.node(trait_ref)) else {
            return Ok(false);
        };
        if ct != wt || self.fits(pred).is_err() {
            return Ok(false);
        }
        let (p_own, w_own) = (self.own(pred)?, self.own(trait_ref)?);
        let (pkids, wkids) = (self.kids_of(pred)?, self.kids_of(trait_ref)?);
        let non_self = if has_subject { wkids.len().saturating_sub(1) } else { wkids.len() };
        if p_own != w_own || pkids.len() != non_self {
            return Ok(false);
        }
        let w_off = u32::from(has_subject);
        if non_self > 0 {
            let Some((_, mut prest)) = pred.slots.split(p_own) else { return Ok(false) };
            let Some((_, mut wrest)) = trait_ref.slots.split(w_own) else { return Ok(false) };
            if has_subject {
                let Ok((_, wr)) = self.kid(trait_ref, &wkids, wrest, 0) else { return Ok(false) };
                wrest = wr;
            }
            for k in 0..non_self {
                let (Ok((pa, pr)), Ok((wa, wr))) = (
                    self.kid(pred, &pkids, prest, k),
                    self.kid(trait_ref, &wkids, wrest, k + w_off),
                ) else {
                    return Ok(false);
                };
                prest = pr;
                wrest = wr;
                if !self.match_clause_arg(pa, wa, allow_alias) {
                    return Ok(false);
                }
            }
        }
        for k in 0..w_own.get() {
            let (x, y) = (self.slot(pred, k)?, self.slot(trait_ref, k)?);
            self.pair(trait_ref.ty, x, y, Variance::In, Self::env_of(pred), Self::env_of(trait_ref))?;
        }
        let (_, mut prest) = pred.slots.split(p_own).ok_or(self.malformed(pred.ty, Bad::StepBound))?;
        let (_, mut wrest) = trait_ref.slots.split(w_own).ok_or(self.malformed(trait_ref.ty, Bad::StepBound))?;
        if has_subject {
            let (_, wr) = self.kid(trait_ref, &wkids, wrest, 0)?;
            wrest = wr;
        }
        for k in 0..non_self {
            let (p, pr) = self.kid(pred, &pkids, prest, k)?;
            let (w, wr) = self.kid(trait_ref, &wkids, wrest, k + w_off)?;
            prest = pr;
            wrest = wr;
            self.walk_with_binder(p, w, Variance::In, BinderCtx::Clause, 1)?;
        }
        Ok(true)
    }

    /// Match a subject-first `ExProj { trait_, name, [c_self, c_args..], term }` clause against
    /// `want` (an `Alias` or `ExProj` with `want_arg_count` arguments `[Self, A..]`) using its
    /// already-normalized `subject` for argument `0`, returning the clause's `term` side on match.
    fn match_proj_clause(
        &mut self,
        clause: Side<'c>,
        binders: u32,
        subject: Side<'c>,
        want: Side<'c>,
        want_arg_count: u32,
        want_trait: ItemKey,
        want_name: blaze_typeck::Name,
        allow_alias: bool,
    ) -> Result<Option<Side<'c>>, Refused> {
        let Ok(PNode::ExProj { trait_: ct, name: cn, .. }) = self.node(clause) else { return Ok(None) };
        if ct != want_trait || cn != want_name || self.fits(clause).is_err() {
            return Ok(None);
        }
        let (c_own, w_own) = (self.own(clause)?, self.own(want)?);
        let (ckids, wkids) = (self.kids_of(clause)?, self.kids_of(want)?);
        if c_own != w_own || ckids.len() != want_arg_count + 1 {
            return Ok(None);
        }
        if want_arg_count > 0 {
            if !self.match_clause_self(clause, c_own, &ckids, subject)? {
                return Ok(None);
            }
            if want_arg_count > 1 {
                let Some((_, crest0)) = clause.slots.split(c_own) else { return Ok(None) };
                let Ok((_, mut crest)) = self.kid(clause, &ckids, crest0, 0) else { return Ok(None) };
                let Some((_, wrest0)) = want.slots.split(w_own) else { return Ok(None) };
                let Ok((_, mut wrest)) = self.kid(want, &wkids, wrest0, 0) else { return Ok(None) };
                for k in 1..want_arg_count {
                    let (Ok((ca, cr)), Ok((wa, wr))) = (
                        self.kid(clause, &ckids, crest, k),
                        self.kid(want, &wkids, wrest, k),
                    ) else {
                        return Ok(None);
                    };
                    crest = cr;
                    wrest = wr;
                    if !self.match_clause_arg(ca, wa, allow_alias) {
                        return Ok(None);
                    }
                }
            }
        }
        let clause = self.instantiate_clause_side(clause, binders)?;
        let saved_bv = self.binder_v;
        self.binder_v = BinderCtx::Clause;
        for k in 0..w_own.get() {
            let (x, y) = (self.slot(clause, k)?, self.slot(want, k)?);
            if let Err(e) = self.pair(want.ty, x, y, Variance::In, Self::env_of(clause), Self::env_of(want)) {
                self.binder_v = saved_bv;
                return Err(e);
            }
        }
        self.binder_v = saved_bv;
        let (_, mut crest) = clause.slots.split(c_own).ok_or(self.malformed(clause.ty, Bad::StepBound))?;
        let (_, mut wrest) = want.slots.split(w_own).ok_or(self.malformed(want.ty, Bad::StepBound))?;
        for k in 0..want_arg_count {
            let (c, cr) = self.kid(clause, &ckids, crest, k)?;
            let (w, wr) = self.kid(want, &wkids, wrest, k)?;
            crest = cr;
            wrest = wr;
            let rhs = if k == 0 { subject } else { w };
            self.walk_with_binder(c, rhs, Variance::In, BinderCtx::Clause, 1)?;
        }
        let (term, _) = self.kid(clause, &ckids, crest, want_arg_count)?;
        Ok(Some(term))
    }

    /// Build a trait's environment from a proven `seed_trait` (`ExTrait(seed_tr, ..)`), binding
    /// its lifetime params from `seed_trait`'s own slots and `Param(0..)` from `[seed_self, args..]`.
    fn trait_env_from_seed(&mut self, seed_tr: ItemKey, seed_self: Side<'c>, seed_trait: Side<'c>, seed_has_self: bool) -> Result<Option<(EnvId, &'c [blaze_typeck::region_facts::ClauseView<'c>])>, Refused> {
        let selected: &'c dyn Selected = self.selected;
        let Some((tr_lts, views)) = selected.trait_clauses(seed_tr)?? else { return Ok(None) };
        if views.is_empty() || self.fits(seed_trait).is_err() {
            return Ok(None);
        }
        Ok(self.bind_trait_seed(tr_lts, seed_self, seed_trait, seed_has_self)?.map(|env| (env, views)))
    }

    fn bind_trait_seed(&mut self, tr_lts: u32, seed_self: Side<'c>, seed_trait: Side<'c>, seed_has_self: bool) -> Result<Option<EnvId>, Refused> {
        let own = self.own(seed_trait)?;
        let kids = self.kids_of(seed_trait)?;
        let n_types = if seed_has_self { kids.len() } else { kids.len() + 1 };
        // An alias carries the trait's arguments followed by the GAT's.
        // Bind actual slots only. A missing argument cannot be supplied by
        // an unconstrained existential when deriving assumed bounds.
        let Some(gat) = own.get().checked_sub(tr_lts) else { return Ok(None) };
        if gat != 0 && !matches!(self.node(seed_trait)?, PNode::Alias { .. }) {
            return Ok(None);
        }
        let mark = self.envs.len();
        let tenv = self.envs.impl_env_gat(tr_lts, gat, n_types).ok_or(self.malformed(seed_trait.ty, Bad::StepBound))?;
        for k in 0..own.get() {
            let RegAt::Known(r) = self.slot(seed_trait, k)? else {
                self.truncate_envs(mark);
                return Ok(None);
            };
            self.envs.bind_reg(tenv, k, r).map_err(|why| self.malformed(seed_trait.ty, why))?;
        }
        let (_, mut rest) = seed_trait.slots.split(own).ok_or(self.malformed(seed_trait.ty, Bad::StepBound))?;
        if seed_has_self {
            for k in 0..kids.len() {
                let (c, r) = self.kid(seed_trait, &kids, rest, k)?;
                rest = r;
                self.envs.bind_type(tenv, k, c).map_err(|why| self.malformed(seed_trait.ty, why))?;
            }
        } else {
            self.envs.bind_type(tenv, 0, seed_self).map_err(|why| self.malformed(seed_trait.ty, why))?;
            for k in 0..kids.len() {
                let (c, r) = self.kid(seed_trait, &kids, rest, k)?;
                rest = r;
                self.envs.bind_type(tenv, k + 1, c).map_err(|why| self.malformed(seed_trait.ty, why))?;
            }
        }
        Ok(Some(tenv))
    }

    /// Deterministic 64-bit region-erased structural hash of `s` (following `self.resolve()`).
    /// Used in `ElabKey` so supertrait elaboration deduplicates diamond paths without conflating
    /// distinct instantiations of the same trait (e.g. `ScalarMul<Self::Scalar>` vs
    /// `for<'r> ScalarMul<&'r Self::Scalar>` in `group`) and without retaining `EnvId`s past
    /// `truncate_envs`.
    fn erased_side_hash(&self, s: Side<'c>) -> u64 {
        let mut h: u64 = 0xcbf29ce484222325;
        let mix = |h: &mut u64, x: u64| {
            *h ^= x;
            *h = h.wrapping_mul(0x100000001b3);
        };
        let mix_u128 = |h: &mut u64, v: u128| {
            let b = v.to_le_bytes();
            mix(h, u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]));
            mix(h, u64::from_le_bytes([b[8], b[9], b[10], b[11], b[12], b[13], b[14], b[15]]));
        };
        let mix_key = |h: &mut u64, k: ItemKey| mix_u128(h, k.0);
        let mut stack: [Option<Side<'c>>; 64] = [None; 64];
        if let Some(slot) = stack.get_mut(0) {
            *slot = Some(s);
        }
        let mut sp = 1usize;
        let mut steps = 0u32;
        while let Some(top) = sp.checked_sub(1) {
            sp = top;
            steps += 1;
            if steps > 64 {
                mix(&mut h, 0xff);
                break;
            }
            let Some(cur) = stack.get(top).copied().flatten() else { continue };
            let cur = match self.resolve(cur) {
                Ok(Resolved::Side(r)) => r,
                Ok(Resolved::Unbound { param, .. }) => {
                    mix(&mut h, 0xfe);
                    mix(&mut h, u64::from(param));
                    continue;
                }
                Err(_) => {
                    mix(&mut h, 0xfd);
                    continue;
                }
            };
            let Ok(node) = self.node(cur) else {
                mix(&mut h, 0xfc);
                continue;
            };
            match node {
                PNode::Bool => mix(&mut h, 1),
                PNode::Char => mix(&mut h, 2),
                PNode::Str => mix(&mut h, 3),
                PNode::Never => mix(&mut h, 4),
                PNode::Error => mix(&mut h, 5),
                PNode::Infer => mix(&mut h, 6),
                PNode::Int(i) => {
                    mix(&mut h, 7);
                    let tag = match i {
                        IntTy::Isize => 0u64,
                        IntTy::I8 => 1,
                        IntTy::I16 => 2,
                        IntTy::I32 => 3,
                        IntTy::I64 => 4,
                        IntTy::I128 => 5,
                        IntTy::Bits(b) => 0x100 | u64::from(b.get()),
                    };
                    mix(&mut h, tag);
                }
                PNode::Uint(u) => {
                    mix(&mut h, 8);
                    let tag = match u {
                        UintTy::Usize => 0u64,
                        UintTy::U8 => 1,
                        UintTy::U16 => 2,
                        UintTy::U32 => 3,
                        UintTy::U64 => 4,
                        UintTy::U128 => 5,
                        UintTy::Bits(b) => 0x100 | u64::from(b.get()),
                    };
                    mix(&mut h, tag);
                }
                PNode::Float(f) => {
                    mix(&mut h, 9);
                    mix(&mut h, f as u64);
                }
                PNode::Param(p) => {
                    mix(&mut h, 10);
                    mix(&mut h, u64::from(p));
                }
                PNode::ConstParam(p) => {
                    mix(&mut h, 11);
                    mix(&mut h, u64::from(p));
                }
                PNode::ConstValue { bits, .. } => {
                    mix(&mut h, 12);
                    mix_u128(&mut h, bits);
                }
                PNode::Ref(m, _) => {
                    mix(&mut h, 13);
                    mix(&mut h, m as u64);
                }
                PNode::OutRef(_) => mix(&mut h, 14),
                PNode::Ptr(m, _) => {
                    mix(&mut h, 15);
                    mix(&mut h, m as u64);
                }
                PNode::Slice(_) => mix(&mut h, 16),
                PNode::Array(..) => mix(&mut h, 17),
                PNode::Pat(..) => mix(&mut h, 18),
                PNode::Tuple(_) => mix(&mut h, 19),
                PNode::Record(sym, _) => {
                    mix(&mut h, 20);
                    mix(&mut h, sym.0);
                }
                PNode::Union(_) => mix(&mut h, 21),
                PNode::Dynamic(_) => mix(&mut h, 22),
                PNode::FnPtr(..) => mix(&mut h, 23),
                PNode::Adt(k, _) => {
                    mix(&mut h, 24);
                    mix_key(&mut h, k);
                }
                PNode::FnDef(k, _) => {
                    mix(&mut h, 25);
                    mix_key(&mut h, k);
                }
                PNode::Opaque(k, _) => {
                    mix(&mut h, 26);
                    mix_key(&mut h, k);
                }
                PNode::Foreign(k) => {
                    mix(&mut h, 27);
                    mix_key(&mut h, k);
                }
                PNode::ExTrait(k, _) => {
                    mix(&mut h, 28);
                    mix_key(&mut h, k);
                }
                PNode::ExAuto(k) => {
                    mix(&mut h, 29);
                    mix_key(&mut h, k);
                }
                PNode::Alias { trait_, name, .. } => {
                    mix(&mut h, 30);
                    mix_key(&mut h, trait_);
                    mix(&mut h, name.0);
                }
                PNode::ExProj { trait_, name, .. } => {
                    mix(&mut h, 31);
                    mix_key(&mut h, trait_);
                    mix(&mut h, name.0);
                }
                PNode::Closure { owner, ordinal, .. } => {
                    mix(&mut h, 32);
                    mix_key(&mut h, owner);
                    mix(&mut h, u64::from(ordinal));
                }
                PNode::Coroutine { owner, ordinal, .. } => {
                    mix(&mut h, 33);
                    mix_key(&mut h, owner);
                    mix(&mut h, u64::from(ordinal));
                }
                PNode::Future(e, ..) => {
                    mix(&mut h, 34);
                    mix(&mut h, u64::from(e.0));
                }
            }
            if self.fits(cur).is_ok()
                && let (Ok(own), Ok(kids)) = (self.own(cur), self.kids_of(cur))
                && let Some((_, mut rest)) = cur.slots.split(own)
            {
                mix(&mut h, u64::from(kids.len()));
                for k in 0..kids.len() {
                    let Ok((child, rem)) = self.kid(cur, &kids, rest, k) else { break };
                    rest = rem;
                    if let Some(slot) = stack.get_mut(sp) {
                        *slot = Some(child);
                        sp += 1;
                    }
                }
            }
        }
        h
    }

    fn elaborate_for_trait(
        &mut self,
        seed_tr: ItemKey,
        seed_self: Side<'c>,
        seed_trait: Side<'c>,
        seed_has_self: bool,
        _want_tr: ItemKey,
        subject: Side<'c>,
        trait_ref: Side<'c>,
        has_subject: bool,
        depth: u32,
        visited: &mut [ElabKey; MAX_ELAB_VISITED],
        vlen: &mut usize,
    ) -> Result<bool, Refused> {
        let env_mark = self.envs.len();
        let (sub_chain, sub_clen) = self.alias_self_chain(subject)?;
        let mut stack: [Option<(ItemKey, Side<'c>, Side<'c>, bool, u32)>; MAX_ELAB_STACK] = [None; MAX_ELAB_STACK];
        let mut sp = 0usize;
        if let Some(slot) = stack.get_mut(sp) {
            *slot = Some((seed_tr, seed_self, seed_trait, seed_has_self, depth));
            sp += 1;
        }
        while sp > 0 {
            sp -= 1;
            let Some((cur_tr, cur_self, cur_trait, cur_has_self, cur_depth)) = stack.get_mut(sp).and_then(Option::take) else {
                continue;
            };
            let is_sub = self.erased_sides(cur_self, subject);
            let visit_key = (cur_tr, self.erased_side_hash(cur_self), self.erased_side_hash(cur_trait), is_sub);
            if cur_depth >= MAX_ELAB_DEPTH || *vlen >= MAX_ELAB_VISITED || visited.iter().take(*vlen).any(|&k| k == visit_key) {
                continue;
            }
            if let Some(slot) = visited.get_mut(*vlen) {
                *slot = visit_key;
                *vlen += 1;
            } else {
                continue;
            }
            let Some((tenv, views)) = self.trait_env_from_seed(cur_tr, cur_self, cur_trait, cur_has_self)? else {
                continue;
            };
            for allow_alias in [false, true] {
                for cv in views {
                    let c = Side { ty: cv.col.ty(), slots: Slots::Sig { col: cv.col.as_slice(), env: tenv } };
                    if self.match_trait_clause(c, cv.binders, subject, trait_ref, has_subject, allow_alias)? {
                        return Ok(true);
                    }
                }
            }
            let next_depth = cur_depth + 1;
            if next_depth < MAX_ELAB_DEPTH {
                let start = sp;
                for cv in views {
                    let c = Side { ty: cv.col.ty(), slots: Slots::Sig { col: cv.col.as_slice(), env: tenv } };
                    if let Ok(PNode::ExTrait(ct, _)) = self.node(c)
                        && self.fits(c).is_ok()
                        && let Ok(c_own) = self.own(c)
                        && let Ok(ckids) = self.kids_of(c)
                        && ckids.len() > 0
                        && let Some((_, crest)) = c.slots.split(c_own)
                        && let Ok((c_self, _)) = self.kid(c, &ckids, crest, 0)
                        && (self.erased_sides(c_self, subject)
                            || self.erased_sides(c_self, cur_self)
                            || sub_chain.iter().take(sub_clen).flatten().any(|&a| self.erased_sides(c_self, a)))
                    {
                        let c = self.instantiate_clause_side(c, cv.binders)?;
                        let (_, crest) = c.slots.split(c_own).ok_or(self.malformed(c.ty, Bad::StepBound))?;
                        let (c_self, _) = self.kid(c, &ckids, crest, 0)?;
                        if let Some(slot) = stack.get_mut(sp) {
                            *slot = Some((ct, c_self, c, true, next_depth));
                            sp += 1;
                        }
                    }
                }
                if let Some(pushed) = stack.get_mut(start..sp) {
                    pushed.reverse();
                }
            }
        }
        self.truncate_envs(env_mark);
        Ok(false)
    }

    fn elaborate_for_proj(
        &mut self,
        seed_tr: ItemKey,
        seed_self: Side<'c>,
        seed_trait: Side<'c>,
        seed_has_self: bool,
        want: Side<'c>,
        want_arg_count: u32,
        subject: Side<'c>,
        want_tr: ItemKey,
        want_name: blaze_typeck::Name,
        depth: u32,
        visited: &mut [ElabKey; MAX_ELAB_VISITED],
        vlen: &mut usize,
    ) -> Result<Option<Side<'c>>, Refused> {
        let env_mark = self.envs.len();
        let (sub_chain, sub_clen) = self.alias_self_chain(subject)?;
        let mut stack: [Option<(ItemKey, Side<'c>, Side<'c>, bool, u32)>; MAX_ELAB_STACK] = [None; MAX_ELAB_STACK];
        let mut sp = 0usize;
        if let Some(slot) = stack.get_mut(sp) {
            *slot = Some((seed_tr, seed_self, seed_trait, seed_has_self, depth));
            sp += 1;
        }
        while sp > 0 {
            sp -= 1;
            let Some((cur_tr, cur_self, cur_trait, cur_has_self, cur_depth)) = stack.get_mut(sp).and_then(Option::take) else {
                continue;
            };
            let is_sub = self.erased_sides(cur_self, subject);
            let visit_key = (cur_tr, self.erased_side_hash(cur_self), self.erased_side_hash(cur_trait), is_sub);
            if cur_depth >= MAX_ELAB_DEPTH || *vlen >= MAX_ELAB_VISITED || visited.iter().take(*vlen).any(|&k| k == visit_key) {
                continue;
            }
            if let Some(slot) = visited.get_mut(*vlen) {
                *slot = visit_key;
                *vlen += 1;
            } else {
                continue;
            }
            let Some((tenv, views)) = self.trait_env_from_seed(cur_tr, cur_self, cur_trait, cur_has_self)? else {
                continue;
            };
            for allow_alias in [false, true] {
                for cv in views {
                    let c = Side { ty: cv.col.ty(), slots: Slots::Sig { col: cv.col.as_slice(), env: tenv } };
                    if let Some(term) = self.match_proj_clause(c, cv.binders, subject, want, want_arg_count, want_tr, want_name, allow_alias)? {
                        return Ok(Some(term));
                    }
                }
            }
            let next_depth = cur_depth + 1;
            if next_depth < MAX_ELAB_DEPTH {
                let start = sp;
                for cv in views {
                    let c = Side { ty: cv.col.ty(), slots: Slots::Sig { col: cv.col.as_slice(), env: tenv } };
                    if let Ok(PNode::ExTrait(ct, _)) = self.node(c)
                        && self.fits(c).is_ok()
                        && let Ok(c_own) = self.own(c)
                        && let Ok(ckids) = self.kids_of(c)
                        && ckids.len() > 0
                        && let Some((_, crest)) = c.slots.split(c_own)
                        && let Ok((c_self, _)) = self.kid(c, &ckids, crest, 0)
                        && (self.erased_sides(c_self, subject)
                            || self.erased_sides(c_self, cur_self)
                            || sub_chain.iter().take(sub_clen).flatten().any(|&a| self.erased_sides(c_self, a)))
                    {
                        let c = self.instantiate_clause_side(c, cv.binders)?;
                        let (_, crest) = c.slots.split(c_own).ok_or(self.malformed(c.ty, Bad::StepBound))?;
                        let (c_self, _) = self.kid(c, &ckids, crest, 0)?;
                        if let Some(slot) = stack.get_mut(sp) {
                            *slot = Some((ct, c_self, c, true, next_depth));
                            sp += 1;
                        }
                    }
                }
                if let Some(pushed) = stack.get_mut(start..sp) {
                    pushed.reverse();
                }
            }
        }
        self.truncate_envs(env_mark);
        Ok(None)
    }

    /// Collect up to 16 ancestor `Self` subjects of a nested `PNode::Alias` (e.g. for
    /// `<<NodeAdapter<N, C> as FullNodeTypes>::Provider as DatabaseProviderFactory>::Provider`,
    /// or `<<RpcNodeCoreFor<N> as RpcNodeCore>::Evm as ConfigureEvm>::BlockExecutorFactory` where
    /// `<RpcNodeCoreFor<N> as RpcNodeCore>::Evm == <N as FullNodeComponents>::Evm`), walking BOTH
    /// the raw ancestor chain (`RpcNodeCoreFor<N>`) and any normalized alias's ancestor chain
    /// (`N`) so caller bounds on either side remain reachable.
    ///
    /// A normalization of an ancestor that is refused but not rigid is passed up
    /// ([`Walk::try_normalize_subject_flag`]).
    fn alias_self_chain(&mut self, subject: Side<'c>) -> Result<([Option<Side<'c>>; 16], usize), Refused> {
        let mut out: [Option<Side<'c>>; 16] = [None; 16];
        let mut len = 0usize;
        let mut queue: [Option<Side<'c>>; 16] = [None; 16];
        let mut qhead = 0usize;
        let mut qtail = 0usize;
        if let Some(slot) = queue.get_mut(qtail) {
            *slot = Some(subject);
            qtail += 1;
        }
        while qhead < qtail && len < out.len() {
            let Some(cur) = queue.get(qhead).copied().flatten() else { break };
            qhead += 1;
            // Reverse projection equality: if a caller `where`-clause states
            // `<X as Tr>::Assoc == cur` (e.g. `RpcNodeCoreFor<N>: RpcNodeCore<Evm = N::Evm>`
            // alongside `RpcNodeCoreFor<N>: TempoEthApiBounds`), then `X` (`RpcNodeCoreFor<N>`)
            // is also an ancestor whose trait bounds constrain `cur` even after `blaze-typeck`
            // normalized `<X as Tr>::Assoc` to `cur` in body types.
            if self.erased_norm_depth == 0
                && matches!(self.node(cur), Ok(PNode::Alias { .. } | PNode::Param(_)))
                && let Some(oenv) = self.envs.owner_env()
            {
                let owner: &'c dyn Owner = self.owner;
                let clauses = owner.clauses();
                for cv in clauses {
                    let c = Side { ty: cv.col.ty(), slots: Slots::Sig { col: cv.col.as_slice(), env: oenv } };
                    if let Ok(PNode::ExProj { .. }) = self.node(c)
                        && self.fits(c).is_ok()
                        && let Ok(c_own) = self.own(c)
                        && let Ok(ckids) = self.kids_of(c)
                        && ckids.len() >= 2
                        && let Some((_, mut crest)) = c.slots.split(c_own)
                        && let Ok((c_self, r0)) = self.kid(c, &ckids, crest, 0)
                    {
                        crest = r0;
                        let mut term = None;
                        for k in 1..ckids.len() {
                            let Ok((ck, r)) = self.kid(c, &ckids, crest, k) else {
                                term = None;
                                break;
                            };
                            crest = r;
                            if k + 1 == ckids.len() {
                                term = Some(ck);
                            }
                        }
                        if let Some(term) = term
                            && self.erased_sides(term, cur)
                            && let Ok(Resolved::Side(c_self)) = self.resolve(c_self)
                            && !out.iter().take(len).flatten().any(|&prev| prev.ty == c_self.ty && Self::env_of(prev) == Self::env_of(c_self))
                        {
                            if let Some(slot) = out.get_mut(len) {
                                *slot = Some(c_self);
                                len += 1;
                            }
                            if qtail < queue.len()
                                && let Some(slot) = queue.get_mut(qtail)
                            {
                                *slot = Some(c_self);
                                qtail += 1;
                            }
                        }
                    }
                }
            }
            let Ok(PNode::Alias { .. }) = self.node(cur) else { continue };
            let Ok(own) = self.own(cur) else { continue };
            let Ok(kids) = self.kids_of(cur) else { continue };
            if kids.len() == 0 {
                continue;
            }
            let Some((_, rest)) = cur.slots.split(own) else { continue };
            let Ok((inner, _)) = self.kid(cur, &kids, rest, 0) else { continue };
            let Ok(Resolved::Side(inner)) = self.resolve(inner) else { continue };
            if let Some(slot) = out.get_mut(len) {
                *slot = Some(inner);
                len += 1;
            }
            if qtail < queue.len()
                && let Some(slot) = queue.get_mut(qtail)
            {
                *slot = Some(inner);
                qtail += 1;
            }
            if self.erased_norm_depth == 0 && matches!(self.node(inner), Ok(PNode::Alias { .. })) && self.fits(inner).is_ok() {
                let (norm, did) = self.try_normalize_subject_flag(inner, 0)?;
                if did {
                    if let Some(slot) = out.get_mut(len) {
                        *slot = Some(norm);
                        len += 1;
                    }
                    if qtail < queue.len()
                        && let Some(slot) = queue.get_mut(qtail)
                    {
                        *slot = Some(norm);
                        qtail += 1;
                    }
                }
            }
        }
        Ok((out, len))
    }

    /// Bind an opaque type's defining-item env from a clause whose child 0 is `Opaque(op_key, ..)`
    /// or a projection `Alias` whose self-chain reaches `Opaque(op_key, ..)`.
    fn opaque_clause_side(&mut self, cv: &blaze_typeck::region_facts::ClauseView<'c>, op_lts: u32, subject: Side<'c>, op_key: ItemKey) -> Result<Option<Side<'c>>, Refused> {
        let sub_kids = self.kids_of(subject)?;
        let env_mark = self.envs.len();
        let Some(oenv) = self.envs.impl_env(op_lts, sub_kids.len()) else { return Ok(None) };
        let c = Side { ty: cv.col.ty(), slots: Slots::Sig { col: cv.col.as_slice(), env: oenv } };
        if self.fits(c).is_err() {
            self.truncate_envs(env_mark);
            return Ok(None);
        }
        let c = self.instantiate_clause_side(c, cv.binders)?;
        let c_env = Self::env_of(c).unwrap_or(oenv);
        let c_own = self.own(c)?;
        let ckids = self.kids_of(c)?;
        if ckids.len() == 0 {
            self.truncate_envs(env_mark);
            return Ok(None);
        }
        let Some((_, crest)) = c.slots.split(c_own) else {
            self.truncate_envs(env_mark);
            return Ok(None);
        };
        let (c0, _) = self.kid(c, &ckids, crest, 0)?;
        let op_in_clause = if matches!(self.node(c0)?, PNode::Opaque(k, _) if k == op_key) {
            c0
        } else {
            let (chain, clen) = self.alias_self_chain(c0)?;
            let Some(found) = chain.iter().take(clen).flatten().copied().find(|&a| matches!(self.node(a), Ok(PNode::Opaque(k, _)) if k == op_key)) else {
                self.truncate_envs(env_mark);
                return Ok(None);
            };
            found
        };
        // Walking `op_in_clause` against `subject` binds every captured lifetime and type param of `c_env`.
        if self.walk(op_in_clause, subject, Variance::In, 1).is_err() {
            self.truncate_envs(env_mark);
            return Ok(None);
        }
        for i in 0..op_lts {
            if let Ok(RegAt::Unbound { param, .. }) = self.envs.reg(c_env, Region::Param(i)) {
                let o = self.out.fresh(Kind::Existential);
                let _ = self.envs.bind_reg(c_env, param, Reg::Origin(o));
            }
        }
        Ok(Some(c))
    }

    /// Try to prove `subject: trait_ref` from the opaque clauses of `op_key` (bound against
    /// `op_side`, which is either `subject` itself or an `Opaque` ancestor in `alias_self_chain`).
    fn try_prove_from_opaque_clauses(
        &mut self,
        op_key: ItemKey,
        op_side: Side<'c>,
        subject: Side<'c>,
        trait_ref: Side<'c>,
        has_subject: bool,
        trait_: ItemKey,
    ) -> Result<bool, Refused> {
        let selected: &'c dyn Selected = self.selected;
        let Some((op_lts, views)) = selected.opaque_clauses(op_key)?? else {
            return Ok(false);
        };
        for allow_alias in [false, true] {
            for cv in views {
                if let Ok(PNode::ExTrait(ct, _)) = self.sig_types.node(cv.col.ty())
                    && ct == trait_
                {
                    let env_mark = self.envs.len();
                    let hit = match self.opaque_clause_side(cv, op_lts, op_side, op_key)? {
                        Some(c) => self.match_trait_clause(c, 0, subject, trait_ref, has_subject, allow_alias)?,
                        None => false,
                    };
                    self.truncate_envs(env_mark);
                    if hit {
                        return Ok(true);
                    }
                }
            }
        }
        let mut visited = [ELAB_KEY_ZERO; MAX_ELAB_VISITED];
        let mut vlen = 0usize;
        for cv in views {
            if let Ok(PNode::ExTrait(ct, _)) = self.sig_types.node(cv.col.ty()) {
                let env_mark = self.envs.len();
                let hit = if let Some(c) = self.opaque_clause_side(cv, op_lts, op_side, op_key)?
                    && let Ok(c_own) = self.own(c)
                    && let Ok(ckids) = self.kids_of(c)
                    && ckids.len() > 0
                    && let Some((_, crest)) = c.slots.split(c_own)
                    && let Ok((c_self, _)) = self.kid(c, &ckids, crest, 0)
                {
                    self.elaborate_for_trait(ct, c_self, c, true, trait_, subject, trait_ref, has_subject, 0, &mut visited, &mut vlen)?
                } else {
                    false
                };
                self.truncate_envs(env_mark);
                if hit {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    /// Try to normalize `want` from the opaque clauses of `op_key` (bound against `op_side`).
    fn try_normalize_from_opaque_clauses(
        &mut self,
        op_key: ItemKey,
        op_side: Side<'c>,
        want: Side<'c>,
        want_arg_count: u32,
        subject: Side<'c>,
        trait_: ItemKey,
        name: blaze_typeck::Name,
    ) -> Result<Option<Side<'c>>, Refused> {
        let selected: &'c dyn Selected = self.selected;
        let Some((op_lts, views)) = selected.opaque_clauses(op_key)?? else {
            return Ok(None);
        };
        for allow_alias in [false, true] {
            for cv in views {
                if let Ok(PNode::ExProj { trait_: ct, name: cn, .. }) = self.sig_types.node(cv.col.ty())
                    && ct == trait_
                    && cn == name
                {
                    let env_mark = self.envs.len();
                    if let Some(c) = self.opaque_clause_side(cv, op_lts, op_side, op_key)?
                        && let Some(term) = self.match_proj_clause(c, 0, subject, want, want_arg_count, trait_, name, allow_alias)?
                    {
                        return Ok(Some(term));
                    }
                    self.truncate_envs(env_mark);
                }
            }
        }
        let mut visited = [ELAB_KEY_ZERO; MAX_ELAB_VISITED];
        let mut vlen = 0usize;
        for cv in views {
            if let Ok(PNode::ExTrait(ct, _)) = self.sig_types.node(cv.col.ty()) {
                let env_mark = self.envs.len();
                if let Some(c) = self.opaque_clause_side(cv, op_lts, op_side, op_key)?
                    && let Ok(c_own) = self.own(c)
                    && let Ok(ckids) = self.kids_of(c)
                    && ckids.len() > 0
                    && let Some((_, crest)) = c.slots.split(c_own)
                    && let Ok((c_self, _)) = self.kid(c, &ckids, crest, 0)
                    && let Some(term) = self.elaborate_for_proj(ct, c_self, c, true, want, want_arg_count, subject, trait_, name, 0, &mut visited, &mut vlen)?
                {
                    return Ok(Some(term));
                }
                self.truncate_envs(env_mark);
            }
        }
        Ok(None)
    }

    /// Try to prove `subject: trait_ref` from non-impl sources: builtin `Fn*`, caller bounds
    /// (including compound subjects and transitive supertraits), `dyn` object predicates,
    /// `impl Trait` opaque bounds, or associated type trait bounds.
    fn try_prove_trait_non_impl(&mut self, subject: Side<'c>, trait_ref: Side<'c>, has_subject: bool, trait_: ItemKey) -> Result<bool, Refused> {
        // 1. Builtin `Fn` / `FnMut` / `FnOnce` on `FnPtr`, caller `Closure`, or `FnDef`.
        if self.selected.is_fn_trait(trait_) {
            let own = self.own(trait_ref)?;
            let kids = self.kids_of(trait_ref)?;
            let arg_idx = u32::from(has_subject);
            if kids.len() == arg_idx + 1 {
                let (_, mut rest) = trait_ref.slots.split(own).ok_or(self.malformed(trait_ref.ty, Bad::StepBound))?;
                if has_subject {
                    let (_, r0) = self.kid(trait_ref, &kids, rest, 0)?;
                    rest = r0;
                }
                let (args_tuple, _) = self.kid(trait_ref, &kids, rest, arg_idx)?;
                if self.builtin_fn_trait(subject, args_tuple, None, trait_, trait_ref.ty)?.is_some() {
                    return Ok(true);
                }
            }
        }
        // 1b. Builtin `async { .. }: Future` and `async { .. }: IntoFuture` (via the blanket
        //     `impl<F: Future> IntoFuture for F`): neither puts any extra region constraint on
        //     an anonymous `PNode::Future`.
        if matches!(self.node(subject)?, PNode::Future(..))
            && (self.selected.is_future_trait(trait_) || self.selected.is_into_future_trait(trait_))
            && self.nothing_to_tie(trait_ref, u32::from(has_subject))?
        {
            return Ok(true);
        }
        // 1c. Builtin `dyn Trait<'b, ..> + 'o: TryAsDynCompatible<'a>` (`#[lang = "try_as_dyn"]`,
        //     `#[rustc_deny_explicit_impl]`, library/core/src/any.rs): ties `'a` invariantly to
        //     the trait object's own lifetime `'o` (slot 0 of `PNode::Dynamic`).
        if self.selected.is_try_as_dyn_trait(trait_)
            && matches!(self.node(subject)?, PNode::Dynamic(_))
        {
            self.fits(trait_ref)?;
            self.fits(subject)?;
            let t_own = self.own(trait_ref)?;
            let tkids = self.kids_of(trait_ref)?;
            let s_own = self.own(subject)?;
            let non_self = if has_subject { tkids.len().saturating_sub(1) } else { tkids.len() };
            if t_own == SlotCount::new(1) && non_self == 0 && s_own == SlotCount::new(1) {
                let a = self.slot(trait_ref, 0)?;
                let o = self.slot(subject, 0)?;
                self.pair(trait_ref.ty, a, o, Variance::In, Self::env_of(trait_ref), Self::env_of(subject))?;
                return Ok(true);
            }
        }
        let owner: &'c dyn Owner = self.owner;
        let clauses = owner.clauses();
        // 2. Direct `Param(p)` bound via `Owner::bound` ONLY when `Owner::clauses` is empty
        //    (unit-test stubs). When `clauses` is populated, step 3 matches ALL trait arguments
        //    so multi-bound parameters like `Idx: PartialOrd<Idx> + PartialOrd<U>` pick the right one.
        if clauses.is_empty()
            && let PNode::Param(p) = self.node(subject)?
            && let Some(bound) = owner.bound(p, trait_)
        {
            let env = self.envs.owner_env().ok_or(self.malformed(trait_ref.ty, Bad::StepBound))?;
            let b = Side { ty: bound.ty, slots: Slots::Sig { col: bound.col, env } };
            if matches!(self.node(trait_ref)?, PNode::ExAuto(_)) {
                return self.match_trait_clause(b, 0, subject, trait_ref, false, false);
            }
            self.walk(trait_ref, b, Variance::In, 1)?;
            return Ok(true);
        }
        // 3. Caller's `where`-clauses (any subject: `Param`, `Alias`, compound `OnceCell<T>`, etc.)
        //    plus transitive supertraits.
        if !clauses.is_empty() {
            let oenv = self.envs.owner_env().ok_or(self.malformed(trait_ref.ty, Bad::StepBound))?;
            for allow_alias in [false, true] {
                for cv in clauses {
                    let c = Side { ty: cv.col.ty(), slots: Slots::Sig { col: cv.col.as_slice(), env: oenv } };
                    if self.match_trait_clause(c, cv.binders, subject, trait_ref, has_subject, allow_alias)? {
                        return Ok(true);
                    }
                }
            }
            let mut visited = [ELAB_KEY_ZERO; MAX_ELAB_VISITED];
            let mut vlen = 0usize;
            for cv in clauses {
                let c = Side { ty: cv.col.ty(), slots: Slots::Sig { col: cv.col.as_slice(), env: oenv } };
                if let Ok(PNode::ExTrait(ct, _)) = self.node(c)
                    && self.fits(c).is_ok()
                    && let Ok(c_own) = self.own(c)
                    && let Ok(ckids) = self.kids_of(c)
                    && ckids.len() > 0
                    && let Some((_, crest)) = c.slots.split(c_own)
                    && let Ok((c_self, _)) = self.kid(c, &ckids, crest, 0)
                    && self.erased_sides(c_self, subject)
                {
                    let env_mark = self.envs.len();
                    let c = self.instantiate_clause_side(c, cv.binders)?;
                    let (_, crest) = c.slots.split(c_own).ok_or(self.malformed(c.ty, Bad::StepBound))?;
                    let (c_self, _) = self.kid(c, &ckids, crest, 0)?;
                    let hit = self.elaborate_for_trait(ct, c_self, c, true, trait_, subject, trait_ref, has_subject, 0, &mut visited, &mut vlen)?;
                    self.truncate_envs(env_mark);
                    if hit {
                        return Ok(true);
                    }
                }
            }
            // If `subject` is a projection (e.g. `<N as FullNodeTypes>::Provider`), also
            // elaborate caller clauses on its ancestor `Self` (`N: FullNodeComponents`) so
            // subtrait where-clauses constraining associated types (`Self::Provider: Tr`) apply.
            let (roots, rlen) = self.alias_self_chain(subject)?;
            for root_opt in roots.iter().take(rlen) {
                let Some(root_self) = *root_opt else { continue };
                for cv in clauses {
                    let c = Side { ty: cv.col.ty(), slots: Slots::Sig { col: cv.col.as_slice(), env: oenv } };
                    if let Ok(PNode::ExTrait(ct, _)) = self.node(c)
                        && self.fits(c).is_ok()
                        && let Ok(c_own) = self.own(c)
                        && let Ok(ckids) = self.kids_of(c)
                        && ckids.len() > 0
                        && let Some((_, crest)) = c.slots.split(c_own)
                        && let Ok((c_self, _)) = self.kid(c, &ckids, crest, 0)
                        && self.erased_sides(c_self, root_self)
                    {
                        let env_mark = self.envs.len();
                        let c = self.instantiate_clause_side(c, cv.binders)?;
                        let (_, crest) = c.slots.split(c_own).ok_or(self.malformed(c.ty, Bad::StepBound))?;
                        let (c_self, _) = self.kid(c, &ckids, crest, 0)?;
                        let hit = self.elaborate_for_trait(ct, c_self, c, true, trait_, subject, trait_ref, has_subject, 0, &mut visited, &mut vlen)?;
                        self.truncate_envs(env_mark);
                        if hit {
                            return Ok(true);
                        }
                    }
                }
            }
        }
        // 4. Subject-specific bounds: `Dynamic`, `Opaque`, `Alias`.
        match SubjectBounds::of(self.node(subject)?) {
            SubjectBounds::Dynamic => {
                self.fits(subject)?;
                let s_own = self.own(subject)?;
                let skids = self.kids_of(subject)?;
                for allow_alias in [false, true] {
                    let (_, mut srest) = subject.slots.split(s_own).ok_or(self.malformed(subject.ty, Bad::StepBound))?;
                    for k in 0..skids.len() {
                        let (pred, sr) = self.kid(subject, &skids, srest, k)?;
                        srest = sr;
                        let node = self.node(pred)?;
                        if matches!(node, PNode::ExAuto(at) if at == trait_)
                            || (matches!(node, PNode::ExTrait(pt, _) if pt == trait_)
                                && self.match_trait_no_self(pred, trait_ref, has_subject, allow_alias)?)
                        {
                            return Ok(true);
                        }
                    }
                }
                let (_, mut srest) = subject.slots.split(s_own).ok_or(self.malformed(subject.ty, Bad::StepBound))?;
                let mut visited = [ELAB_KEY_ZERO; MAX_ELAB_VISITED];
                let mut vlen = 0usize;
                for k in 0..skids.len() {
                    let (pred, sr) = self.kid(subject, &skids, srest, k)?;
                    srest = sr;
                    if let PNode::ExTrait(pt, _) = self.node(pred)?
                        && self.elaborate_for_trait(pt, subject, pred, false, trait_, subject, trait_ref, has_subject, 0, &mut visited, &mut vlen)?
                    {
                        return Ok(true);
                    }
                }
            }
            SubjectBounds::Opaque(op_key) => {
                if self.try_prove_from_opaque_clauses(op_key, subject, subject, trait_ref, has_subject, trait_)? {
                    return Ok(true);
                }
            }
            SubjectBounds::Alias(at, name) => {
                let selected: &'c dyn Selected = self.selected;
                // Check the associated type's own item bounds (`type Searcher<'a>: Searcher<'a>`,
                // `type Structural: UniqueSet`) first, then the trait's own clauses.
                for source in [selected.assoc_clauses(at, name)??, selected.trait_clauses(at)??] {
                    if let Some((at_lts, views)) = source
                        && !views.is_empty()
                        && self.fits(subject).is_ok()
                        && self.try_prove_from_alias_clauses(at_lts, views, subject, subject, trait_ref, has_subject, trait_)?
                    {
                        return Ok(true);
                    }
                }
                // Also elaborate bounds of any ancestor `Opaque` or `Alias` in `subject`'s
                // self-chain (e.g. `<impl ExecutableTxIterator<Evm> as ExecutableTxTuple>::Tx`,
                // or `<<N as FullNodeTypes>::Provider as BlockReader>::Block`).
                let (chain, clen) = self.alias_self_chain(subject)?;
                for anc in chain.iter().take(clen).flatten().copied() {
                    match SubjectBounds::of(self.node(anc)?) {
                        SubjectBounds::Opaque(op_key) => {
                            if self.try_prove_from_opaque_clauses(op_key, anc, subject, trait_ref, has_subject, trait_)? {
                                return Ok(true);
                            }
                        }
                        SubjectBounds::Alias(aat, aname) => {
                            for source in [selected.assoc_clauses(aat, aname)??, selected.trait_clauses(aat)??] {
                                if let Some((at_lts, views)) = source
                                    && !views.is_empty()
                                    && self.fits(anc).is_ok()
                                    && self.try_prove_from_alias_clauses(at_lts, views, anc, subject, trait_ref, has_subject, trait_)?
                                {
                                    return Ok(true);
                                }
                            }
                        }
                        SubjectBounds::Dynamic | SubjectBounds::None => {}
                    }
                }
            }
            SubjectBounds::None => {}
        }
        Ok(false)
    }

    fn try_prove_from_alias_clauses(
        &mut self,
        at_lts: u32,
        views: &'c [blaze_typeck::region_facts::ClauseView<'c>],
        alias_side: Side<'c>,
        subject: Side<'c>,
        trait_ref: Side<'c>,
        has_subject: bool,
        trait_: ItemKey,
    ) -> Result<bool, Refused> {
        let env_mark = self.envs.len();
        let Some(aenv) = self.bind_trait_seed(at_lts, alias_side, alias_side, true)? else { return Ok(false) };
        for allow_alias in [false, true] {
            for cv in views {
                let c = Side { ty: cv.col.ty(), slots: Slots::Sig { col: cv.col.as_slice(), env: aenv } };
                if self.match_trait_clause(c, cv.binders, subject, trait_ref, has_subject, allow_alias)? {
                    return Ok(true);
                }
            }
        }
        let mut visited = [ELAB_KEY_ZERO; MAX_ELAB_VISITED];
        let mut vlen = 0usize;
        for cv in views {
            let c = Side { ty: cv.col.ty(), slots: Slots::Sig { col: cv.col.as_slice(), env: aenv } };
            if let Ok(PNode::ExTrait(ct, _)) = self.node(c)
                && self.fits(c).is_ok()
                && let Ok(c_own) = self.own(c)
                && let Ok(ckids) = self.kids_of(c)
                && ckids.len() > 0
                && let Some((_, crest)) = c.slots.split(c_own)
                && let Ok((c_self, _)) = self.kid(c, &ckids, crest, 0)
                && (self.erased_sides(c_self, alias_side) || self.erased_sides(c_self, subject))
            {
                let c = self.instantiate_clause_side(c, cv.binders)?;
                let (_, crest) = c.slots.split(c_own).ok_or(self.malformed(c.ty, Bad::StepBound))?;
                let (c_self, _) = self.kid(c, &ckids, crest, 0)?;
                if self.elaborate_for_trait(ct, c_self, c, true, trait_, subject, trait_ref, has_subject, 0, &mut visited, &mut vlen)? {
                    return Ok(true);
                }
            }
        }
        self.truncate_envs(env_mark);
        Ok(false)
    }

    /// Slice the trailing `count(output)` output slots off an async-block
    /// `PNode::Future(_, output, _)` (`SLOTS` layout: capture slots first, then `output`'s slots).
    fn future_output_side(&self, at: PTy, subject: Side<'c>, output: PTy) -> Result<Side<'c>, Refused> {
        self.fits(subject)?;
        let n = self.tab(subject.slots).count(output).map_err(|u| self.count_err(u))?;
        let total = subject.slots.len().ok_or(self.malformed(at, Bad::StepBound))?;
        let cap_len = total.checked_sub(n).ok_or(self.malformed(at, Bad::ColumnLength { want: n, got: total }))?;
        let (_, out_slots) = subject.slots.split(cap_len).ok_or(self.malformed(at, Bad::StepBound))?;
        Ok(Side { ty: output, slots: out_slots })
    }

    /// Try to normalize an `Alias` or `ExProj` (with `want_arg_count` arguments `[Self, A..]`)
    /// from non-impl sources: builtin `FnOnce::Output`, caller `ExProj` bounds + supertraits,
    /// `Dynamic` `ExProj` predicates, `Opaque` bounds, or `Alias` trait bounds.
    fn try_normalize_non_impl(
        &mut self,
        want: Side<'c>,
        want_arg_count: u32,
        subject: Side<'c>,
        trait_: ItemKey,
        name: blaze_typeck::Name,
    ) -> Result<Option<Side<'c>>, Refused> {
        // 1. Builtin `FnOnce::Output` (when called from `normalize`; `proj_of` handles `want_output` directly).
        if self.selected.is_fn_trait(trait_) && want_arg_count == 2 {
            let own = self.own(want)?;
            let kids = self.kids_of(want)?;
            let (_, rest) = want.slots.split(own).ok_or(self.malformed(want.ty, Bad::StepBound))?;
            let (_, rest) = self.kid(want, &kids, rest, 0)?;
            let (args_tuple, _) = self.kid(want, &kids, rest, 1)?;
            if let Some(out) = self.builtin_fn_trait(subject, args_tuple, None, trait_, want.ty)? {
                return Ok(Some(out));
            }
        }
        // 1b. Builtin `<async { .. } as Future>::Output` and `<async { .. } as IntoFuture>::IntoFuture`
        // (via `impl<F: Future> IntoFuture for F { type Output = F::Output; type IntoFuture = F; }`).
        if want_arg_count == 1
            && let PNode::Future(_, output, _) = self.node(subject)?
        {
            if name == blaze_typeck::Name::of("Output")
                && (self.selected.is_future_trait(trait_) || self.selected.is_into_future_trait(trait_))
            {
                return Ok(Some(self.future_output_side(want.ty, subject, output)?));
            } else if name == blaze_typeck::Name::of("IntoFuture") && self.selected.is_into_future_trait(trait_) {
                return Ok(Some(subject));
            }
        }
        let owner: &'c dyn Owner = self.owner;
        let clauses = owner.clauses();
        // 2. Direct `Param(p)` projection bound via `Owner::proj_bound` (unit-test stubs).
        if clauses.is_empty()
            && let PNode::Param(p) = self.node(subject)?
            && let Some(bound) = owner.proj_bound(p, trait_, name)
        {
            let env = self.envs.owner_env().ok_or(self.malformed(want.ty, Bad::StepBound))?;
            let b = Side { ty: bound.ty, slots: Slots::Sig { col: bound.col, env } };
            if let Some(term) = self.match_proj_clause(b, 0, subject, want, want_arg_count, trait_, name, false)? {
                return Ok(Some(term));
            }
        }
        // 3. Caller's `where`-clauses + transitive supertraits.
        if !clauses.is_empty() {
            let oenv = self.envs.owner_env().ok_or(self.malformed(want.ty, Bad::StepBound))?;
            for allow_alias in [false, true] {
                for cv in clauses {
                    let c = Side { ty: cv.col.ty(), slots: Slots::Sig { col: cv.col.as_slice(), env: oenv } };
                    if let Some(term) = self.match_proj_clause(c, cv.binders, subject, want, want_arg_count, trait_, name, allow_alias)? {
                        return Ok(Some(term));
                    }
                }
            }
            let mut visited = [ELAB_KEY_ZERO; MAX_ELAB_VISITED];
            let mut vlen = 0usize;
            for cv in clauses {
                let c = Side { ty: cv.col.ty(), slots: Slots::Sig { col: cv.col.as_slice(), env: oenv } };
                if let Ok(PNode::ExTrait(ct, _)) = self.node(c)
                    && self.fits(c).is_ok()
                    && let Ok(c_own) = self.own(c)
                    && let Ok(ckids) = self.kids_of(c)
                    && ckids.len() > 0
                    && let Some((_, crest)) = c.slots.split(c_own)
                    && let Ok((c_self, _)) = self.kid(c, &ckids, crest, 0)
                    && self.erased_sides(c_self, subject)
                {
                    let env_mark = self.envs.len();
                    let c = self.instantiate_clause_side(c, cv.binders)?;
                    let (_, crest) = c.slots.split(c_own).ok_or(self.malformed(c.ty, Bad::StepBound))?;
                    let (c_self, _) = self.kid(c, &ckids, crest, 0)?;
                    if let Some(term) = self.elaborate_for_proj(ct, c_self, c, true, want, want_arg_count, subject, trait_, name, 0, &mut visited, &mut vlen)? {
                        return Ok(Some(term));
                    }
                    self.truncate_envs(env_mark);
                }
            }
            let (roots, rlen) = self.alias_self_chain(subject)?;
            for root_opt in roots.iter().take(rlen) {
                let Some(root_self) = *root_opt else { continue };
                for cv in clauses {
                    let c = Side { ty: cv.col.ty(), slots: Slots::Sig { col: cv.col.as_slice(), env: oenv } };
                    if let Ok(PNode::ExTrait(ct, _)) = self.node(c)
                        && self.fits(c).is_ok()
                        && let Ok(c_own) = self.own(c)
                        && let Ok(ckids) = self.kids_of(c)
                        && ckids.len() > 0
                        && let Some((_, crest)) = c.slots.split(c_own)
                        && let Ok((c_self, _)) = self.kid(c, &ckids, crest, 0)
                        && self.erased_sides(c_self, root_self)
                    {
                        let env_mark = self.envs.len();
                        let c = self.instantiate_clause_side(c, cv.binders)?;
                        let (_, crest) = c.slots.split(c_own).ok_or(self.malformed(c.ty, Bad::StepBound))?;
                        let (c_self, _) = self.kid(c, &ckids, crest, 0)?;
                        if let Some(term) = self.elaborate_for_proj(ct, c_self, c, true, want, want_arg_count, subject, trait_, name, 0, &mut visited, &mut vlen)? {
                            return Ok(Some(term));
                        }
                        self.truncate_envs(env_mark);
                    }
                }
            }
        }
        // 4. Subject-specific bounds: `Dynamic`, `Opaque`, `Alias`.
        match SubjectBounds::of(self.node(subject)?) {
            SubjectBounds::Dynamic => {
                self.fits(subject)?;
                let s_own = self.own(subject)?;
                let skids = self.kids_of(subject)?;
                let w_own = self.own(want)?;
                let wkids = self.kids_of(want)?;
                let non_self = want_arg_count.saturating_sub(1);
                for allow_alias in [false, true] {
                    let (_, mut srest) = subject.slots.split(s_own).ok_or(self.malformed(subject.ty, Bad::StepBound))?;
                    for k in 0..skids.len() {
                        let (pred, sr) = self.kid(subject, &skids, srest, k)?;
                        srest = sr;
                        if let PNode::ExProj { trait_: pt, name: pn, .. } = self.node(pred)?
                            && pt == trait_
                            && pn == name
                            && self.fits(pred).is_ok()
                        {
                            let p_own = self.own(pred)?;
                            let pkids = self.kids_of(pred)?;
                            if p_own == w_own && pkids.len() == non_self + 1 {
                                let mut same = true;
                                if non_self > 0 {
                                    if let (Some((_, mut pr0)), Some((_, wr0))) = (pred.slots.split(p_own), want.slots.split(w_own))
                                        && let Ok((_, mut wr1)) = self.kid(want, &wkids, wr0, 0)
                                    {
                                        for j in 0..non_self {
                                            let (Ok((pa, pr)), Ok((wa, wr))) = (
                                                self.kid(pred, &pkids, pr0, j),
                                                self.kid(want, &wkids, wr1, j + 1),
                                            ) else {
                                                same = false;
                                                break;
                                            };
                                            pr0 = pr;
                                            wr1 = wr;
                                            if !self.match_clause_arg(pa, wa, allow_alias) {
                                                same = false;
                                                break;
                                            }
                                        }
                                    } else {
                                        same = false;
                                    }
                                }
                                if same {
                                    for j in 0..w_own.get() {
                                        let (x, y) = (self.slot(pred, j)?, self.slot(want, j)?);
                                        self.pair(want.ty, x, y, Variance::In, Self::env_of(pred), Self::env_of(want))?;
                                    }
                                    let (_, mut prest) = pred.slots.split(p_own).ok_or(self.malformed(pred.ty, Bad::StepBound))?;
                                    let (_, wrest0) = want.slots.split(w_own).ok_or(self.malformed(want.ty, Bad::StepBound))?;
                                    let (_, mut wrest) = self.kid(want, &wkids, wrest0, 0)?;
                                    for j in 0..non_self {
                                        let (p, pr) = self.kid(pred, &pkids, prest, j)?;
                                        let (w, wr) = self.kid(want, &wkids, wrest, j + 1)?;
                                        prest = pr;
                                        wrest = wr;
                                        self.walk_with_binder(p, w, Variance::In, BinderCtx::Clause, 1)?;
                                    }
                                    let (term, _) = self.kid(pred, &pkids, prest, non_self)?;
                                    return Ok(Some(term));
                                }
                            }
                        }
                    }
                }
                let (_, mut srest) = subject.slots.split(s_own).ok_or(self.malformed(subject.ty, Bad::StepBound))?;
                let mut visited = [ELAB_KEY_ZERO; MAX_ELAB_VISITED];
                let mut vlen = 0usize;
                for k in 0..skids.len() {
                    let (pred, sr) = self.kid(subject, &skids, srest, k)?;
                    srest = sr;
                    if let PNode::ExTrait(pt, _) = self.node(pred)?
                        && let Some(term) = self.elaborate_for_proj(pt, subject, pred, false, want, want_arg_count, subject, trait_, name, 0, &mut visited, &mut vlen)?
                    {
                        return Ok(Some(term));
                    }
                }
            }
            SubjectBounds::Opaque(op_key) => {
                if let Some(term) = self.try_normalize_from_opaque_clauses(op_key, subject, want, want_arg_count, subject, trait_, name)? {
                    return Ok(Some(term));
                }
            }
            SubjectBounds::Alias(at, an) => {
                let selected: &'c dyn Selected = self.selected;
                for source in [selected.assoc_clauses(at, an)??, selected.trait_clauses(at)??] {
                    if let Some((at_lts, views)) = source
                        && !views.is_empty()
                        && self.fits(subject).is_ok()
                        && let Some(term) = self.try_normalize_from_alias_clauses(at_lts, views, subject, subject, want, want_arg_count, trait_, name)?
                    {
                        return Ok(Some(term));
                    }
                }
                let (chain, clen) = self.alias_self_chain(subject)?;
                for anc in chain.iter().take(clen).flatten().copied() {
                    match SubjectBounds::of(self.node(anc)?) {
                        SubjectBounds::Opaque(op_key) => {
                            if let Some(term) = self.try_normalize_from_opaque_clauses(op_key, anc, want, want_arg_count, subject, trait_, name)? {
                                return Ok(Some(term));
                            }
                        }
                        SubjectBounds::Alias(anc_tr, anc_name) => {
                            for source in [selected.assoc_clauses(anc_tr, anc_name)??, selected.trait_clauses(anc_tr)??] {
                                if let Some((at_lts, views)) = source
                                    && !views.is_empty()
                                    && self.fits(anc).is_ok()
                                    && let Some(term) = self.try_normalize_from_alias_clauses(at_lts, views, anc, subject, want, want_arg_count, trait_, name)?
                                {
                                    return Ok(Some(term));
                                }
                            }
                        }
                        SubjectBounds::Dynamic | SubjectBounds::None => {}
                    }
                }
            }
            SubjectBounds::None => {}
        }
        Ok(None)
    }

    fn try_normalize_from_alias_clauses(
        &mut self,
        at_lts: u32,
        views: &'c [blaze_typeck::region_facts::ClauseView<'c>],
        alias_side: Side<'c>,
        subject: Side<'c>,
        want: Side<'c>,
        want_arg_count: u32,
        trait_: ItemKey,
        name: blaze_typeck::Name,
    ) -> Result<Option<Side<'c>>, Refused> {
        let env_mark = self.envs.len();
        let Some(aenv) = self.bind_trait_seed(at_lts, alias_side, alias_side, true)? else { return Ok(None) };
        for allow_alias in [false, true] {
            for cv in views {
                let c = Side { ty: cv.col.ty(), slots: Slots::Sig { col: cv.col.as_slice(), env: aenv } };
                if let Some(term) = self.match_proj_clause(c, cv.binders, subject, want, want_arg_count, trait_, name, allow_alias)? {
                    return Ok(Some(term));
                }
            }
        }
        let mut visited = [ELAB_KEY_ZERO; MAX_ELAB_VISITED];
        let mut vlen = 0usize;
        for cv in views {
            let c = Side { ty: cv.col.ty(), slots: Slots::Sig { col: cv.col.as_slice(), env: aenv } };
            if let Ok(PNode::ExTrait(ct, _)) = self.node(c)
                && self.fits(c).is_ok()
                && let Ok(c_own) = self.own(c)
                && let Ok(ckids) = self.kids_of(c)
                && ckids.len() > 0
                && let Some((_, crest)) = c.slots.split(c_own)
                && let Ok((c_self, _)) = self.kid(c, &ckids, crest, 0)
                && (self.erased_sides(c_self, alias_side) || self.erased_sides(c_self, subject))
            {
                let c = self.instantiate_clause_side(c, cv.binders)?;
                let (_, crest) = c.slots.split(c_own).ok_or(self.malformed(c.ty, Bad::StepBound))?;
                let (c_self, _) = self.kid(c, &ckids, crest, 0)?;
                if let Some(term) = self.elaborate_for_proj(ct, c_self, c, true, want, want_arg_count, subject, trait_, name, 0, &mut visited, &mut vlen)? {
                    return Ok(Some(term));
                }
            }
        }
        self.truncate_envs(env_mark);
        Ok(None)
    }

    fn clauses(&mut self, clauses: &[Clause<'c>]) -> Result<(), Refused> {
        for &clause in clauses {
            match clause {
                Clause::Outlives { long, short, at } => self.outlives(at, long, short)?,
                Clause::TypeOutlives { subject, region } => self.components(subject, region, 0)?,
                Clause::Trait { subject, trait_ref } => self.tie(subject, trait_ref)?,
                Clause::TraitOf { trait_ref, binders } => self.tie_of(trait_ref, binders)?,
                Clause::ProjOf { proj, binders } => self.proj_of(proj, binders)?,
            }
        }
        Ok(())
    }
}

/// Two nodes of one head: one variant and the same non-type payload. Children are walked.
/// The ONE home of the rule (rule 30): the flow's own signature laying (borrow lowering
/// grain.rs `lay_slots`) walks a declared type beside the body's by it too.
///
/// A body type (a closure, an async block's future, another body's coroutine) is one head per
/// expression: the same closure of the same owner, the same future expression. Its slots are
/// all its own (no children: borrow lowering grain.rs `BodyTypes`), related invariantly by
/// [`crate::types::rule_variance`] (rustc's `relate_args_invariantly` for closures and
/// coroutines).
pub fn head_eq(a: PNode, b: PNode) -> bool {
    match a {
        PNode::Closure { owner, ordinal, .. } => matches!(b, PNode::Closure { owner: p, ordinal: y, .. } if owner == p && ordinal == y),
        PNode::Coroutine { owner, ordinal, .. } => matches!(b, PNode::Coroutine { owner: p, ordinal: y, .. } if owner == p && ordinal == y),
        PNode::Future(x, ..) => matches!(b, PNode::Future(y, ..) if x == y),
        PNode::Bool | PNode::Char | PNode::Str | PNode::Never | PNode::Error
        | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_) | PNode::ExAuto(_) | PNode::Foreign(_)
        | PNode::Param(_) | PNode::ConstParam(_) | PNode::ConstValue { .. } => a == b,
        PNode::Tuple(_) => matches!(b, PNode::Tuple(_)),
        PNode::Union(_) => matches!(b, PNode::Union(_)),
        PNode::Slice(_) => matches!(b, PNode::Slice(_)),
        PNode::Dynamic(_) => matches!(b, PNode::Dynamic(_)),
        PNode::Record(x, _) => matches!(b, PNode::Record(y, _) if x == y),
        PNode::Ref(m, _) => matches!(b, PNode::Ref(n, _) if m == n),
        PNode::Ptr(m, _) => matches!(b, PNode::Ptr(n, _) if m == n),
        PNode::OutRef(_) => matches!(b, PNode::OutRef(_)),
        // The length is a const: equal by the type checker.
        PNode::Array(..) => matches!(b, PNode::Array(..)),
        PNode::Pat(..) => matches!(b, PNode::Pat(..)),
        PNode::Adt(x, _) => matches!(b, PNode::Adt(y, _) if x == y),
        PNode::FnDef(x, _) => matches!(b, PNode::FnDef(y, _) if x == y),
        PNode::Opaque(x, _) => matches!(b, PNode::Opaque(y, _) if x == y),
        PNode::ExTrait(x, _) => matches!(b, PNode::ExTrait(y, _) if x == y),
        PNode::FnPtr(_, h) => matches!(b, PNode::FnPtr(_, g) if h == g),
        PNode::Alias { trait_: t, name: n, .. } => matches!(b, PNode::Alias { trait_: u, name: m, .. } if t == u && n == m),
        PNode::ExProj { trait_: t, name: n, .. } => matches!(b, PNode::ExProj { trait_: u, name: m, .. } if t == u && n == m),
        PNode::Infer => false,
    }
}

/// A const generic argument's node: a value or a const parameter. It holds no region.
fn is_const(n: PNode) -> bool {
    matches!(n, PNode::ConstValue { .. } | PNode::ConstParam(_))
}

fn walker<'w, 'c, 'k: 'c, A: Allocator + Copy>(
    cx: &'w mut Cx<'k, '_>,
    envs: &'w mut Envs<'c, A>,
    impl_seen: &'w mut Vec<(ItemKey, EnvId), A>,
    item: ItemKey,
) -> Walk<'w, 'c, A> {
    Walk {
        types: cx.types,
        sig_types: cx.sig_types,
        selected: cx.selected,
        owner: cx.owner,
        origins: cx.origins,
        out: &mut *cx.out,
        envs,
        item,
        budget: MOST_WALK_STEPS,
        bound: [None; MOST_BOUND_PAIRS],
        bound_len: 0,
        hr: [None; MOST_BOUND_PAIRS],
        hr_len: 0,
        binder_v: BinderCtx::None,
        outlives_mode: OutlivesMode::Emit,
        resolve_hr_in_wf: false,
        no_bound_pair: false,
        outlives_log: [(At::Static, At::Static); MOST_FN_IMPLIED_EDGES],
        outlives_log_len: 0,
        outlives_log_overflow: false,
        nested: 0,
        erased_norm_depth: 0,
        impl_seen,
        walk_stack: [None; WALK_STACK_CAP],
        walk_sp: 0,
        comp_stack: [None; COMP_STACK_CAP],
        comp_sp: 0,
    }
}

/// A place operator has a selected impl but no ordinary method call node.
/// Match its subject-first header in one environment, then discharge that
/// same instance's clauses, even when the projected result has no regions.
pub(crate) fn prove_operator_impl<'c, 'k: 'c, A: Allocator + Copy>(
    cx: &mut Cx<'k, '_>,
    head: crate::ImplHead<'c>,
    args: &[Arg],
    alloc: A,
) -> Result<(), Refused> {
    let mut envs = Envs::new_in(alloc);
    let mut seen = Vec::new_in(alloc);
    let mut w = walker(cx, &mut envs, &mut seen, head.imp);
    let ty = head.trait_ref.ty;
    let env = w.envs.impl_env(head.lifetimes, head.types).ok_or(w.malformed(ty, Bad::StepBound))?;
    let header = Side { ty, slots: Slots::Sig { col: head.trait_ref.col, env } };
    let PNode::ExTrait(trait_, _) = w.node(header)? else { return Err(w.malformed(ty, Bad::NotOfKind)) };
    w.fits(header)?;
    let kids = w.kids_of(header)?;
    let alias = u32::try_from(args.len()).map_err(|_| w.malformed(ty, Bad::StepBound))?;
    if w.own(header)? != SlotCount::ZERO {
        return Err(w.malformed(ty, Bad::NotOfKind));
    }
    if kids.len() != alias || args.is_empty() {
        return Err(w.malformed(ty, Bad::HeaderKids { alias, header: kids.len() }));
    }
    // Bind direct parameters before normalizing projections in sibling arguments.
    for aliases in [false, true] {
        let mut rest = header.slots;
        for (k, &actual) in (0..kids.len()).zip(args) {
            let (formal, after) = w.kid(header, &kids, rest, k)?;
            rest = after;
            if w.has_alias(formal)? == aliases {
                w.walk(formal, Side::caller(actual), Variance::In, 1)?;
            }
        }
    }
    w.impl_where(head.imp, trait_, ty, env, head.lifetimes, None)
}

/// Runs a full call relation (arguments, output, clauses, and well-formedness) using one shared
/// [`Walk`] and reusable `envs` / `impl_seen` buffers.
pub(crate) fn run_call<'c, 'k: 'c, A: Allocator + Copy>(
    cx: &mut Cx<'k, '_>,
    item: ItemKey,
    args: &[Arg],
    inputs: &[Side<'c>],
    output: Side<'c>,
    dest: Arg,
    clauses: &[Clause<'c>],
    envs: &mut Envs<'c, A>,
    impl_seen: &mut Vec<(ItemKey, EnvId), A>,
) -> Result<(), Refused> {
    impl_seen.clear();
    let mut w = walker(cx, envs, impl_seen, item);
    for (a, &input) in args.iter().zip(inputs.iter()) {
        w.budget = MOST_WALK_STEPS;
        w.walk(Side::caller(*a), input, Variance::Co, 0)?;
    }
    w.budget = MOST_WALK_STEPS;
    w.walk(output, Side::caller(dest), Variance::Co, 0)?;
    w.budget = MOST_WALK_STEPS;
    w.clauses(clauses)?;
    w.budget = MOST_WALK_STEPS;
    for &input in inputs.iter() {
        w.wf(input, 0)?;
    }
    w.wf(output, 0)
}

/// `a` flows where `b` is wanted, under `v`, over the call's environments `envs`; `item` the
/// item a refusal names.
pub fn relate_sides<'c, 'k: 'c, A: Allocator + Copy>(
    cx: &mut Cx<'k, '_>,
    envs: &mut Envs<'c, A>,
    item: ItemKey,
    a: Side<'c>,
    b: Side<'c>,
    v: Variance,
) -> Result<(), Refused> {
    let mut impl_seen = Vec::new_in(envs.alloc());
    walker(cx, envs, &mut impl_seen, item).walk(a, b, v, 0)
}

/// Two of the caller's values related under `v` (an assignment, a coercion site's subtyping).
pub fn relate<A: Allocator + Copy>(cx: &mut Cx<'_, '_>, a: Arg, b: Arg, v: Variance, item: ItemKey, alloc: A) -> Result<(), Refused> {
    let mut envs: Envs<'_, A> = Envs::new_in(alloc);
    relate_sides(cx, &mut envs, item, Side::caller(a), Side::caller(b), v)
}

/// The well-formedness of each of `inst`'s inputs and its output at the call ([`Walk::wf`]):
/// a call's instance of `&'a &'b T` makes `'b: 'a` hold, as the declaration's implied bound
/// promised the callee.
pub fn well_formed<'c, 'k: 'c, A: Allocator + Copy>(cx: &mut Cx<'k, '_>, inst: &mut Inst<'c, A>) -> Result<(), Refused> {
    let item = inst.item;
    let mut impl_seen = Vec::new_in(inst.envs.alloc());
    let mut w = walker(cx, &mut inst.envs, &mut impl_seen, item);
    for &input in inst.inputs.iter() {
        w.wf(input, 0)?;
    }
    w.wf(inst.output, 0)
}

/// The instantiated clauses of `inst` turned into outlives constraints.
pub fn clauses<'c, 'k: 'c, A: Allocator + Copy>(cx: &mut Cx<'k, '_>, inst: &mut Inst<'c, A>) -> Result<(), Refused> {
    let item = inst.item;
    let mut impl_seen = Vec::new_in(inst.envs.alloc());
    let mut w = walker(cx, &mut inst.envs, &mut impl_seen, item);
    w.clauses(inst.clauses.as_slice())
}
