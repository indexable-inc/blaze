//! The seam: what drop elaboration asks of the move check and of the type table. The pass
//! depends on neither (it names no blaze-flow or blaze-build type); a driver implements
//! [`DropFacts`] over the check's move dataflow (blaze-flow moves.rs `inits`) and the type
//! table's drop answer.
//!
//! How blaze-flow's answer maps onto it, at a `Drop P` row `s` (its `init`/`uninit` bits are the
//! maybe-initialized and maybe-uninitialized dataflows at `s`):
//!
//! - `s` not reached, or `P`'s init bit clear: [`DropState::Uninit`] (moves.rs `Nothing`).
//! - a strict sub-place of `P` maybe uninitialized: [`DropState::Partial`] (moves.rs `Open`, and
//!   ALSO the `Flag` case when a part is moved too: `drop_kind` tests `P`'s own bits first, so
//!   "moved whole on one path, a field moved on another" is `Flag` there, which would drop the
//!   moved field on the second path).
//! - both of `P`'s bits set: [`DropState::Maybe`] (moves.rs `Flag`).
//! - otherwise: [`DropState::Init`] (moves.rs `Static`).
//!
//! The parts of a `Partial` answer are the fields of `P`'s type (the type table's, which moves.rs
//! does not read): a field with a part moved below it is opened into its own fields; any other
//! field takes its state from its own place row's bits, or, when the field is no row of the
//! flow (nothing named it), from its nearest ancestor row's; a field not initialized on any path
//! is left out.
#![blaze::sans_io]

use blaze_body::{CalleeId, Local, Proj, Stmt};
use blaze_body::body::{ItemKey, PTy, PTys};

/// One field step of a part's path: `.index`, whose type is `ty`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Field {
    pub index: u32,
    pub ty: PTy,
}

/// Whether a part left to drop is initialized on every path or on some.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum PartState {
    Init,
    Maybe,
}

/// A part of a partly moved place that is still to be dropped: the field path from the dropped
/// place (never empty), and its state.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Part<'f> {
    pub path: &'f [Field],
    pub state: PartState,
}

/// One variant's remaining drops for a partially-moved enum ([`DropState::Enum`]).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct VariantDrop<'f> {
    pub variant: u32,
    /// The discriminant value matching `Value::Discriminant(place)`.
    pub discr: u128,
    /// Remaining parts of `place#variant` to drop in field order (empty if nothing left).
    pub parts: &'f [Part<'f>],
}

/// What the move check says of the place a `Drop` row names, at that row.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum DropState<'f> {
    /// Initialized on every path: the drop stays.
    Init,
    /// Moved out of or never initialized on every path: the drop goes.
    Uninit,
    /// Initialized on some paths: the drop is guarded by the place's drop flag.
    Maybe,
    /// Some parts moved out: the parts listed are dropped one by one, in field order (the pass
    /// orders them; the answer may list them in any order). Parts initialized on no path are
    /// not listed.
    Partial(&'f [Part<'f>]),
    /// An enum with some variant field(s) moved out: switch on `Value::Discriminant(place)` (in
    /// a temporary of type `discr_ty`) and drop each variant's remaining parts.
    Enum {
        discr_ty: PTy,
        variants: &'f [VariantDrop<'f>],
    },
}

/// Whether a type's values need drop.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum NeedsDrop {
    Yes,
    No,
    /// It depends on the instance's type arguments: the drop row stays, and the builder decides
    /// after substitution.
    Generic,
}

/// How the context type `C` in `DropWith<C>` is formed from a body type handle during elaboration.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum DropWithCtxTy {
    /// `C = ty` directly (already `&X`, `&mut X`, or a by-value `Copy` context `X`).
    Direct(PTy),
    /// `C = &base` (interned as `PNode::Ref(Mutbl::Not, base)` in the output body's type overlay).
    SharedRef(PTy),
    /// `C = &mut base` (interned as `PNode::Ref(Mutbl::Mut, base)` in the output body's type overlay).
    MutRef(PTy),
}

/// How the `DropWith::drop_with` callee is supplied during drop elaboration.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum DropWithCallee {
    /// An already-interned callee row in the input body's callee table.
    Interned(CalleeId),
    /// A `DropWith::drop_with` trait method to intern during elaboration (`Callee::Method { key, args }`
    /// with `args = [self_ty, ctx_ty]`, interned in the output body's type overlay).
    Method { key: ItemKey, self_ty: PTy, ctx_ty: DropWithCtxTy },
}

/// How the context local is passed as the second argument to `DropWith::drop_with(self, cx)`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum DropWithContextPass {
    /// Borrow `context_local` (`&local` or `&mut local`): owned binding supplying `&X` or `&mut X`.
    Borrow { borrow_mut: bool, context_ref_ty: Option<PTy> },
    /// Reborrow `*context_local` (`&*local` or `&mut *local`): `&mut X` binding supplying `&X` or `&mut X`.
    Reborrow { borrow_mut: bool, context_ref_ty: Option<PTy> },
    /// Copy `context_local` directly (`Operand::Copy(local)`): `&X` binding supplying `&X`, or `Copy` `X` by value.
    CopyLocal,
}

/// How a field or array element is projected inside a [`StructuralDropNode::Fields`] sequence.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum StructuralProj {
    /// Struct, tuple, or downcast-variant field `.index` whose type `ty` lives in
    /// [`StructuralDropTree::types`] (when `Some`) or the body's type table.
    Field { index: u32, ty: PTy },
    /// Fixed-size array element `[offset]` (`from_end = false`).
    ConstIndex { offset: u32, min_length: u32 },
}

/// One child field edge in a [`StructuralDropNode::Fields`] sequence.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct StructuralField {
    pub proj: StructuralProj,
    /// Index into [`StructuralDropTree::nodes`].
    pub node: u32,
    /// If true, guard this field's drop with its own drop flag (partially/conditionally moved).
    pub maybe_flag: bool,
}

/// One variant arm in a [`StructuralDropNode::Enum`] switch.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct StructuralArm {
    pub variant: u32,
    pub discr: u128,
    /// Index into [`StructuralDropTree::nodes`] (evaluated on `Proj::Downcast(variant)`).
    pub node: u32,
}

/// One node in a compiler-synthesized structural teardown tree for a composite
/// (`struct`, `enum`, tuple, array) containing `DropWith<C>` fields (and optionally
/// standard `Drop` fields).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum StructuralDropNode {
    /// Standard `Drop` of this sub-place (`StmtKind::Drop`).
    NormalDrop,
    /// Contextual `DropWith<C>` call on this sub-place.
    /// Any `PTy` inside `callee` (`self_ty`, `ctx_ty`) lives in [`StructuralDropTree::types`]
    /// when `Some`, otherwise in the body's type table.
    DropWith {
        callee: DropWithCallee,
        context_local: Local,
        pass: DropWithContextPass,
        unit_ty: Option<PTy>,
    },
    /// Elided `DropWith<C>` (e.g. `#[blaze::bump_alloc]` POD payload) — 0 instructions.
    Elide,
    /// Drop a sequence of projected child fields (in the order listed, e.g. reverse
    /// declaration order): `fields[start..end]`.
    Fields { start: u32, end: u32 },
    /// Switch on `Value::Discriminant(place)` (stored in a temp of `discr_ty`, which lives in
    /// [`StructuralDropTree::types`] when `Some`) and run the matching variant arm in
    /// `arms[start..end]`.
    Enum { discr_ty: PTy, start: u32, end: u32 },
    /// Counted LIFO teardown loop for a fixed-size array `[T; len]` of arbitrary length:
    /// decrements an index local from `len` down to `0` and runs `nodes[elem_node]` on
    /// `place[idx]` (with unwind cleanup continuing over remaining elements `idx - 1..0`).
    ArrayLoop {
        len: u64,
        /// Index into [`StructuralDropTree::nodes`] for one element `place[idx]`.
        elem_node: u32,
        /// `usize` type handle in [`StructuralDropTree::types`] (when `Some`) or body types;
        /// `PTy(NONE)` interns `PNode::Uint(UintTy::Usize)` automatically.
        usize_ty: PTy,
    },
}

/// Flat arena of structural teardown nodes for a body's [`DropWithPlan::Structural`] plans.
#[derive(Clone, Copy, Debug, Default)]
pub struct StructuralDropTree<'f> {
    pub nodes: &'f [StructuralDropNode],
    pub fields: &'f [StructuralField],
    pub arms: &'f [StructuralArm],
    /// Optional type table holding all `PTy`s referenced by `StructuralProj::Field::ty`,
    /// `StructuralDropNode::DropWith`, and `StructuralDropNode::Enum::discr_ty`.
    pub types: Option<PTys<'f>>,
}

/// How a `Drop` row for a `#[blaze::linear]` `DropWith<C>` place is elaborated.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum DropWithPlan {
    /// Standard `Drop` (not a contextual `DropWith<C>` teardown).
    Normal,
    /// Rewrite `Drop(place)` into `Call { callee, args: [Move(place), ctx_arg] }`.
    Elaborate {
        callee: DropWithCallee,
        context_local: Local,
        pass: DropWithContextPass,
        /// Unit return type `()`, or `None` to intern `()` in the output body's type overlay.
        unit_ty: Option<PTy>,
    },
    /// 0-instruction elision: `DropWith<C>` resolved to a `#[blaze::bump_alloc]` / `BumpAlloc`
    /// region and the dropped payload needs no drop (`!needs_drop`).
    Elide,
    /// Compiler-synthesized structural field-by-field teardown rooted at `nodes[root]` in
    /// [`DropFacts::structural_drops`].
    Structural { root: u32 },
    /// Required `DropWith<C>` context has 0 live matching bindings in scope (compile error).
    MissingContext { required_ty: PTy },
    /// Required `DropWith<C>` context matches 2+ live bindings in scope (compile error).
    AmbiguousContext { first: Local, second: Local },
}

/// The move check's and the type table's answers the pass reads.
pub trait DropFacts {
    /// The state of the place `drop` (a `Drop` row of the input body) names, at that row.
    fn at(&self, drop: Stmt) -> DropState<'_>;
    /// Whether values of `ty` (a type of the checked record) need drop.
    fn needs_drop(&self, ty: PTy) -> NeedsDrop;
    /// The checked record's `bool`: the type of every drop flag.
    fn bool_ty(&self) -> PTy;
    /// Optional checked-record type table, enabling overlay type/list interning for synthesized
    /// `DropWith::drop_with` callees, reference temporaries, and unit return types.
    fn type_table(&self) -> Option<PTys<'_>> {
        None
    }
    /// The type reached by non-field projection `proj` from `parent_ty` (`Deref`, `DerefBox`,
    /// `Index`, `ConstIndex`, `Subslice`, `Downcast`). Defaults to `None` (`Downcast` falls back
    /// to `parent_ty`; other non-field projections without an answer refuse with
    /// [`crate::ElabError::PlaceType`]).
    fn project_ty(&self, _parent_ty: PTy, _proj: Proj) -> Option<PTy> {
        None
    }
    /// How a `Drop` row for a `#[blaze::linear]` `DropWith<C>` place is elaborated.
    /// Defaults to [`DropWithPlan::Normal`] (standard `Drop` elaboration).
    fn drop_with(&self, _drop: Stmt) -> DropWithPlan {
        DropWithPlan::Normal
    }
    /// Flat structural teardown arena for any [`DropWithPlan::Structural`] plans in this body.
    fn structural_drops(&self) -> StructuralDropTree<'_> {
        StructuralDropTree::default()
    }
    /// Whether `ty` is an `&out T` reference whose dereferenced pointee `(*arg)` starts
    /// uninitialized at function entry (so its drop flag initializes to `false`, not `true`).
    fn is_out_ref(&self, _ty: PTy) -> bool {
        false
    }
}

/// Summary of `blaze_flow::moves::inits` (`drop_kind`) for one `StmtKind::Drop` row when driving
/// [`crate::elaborate`] directly from `blaze-body-flow::Projected::drop_kinds`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum MoveInitState {
    /// Definitely initialized on every reaching path (`DropKind::Static`).
    Init,
    /// Uninitialized or unreachable on every path (`DropKind::Nothing`).
    Uninit,
    /// Initialized on some paths (`DropKind::Flag`): emit a drop flag.
    Maybe,
}

/// Ready-made [`DropFacts`] adapter backed by sorted `(Stmt, MoveInitState)` answers from
/// `blaze_flow::moves::inits` (`blaze-body-flow::Projected::drop_kinds`), removing manual
/// boilerplate for wiring `blaze-flow::moves::inits` directly into [`crate::elaborate`].
pub struct InitsDropFacts<'a, N, P, D = fn(Stmt) -> DropWithPlan> {
    /// Sorted by `Stmt` (ascending, matching `Projected::drop_kinds` row order).
    pub states: &'a [(Stmt, MoveInitState)],
    /// `bool` type handle in the body's type table.
    pub bool_ty: PTy,
    /// Optional checked-record type table for `DropWith` overlay interning.
    pub tys: Option<PTys<'a>>,
    /// Drop-need predicate over `PTy`.
    pub needs_drop: N,
    /// Optional non-field projection type resolver.
    pub project_ty: P,
    /// Per-statement `DropWith<C>` elaboration plan resolver.
    pub drop_with: D,
    /// Optional structural teardown arena for [`DropWithPlan::Structural`] plans.
    pub structural: StructuralDropTree<'a>,
}

impl<N, P, D> DropFacts for InitsDropFacts<'_, N, P, D>
where
    N: Fn(PTy) -> NeedsDrop,
    P: Fn(PTy, Proj) -> Option<PTy>,
    D: Fn(Stmt) -> DropWithPlan,
{
    fn at(&self, drop: Stmt) -> DropState<'_> {
        match self.states.binary_search_by_key(&drop.0, |&(s, _)| s.0) {
            Ok(i) => match self.states.get(i).map(|&(_, st)| st) {
                Some(MoveInitState::Init) => DropState::Init,
                Some(MoveInitState::Uninit) => DropState::Uninit,
                Some(MoveInitState::Maybe) | None => DropState::Maybe,
            },
            // Cleanup-block drops are absent from the projected flow: guard them conservatively
            // with a drop flag (or leave `Maybe` so unwind respects dynamic initialization).
            Err(_) => DropState::Maybe,
        }
    }

    fn needs_drop(&self, ty: PTy) -> NeedsDrop {
        (self.needs_drop)(ty)
    }

    fn bool_ty(&self) -> PTy {
        self.bool_ty
    }

    fn type_table(&self) -> Option<PTys<'_>> {
        self.tys
    }

    fn project_ty(&self, parent_ty: PTy, proj: Proj) -> Option<PTy> {
        (self.project_ty)(parent_ty, proj)
    }

    fn drop_with(&self, drop: Stmt) -> DropWithPlan {
        (self.drop_with)(drop)
    }

    fn structural_drops(&self) -> StructuralDropTree<'_> {
        self.structural
    }
}
