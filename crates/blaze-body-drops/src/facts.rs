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
use blaze_body::body::PTy;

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

/// How a `Drop` row for a `#[blaze::linear]` `DropWith<C>` place is elaborated.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum DropWithPlan {
    /// Standard `Drop` (not a contextual `DropWith<C>` teardown).
    Normal,
    /// Rewrite `Drop(place)` into `Call { callee, args: [Move(place), Ref(context_local)] }`.
    Elaborate {
        callee: CalleeId,
        context_local: Local,
        borrow_mut: bool,
        /// Type of the borrowed context reference (`&C` or `&mut C`) and unit return type `()`.
        context_ref_ty: PTy,
        unit_ty: PTy,
    },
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
pub struct InitsDropFacts<'a, N, P> {
    /// Sorted by `Stmt` (ascending, matching `Projected::drop_kinds` row order).
    pub states: &'a [(Stmt, MoveInitState)],
    /// `bool` type handle in the body's type table.
    pub bool_ty: PTy,
    /// Drop-need predicate over `PTy`.
    pub needs_drop: N,
    /// Optional non-field projection type resolver.
    pub project_ty: P,
}

impl<N, P> DropFacts for InitsDropFacts<'_, N, P>
where
    N: Fn(PTy) -> NeedsDrop,
    P: Fn(PTy, Proj) -> Option<PTy>,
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

    fn project_ty(&self, parent_ty: PTy, proj: Proj) -> Option<PTy> {
        (self.project_ty)(parent_ty, proj)
    }
}
