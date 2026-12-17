//! The linearity check: a value of a `#[blaze::linear]` type, or an error of a
//! `#[blaze::must_handle]` type, is never dropped implicitly (docs/plan/design/linear.md,
//! errors-must-be-handled.md phase 2). It runs once per checked body, after the borrow check
//! lowered it, from front2's borrow_linear.rs, and its findings refuse the item as a borrow
//! error does.
//!
//! **Gate.** The body's expression and pattern types are asked first ([`Types::holds`], each
//! ADT's summary from [`LinearFacts`]); a body none of whose types holds a marked value is
//! [`LinearOutcome::NoLinear`] and is not lowered again: a program with no mark pays one walk of
//! its types and nothing else.
//!
//! **Flow.** Otherwise the body is lowered once more with the lowering's [`Hooks`] on (each place
//! row's type, each aggregate's expression, each switch's arms), and a forward may-analysis runs
//! over the flow's place rows with four bits a row (`OWN_*`: the row is itself a marked value,
//! live; `REST_*`: a part of it no row covers may hold one). A move clears the moved
//! rows. Only a full by-value destructure consumes the enclosing linear mark. A
//! write sets the written rows from the value (a call's result: everything its type holds; a
//! move: the moved rows' bits; a constant: only its own mark; an aggregate: each operand into
//! its field); a switch edge applies what its arm's pattern proves ([`Pass::narrow`], the whole
//! pattern, nested: rows of other variants hold nothing at every level, a part no row covers
//! holds what its subpattern lets through, an or-pattern proves what one of its alternatives
//! does, and a variant test of a must-handle error consumes it); a failed unguarded arm proves
//! its `Not` facts to the later arms. A `StorageDead`, a `Drop`, an overwrite or a `Return`
//! that meets a set bit is a finding.
//!
//! **Async.** An `async fn`'s root block is lowered as the borrow check lowers it (coroutine.rs
//! `lower_async_linear`) and checked like any body, with rule 5 at each `Suspend`: a linear
//! value live there is a finding ([`LinearKind::InCoroutine`]); an `.await`'s own result is
//! made at the resumption (its poll's `Pending` edge holds nothing, `EdgeFact::Pending`), so
//! only a value made before the `.await` and ended after it is live there; the cancel edge (the future
//! dropped there) is followed holding nothing, as unwinding is not walked (rule 3; a must-handle
//! error dropped by a cancellation is not the body's drop, errors-must-be-handled.md phase 2).
//!
//! **Closures** (linear.md rule 8). Each closure of the body that names a marked value (an
//! expression or pattern of a holding type inside its range) is its own flow, as it is for the
//! borrow check (closure.rs `lower_closure_linear`): its arguments (the captures the body owns,
//! then its parameters) are live on entry and must be consumed on every exit, exactly as a fn's
//! parameters are; its return place hands what it holds to the caller. In the owner, a closure
//! type of this body holds what its by-value captures hold ([`Types::holds`]), so the closure
//! value made at the expression (an aggregate of its captures) carries them: calling an `FnOnce`
//! closure moves it (consumed), giving it to a call moves it (consumed, the rule 4 hole), and
//! dropping it uncalled is the finding. A by-value capture of an `Fn`/`FnMut` closure is reached
//! through `&self` in the body, so nothing can consume it: a finding at the closure,
//! [`LinearKind::HeldByFnClosure`].
//!
//! Generic admission and implicit drops ask the same contextual teardown question at the
//! statement where ownership changes. The type still carries its mark for moves and leaks.
//! Error exits follow the strict reading of rule 6. Unsupported cases include `async`
//! closures (a marked value named anywhere inside one is a finding,
//! [`LinearKind::InAsyncBlock`]).
//!
//! **Async blocks nested in a body** (2026-11-28 round 4, uncompiled) are checked as closures
//! are: each that names a marked value is lowered again as its own flow (coroutine.rs
//! `lower_async_linear` of the block) with its captures live on entry, rule 5 at each of its
//! suspensions (a linear value held across one is a finding; a must-handle one is not); in the
//! owner, its future holds what its by-value captures hold ([`Types::futs`]), so a future
//! holding a linear capture must be awaited, run or handed on like any linear value.
//!
//! **Inline const blocks** (2026-11-28 round 5, uncompiled): each that names a marked value is
//! lowered again as its own flow (const_block.rs `lower_const_block_linear`), with no arguments
//! (it names none of the owner's locals); its value, which the owner takes as a constant, is a
//! new value at each evaluation, so a block whose type holds a marked value is
//! [`LinearKind::FromConst`], as a `const` item's read is.
//!
//! **Proved empty behind a reference** ([`OPEN`]): a place behind a reference is untracked,
//! but a switch that proves it holds nothing (`if self.x.is_none()`, `if let None = &self.x`,
//! a tuple scrutinee `(&due, ..)` matched `(None, ..)`) lets the next write to it overwrite
//! nothing, until a call, a drop, a suspension or a write through a reference.
//!
//! **Rows shown.** With a `show` sink ([`check_linear`]), each flow checked writes its place
//! rows (local, parent, projection, the bits its type gives) and, per statement of the last
//! pass, the rows whose bits are set after it ([`Pass::show_rows`]): what the pass saw.

use blaze_flow::flow::{Block, BorrowKind, Flow, Local, Operand, Origin, Place, Proj, Stmt, StmtKind, Value};
use blaze_flow::{LocalBorrowState, ScratchVec};
use blaze_own::blaze_int::Cast;
use blaze_own::Vec;
use blaze_typeck::drop_with::{BindingForm, BorrowState};
use blaze_typeck::{BodyView, CaptureKind, Checked, ClosureKind, Def, Expr, ExprId, ItemKey, Mutbl, PNode, PTy, PTys, Pat, PatId};
use core::alloc::Allocator;
use core::fmt::Write;

use crate::lower::identity::{Identity, Role};
use crate::lower::{Facts, Form, Refusal};

/// The two kinds of marked value, as bits.
const L: u8 = 1;
const M: u8 = 2;
/// Memo-only evidence of an owned linear type parameter. The head resolver sees
/// concrete impls but cannot prove teardown of an abstract linear argument.
const LINEAR_PARAM: u8 = 4;
/// Only this body knows the captured types. Head summaries cannot see them.
const LINEAR_CAPTURE: u8 = 8;
/// Sentinel for uncached entries in `Types::memo`.
const MEMO_UNSET: u8 = u8::MAX;
/// A row's state: `OWN` bits are `L`/`M`, `REST` bits are the same shifted by two.
const OWN: u8 = L | M;
const REST_SHIFT: u8 = 2;

/// An ADT's own mark.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mark {
    None,
    /// `#[blaze::linear]`.
    Linear,
    /// `#[blaze::must_handle]`.
    MustHandle,
}

/// What a part (a field, or an ADT as a whole) holds: `fixed` the marked kinds it holds at every
/// instantiation (bits `1` linear, `2` must-handle), `args` the type arguments (bit `i`, the
/// ADT's `i`th generic) whose marked values it holds.
/// `args_m`: the arguments whose must-handle values it holds, independent of linearity. A struct
/// holds none (errors-must-be-handled.md phase 2: a move into a struct's field consumes the
/// error; the struct is ordinary); an enum, a tuple and a `#[blaze::holds]` type hold them.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Holds {
    pub fixed: u8,
    pub args: u64,
    pub args_m: u64,
}

impl Holds {
    /// Every argument, linear and must-handle values alike (a `#[blaze::holds]` type).
    pub const ALL_ARGS: Holds = Holds { fixed: 0, args: u64::MAX, args_m: u64::MAX };

    pub fn union(self, o: Holds) -> Holds {
        Holds { fixed: self.fixed | o.fixed, args: self.args | o.args, args_m: self.args_m | o.args_m }
    }

    /// The same, holding no must-handle value (a struct's field).
    pub fn without_must_handle(self) -> Holds {
        Holds { fixed: self.fixed & !M, args: self.args, args_m: 0 }
    }

    pub fn without_linear(self) -> Holds {
        Holds { fixed: self.fixed & !L, args: 0, args_m: self.args_m }
    }
}

/// The kind bits of a [`Holds::fixed`]: a linear value.
pub const HOLDS_LINEAR: u8 = L;
/// The kind bits of a [`Holds::fixed`]: a must-handle value.
pub const HOLDS_MUST_HANDLE: u8 = M;

/// What the check reads of an ADT ([`LinearFacts::adt`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LinearAdt {
    pub mark: Mark,
    /// Ordinary Drop owns teardown of the fields, including projected flow rows.
    pub drop_boundary: bool,
    /// What its fields hold, all variants together, and a holder's arguments.
    pub holds: Holds,
    pub is_enum: bool,
    pub variants: u32,
    /// `Box` (`owned_box`): its content is argument 0, behind `DerefBox`.
    pub boxed: bool,
    /// `#[blaze::holds]` (rule 7): it holds each of its type arguments, though no field does.
    pub holder: bool,
}

impl LinearAdt {
    pub fn drop_boundary(mark: Mark, has_drop: bool, has_drop_with: bool) -> bool {
        has_drop && mark != Mark::Linear && !has_drop_with
    }
}

/// What a call does to a marked value it is given by value, beyond moving it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Callee {
    Plain,
    /// `mem::forget`, `mem::drop`, `ManuallyDrop::new`, `Box::leak`: drops or leaks the value
    /// on purpose (linear.md "What it is").
    Forgets,
    /// A generic function whose type parameters in owned or `&mut`/`*mut` input positions lack
    /// `#[blaze::linear]` (linear.md rule 4 / M5): `unmarked_input_params` has bit `i` set for
    /// each generic parameter index `i < 64` appearing in a non-`#[blaze::consumes]` input
    /// without `#[blaze::linear]`. An unresolved obligation at the call is [`LinearKind::GenericSink`].
    Generic { unmarked_input_params: u64 },
    /// A test of its `&` receiver's variant (Option and Result predicates): given nothing
    /// by value; when its `bool` is switched on right after, the receiver is variant `on_true`
    /// on the `true` edge and `on_false` on the other (variant indices of the receiver's enum),
    /// so `if x.is_none() { x = Some(e) }` overwrites nothing ([`Pass::new`]'s tests).
    Discriminates { adt: ItemKey, on_true: u32, on_false: u32 },
}

/// One live lexical candidate binding visible at a `DropWith<C>` drop point.
#[derive(Clone, Copy, Debug)]
pub struct DropWithCandidate {
    pub local: u32,
    /// Incidental bindings are at zero, owner capabilities at one, then lexical blocks.
    pub depth: u32,
    pub converted: bool,
    /// Peeled base type (`X` for `X`, `&X`, `&mut X`) in the body's `PTys` table.
    pub base_ty: PTy,
    pub form: BindingForm,
    pub initialized: bool,
    pub borrow: BorrowState,
}

impl DropWithCandidate {
    /// Search one frame at a time, preferring direct matches to Provide conversions.
    /// Only a missing match permits continuing to the next tier.
    pub fn tiers(candidates: &[Self]) -> impl Iterator<Item = &[Self]> {
        candidates.chunk_by(|a, b| a.depth == b.depth && a.converted == b.converted)
    }
}

fn binding_form(tys: PTys<'_>, ty: PTy) -> (PTy, BindingForm) {
    if let Ok(PNode::Ref(m, inner)) = tys.node(ty) {
        let form = match m {
            Mutbl::Not => BindingForm::SharedRef,
            Mutbl::Mut => BindingForm::MutRef,
        };
        (inner, form)
    } else {
        (ty, BindingForm::Owned)
    }
}

/// The check's questions (front2 borrow_linear.rs answers them from the head records). `None`:
/// not read, and the body is not checked ([`NotChecked::Fact`]), never taken as unmarked.
pub trait LinearFacts {
    fn adt(&self, adt: ItemKey) -> Option<LinearAdt>;
    fn field(&self, adt: ItemKey, variant: u32, field: u32) -> Option<Holds>;
    fn field_count(&self, adt: ItemKey, variant: u32) -> Option<u32>;
    fn callee(&self, callee: ItemKey) -> Callee;
    /// The body's owner is `#[blaze::consumes]`: its by-value parameters are not linear in it.
    fn owner_consumes(&self) -> bool;
    fn owner_using_params(&self) -> &[blaze_typeck::UsingParam] {
        &[]
    }
    /// Bitmask of the body's owner's generic type parameter indices (`0..64`) carrying
    /// `#[blaze::linear]`.
    fn owner_linear_params(&self) -> u64 {
        0
    }
    /// Bitmask of the body's owner's input parameter indices (`0..64`, 0 = first param / `self`)
    /// carrying `#[blaze::consumes]`.
    fn owner_consumes_params(&self) -> u64 {
        0
    }
    /// Fast check: `true` if `self_ty` (in `tys`) may be dropped via `DropWith<C>` (directly or
    /// as a structural composite struct/enum/tuple/array containing `DropWith` fields).
    fn may_have_drop_with(&self, _tys: PTys<'_>, _self_ty: PTy) -> bool {
        false
    }
    /// Resolves `DropWith<C>` for `self_ty` (in `tys`) across ALL matching impls and structural
    /// composite fields against the live lexical `candidates` in scope.
    ///
    /// - `None`: `self_ty` is not `DropWith`-droppable (caller emits `Dropped`/`Overwritten`).
    /// - `Some(Ok(()))`: every required `DropWith<C>` context resolved uniquely.
    /// - `Some(Err(kind))`: `DropWith<C>` applies, but resolution failed (`DropWithMissing`,
    ///   `DropWithAmbiguous`, `DropWithBlockedByBorrow`, or `DropWithUninitialized`).
    fn resolve_drop_with(
        &self,
        _tys: PTys<'_>,
        _self_ty: PTy,
        _candidates: &[DropWithCandidate],
    ) -> Option<Result<(), LinearKind>> {
        None
    }
    /// Report each selected binding and whether teardown takes its value.
    /// A conversion supplies its result by value without consuming the provider.
    /// Single-context resolvers that report only success must conservatively
    /// treat a matching owned binding as moved. Composite and borrowing
    /// resolvers report the selected passing mode for each leaf directly.
    fn resolve_drop_with_tracking(
        &self,
        tys: PTys<'_>,
        self_ty: PTy,
        candidates: &[DropWithCandidate],
        used: &mut dyn FnMut(u32, bool) -> Result<(), LinearKind>,
    ) -> Option<Result<(), LinearKind>> {
        if let Err(kind) = self.resolve_drop_with(tys, self_ty, candidates)? {
            return Some(Err(kind));
        }
        for binding in candidates {
            if self.resolve_drop_with(tys, self_ty, core::slice::from_ref(binding)) == Some(Ok(())) {
                return Some(used(binding.local, !binding.converted && binding.form == BindingForm::Owned));
            }
        }
        Some(Err(LinearKind::DropWithMissing))
    }
}

/// Why a value is reported.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum LinearKind {
    /// Dropped where its scope, a temporary or an early exit (`return`, `?`, `break`) ends.
    Dropped,
    /// Overwritten while it held one.
    Overwritten,
    /// Written over or dropped behind a reference: the old value is dropped untracked.
    BehindRef,
    /// Given to `mem::forget`, `mem::drop`, `ManuallyDrop::new` or `Box::leak`.
    Forgotten,
    /// A must-handle error given to a `Result` method that drops it.
    Discarded,
    /// Passed to a generic function whose type parameter lacks `#[blaze::linear]` (linear.md
    /// rule 4 / M5): the callee may drop it without returning it.
    GenericSink,
    /// Captured by value into an `Fn` or `FnMut` closure (rule 8): its body reaches the value
    /// through `&self` and cannot move it, so the closure value's drop is the only end it has.
    HeldByFnClosure,
    /// A linear value live at a suspension of an `async` body (rule 5): the future may be
    /// dropped there, where no code of the body runs.
    InCoroutine,
    /// Named inside an `async` closure: its body is not checked yet (a nested `async` block's
    /// is, as its own flow).
    InAsyncBlock,
    /// Read from a `const` or `static` (a copy of a marked value), or the value of an inline
    /// `const { .. }` block (an anonymous `const`: each evaluation site makes a new one).
    FromConst,
    /// A marked type that is `Copy` (linear.md "Copy"): every read of it makes a second value
    /// that must be ended, where no move is, so "ended once" means nothing for it.
    CopyMarked,
    /// A `#[blaze::linear]` `DropWith<C>` value dropped with 0 matching live context bindings in scope.
    DropWithMissing,
    /// A `#[blaze::linear]` `DropWith<C>` value dropped with 2+ matching live context bindings in scope.
    DropWithAmbiguous,
    /// A `#[blaze::linear]` `DropWith<C>` value dropped while its sole matching context binding is blocked by an active borrow.
    DropWithBlockedByBorrow,
    /// A `#[blaze::linear]` `DropWith<C>` value dropped while its sole matching context binding is uninitialized or moved out.
    DropWithUninitialized,
}

/// One finding, at an item-relative range.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LinearFinding {
    pub lo: u32,
    pub hi: u32,
    pub kind: LinearKind,
    /// The value is a must-handle error (`#[blaze::must_handle]`), not a linear value.
    pub must_handle: bool,
}

/// What the check found.
pub enum LinearOutcome<A: Allocator> {
    /// No type of the body holds a marked value: there was nothing to check.
    NoLinear,
    /// The check ran to the end of the body's flow; empty findings is a clean body.
    Checked(Vec<LinearFinding, A>),
}

/// Why the check did not run to the end: the body is "not checked", never a pass.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NotChecked {
    Lowering(Refusal),
    /// ADT `adt`'s summary was not read where the check met it (`at`): the facts hold no
    /// answer for it (front2 borrow_linear.rs gathers every ADT the body's types and the
    /// gathered ADTs' fields reach in owned positions, so an ADT asked past those is a bug of
    /// the asking or the gathering, named by both).
    Fact { adt: ItemKey, at: MetAt },
    /// A table or a pass bound was reached (rule 18): which, and its limit.
    Bound { what: &'static str, limit: u64 },
    /// A place row the lowering made without naming its type (none should exist: every row
    /// comes from `set_local` or `project_mark`); refused, never taken as holding nothing.
    Untyped(Place),
}

/// Where the check met an ADT it asked about ([`NotChecked::Fact`], rule 19).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MetAt {
    /// At an expression, a pattern or a statement: its item-relative range.
    Range { lo: u32, hi: u32 },
    /// Laying out the place rows of local `local` (before any statement is walked).
    Row { local: u32 },
}

/// A place row's type as the lowering named it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Slot {
    Unset,
    /// A reference the lowering made (an overloaded deref's or index's temporary): owns nothing.
    Ref,
    Ty(PTy),
}

/// The lowering's tables for the check, filled only when [`check_linear`] lowers.
pub(crate) struct Hooks<A: Allocator + Copy> {
    place_ty: Vec<Slot, A>,
    aggs: Vec<(Stmt, ExprId, bool), A>,
    arms: Vec<(Stmt, ExprId), A>,
    lets: Vec<(Stmt, PatId), A>,
    /// The switch an or-pattern that binds makes to bind each alternative (pattern_forms.rs
    /// `or_alternatives`), and the or-pattern: edge `i` is alternative `i`.
    ors: Vec<(Stmt, PatId), A>,
}

impl<A: Allocator + Copy> Hooks<A> {
    pub(crate) fn new_in(alloc: A) -> Self {
        Hooks { place_ty: Vec::new_in(alloc), aggs: Vec::new_in(alloc), arms: Vec::new_in(alloc), lets: Vec::new_in(alloc), ors: Vec::new_in(alloc) }
    }

    /// Row `p`'s type (`None`: a reference the lowering made).
    pub(crate) fn place_ty(&mut self, p: Place, t: Option<PTy>) {
        let i = p.index();
        if self.place_ty.len() <= i {
            self.place_ty.resize(i + 1, Slot::Unset);
        }
        self.place_ty[i] = match t {
            Some(t) => Slot::Ty(t),
            None => Slot::Ref,
        };
    }

    pub(crate) fn aggregate(&mut self, s: Stmt, e: ExprId, fmt: bool) {
        self.aggs.push((s, e, fmt));
    }

    pub(crate) fn match_arms(&mut self, s: Stmt, e: ExprId) {
        self.arms.push((s, e));
    }

    pub(crate) fn let_branch(&mut self, s: Stmt, pat: PatId) {
        self.lets.push((s, pat));
    }

    pub(crate) fn or_branch(&mut self, s: Stmt, pat: PatId) {
        self.ors.push((s, pat));
    }

    /// Polarity of a two-way bool switch. Hooks are appended in statement order.
    /// Only BranchOn switches on bool without a pattern hook. Negation swaps
    /// the destination blocks, preserving the true-then-false convention.
    fn bool_edges(&self, body: &BodyView<'_>, s: Stmt) -> Option<[bool; 2]> {
        if self.lets.binary_search_by_key(&s, |&(stmt, _)| stmt).is_ok()
            || self.ors.binary_search_by_key(&s, |&(stmt, _)| stmt).is_ok()
        {
            return None;
        }
        let Ok(i) = self.arms.binary_search_by_key(&s, |&(stmt, _)| stmt) else { return Some([true, false]) };
        let Expr::Match { arms, .. } = body.exprs.get(self.arms[i].1.ix())? else { return None };
        let [a, b] = body.arms.get(arms.range())? else { return None };
        if a.guard.is_some() || b.guard.is_some() {
            return None;
        }
        let Pat::Lit(blaze_typeck::Lit::Bool(first)) = body.pats.get(strip(body, a.pat).ix())? else { return None };
        let second = body.pats.get(strip(body, b.pat).ix())?;
        if matches!(second, Pat::Wild | Pat::Bind { sub: None, .. }) {
            return Some([*first, !*first]);
        }
        let Pat::Lit(blaze_typeck::Lit::Bool(last)) = second else { return None };
        Some([*first, *last])
    }
}

/// `pat` with its `x @` bindings taken off.
fn strip(body: &BodyView<'_>, mut pat: PatId) -> PatId {
    for _ in 0..MOST_PATH {
        let Some(Pat::Bind { sub: Some(s), .. }) = body.pats.get(pat.ix()) else { break };
        pat = *s;
    }
    pat
}

/// The most nested type steps one `holds` question takes (rule 18).
const MOST_TY_DEPTH: u32 = 128;
/// Retain the budget of 2^23 pairs of state bytes and their origin slots.
/// A sparse entry includes the place key as well as the row.
const MOST_STATE_BYTES: usize = (1 << 23) * (2 + core::mem::size_of::<Option<blaze_flow::flow::Span>>());
const TY_BOUND: NotChecked = NotChecked::Bound {
    what: "the linearity check's type walk (nesting)", limit: Cast::<u32, u64>::widen(MOST_TY_DEPTH),
};
const INDEX_BOUND: NotChecked = NotChecked::Bound {
    what: "the linearity check's table indices", limit: Cast::<u32, u64>::widen(u32::MAX),
};

fn table_index(body: &BodyView<'_>, i: usize) -> Result<u32, NotChecked> {
    blaze_own::blaze_int::len32(i).map_err(|cause| {
        NotChecked::Lowering(Refusal::failure(body.owner, crate::lower::range_of(body, body.root), crate::lower::LowerCause::LinearIndex(cause)))
    })
}

#[cfg(all(test, target_pointer_width = "64"))]
#[test]
fn linear_index_keeps_the_rejected_value() {
    let mut b = blaze_typeck::fixture::Bb::new();
    let root = b.block(&[], None);
    let body = b.view(ItemKey(1), root);
    let Err(NotChecked::Lowering(Refusal {
        form: Form::OneRule { why: crate::lower::OneRuleWhy::FactRefused(crate::lower::LowerCause::LinearIndex(cause)), .. },
        ..
    })) = table_index(&body, usize::MAX) else { panic!("missing index cause") };
    assert_eq!(cause.value, blaze_own::blaze_int::Value::Unsigned(u128::from(u64::MAX)));
    assert_eq!((cause.from, cause.to), ("usize", "u32"));
}

/// The most projections a path between two rows has (rule 18).
const MOST_PATH: u32 = 32;
const PATH_LEN: usize = crate::index32(MOST_PATH);
/// The edge index of a suspension's cancel edge ([`Pass::succs`]).
const CANCEL: u32 = u32::MAX;

/// Each type's marked kinds, asked once.
struct Types<'t, 'l, A: Allocator + Copy> {
    tys: PTys<'t>,
    lin: &'l dyn LinearFacts,
    /// Dense memo indexed by `PTy::0` (`MEMO_UNSET` = uncomputed), eliminating O(N^2) linear scans.
    memo: Vec<u8, A>,
    /// The first type summary we cannot read or represent.
    unread: Option<NotChecked>,
    /// Where the check is now (what an unread ADT is met at).
    here: MetAt,
    bound: bool,
    /// The body's owner: a closure type of it (`PNode::Closure { owner, .. }`) holds what its
    /// by-value captures hold.
    owner: ItemKey,
    /// Per closure of the body, by ordinal (`Checked::closures` row), each by-value capture's
    /// type: `(ordinal, type)`, sorted. For a foreign closure we only have its substitutions.
    caps: Vec<(u32, PTy), A>,
    /// Per `async` block of the body (not an `async fn`'s root), each by-value capture's type:
    /// `(block, coroutine ordinal, type)`. Its future (`PNode::Future(block, ..)`, or
    /// `PNode::Coroutine { owner, ordinal, .. }` of this owner) holds what they hold: a future
    /// holding a linear capture is linear until it is run or handed on (linear.md rule 5).
    futs: Vec<(ExprId, u32, PTy), A>,
    /// Binding depths in the source body, shared by the owner and nested flows.
    capabilities: Vec<(PatId, u32), A>,
    /// Immutable direct aliases. Each flow still checks Copy and current loan state.
    aliases: Vec<(PatId, PatId, ExprId), A>,
}

impl<A: Allocator + Copy> Types<'_, '_, A> {
    fn note_unread(&mut self, k: ItemKey) {
        self.unread.get_or_insert(NotChecked::Fact { adt: k, at: self.here });
    }

    fn malformed_type(&mut self) -> u8 {
        let (start, end) = match self.here {
            MetAt::Range { lo, hi } => (lo, hi),
            MetAt::Row { .. } => (0, 0),
        };
        self.unread.get_or_insert(NotChecked::Lowering(Refusal {
            form: Form::Malformed,
            range: blaze_typeck::Range { start, end },
        }));
        L
    }

    fn adt(&mut self, k: ItemKey) -> Option<LinearAdt> {
        let a = self.lin.adt(k);
        if a.is_none() {
            self.note_unread(k);
        }
        a
    }

    fn mark_bits(m: Mark) -> u8 {
        match m {
            Mark::None => 0,
            Mark::Linear => L,
            Mark::MustHandle => M,
        }
    }

    fn param_bits(&self, i: u32) -> u8 {
        if i < 64 && (self.lin.owner_linear_params() & (1u64 << i)) != 0 { L } else { 0 }
    }

    /// The kinds of marked value `t` holds, itself or in a part.
    fn holds(&mut self, t: PTy) -> u8 {
        self.holds_at(t, 0) & OWN
    }

    /// What an async block holds through its by-value captures ([`Types::futs`]).
    fn future_holds(&mut self, key: u32, by_block: bool, depth: u32) -> u8 {
        // Block ids and coroutine ordinals both increase in expression order.
        let index = |(e, o, _): (ExprId, u32, PTy)| if by_block { e.0 } else { o };
        let mut i = self.futs.partition_point(|&row| index(row) < key);
        let mut bits = 0;
        while let Some(&row) = self.futs.get(i) {
            if index(row) != key {
                break;
            }
            bits |= self.holds_at(row.2, depth + 1);
            i += 1;
        }
        bits
    }

    fn held_list(&mut self, list: blaze_typeck::List, depth: u32) -> u8 {
        let Ok(children) = self.tys.list(list) else { return self.malformed_type() };
        let mut bits = 0;
        for &child in children {
            bits |= self.holds_at(child, depth + 1);
        }
        bits
    }

    fn holds_at(&mut self, t: PTy, depth: u32) -> u8 {
        if self.unread.is_some() {
            return L;
        }
        if self.bound || depth > MOST_TY_DEPTH {
            self.bound = true;
            return L;
        }
        let idx = crate::index32(t.0);
        if let Some(b) = self.memo.get(idx).copied().filter(|&bits| bits != MEMO_UNSET) {
            return b;
        }
        let tys = self.tys;
        let bits = match tys.node(t) {
            Ok(PNode::Adt(k, args)) => match self.adt(k) {
                Some(a) => {
                    let Ok(args) = tys.list(args) else { return self.malformed_type() };
                    Self::mark_bits(a.mark) | self.apply_at(a.holds, args, depth)
                }
                None => L,
            },
            Ok(PNode::Param(i)) => if self.param_bits(i) != 0 { L | LINEAR_PARAM } else { 0 },
            Ok(PNode::Tuple(l) | PNode::Record(_, l) | PNode::Union(l)
                | PNode::Alias { args: l, .. } | PNode::Opaque(_, l)
                | PNode::Dynamic(l) | PNode::ExTrait(_, l)) => self.held_list(l, depth),
            Ok(PNode::ExProj { args, term, .. }) => {
                self.held_list(args, depth) | self.holds_at(term, depth + 1)
            }
            Ok(PNode::Array(e, _) | PNode::Slice(e) | PNode::Pat(e, _)) => self.holds_at(e, depth + 1),
            // A closure of this body: what its by-value captures hold (rule 1, "captures of a
            // closure"), must-handle errors included (a closure is not a struct the error is
            // moved into: it hands the error to its body, which must handle it).
            Ok(PNode::Closure { owner, ordinal, args }) => {
                if owner == self.owner {
                    let mut b = 0;
                    let mut i = self.caps.partition_point(|&(o, _)| o < ordinal);
                    while let Some(&(o, ct)) = self.caps.get(i) {
                        if o != ordinal {
                            break;
                        }
                        b |= self.holds_at(ct, depth + 1);
                        i += 1;
                    }
                    if b & L != 0 { b | LINEAR_CAPTURE } else { b }
                } else {
                    self.held_list(args, depth)
                }
            }
            // The third field is the stored interior. Output belongs to the caller
            // only once the poll completes, not to an unpolled future.
            Ok(PNode::Future(block, _, interior)) => {
                self.future_holds(block.0, true, depth) | self.holds_at(interior, depth + 1)
            }
            Ok(PNode::Coroutine { owner, ordinal, args }) => {
                let substitutions = self.held_list(args, depth);
                if owner == self.owner {
                    substitutions | self.future_holds(ordinal, false, depth)
                } else {
                    substitutions
                }
            }
            Ok(
                PNode::Bool
                | PNode::Char
                | PNode::Int(_)
                | PNode::Uint(_)
                | PNode::Float(_)
                | PNode::Str
                | PNode::Never
                | PNode::Ref(_, _)
                | PNode::OutRef(_)
                | PNode::Ptr(_, _)
                | PNode::FnDef(_, _)
                | PNode::FnPtr(_, _)
                | PNode::Infer
                | PNode::Error
                | PNode::ConstValue { .. }
                | PNode::ConstParam(_)
                | PNode::ExAuto(_)
                | PNode::Foreign(_),
            ) => 0,
            Err(_) => return self.malformed_type(),
        };
        // A truncated child is not a summary of any of its parents.
        if self.bound || self.unread.is_some() {
            return bits | L;
        }
        if idx >= self.memo.len() {
            self.memo.resize(idx + 1, MEMO_UNSET);
        }
        self.memo[idx] = bits;
        bits
    }

    /// `h` at the type arguments `args`.
    fn apply(&mut self, h: Holds, args: &[PTy]) -> u8 {
        self.apply_at(h, args, 0) & OWN
    }

    fn apply_at(&mut self, h: Holds, args: &[PTy], depth: u32) -> u8 {
        if args.len() > 64 && (h.args | h.args_m) != 0 {
            self.unread.get_or_insert(NotChecked::Bound {
                what: "the linearity check's held argument mask",
                limit: 64,
            });
            return L;
        }
        let mut b = h.fixed;
        for (i, &a) in args.iter().enumerate().take(64) {
            let bit = 1u64 << i;
            if (h.args | h.args_m) & bit != 0 {
                let sub = self.holds_at(a, depth + 1);
                if h.args & bit != 0 {
                    b |= sub & !M;
                }
                if h.args_m & bit != 0 {
                    b |= sub & M;
                }
            }
        }
        b
    }

    fn field_count(&mut self, k: ItemKey, v: u32) -> u32 {
        match self.lin.field_count(k, v) {
            Some(n) => n,
            None => {
                self.note_unread(k);
                0
            }
        }
    }

    fn field_bits(&mut self, k: ItemKey, args: &[PTy], v: u32, f: u32) -> u8 {
        match self.lin.field(k, v, f) {
            Some(h) => self.apply(h, args),
            None => {
                self.note_unread(k);
                0
            }
        }
    }
}

/// The forms that can narrow a row, after peeling bindings.
enum Narrow {
    Or(blaze_typeck::List),
    Tuple(blaze_typeck::List, Option<u32>),
    Ctor,
    None,
}

fn narrowing(body: &BodyView<'_>, p: PatId) -> Narrow {
    match body.pats.get(p.ix()).copied() {
        Some(Pat::Or { alts }) => Narrow::Or(alts),
        Some(Pat::Tuple { elems, rest }) => Narrow::Tuple(elems, rest),
        Some(Pat::TupleStruct { .. } | Pat::Struct { .. } | Pat::Path(_)) => Narrow::Ctor,
        Some(Pat::Missing | Pat::Wild | Pat::Bind { .. } | Pat::Ref { .. } | Pat::Lit(_) | Pat::NegLit(_)
            | Pat::Record { .. } | Pat::Slice { .. } | Pat::Range { .. } | Pat::Regex { .. }) | None => Narrow::None,
    }
}

/// A pattern's field numbers increase after named fields are stably sorted. Consume
/// the written patterns once, retaining the first occurrence for repeated names.
fn matched_fields(subs: &[(u32, PatId)], n: u32) -> impl Iterator<Item = (u32, Option<PatId>)> + '_ {
    let mut i = 0;
    (0..n).map(move |f| {
        let sub = subs.get(i).and_then(|&(g, p)| (g == f).then_some(p));
        while subs.get(i).is_some_and(|&(g, _)| g == f) {
            i += 1;
        }
        (f, sub)
    })
}

#[derive(Clone, Copy)]
enum FieldTypes<'a> {
    Tuple(&'a [PTy]),
    Variant(ItemKey, u32),
}

type SavedRow = (Place, u8, Option<blaze_flow::flow::Span>);

/// A flow and its lowering tables, kept until every required body lowers successfully.
struct Checkable<'b, 'c, F: Facts, A: Allocator + Copy> {
    lower: blaze_own::Box<crate::lower::Lower<'b, 'c, F, A, crate::lower::one_call::Production>, A>,
    flow: Flow<A>,
    hooks: Hooks<A>,
    of: Of,
}

/// Whose flow a [`Checkable`] is.
#[derive(Clone, Copy)]
enum Of {
    /// The owner's (an `async fn`'s root block's included).
    Owner,
    /// Closure `e`'s. Its captures are checked where the enclosing flow creates it.
    Closure(ExprId),
    /// Nested `async` block `e`'s: its captures are its arguments.
    AsyncBlock(ExprId),
    /// Inline const block `e`'s (const_block.rs): no arguments, its value its return place.
    ConstBlock(ExprId),
}

/// Gate on marked types, lower every required flow, then check each to its end.
/// The linearity facts cover every ADT the body's types reach, behind references included
/// (front2 borrow_linear.rs gathers them). A place row
/// the lowering made, an auto-deref copy `*r` into an owned temporary among them, has a type
/// whose ADTs are in owned or pointee positions of an expression's or pattern's type. One
/// asked past that is [`NotChecked::Fact`], never an answer. `show`: each flow checked writes
/// its rows there, and its bits after each statement ([`Pass::show_rows`]).
pub fn check_linear<A: Allocator + Copy, F: Facts>(
    body: &BodyView<'_>,
    ck: &Checked<'_>,
    facts: &F,
    lin: &dyn LinearFacts,
    mut show: Option<&mut (dyn Write + '_)>,
    alloc: A,
) -> Result<LinearOutcome<A>, NotChecked> {
    // Each closure's by-value captures, by ordinal: what its type holds in the owner.
    let closures = ck.closures.column::<0>();
    let mut caps: Vec<(u32, PTy), A> = Vec::new_in(alloc);
    for (ordinal, &ce) in closures.iter().enumerate() {
        for f in ck.env_fields_by::<blaze_typeck::Places>(ce) {
            if f.how != CaptureKind::ByValue {
                continue;
            }
            let Some(t) = f.place_ty(ck) else {
                return Err(NotChecked::Lowering(Refusal { form: Form::Malformed, range: crate::lower::range_of(body, ce) }));
            };
            caps.push((table_index(body, ordinal)?, t));
        }
    }
    // Each nested `async` block's by-value captures: what its future holds in the owner.
    let mut futs: Vec<(ExprId, u32, PTy), A> = Vec::new_in(alloc);
    let mut nested = Vec::new_in(alloc);
    let mut async_ranges = Vec::new_in(alloc);
    // Count all async blocks in ExprId order, including an async fn's root
    // (coroutine_id::async_ordinal). Only nested ones contribute captures.
    let mut next_ordinal = 0;
    for (i, x) in body.exprs.iter().enumerate() {
        let e = ExprId(table_index(body, i)?);
        let is_async = if let Expr::Closure { is_async, .. } = *x {
            is_async
        } else if matches!(x, Expr::AsyncBlock { .. }) {
            let ordinal = next_ordinal;
            next_ordinal += 1;
            if body.coroutine.is_some() && e == body.root {
                continue;
            }
            for f in ck.env_fields_by::<blaze_typeck::Places>(e) {
                if f.how != CaptureKind::ByValue {
                    continue;
                }
                let Some(t) = f.place_ty(ck) else {
                    return Err(NotChecked::Lowering(Refusal { form: Form::Malformed, range: crate::lower::range_of(body, e) }));
                };
                futs.push((e, ordinal, t));
            }
            false
        } else if matches!(x, Expr::ConstBlock { .. }) {
            false
        } else {
            continue;
        };
        if let Some(r) = body.expr_ranges.get(i) {
            if is_async {
                async_ranges.push((r.start, r.end));
            } else {
                nested.push((r.start, r.end, e));
            }
        }
    }
    // Prefix maximum ends identify sites inside any async closure, even for overlapping spans.
    async_ranges.sort_unstable();
    let mut end = 0u32;
    for (_, hi) in async_ranges.iter_mut() {
        end = end.max(*hi);
        *hi = end;
    }
    let in_async = |lo, hi| {
        let n = async_ranges.partition_point(|&(start, _)| start <= lo);
        n != 0 && async_ranges[n - 1].1 >= hi
    };
    // The checked types' table, as the lowering reads it (`Lower::new`).
    let tys = ck.types.view();
    let mut memo = Vec::with_capacity_in(tys.len(), alloc);
    memo.resize(tys.len(), MEMO_UNSET);
    let mut types = Types {
        tys,
        lin,
        memo,
        unread: None,
        here: MetAt::Range { lo: 0, hi: 0 },
        bound: false,
        owner: body.owner,
        caps,
        futs,
        capabilities: Vec::new_in(alloc),
        aliases: Vec::new_in(alloc),
    };
    // The gate, and the kinds the flow does not follow.
    let mut out: Vec<LinearFinding, A> = Vec::new_in(alloc);
    let mut any = false;
    let mut marked = Vec::new_in(alloc);
    // A pattern (e.g. a closure parameter) can be a nested body's only marked site.
    let sites = ck.expr_ty.iter().enumerate().map(|(i, &t)| (t, body.expr_ranges.get(i), Some(i)))
        .chain(ck.pat_ty.iter().enumerate().map(|(i, &t)| (t, body.pat_ranges.get(i), None)));
    for (t, range, expr) in sites {
        if let Some(r) = range {
            types.here = MetAt::Range { lo: r.start, hi: r.end };
        }
        let bits = types.holds(t);
        if bits == 0 {
            continue;
        }
        any = true;
        let Some(r) = range else { continue };
        if !nested.is_empty() {
            marked.push((r.start, r.end));
        }
        let Some(i) = expr else { continue };
        let e = ExprId(table_index(body, i)?);
        let at = |kind| LinearFinding { lo: r.start, hi: r.end, kind, must_handle: bits & L == 0 };
        if in_async(r.start, r.end) {
            out.push(at(LinearKind::InAsyncBlock));
        }
        if matches!(body.exprs.get(i), Some(Expr::Path(..)))
            && crate::lower::first_row(ck.expr_defs.column::<0>(), e)
                .is_some_and(|row| matches!(ck.expr_defs.column::<1>()[row], Def::Const(_) | Def::Static(..)))
        {
            out.push(at(LinearKind::FromConst));
        }
        // An inline const block's value, a constant in the owner (const_block.rs: an anonymous
        // `const`), is a new value at each evaluation, as a `const` item's read is.
        if let Some(Expr::ConstBlock { .. }) = body.exprs.get(i) {
            out.push(at(LinearKind::FromConst));
        }
    }
    if let Some(why) = types.unread {
        return Err(why);
    }
    if types.bound {
        return Err(TY_BOUND);
    }
    if !any {
        return Ok(LinearOutcome::NoLinear);
    }
    for &stmt in body.stmts {
        let blaze_typeck::Stmt::Let { pat, init: Some(init), .. } = stmt else { continue };
        let Some(&Expr::Local(src)) = body.exprs.get(init.ix()) else { continue };
        if [src, pat].iter().all(|p| matches!(body.pats.get(p.ix()),
            Some(Pat::Bind { ann, .. }) if !ann.mutable && ann.by_ref.is_none()))
        {
            types.aliases.push((src, pat, init));
        }
    }
    for param in lin.owner_using_params() {
        if let Some(&pat) = body.params.get(crate::index32(param.param_index)) {
            types.capabilities.push((pat, 1));
        }
    }
    // Statement IDs, source spans and capture order do not encode lexical nesting.
    // A region pins its own values in resolve_binding. It must not shadow
    // providers for unrelated, unpinned values in the same block.
    if !body.with_stmts.is_empty() {
        let mut stack = Vec::new_in(alloc);
        let mut seen = Vec::new_in(alloc);
        seen.resize(body.exprs.len(), false);
        stack.push((body.root, 1u32));
        while let Some((id, mut depth)) = stack.pop() {
            let malformed = NotChecked::Lowering(Refusal { form: Form::Malformed, range: crate::lower::range_of(body, id) });
            let Some(&expr) = body.exprs.get(id.ix()) else { return Err(malformed) };
            if seen[id.ix()] {
                continue;
            }
            seen[id.ix()] = true;
            if let Expr::Block { stmts, .. } | Expr::ConstBlock { stmts, .. } = expr {
                depth += 1;
                let Some(ids) = body.stmt_lists.get(stmts.range()) else { return Err(malformed) };
                for &stmt in ids {
                    if !body.is_with_stmt(stmt) {
                        continue;
                    }
                    let Some(&blaze_typeck::Stmt::Let { pat, .. }) = body.stmts.get(stmt.ix()) else { return Err(malformed) };
                    types.capabilities.push((pat, depth));
                }
            }
            if !super::visit_children(body, expr, true, |child| stack.push((child, depth)), |_| {}) {
                return Err(malformed);
            }
        }
    }
    // The body lowered again, its tables kept (the same lowering the borrow check ran); an
    // `async fn`'s root block as borrows.rs lowers it (coroutine.rs `lower_async`).
    let (mut l, flow) = if body.coroutine.is_some() {
        crate::lower::coroutine::lower_async_linear(body, ck, body.root, facts, alloc).map_err(NotChecked::Lowering)?
    } else {
        let mut l: blaze_own::Box<crate::lower::Lower<'_, '_, F, A, crate::lower::one_call::Production>, A> = crate::lower::Lower::new(body, ck, facts, alloc);
        l.lin = Some(Hooks::new_in(alloc));
        l.run().map_err(NotChecked::Lowering)?;
        let flow = l.take_flow(crate::lower::range_of(body, body.root)).map_err(NotChecked::Lowering)?;
        (l, flow)
    };
    let Some(hooks) = l.lin.take() else {
        return Err(NotChecked::Bound { what: "the lowering's linearity tables (not kept)", limit: 0 });
    };
    let mut flows = Vec::new_in(alloc);
    flows.push(Checkable { lower: l, flow, hooks, of: Of::Owner });
    // Each closure and each nested `async` block that names a marked value, lowered as its own
    // flow (rule 8; an `async` block as an `async fn`'s root is, coroutine.rs
    // `lower_async_linear`: its captures are its arguments, live on entry).
    // Suffix minimum ends identify bodies containing at least one marked site.
    marked.sort_unstable();
    let mut end = u32::MAX;
    for (_, hi) in marked.iter_mut().rev() {
        end = end.min(*hi);
        *hi = end;
    }
    for &(lo, hi, ce) in nested.iter() {
        let i = marked.partition_point(|&(start, _)| start < lo);
        if marked.get(i).is_none_or(|&(_, end)| end > hi) || in_async(lo, hi) {
            continue;
        }
        let (of, lowered, what) = if let Some(Expr::AsyncBlock { .. }) = body.exprs.get(ce.ix()) {
            (Of::AsyncBlock(ce), crate::lower::coroutine::lower_async_linear(body, ck, ce, facts, alloc),
                "the async block lowering's linearity tables (not kept)")
        } else if let Some(Expr::ConstBlock { .. }) = body.exprs.get(ce.ix()) {
            (Of::ConstBlock(ce), crate::lower::const_block::lower_const_block_linear(body, ck, ce, facts, alloc),
                "the const block lowering's linearity tables (not kept)")
        } else {
            let malformed = NotChecked::Lowering(Refusal { form: Form::Malformed, range: crate::lower::range_of(body, ce) });
            let Some(row) = crate::lower::first_row(closures, ce) else { return Err(malformed) };
            if ck.closures.column::<1>().get(row).is_none() {
                return Err(malformed);
            }
            (Of::Closure(ce), crate::lower::closure::lower_closure_linear(body, ck, ce, facts, alloc),
                "the closure lowering's linearity tables (not kept)")
        };
        let (mut lower, flow) = lowered.map_err(NotChecked::Lowering)?;
        let hooks = lower.lin.take().ok_or(NotChecked::Bound { what, limit: 0 })?;
        flows.push(Checkable { lower, flow, hooks, of });
    }
    // Preserve the independent depth limit and first-unread location for the flow walk.
    types.memo.fill(MEMO_UNSET);
    types.here = MetAt::Range { lo: 0, hi: 0 };

    // A marked type that is `Copy`: a copy is a second value that must be ended, made where no
    // move is (linear.md "Copy"), so no flow can hold it to one end.
    let mut copied = blaze_own::BTreeSet::new_in(alloc);
    let sites = ck.expr_ty.iter().zip(body.expr_ranges.iter()).chain(ck.pat_ty.iter().zip(body.pat_ranges.iter()));
    for (&t, r) in sites {
        let Ok(PNode::Adt(k, _)) = types.tys.node(t) else { continue };
        if copied.get(&k).is_some() {
            continue;
        }
        types.here = MetAt::Range { lo: r.start, hi: r.end };
        let own = types.adt(k).map_or(0, |a| Types::<A>::mark_bits(a.mark));
        if own != 0 && facts.adt(k).is_some_and(|a| a.copy) {
            copied.insert(k);
            out.push(LinearFinding { lo: r.start, hi: r.end, kind: LinearKind::CopyMarked, must_handle: own & L == 0 });
        }
    }
    for c in flows.iter() {
        let (of, args_live, consumes_params) = match c.of {
            Of::Owner => (None, !lin.owner_consumes(), lin.owner_consumes_params()),
            Of::AsyncBlock(e) => (Some(e), true, 0),
            Of::ConstBlock(e) => (Some(e), false, 0),
            Of::Closure(ce) => (Some(ce), true, 0),
        };
        let mut pass = Pass::new(&c.flow, &c.hooks, &c.lower, &mut types, alloc)?;
        pass.run(args_live, consumes_params, &mut out, show.as_deref_mut(), of)?;
    }
    if let Some(why) = types.unread {
        return Err(why);
    }
    if types.bound {
        return Err(TY_BOUND);
    }
    out.sort_unstable();
    out.dedup();
    Ok(LinearOutcome::Checked(out))
}

/// The kinds `b` (two bits, `L` and `M`) as the rows dump writes them.
fn kinds(b: u8) -> &'static str {
    match b & OWN {
        0 => "-",
        L => "L",
        M => "M",
        _ => "LM",
    }
}

/// A statement's kind, one word, for the rows dump.
fn stmt_word(k: &StmtKind) -> &'static str {
    match k {
        StmtKind::Assign { .. } => "assign",
        StmtKind::Call { .. } => "call",
        StmtKind::StorageLive(_) => "live",
        StmtKind::StorageDead(_) => "dead",
        StmtKind::Drop(_) => "drop",
        StmtKind::Suspend { .. } => "suspend",
        StmtKind::Return => "return",
        StmtKind::Switch { .. } => "switch",
        StmtKind::Goto(_) => "goto",
        StmtKind::Activate(_) => "activate",
        StmtKind::Mention(_) => "mention",
        StmtKind::Unreachable => "unreachable",
    }
}

/// What one switch edge proves of its scrutinee row.
#[derive(Clone, Copy, Debug)]
enum EdgeFact {
    /// The row matched pattern `pat` ([`Pass::narrow`]); `unguarded`: no guard follows, so a
    /// variant test of a must-handle error in it consumes the error.
    Is { at: Place, pat: PatId, unguarded: bool },
    /// The row is not variant `v`.
    Not { at: Place, v: u32 },
    /// The row is an `.await`'s poll result on its `Pending` edge: `Poll::Pending` holds
    /// nothing (core/src/task/poll.rs), so the row is empty there (rule 5, "the awaited call's
    /// own result is made at the resumption").
    Pending { at: Place },
    /// The row is variant `v` of its enum, by a test that is no pattern (`x.is_none()` switched
    /// on; [`Callee::Discriminates`]).
    Variant { at: Place, v: u32 },
}

/// Brand matching follows subset edges in both directions, independent of statement.
/// Two locals reach a common placeholder exactly when they share a component
/// containing one. Keep just those components, once per local.
pub(crate) struct Brands<A: Allocator> {
    rows: Vec<(Local, Origin), A>,
}

impl<A: Allocator + Copy> Brands<A> {
    pub(crate) fn new(flow: &Flow<A>, alloc: A) -> Self {
        let mut rows = Vec::new_in(alloc);
        let n = crate::index32(flow.origins);
        if n == 0 || flow.local_origins.is_empty() || !flow.placeholder.iter().take(n).any(|&p| p) {
            return Self { rows };
        }

        // Parent, rank, and whether the component contains a placeholder.
        fn root(nodes: &mut [(Origin, u8, bool)], mut o: Origin) -> Origin {
            while nodes[o.index()].0 != o {
                let parent = nodes[o.index()].0;
                let grandparent = nodes[parent.index()].0;
                nodes[o.index()].0 = grandparent;
                o = grandparent;
            }
            o
        }
        let mut nodes = Vec::with_capacity_in(n, alloc);
        for i in 0..flow.origins {
            let o = Origin(i);
            nodes.push((o, 0u8, flow.placeholder.get(o.index()).copied().unwrap_or(false)));
        }
        for &(_, a, b) in flow.subsets.iter() {
            if a.index() >= n || b.index() >= n {
                continue;
            }
            let mut x = root(&mut nodes, a);
            let mut y = root(&mut nodes, b);
            if x == y {
                continue;
            }
            if nodes[x.index()].1 < nodes[y.index()].1 {
                core::mem::swap(&mut x, &mut y);
            }
            let (_, rank, marked) = nodes[y.index()];
            nodes[y.index()].0 = x;
            let winner = &mut nodes[x.index()];
            winner.2 |= marked;
            if winner.1 == rank {
                winner.1 += 1;
            }
        }
        for &(local, o) in flow.local_origins.iter() {
            if o.index() < n {
                let component = root(&mut nodes, o);
                if nodes[component.index()].2 {
                    rows.push((local, component));
                }
            }
        }
        rows.sort_unstable();
        rows.dedup();
        Self { rows }
    }

    fn components(&self, local: Local) -> &[(Local, Origin)] {
        let start = self.rows.partition_point(|&(l, _)| l < local);
        let rest = &self.rows[start..];
        &rest[..rest.partition_point(|&(l, _)| l == local)]
    }

    pub(crate) fn compatible(&self, a: Local, b: Local) -> bool {
        let mut left = self.components(a);
        if left.is_empty() {
            return true;
        }
        let mut right = self.components(b);
        if right.is_empty() {
            return true;
        }
        while let (Some(&(_, x)), Some(&(_, y))) = (left.first(), right.first()) {
            match x.cmp(&y) {
                core::cmp::Ordering::Equal => return true,
                core::cmp::Ordering::Less => left = &left[1..],
                core::cmp::Ordering::Greater => right = &right[1..],
            }
        }
        false
    }
}

/// Lazily computed move-init, active-loan, and lexical-scope-liveness facts for `DropWith<C>`
/// context resolution inside [`Pass`]. Allocated only when a body actually drops a `DropWith<C>`
/// linear value.
pub(crate) struct DropWithFlowEnv<'p, A: Allocator> {
    loan_facts: blaze_flow::loans::Facts<A>,
    queries: Option<blaze_flow::LocalBorrowQueries<'p, A>>,
    brands: Brands<A>,
    /// Per block: bitset (`words` u64s) of locals lexically in scope at block entry.
    live_in: Vec<Vec<u64, A>, A>,
    /// Whether each block was reached during the forward scope-liveness dataflow.
    reached: Vec<bool, A>,
    /// Scratch reused across drops and overwrites, including several drops at a return.
    live_bits: Vec<u64, A>,
    /// Statement whose entry state is in `live_bits`.
    live_position: Option<(Block, Stmt)>,
    candidates: Vec<DropWithCandidate, A>,
    depths: Vec<u32, A>,
    /// (Local, parent index) in candidate order, empty when there are no copies.
    aliases: Vec<(u32, usize), A>,
}

impl<'p, A: Allocator + Copy> DropWithFlowEnv<'p, A> {
    pub(crate) fn build(flow: &'p Flow<A>, identity: &[Identity], alloc: A) -> Option<Self> {
        let max_steps = flow.blocks.len().saturating_mul(crate::index32(flow.locals).saturating_add(4)).saturating_add(16);
        Self::build_with_limit(flow, identity, alloc, max_steps)
    }

    pub(super) fn build_with_limit(flow: &'p Flow<A>, identity: &[Identity], alloc: A, max_steps: usize) -> Option<Self> {
        let loan_facts = blaze_flow::loans::facts(flow, alloc).ok()?;
        let brands = Brands::new(flow, alloc);
        let nb = flow.blocks.len();
        let n_locals = crate::index32(flow.locals);
        let words = n_locals.div_ceil(64);
        let mut live_in: Vec<Vec<u64, A>, A> = Vec::with_capacity_in(nb, alloc);
        for _ in 0..nb {
            let mut row = Vec::with_capacity_in(words, alloc);
            row.resize(words, 0u64);
            live_in.push(row);
        }
        let mut reached = Vec::with_capacity_in(nb, alloc);
        reached.resize(nb, false);
        let candidates = Vec::new_in(alloc);
        let depths = Vec::new_in(alloc);
        let aliases = Vec::new_in(alloc);
        if nb == 0 {
            return Some(Self { loan_facts, queries: None, brands, live_in, reached, live_bits: Vec::new_in(alloc), live_position: None, candidates, depths, aliases });
        }
        // Entry block: all argument locals (`1..=flow.args`, including params renamed to
        // `Identity::Binding(p)` without an explicit `StorageLive`) are lexically in scope at entry.
        let entry_b = flow.stmt_block.get(flow.entry().index()).copied().unwrap_or(Block(0)).index();
        if entry_b < nb {
            let arg_end = crate::index32(flow.args).min(n_locals.saturating_sub(1));
            for l in 1..=arg_end {
                live_in[entry_b][l / 64] |= 1u64 << (l % 64);
            }
            for (l, id) in identity.iter().enumerate().take(n_locals) {
                if matches!(id, Identity::Arg(_)) {
                    live_in[entry_b][l / 64] |= 1u64 << (l % 64);
                }
            }
            reached[entry_b] = true;
        }
        let mut work = Vec::with_capacity_in(nb, alloc);
        if entry_b < nb {
            work.push(entry_b);
        }
        let mut cur = Vec::with_capacity_in(words, alloc);
        cur.resize(words, 0u64);
        let mut steps = 0usize;
        while let Some(b) = work.pop() {
            steps += 1;
            if steps > max_steps {
                return None;
            }
            cur.copy_from_slice(live_in[b].as_slice());
            let range = flow.blocks[b];
            Self::apply_storage(flow, range.start..range.end, &mut cur);
            if range.end > range.start {
                let last = Stmt(range.end - 1);
                flow.for_each_succ(last, |succ_stmt| {
                    let sb = flow.stmt_block[succ_stmt.index()].index();
                    if sb >= nb {
                        return;
                    }
                    if !reached[sb] {
                        reached[sb] = true;
                        live_in[sb].copy_from_slice(cur.as_slice());
                        work.push(sb);
                    } else {
                        let mut changed = false;
                        for w in 0..words {
                            let next = live_in[sb][w] & cur[w];
                            if next != live_in[sb][w] {
                                live_in[sb][w] = next;
                                changed = true;
                            }
                        }
                        if changed {
                            work.push(sb);
                        }
                    }
                });
            }
        }
        Some(Self { loan_facts, queries: None, brands, live_in, reached, live_bits: cur, live_position: None, candidates, depths, aliases })
    }

    fn apply_storage(flow: &Flow<A>, range: core::ops::Range<u32>, out: &mut [u64]) {
        let n_locals = crate::index32(flow.locals);
        for s_idx in range {
            match flow.stmt(Stmt(s_idx)).kind {
                StmtKind::StorageLive(l) => {
                    let li = l.index();
                    if li < n_locals {
                        out[li / 64] |= 1u64 << (li % 64);
                    }
                }
                StmtKind::StorageDead(l) => {
                    let li = l.index();
                    if li < n_locals {
                        out[li / 64] &= !(1u64 << (li % 64));
                    }
                }
                StmtKind::Assign { .. } | StmtKind::Call { .. } | StmtKind::Activate(_) | StmtKind::Drop(_)
                | StmtKind::Mention(_) | StmtKind::Goto(_) | StmtKind::Switch { .. } | StmtKind::Suspend { .. }
                | StmtKind::Return | StmtKind::Unreachable => {}
            }
        }
    }

    /// Computes the bitset of locals lexically in scope at the entry of statement `s`.
    pub(crate) fn live_at(&mut self, flow: &Flow<A>, blk: Block, s: Stmt) -> &[u64] {
        let b = blk.index();
        if !self.reached.get(b).copied().unwrap_or(false) {
            self.live_bits.fill(0);
            self.live_position = None;
            return &self.live_bits;
        }
        let start = match self.live_position {
            Some((block, prev)) if block == blk && prev.0 <= s.0 => prev.0,
            Some(_) | None => {
                self.live_bits.copy_from_slice(self.live_in[b].as_slice());
                flow.blocks[b].start
            }
        };
        Self::apply_storage(flow, start..s.0, &mut self.live_bits);
        self.live_position = Some((blk, s));
        &self.live_bits
    }
}

struct Pass<'p, 'b, 'c, 't, 'l, A: Allocator + Copy, F: Facts> {
    flow: &'p Flow<A>,
    lower: &'p crate::lower::Lower<'b, 'c, F, A, crate::lower::one_call::Production>,
    types: &'p mut Types<'t, 'l, A>,
    /// Per row: its type, whether it is behind a `Deref`, its own and its uncovered bits.
    ty: Vec<Option<PTy>, A>,
    deref: Vec<bool, A>,
    /// Only these projected places can lose an obligation on an untracked overwrite.
    open_rows: Vec<usize, A>,
    own: Vec<u8, A>,
    rest: Vec<u8, A>,
    /// Per row, the bits it may carry: a row under a struct's field carries no must-handle bit
    /// (errors-must-be-handled.md phase 2: the move into the field consumed the error).
    mmask: Vec<u8, A>,
    /// Per local, its rows.
    rows: Vec<Vec<u32, A>, A>,
    /// Projected rows sorted by parent, projection, then row (first occurrence wins).
    children: Vec<Place, A>,
    /// Per switch statement and target index, its facts: `(stmt, target, fact)`, sorted.
    edges: Vec<(Stmt, u32, EdgeFact), A>,
    /// The last binding of a complete by-value constructor pattern and its source.
    destructures: Vec<(Stmt, Place), A>,
    /// Per aggregate statement: its variant (an enum's) and each operand's field.
    aggs: Vec<(Stmt, Option<u32>, ScratchVec<u32, A>), A>,
    /// Per lowered call statement, in flow order. Source ranges can be shared.
    calls: Vec<(Stmt, Callee), A>,
    /// Keep each unmarked input substitution until its call's live contexts are known.
    generic_sinks: Vec<(Stmt, PTy, u8), A>,
    /// Sorted (local, target) may-loans, including references carried in projections.
    lends: Vec<(u32, Place), A>,
    /// Only a single-write borrow temporary proves a specific target for a
    /// generic sink. Absence of other may-loans is not such proof.
    fresh_mut: Vec<(Local, Place), A>,
    /// What a row of reference type refers to, when the flow says so for its whole life: the
    /// local is assigned once, a shared borrow `l = &q` (or a copy of such a local, or a tuple
    /// field built from one: `(&due, ..)`): `(row, None, q)`, or `(tuple row, Some(j), q)` for
    /// a field with no row of its own. A shared borrow lives to its last use, and nothing
    /// writes or moves `q` while it lives, so a pattern proved through the reference at a
    /// switch is proved of `q` there ([`Pass::narrow`]).
    /// `direct_ref[place.index()]` = direct referent of `place` (`O(1)` lookup, replacing linear scan over `refs`).
    direct_ref: Vec<Option<Place>, A>,
    /// Sorted `(tuple_place, field_index, target)` for tuple fields without their own place row (`O(log F)` lookup).
    field_refs: Vec<(u32, u32, Place), A>,
    /// Per row: behind a reference, every `Deref` on its path is through a `&mut` (`DerefBox`
    /// is owned), so while the owner's flow still uses its root local no other path to it is
    /// usable (the borrow check), and only code given a way to that local can write it
    /// ([`Pass::touched`]). A row through a `&`, a raw pointer or an overloaded deref's
    /// reference is reached by any code ([`Pass::reopen_reached`]).
    unique: Vec<bool, A>,
    /// Per row: its path names one place (no `Index` or `Subslice`: `Proj::Index` is any
    /// index, so `a[i]` and `a[j]` share the row), so a proof about it is a proof about the
    /// place written later ([`Pass::shut`]).
    exact: Vec<bool, A>,
    /// Per call and drop statement, `(stmt, local)` for each local whose referents the code it
    /// runs may reach (the locals it is given, and every local those may have taken a way to:
    /// [`Pass::find_reach`]), sorted; a lone `(stmt, u32::MAX)`: every local (past
    /// [`MOST_TOUCHED`]).
    touched: Vec<(u32, u32), A>,
    /// Single-write temporary move provenance: `moved_temp[t] = Some(src)` when
    /// temporary `t` is written once by `t = move src` from a whole local `src`
    /// (for example, settling a pinned binding before two-phase borrow activation).
    moved_temp: Vec<Option<Local>, A>,
    /// Lazily initialized move-init + active-loan + scope-liveness environment for `DropWith<C>`.
    drop_with_env: Option<Option<DropWithFlowEnv<'p, A>>>,
    alloc: A,
}

/// The most `(stmt, local)` rows [`Pass::touched`] holds; past it, a statement reaches every
/// local (stricter, never a pass).
const MOST_TOUCHED: usize = 1 << 20;

/// OPEN is nonzero when a guarded field or a place behind a reference may
/// contain an obligation of its type. It is set for every such
/// row at entry, after any suspension or write through a reference, and on a cancel edge; after
/// a call or a drop, for the rows that code may reach ([`Pass::reopen_reached`]: a row through
/// `&mut`s only is reached only by code given a way to its root local); a drop of the place
/// itself leaves it holding nothing (the assignment's own drop); a proof that the place holds nothing (`if let None = &self.x`, `if
/// self.x.is_none()` switched on, a matched `None` behind a reference) clears it until then,
/// so `self.x = Some(e)` there overwrites nothing ([`Pass::write_dest`]). Joined by OR, as the
/// rows are: a place is shut only when every path into the block proved it empty.
const OPEN: u8 = 1;

/// A row's ownership bits, overwrite proof and diagnostic provenance travel
/// together. In particular, OPEN may be its only live bit.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
struct Row {
    bits: u8,
    open: u8,
    origin: Option<blaze_flow::flow::Span>,
    /// An implicit by-value context move on any incoming path. Ordinary
    /// flow move facts cannot see the destructor arguments selected here.
    consumed_at: Option<Stmt>,
}

impl Row {
    fn join(&mut self, other: Self) {
        self.bits |= other.bits;
        self.open |= other.open;
        self.origin = self.origin.or(other.origin);
        self.consumed_at = self.consumed_at.or(other.consumed_at);
    }
}

/// Keep direct place indexing during a transfer. Every write, including a
/// REST bit deposited on an otherwise unmarked ancestor by a move, registers
/// its row. Clearing, copying and joining visit only those registered rows.
struct State<A: Allocator> {
    rows: Vec<Row, A>,
    dirty: Vec<Place, A>,
    listed: Vec<bool, A>,
}

/// A structural query may fail partway through, then try projected
/// destructors. Commit its moves only after the entire query succeeds.
struct ContextUses<'a, A: Allocator> {
    state: &'a State<A>,
    pending: Vec<Place, A>,
}

impl<A: Allocator> core::ops::Index<usize> for State<A> {
    type Output = Row;

    fn index(&self, q: usize) -> &Row {
        &self.rows[q]
    }
}

impl<A: Allocator> core::ops::IndexMut<usize> for State<A> {
    fn index_mut(&mut self, q: usize) -> &mut Row {
        if !self.listed[q] {
            // Pass::new checks the place count before constructing any state.
            self.dirty.push(Place(u32::try_from(q).unwrap_or(u32::MAX)));
            self.listed[q] = true;
        }
        &mut self.rows[q]
    }
}

impl<A: Allocator + Copy> State<A> {
    fn new_in(count: usize, alloc: A) -> Self {
        let mut rows = Vec::new_in(alloc);
        rows.resize(count, Row::default());
        let mut listed = Vec::new_in(alloc);
        listed.resize(count, false);
        Self { rows, dirty: Vec::new_in(alloc), listed }
    }

    fn clear(&mut self) {
        for &place in self.dirty.iter() {
            self.rows[place.index()] = Row::default();
            self.listed[place.index()] = false;
        }
        self.dirty.clear();
    }

    fn occupied(&self) -> impl Iterator<Item = (Place, Row)> + '_ {
        self.dirty.iter().map(move |&place| (place, self[place.index()])).filter(|&(_, row)| row != Row::default())
    }

    fn restore(&mut self, rows: impl Iterator<Item = (Place, Row)>) {
        self.clear();
        for (place, row) in rows {
            self[place.index()] = row;
        }
    }

    /// Entry rows grow monotonically. Build the inverse place map in shared
    /// scratch for this join only. Charge each new row once, including its key.
    fn join_into(&self, entry: &mut Vec<(Place, Row), A>, slots: &mut [Option<usize>], budget: &mut usize) -> Result<bool, NotChecked> {
        for (i, &(place, _)) in entry.iter().enumerate() {
            slots[place.index()] = Some(i);
        }
        let mut changed = false;
        for (place, row) in self.occupied() {
            if let Some(i) = slots[place.index()] {
                let old = entry[i].1;
                entry[i].1.join(row);
                changed |= entry[i].1 != old;
            } else {
                *budget = budget.checked_sub(core::mem::size_of::<(Place, Row)>()).ok_or(NotChecked::Bound {
                    what: "the linearity check's occupied block-entry rows (bytes)",
                    limit: Cast::<usize, u64>::widen(MOST_STATE_BYTES),
                })?;
                entry.push((place, row));
                changed = true;
            }
        }
        for &(place, _) in entry.iter() {
            slots[place.index()] = None;
        }
        Ok(changed)
    }
}

impl<'p, 'b, 'c, 't, 'l, A: Allocator + Copy, F: Facts> Pass<'p, 'b, 'c, 't, 'l, A, F> {
    fn new(
        flow: &'p Flow<A>,
        hooks: &Hooks<A>,
        lower: &'p crate::lower::Lower<'b, 'c, F, A, crate::lower::one_call::Production>,
        types: &'p mut Types<'t, 'l, A>,
        alloc: A,
    ) -> Result<Self, NotChecked> {
        let m = flow.places.len();
        let places = table_index(lower.body, m)?;
        let mut p = Pass {
            flow,
            lower,
            types,
            ty: Vec::new_in(alloc),
            deref: Vec::new_in(alloc),
            open_rows: Vec::new_in(alloc),
            own: Vec::new_in(alloc),
            rest: Vec::new_in(alloc),
            mmask: Vec::new_in(alloc),
            rows: Vec::new_in(alloc),
            children: Vec::new_in(alloc),
            edges: Vec::new_in(alloc),
            destructures: Vec::new_in(alloc),
            aggs: Vec::new_in(alloc),
            calls: Vec::new_in(alloc),
            generic_sinks: Vec::new_in(alloc),
            lends: Vec::new_in(alloc),
            fresh_mut: Vec::new_in(alloc),
            direct_ref: {
                let mut v = Vec::with_capacity_in(m, alloc);
                v.resize(m, None);
                v
            },
            field_refs: Vec::new_in(alloc),
            unique: Vec::new_in(alloc),
            exact: Vec::new_in(alloc),
            touched: Vec::new_in(alloc),
            moved_temp: {
                let mut v = Vec::with_capacity_in(crate::index32(flow.locals), alloc);
                v.resize(crate::index32(flow.locals), None);
                v
            },
            drop_with_env: None,
            alloc,
        };
        for _ in 0..flow.locals {
            p.rows.push(Vec::new_in(alloc));
        }
        for (place, &row) in (0..places).map(Place).zip(flow.places.iter()) {
            let q = place.index();
            let ty = match hooks.place_ty.get(q).copied().unwrap_or(Slot::Unset) {
                Slot::Ty(t) => Some(t),
                Slot::Ref => None,
                Slot::Unset if row.local == Local(0) => None,
                Slot::Unset => return Err(NotChecked::Untyped(place)),
            };
            p.ty.push(ty);
            let up = row.parent.is_some_and(|u| p.deref.get(u.index()).copied().unwrap_or(true));
            p.deref.push(up || row.proj == Some(Proj::Deref));
            if let Some(list) = p.rows.get_mut(row.local.index()) {
                list.push(place.0);
                if row.parent.is_some() && row.proj.is_some() {
                    p.children.push(place);
                }
            }
            // Parents come first, so theirs are known.
            let (up_unique, up_exact) = match row.parent {
                Some(u) => (p.unique.get(u.index()).copied().unwrap_or(false), p.exact.get(u.index()).copied().unwrap_or(false)),
                None => (true, true),
            };
            let here_unique = if let (Some(Proj::Deref), Some(u)) = (row.proj, row.parent) {
                // A captured &mut place is a synthetic reference (Slot::Ref).
                // Its ownership row has no PTy, but its local records the borrow
                // kind. As with an explicit &mut, only calls reaching that local
                // can invalidate an emptiness proof about its referent.
                let parent = flow.places[u.index()];
                matches!(p.ty[u.index()].map(|t| p.types.tys.node(t)), Some(Ok(PNode::Ref(Mutbl::Mut, _))))
                    || (parent.parent.is_none() && (1..=lower.env_now.len()).contains(&parent.local.index())
                        && p.ty[u.index()].is_none()
                        && lower.local_ty.get(parent.local.index()).is_some_and(|t| t.wrap == Some(Mutbl::Mut)))
            } else {
                true
            };
            p.unique.push(up_unique && here_unique);
            p.exact.push(up_exact && !matches!(row.proj, Some(Proj::Index | Proj::Subslice { .. })));
        }
        p.children.sort_unstable_by_key(|&r| {
            let row = flow.places[r.index()];
            (row.local, row.parent, row.proj, r)
        });
        // Rows are made parent first, so a parent's mask is known before its children's.
        for q in 0..m {
            let row = flow.places[q];
            p.types.here = MetAt::Row { local: row.local.0 };
            let mut mask = match row.parent {
                None => u8::MAX,
                Some(up) => {
                    let above = p.mmask.get(up.index()).copied().unwrap_or(u8::MAX);
                    let in_struct = matches!(row.proj, Some(Proj::Field(_))) && p.is_struct(up);
                    let keep = if in_struct { !(M | (M << REST_SHIFT)) } else { u8::MAX };
                    above & keep
                }
            };
            // A destructor takes ownership of the stored fields. Mask both projected
            // rows and REST (aggregate operands without their own place row).
            if !p.deref[q] {
                if let Some(Ok(PNode::Adt(k, _))) = p.ty[q].map(|t| p.types.tys.node(t)) {
                    if p.types.adt(k).is_some_and(|a| a.drop_boundary) {
                        mask &= !(L | (L << REST_SHIFT));
                    }
                }
            }
            p.mmask.push(mask);
        }
        for place in (0..places).map(Place) {
            let q = place.index();
            p.types.here = MetAt::Row { local: flow.places[q].local.0 };
            let (o, r) = p.row_bits(place);
            let mask = p.mmask[q];
            p.own.push(o & mask);
            p.rest.push(r & (mask >> REST_SHIFT));
        }
        // Only a projected drop or write can observe OPEN. StorageDead and
        // Return end whole locals, never guarded fields or dereferences.
        // Never demand a new summary here: even a write can be unreachable
        // or proven empty on all paths. Keep unknowns open until the actual
        // check_referent or ending_content asks for the type at its use.
        for stmt in flow.stmts.iter() {
            let q = match stmt.kind {
                StmtKind::Assign { dest, .. } | StmtKind::Call { dest, .. } | StmtKind::Drop(dest) => dest.index(),
                StmtKind::StorageLive(_) | StmtKind::StorageDead(_) | StmtKind::Mention(_) | StmtKind::Activate(_)
                | StmtKind::Goto(_) | StmtKind::Switch { .. } | StmtKind::Suspend { .. }
                | StmtKind::Return | StmtKind::Unreachable => continue,
            };
            let observed = if p.deref[q] { OWN } else if p.guarded_field(q) { L } else { 0 };
            let known = p.ty[q].and_then(|ty| p.types.memo.get(crate::index32(ty.0))).copied();
            if observed != 0 && known.is_none_or(|bits| bits == MEMO_UNSET || bits & observed != 0) {
                p.open_rows.push(q);
            }
        }
        p.open_rows.sort_unstable();
        p.open_rows.dedup();
        p.find_destructures()?;
        for &(s, e, fmt) in hooks.aggs.iter() {
            p.at_stmt(s);
            p.agg_row(s, e, fmt);
        }
        p.aggs.sort_stable_by(|a, b| a.0.cmp(&b.0), alloc);
        for &(s, e) in hooks.arms.iter() {
            p.at_stmt(s);
            p.arm_facts(s, e);
        }
        for &(s, pat) in hooks.lets.iter() {
            p.at_stmt(s);
            if let Some(on) = p.switch_on(s) {
                p.edges.push((s, 0, EdgeFact::Is { at: on, pat, unguarded: true }));
                let mut nots: Vec<EdgeFact, A> = Vec::new_in(alloc);
                p.not_facts(on, pat, 0, &mut nots);
                for &f in nots.iter() {
                    p.edges.push((s, 1, f));
                }
            }
        }
        // An or-pattern's binding switch: edge `i` proves alternative `i` (guarded or not is
        // the arm's, unknown here: taken as guarded, so it consumes nothing).
        for &(s, pat) in hooks.ors.iter() {
            let (Some(on), Some(&Pat::Or { alts })) = (p.switch_on(s), lower.body.pats.get(pat.ix())) else { continue };
            for (i, &a) in lower.body.pat_lists.get(alts.range()).unwrap_or(&[]).iter().enumerate() {
                p.edges.push((s, table_index(lower.body, i)?, EdgeFact::Is { at: on, pat: a, unguarded: false }));
            }
        }
        // Each `.await`'s poll switch (coroutine.rs `await_done`: `Switch r -> [Ready, Pending]`,
        // `r` the temporary of role `Result`): on the `Pending` edge `r` holds nothing, so its
        // `StorageDead` there before the `Suspend` drops nothing.
        for (i, row) in flow.stmts.iter().enumerate() {
            let StmtKind::Switch { on, .. } = row.kind else { continue };
            let pr = flow.places[on.index()];
            if pr.parent.is_some() {
                continue;
            }
            let Some(&Identity::Temp(e, Role::Result)) = lower.identity.get(pr.local.index()) else { continue };
            if matches!(lower.body.exprs.get(e.ix()), Some(Expr::Await(_))) {
                p.edges.push((Stmt(table_index(lower.body, i)?), 1, EdgeFact::Pending { at: on }));
            }
        }
        p.edges.sort_unstable_by_key(|&(s, k, _)| (s, k));
        // call_done writes the source call to its Value temporary. A synthesized
        // Provide::provide call writes a Result at exactly the same expression
        // and span, before the real operands (and their region pins) are used.
        for (i, row) in flow.stmts.iter().enumerate() {
            let StmtKind::Call { dest, .. } = row.kind else { continue };
            let local = flow.places[dest.index()].local;
            let Some(&Identity::Temp(e, Role::Value)) = lower.identity.get(local.index()) else { continue };
            if !matches!(lower.body.exprs.get(e.ix()), Some(Expr::Call { .. } | Expr::MethodCall { .. })) {
                continue;
            }
            let Some((k, call_args)) = lower.callee_of(e) else { continue };
            let s = Stmt(table_index(lower.body, i)?);
            match p.types.lin.callee(k) {
                Callee::Plain => {}
                Callee::Generic { unmarked_input_params } => {
                    let args = p.types.tys.list(call_args).unwrap_or(&[]);
                    p.at_stmt(s);
                    for (idx, &ty) in args.iter().take(64).enumerate() {
                        if unmarked_input_params & (1u64 << idx) == 0 {
                            continue;
                        }
                        let bits = p.types.holds(ty);
                        if bits != 0 {
                            p.generic_sinks.push((s, ty, bits));
                        }
                    }
                }
                c @ (Callee::Forgets | Callee::Discriminates { .. }) => p.calls.push((s, c)),
            }
        }
        p.find_refs()?;
        p.find_reach()?;
        for (i, row) in flow.stmts.iter().enumerate() {
            let StmtKind::Switch { on, targets } = row.kind else { continue };
            if targets.end.checked_sub(targets.start) != Some(2)
                || !matches!(p.ty[on.index()].map(|ty| p.types.tys.node(ty)), Some(Ok(PNode::Bool)))
            {
                continue;
            }
            let s = Stmt(table_index(lower.body, i)?);
            let Some(polarity) = hooks.bool_edges(lower.body, s) else { continue };
            let Some((call, arg)) = p.tested(s, on) else { continue };
            let Some(Callee::Discriminates { adt, on_true, on_false }) = p.callee_at(call) else { continue };
            let Some(q) = p.referent(arg) else { continue };
            if !p.exact[q.index()] || !matches!(p.adt_of(q), Some((k, _)) if k == adt) {
                continue;
            }
            // tested excluded indirect effects. Check direct writes and lifetime
            // changes too, now that the receiver is known.
            let ql = flow.places[q.index()].local;
            let written = (call.0 + 1..s.0).any(|j| {
                let kind = flow.stmt(Stmt(j)).kind;
                matches!(kind, StmtKind::Assign { dest, .. } | StmtKind::Call { dest, .. } if flow.places[dest.index()].local == ql)
                    || matches!(kind, StmtKind::StorageLive(l) | StmtKind::StorageDead(l) if l == ql)
            });
            if written {
                continue;
            }
            for (edge, truth) in (0u32..2).zip(polarity) {
                let v = if truth { on_true } else { on_false };
                p.edges.push((s, edge, EdgeFact::Variant { at: q, v }));
            }
        }
        p.edges.sort_unstable_by_key(|&(s, k, _)| (s, k));
        Ok(p)
    }

    /// Shared narrowing needs an exact referent. Refilling through mutable
    /// arguments needs every possible target, regardless of statement order.
    fn find_refs(&mut self) -> Result<(), NotChecked> {
        let flow = self.flow;
        let mut writes: Vec<(u32, Option<Place>), A> = Vec::new_in(self.alloc);
        let mut seeds: Vec<(Place, u32), A> = Vec::new_in(self.alloc);
        let mut forwards: Vec<(u32, u32), A> = Vec::new_in(self.alloc);
        let mut indirect = Vec::new_in(self.alloc);
        let bound = NotChecked::Bound {
            what: "the linearity check's mutable loan propagation", limit: Cast::<usize, u64>::widen(MOST_TOUCHED),
        };
        writes.resize(crate::index32(flow.locals), (0, None));
        for row in flow.stmts.iter() {
            let (StmtKind::Assign { dest, .. } | StmtKind::Call { dest, .. }) = row.kind else { continue };
            if let Some((w, _)) = writes.get_mut(flow.places[dest.index()].local.index()) {
                *w = w.saturating_add(1);
            }
        }
        for row in flow.stmts.iter() {
            let StmtKind::Assign { dest, value } = row.kind else { continue };
            let d = flow.places[dest.index()];
            let single = d.parent.is_none() && writes[d.local.index()].0 == 1;
            // A store through p writes the RHS into p's targets, not p.
            // Keep the RHS in its own graph node until those targets are known.
            let to = if self.deref[dest.index()] {
                let slot = flow.locals.checked_add(table_index(self.lower.body, indirect.len())?).ok_or(bound)?;
                indirect.push(d.local);
                slot
            } else {
                d.local.0
            };
            let mut forward = |src: Place| {
                let from = flow.places[src.index()].local;
                if from.0 != to {
                    forwards.push((from.0, to));
                }
            };
            match value {
                Value::Borrow { kind: kind @ (BorrowKind::Shared | BorrowKind::Mut | BorrowKind::TwoPhase | BorrowKind::Out), place, .. } => {
                    // A partial-borrow view still lends the owning struct.
                    let mut target = place;
                    while let Some(Proj::Fields(_)) = flow.places[target.index()].proj {
                        let Some(up) = flow.places[target.index()].parent else { break };
                        target = up;
                    }
                    if kind != BorrowKind::Shared {
                        // &mut *r also lends every target r may name. A target
                        // behind a dereference itself is handled through OPEN.
                        forward(target);
                        if !self.untracked(target) {
                            seeds.push((target, to));
                        }
                    }
                    // coerce_borrowed inserts &*tmp or &mut *tmp. Only a
                    // single-write borrow temporary proves the original place.
                    // Collapse each link as it is created, keeping user bindings
                    // and projected dereferences as independent places.
                    let row = flow.places[target.index()];
                    if row.proj == Some(Proj::Deref) && row.parent == Some(flow.local_place(row.local)) {
                        if let Some(source) = writes[row.local.index()].1 {
                            target = source;
                        }
                    }
                    if single && matches!(self.lower.identity.get(d.local.index()), Some(Identity::Temp(..))) {
                        writes[d.local.index()].1 = Some(target);
                        if matches!(kind, BorrowKind::Mut | BorrowKind::TwoPhase) {
                            self.fresh_mut.push((d.local, target));
                        }
                    }
                    if kind == BorrowKind::Shared && single {
                        self.direct_ref[dest.index()] = Some(target);
                    }
                }
                Value::Use(Operand::Copy(src) | Operand::Move(src)) => {
                    forward(src);
                    if !single {
                        continue;
                    }
                    if matches!(value, Value::Use(Operand::Move(_)))
                        && matches!(self.lower.identity.get(d.local.index()), Some(Identity::Temp(..)))
                    {
                        let srow = flow.places[src.index()];
                        if srow.parent.is_none() {
                            self.moved_temp[d.local.index()] = Some(srow.local);
                        }
                    }
                    let Some(q) = self.referent(src) else { continue };
                    if let Some(slot) = self.direct_ref.get_mut(dest.index()) {
                        slot.get_or_insert(q);
                    }
                }
                // A tuple built in place (`(&due, self.exited)`): its field `j` is operand `j`.
                Value::Aggregate(ops) => {
                    for &o in flow.ops(ops) {
                        if let Operand::Copy(src) | Operand::Move(src) = o {
                            forward(src);
                        }
                    }
                    if !single {
                        continue;
                    }
                    let Some(t) = self.ty.get(dest.index()).copied().flatten() else { continue };
                    if !matches!(self.types.tys.node(t), Ok(PNode::Tuple(_))) {
                        continue;
                    }
                    for (j, &o) in flow.ops(ops).iter().enumerate() {
                        let (Operand::Copy(src) | Operand::Move(src)) = o else { continue };
                        let Some(q) = self.referent(src) else { continue };
                        // The field's row when the flow names one; else the field of the tuple
                        // (a pattern tests it with no row: `(None, false)`).
                        let j = table_index(self.lower.body, j)?;
                        match self.child(dest, Proj::Field(j)) {
                            Some(c) => {
                                if let Some(slot) = self.direct_ref.get_mut(c.index()) {
                                    slot.get_or_insert(q);
                                }
                            }
                            None => self.field_refs.push((dest.0, j, q)),
                        }
                    }
                }
                Value::Borrow { kind: BorrowKind::Shallow, .. }
                | Value::Use(Operand::Const) => {}
            }
        }
        self.fresh_mut.sort_unstable_by_key(|&(l, _)| l);
        self.field_refs.sort_stable_by(|a, b| (a.0, a.1).cmp(&(b.0, b.1)), self.alloc);
        if seeds.is_empty() {
            return Ok(());
        }
        // One visit per (target, local) per round, even for loops and multiple writes.
        // Projections share the local's union, so no field row is required to
        // forward a reference through an aggregate or a whole-local move.
        seeds.sort_unstable();
        seeds.dedup();
        forwards.sort_unstable();
        forwards.dedup();
        let mut seen: Vec<Option<Place>, A> = Vec::new_in(self.alloc);
        seen.resize(writes.len().checked_add(indirect.len()).ok_or(bound)?, None);
        let mut stack = Vec::new_in(self.alloc);
        let mut budget = MOST_TOUCHED;
        loop {
            for &(target, start) in seeds.iter() {
                stack.push(start);
                while let Some(l) = stack.pop() {
                    let slot = seen.get_mut(crate::index32(l)).ok_or(bound)?;
                    if *slot == Some(target) {
                        continue;
                    }
                    *slot = Some(target);
                    let lo = forwards.partition_point(|&(a, _)| a < l);
                    let hi = forwards.partition_point(|&(a, _)| a <= l);
                    budget = budget.checked_sub(1 + hi - lo).ok_or(bound)?;
                    if l < flow.locals {
                        self.lends.push((l, target));
                    }
                    stack.extend(forwards[lo..hi].iter().map(|&(_, to)| to));
                }
            }
            self.lends.sort_unstable();
            // New aliases from one store can expose another store's targets.
            // Add edges monotonically, sharing the work bound across rounds.
            let previous = forwards.len();
            for (i, &pointer) in indirect.iter().enumerate() {
                let targets = self.mutable_loans_into(pointer);
                budget = budget.checked_sub(1 + targets.len()).ok_or(bound)?;
                let slot = flow.locals.checked_add(table_index(self.lower.body, i)?).ok_or(bound)?;
                forwards.extend(targets.iter().map(|&(_, q)| (slot, flow.places[q.index()].local.0)));
            }
            if forwards.len() == previous {
                break;
            }
            forwards.sort_unstable();
            forwards.dedup();
            if forwards.len() == previous {
                break;
            }
            budget = budget.checked_sub(seen.len()).ok_or(bound)?;
            self.lends.clear();
            seen.fill(None);
        }
        Ok(())
    }

    /// [`Pass::touched`]. Over the whole flow (in no order, so sound for any path): local `a`
    /// may take a way to local `b`'s referents when a write to `a` or behind it reads `b`
    /// (`a = b`, `a = &b.f`, `(*a).f = b`, an aggregate of `b`), when a call writing `a` is given
    /// `b`, and between any two operands of one call (`v.push(r)`: `v` may keep `r`). A call
    /// reaches what its operands reach, transitively; a drop of `p` what `p`'s local does.
    fn find_reach(&mut self) -> Result<(), NotChecked> {
        let flow = self.flow;
        let local = |p: Place| flow.places[p.index()].local.0;
        let mut edges: Vec<(u32, u32), A> = Vec::new_in(self.alloc);
        let operand = |&x: &Operand| match x {
            Operand::Copy(p) | Operand::Move(p) => Some(local(p)),
            Operand::Const => None,
        };
        for row in flow.stmts.iter() {
            let (dest, args, call) = match row.kind {
                StmtKind::Assign { dest, value: Value::Use(Operand::Move(p) | Operand::Copy(p)) | Value::Borrow { place: p, .. } } => {
                    if local(dest) != local(p) {
                        edges.push((local(dest), local(p)));
                    }
                    continue;
                }
                StmtKind::Assign { dest, value: Value::Aggregate(args) } => (dest, args, false),
                StmtKind::Call { args, dest } => (dest, args, true),
                StmtKind::Assign { value: Value::Use(Operand::Const), .. } | StmtKind::StorageLive(_)
                | StmtKind::StorageDead(_) | StmtKind::Drop(_) | StmtKind::Activate(_) | StmtKind::Mention(_)
                | StmtKind::Goto(_) | StmtKind::Switch { .. } | StmtKind::Suspend { .. }
                | StmtKind::Return | StmtKind::Unreachable => continue,
            };
            let to = local(dest);
            let locals = flow.ops(args).iter().filter_map(operand);
            // Calls link all operands transitively via the first traversable local.
            let hub = if call { locals.clone().find(|&l| l < flow.locals) } else { None };
            for b in locals {
                if b != to {
                    edges.push((to, b));
                }
                if let Some(a) = hub.filter(|&a| a != b) {
                    edges.push((a, b));
                    edges.push((b, a));
                }
            }
        }
        edges.sort_unstable();
        edges.dedup();
        let n = crate::index32(flow.locals);
        let mut seen: Vec<u32, A> = Vec::new_in(self.alloc);
        seen.resize(n, 0);
        let mut stack: Vec<u32, A> = Vec::new_in(self.alloc);
        let mut reached: Vec<u32, A> = Vec::new_in(self.alloc);
        for (i, row) in flow.stmts.iter().enumerate() {
            stack.clear();
            if let StmtKind::Call { args, .. } = row.kind {
                stack.extend(flow.ops(args).iter().filter_map(operand));
            } else if let StmtKind::Drop(p) = row.kind {
                stack.push(local(p));
            } else {
                continue;
            }
            let i = table_index(self.lower.body, i)?;
            let stamp = i.checked_add(1).ok_or(INDEX_BOUND)?;
            reached.clear();
            while let Some(l) = stack.pop() {
                let Some(s) = seen.get_mut(crate::index32(l)) else { continue };
                if *s == stamp {
                    continue;
                }
                *s = stamp;
                reached.push(l);
                let lo = edges.partition_point(|&(a, _)| a < l);
                let hi = edges.partition_point(|&(a, _)| a <= l);
                stack.extend(edges[lo..hi].iter().map(|&(_, b)| b));
            }
            if self.touched.len() + reached.len() > MOST_TOUCHED {
                self.touched.push((i, u32::MAX));
                continue;
            }
            reached.sort_unstable();
            self.touched.extend(reached.iter().map(|&l| (i, l)));
        }
        Ok(())
    }

    /// After call or drop `s`: each row behind a reference that the code it ran may have written
    /// may hold what its type holds again ([`OPEN`]): a row not [`Pass::unique`], or one whose
    /// local `s` reached ([`Pass::touched`]).
    fn reopen_reached(&self, st: &mut State<A>, s: Stmt) {
        let lo = self.touched.partition_point(|&(x, _)| x < s.0);
        let hi = self.touched.partition_point(|&(x, _)| x <= s.0);
        let reached = &self.touched[lo..hi];
        let all = reached.last().is_some_and(|&(_, l)| l == u32::MAX);
        for &q in self.open_rows.iter() {
            if !self.deref[q] {
                continue;
            }
            let l = self.flow.places[q].local.0;
            if all || !self.unique[q] || reached.binary_search_by_key(&l, |&(_, x)| x).is_ok() {
                st[q].open = OPEN;
            }
        }
    }

    /// The place reference row `r` refers to (`O(1)`).
    fn referent(&self, r: Place) -> Option<Place> {
        self.direct_ref.get(r.index()).copied().flatten()
    }

    /// The place field `j` of tuple row `r`, a reference with no row of its own, refers to (`O(log F)`).
    fn field_referent(&self, r: Place, j: u32) -> Option<Place> {
        let key = (r.0, j);
        let pos = self.field_refs.partition_point(|&(x, f, _)| (x, f) < key);
        self.field_refs.get(pos).filter(|&&(x, f, _)| (x, f) == key).map(|&(_, _, q)| q)
    }

    fn callee_at(&self, s: Stmt) -> Option<Callee> {
        let pos = self.calls.binary_search_by_key(&s, |&(stmt, _)| stmt).ok()?;
        Some(self.calls[pos].1)
    }

    fn mutable_loans_into(&self, local: Local) -> &[(u32, Place)] {
        let lo = self.lends.partition_point(|&(l, _)| l < local.0);
        let hi = self.lends.partition_point(|&(l, _)| l <= local.0);
        &self.lends[lo..hi]
    }

    fn generic_sink_at(&mut self, st: &State<A>, s: Stmt, args: blaze_flow::flow::Ops) -> u8 {
        let flow = self.flow;
        let start = self.generic_sinks.partition_point(|&(stmt, ..)| stmt < s);
        let mut bad = 0;
        for i in start..self.generic_sinks.len() {
            let (stmt, ty, bits) = self.generic_sinks[i];
            if stmt != s {
                break;
            }
            if bits & M != 0 {
                bad |= bits;
                continue;
            }
            // A fresh &mut T loan identifies T's place just like a move of T.
            // A reference binding can be reassigned, so only follow a unique
            // loan into a temporary. The generic mask doesn't say which inputs
            // mention T, so a loan's pin cannot cover another argument.
            let mut direct = false;
            let mut mutable_inputs = 0;
            let mut loans = 0;
            for &op in flow.ops(args) {
                let Operand::Move(p) = op else { continue };
                let source = if self.ty[p.index()] == Some(ty) {
                    direct = true;
                    p
                } else {
                    let Some(arg_ty) = self.ty[p.index()] else { continue };
                    if !matches!(self.types.tys.node(arg_ty), Ok(PNode::Ref(Mutbl::Mut, inner)) if inner == ty) {
                        continue;
                    }
                    mutable_inputs += 1;
                    let row = flow.places[p.index()];
                    if row.parent.is_some()
                        || !matches!(self.lower.identity.get(row.local.index()), Some(Identity::Temp(..)))
                    {
                        continue;
                    }
                    let Ok(index) = self.fresh_mut.binary_search_by_key(&row.local, |&(l, _)| l) else { continue };
                    let q = self.fresh_mut[index].1;
                    if self.ty[q.index()] != Some(ty) || self.untracked(q) {
                        continue;
                    }
                    loans += 1;
                    q
                };
                let local = flow.places[source.index()].local;
                if self.resolve_at(&mut ContextUses { state: st, pending: Vec::new_in(self.alloc) }, ty, Some(local), s) != Some(Ok(())) {
                    bad |= bits;
                    break;
                }
            }
            // replace(&mut v, w) must check both v and w. Even a direct w
            // cannot discharge an unresolved &mut T. Loans alone suffice
            // only when each input has its own proven source.
            let ambient = loans != mutable_inputs || (!direct && (loans == 0 || loans != flow.ops(args).len()));
            if ambient && self.resolve_at(&mut ContextUses { state: st, pending: Vec::new_in(self.alloc) }, ty, None, s) != Some(Ok(())) {
                bad |= bits;
            }
        }
        bad
    }

    /// The call whose `bool` result switch `s` switches on, in the same block with nothing
    /// between them but copies of it, storage markers, mentions and writes to
    /// places not behind a reference (a call, a drop or a write through a reference may change
    /// the tested place): the call and its first argument's place.
    fn tested(&self, s: Stmt, on: Place) -> Option<(Stmt, Place)> {
        let flow = self.flow;
        let b = flow.stmt_block[s.index()];
        let start = flow.blocks[b.index()].start;
        if flow.places[on.index()].parent.is_some() {
            return None;
        }
        let mut want = on;
        let mut j = s.0;
        while j > start {
            j -= 1;
            match flow.stmt(Stmt(j)).kind {
                StmtKind::Assign { dest, value: Value::Use(Operand::Copy(src) | Operand::Move(src)) } if dest == want && flow.places[src.index()].parent.is_none() => want = src,
                StmtKind::Call { args, dest } if dest == want => {
                    let (Operand::Copy(a) | Operand::Move(a)) = *flow.ops(args).first()? else { return None };
                    return Some((Stmt(j), a));
                }
                StmtKind::Assign { value: Value::Borrow { kind: BorrowKind::Mut | BorrowKind::TwoPhase | BorrowKind::Out, .. }, .. }
                | StmtKind::Activate(_) => return None,
                StmtKind::Assign { dest, .. } if flow.places[dest.index()].local == flow.places[want.index()].local || self.deref[dest.index()] => return None,
                StmtKind::Assign { .. } | StmtKind::StorageLive(_) | StmtKind::StorageDead(_) | StmtKind::Mention(_) => {}
                StmtKind::Call { .. } | StmtKind::Drop(_) | StmtKind::Goto(_) | StmtKind::Switch { .. }
                | StmtKind::Suspend { .. } | StmtKind::Return | StmtKind::Unreachable => return None,
            }
        }
        None
    }

    // Whole-owner teardown discharges a guarded field, but writing over that
    // field alone bypasses the destructor. Track the drop/write pair with OPEN.
    fn guarded_field(&self, q: usize) -> bool {
        self.flow.places[q].parent.is_some_and(|p| self.mmask[p.index()] & L == 0)
    }

    fn ending_content(&mut self, st: &State<A>, p: Place) -> u8 {
        let mut bits = self.content(st, p);
        if self.guarded_field(p.index()) && st[p.index()].open != 0 {
            bits |= self.type_holds(p) & L;
        }
        bits
    }

    /// Every row behind a reference or inside a guard may hold its type again.
    fn reopen_all(&self, st: &mut State<A>) {
        for &q in self.open_rows.iter() {
            st[q].open = OPEN;
        }
    }

    /// The rows behind a reference under `p` (a reference local written anew) may hold what
    /// their types hold again.
    fn reopen_under(&self, st: &mut State<A>, p: Place) {
        for q in self.subtree(p) {
            if (self.deref[q] || self.guarded_field(q)) && self.open_rows.binary_search(&q).is_ok() {
                st[q].open = OPEN;
            }
        }
    }

    /// Row `at` behind a reference, and every row under it, proved to hold nothing; a row that
    /// is not [`Pass::exact`] (`a[i]`, standing for every element) is not.
    fn shut(&self, st: &mut State<A>, at: Place) {
        for q in self.subtree(at) {
            if self.deref[q] && self.exact[q] {
                st[q].open = 0;
            }
        }
    }

    /// Row `at` behind a reference just dropped, and every row under it: nothing is there until
    /// the write that follows the drop (an assignment's), exact or not, since that write is to
    /// the same place.
    fn shut_dropped(&self, st: &mut State<A>, at: Place) {
        for q in self.subtree(at) {
            if self.deref[q] || self.guarded_field(q) {
                st[q].open = 0;
            }
        }
    }

    /// Whether variant `v` of enum `k` (at `args`) holds no marked value: the enum unmarked and
    /// no holder, and no field of `v` holding one (`Option::None`).
    fn variant_empty(&mut self, k: ItemKey, args: &[PTy], v: u32) -> bool {
        let Some(a) = self.types.adt(k) else { return false };
        if !a.is_enum || a.boxed || a.holder || Types::<A>::mark_bits(a.mark) != 0 {
            return false;
        }
        for f in 0..self.types.field_count(k, v) {
            if self.types.field_bits(k, args, v, f) != 0 {
                return false;
            }
        }
        true
    }

    /// Whether matching `pat` proves row `at` (of an enum type, never a reference) holds no
    /// marked value: a constructor pattern of `at`'s own enum naming a variant that holds none
    /// ([`Pass::variant_empty`]), or an or-pattern of such.
    fn proves_empty(&mut self, at: Place, pat: PatId, depth: u32) -> bool {
        if depth > MOST_PATH {
            return false;
        }
        let Some((k, args)) = self.adt_of(at) else { return false };
        let body = self.lower.body;
        let p = strip(self.lower.body, pat);
        match narrowing(body, p) {
            Narrow::Or(alts) => {
                let alts = body.pat_lists.get(alts.range()).unwrap_or(&[]);
                if alts.is_empty() {
                    return false;
                }
                for &a in alts {
                    if !self.proves_empty(at, a, depth + 1) {
                        return false;
                    }
                }
                true
            }
            Narrow::Ctor => {
                let Some((adt, v, _)) = self.ctor_fields(p) else { return false };
                adt == k && self.variant_empty(k, args, v)
            }
            Narrow::Tuple(..) | Narrow::None => false,
        }
    }

    /// The check is at statement `s`: an ADT asked about now is met at its range ([`MetAt`]).
    fn at_stmt(&mut self, s: Stmt) {
        let span = self.flow.stmt(s).span;
        self.types.here = MetAt::Range { lo: span.lo, hi: span.hi };
    }

    /// Row `p`'s type is a struct (not an enum, not `Box`): what a move into its field puts there
    /// is no must-handle value of it. A row behind a reference (`*self`, `*key` of `key.0`) is
    /// none: it and every row under it hold nothing the check follows ([`Pass::row_bits`],
    /// [`Pass::untracked`]), so its mask is never read, and its ADT, reached only through a
    /// reference, is not one the facts gather (owned positions only): asking it was the
    /// `NotChecked::Fact` of every body naming a marked type that read a field through a
    /// reference.
    fn is_struct(&mut self, p: Place) -> bool {
        if self.deref[p.index()] {
            return false;
        }
        let Some(t) = self.ty.get(p.index()).copied().flatten() else { return false };
        let Ok(PNode::Adt(k, _)) = self.types.tys.node(t) else { return false };
        self.types.adt(k).is_some_and(|a| !a.is_enum && !a.boxed && !a.holder)
    }

    /// Each row of `p` kept to the bits it may carry ([`Pass::mmask`]).
    fn masked(&self, st: &mut State<A>, p: Place) {
        for q in self.subtree(p) {
            st[q].bits &= self.mmask[q];
        }
    }

    fn child(&self, q: Place, proj: Proj) -> Option<Place> {
        let key = |r: Place| {
            let row = self.flow.places[r.index()];
            (row.local, row.parent, row.proj)
        };
        let want = (self.flow.places[q.index()].local, Some(q), Some(proj));
        let i = self.children.partition_point(|&r| key(r) < want);
        let &r = self.children.get(i)?;
        (key(r) == want).then_some(r)
    }

    /// `q`'s own bits and the bits of the parts of it no row covers.
    fn row_bits(&mut self, q: Place) -> (u8, u8) {
        if self.deref[q.index()] {
            return (0, 0);
        }
        let Some(t) = self.ty.get(q.index()).copied().flatten() else { return (0, 0) };
        let row = self.flow.places[q.index()];
        let downcast = if let Some(Proj::Downcast(v)) = row.proj { Some(v) } else { None };
        let tys = self.types.tys;
        match tys.node(t) {
            Ok(PNode::Adt(k, args)) => {
                let Some(a) = self.types.adt(k) else { return (0, 0) };
                let args = tys.list(args).unwrap_or(&[]);
                let own = if downcast.is_some() { 0 } else { Types::<A>::mark_bits(a.mark) };
                let mut rest = 0;
                if a.boxed {
                    if self.child(q, Proj::DerefBox).is_none() {
                        if let Some(&c) = args.first() {
                            rest |= self.types.holds(c);
                        }
                    }
                    return (own, rest);
                }
                if a.holder && downcast.is_none() {
                    rest |= self.types.apply(Holds::ALL_ARGS, args);
                }
                // Variant `v`'s fields that no row under `base` covers (`None`: no row at all).
                let uncovered = |this: &mut Self, v: u32, base: Option<Place>| -> u8 {
                    let n = this.types.field_count(k, v);
                    let mut b = 0;
                    for f in 0..n {
                        if base.and_then(|base| this.child(base, Proj::Field(f))).is_some() {
                            continue;
                        }
                        b |= this.types.field_bits(k, args, v, f);
                    }
                    b
                };
                match (a.is_enum, downcast) {
                    // A whole enum: the variants without a `Downcast` row are uncovered here;
                    // each `Downcast` row answers for its own.
                    (true, None) => {
                        for v in 0..a.variants {
                            if self.child(q, Proj::Downcast(v)).is_none() {
                                rest |= uncovered(self, v, None);
                            }
                        }
                    }
                    (_, Some(v)) => rest |= uncovered(self, v, Some(q)),
                    (false, None) => rest |= uncovered(self, 0, Some(q)),
                }
                (own, rest)
            }
            Ok(PNode::Param(i)) => (if downcast.is_none() { self.types.param_bits(i) } else { 0 }, 0),
            Ok(PNode::Tuple(l) | PNode::Record(_, l) | PNode::Union(l)) => {
                let mut rest = 0;
                for (i, &e) in (0..l.len).zip(tys.list(l).unwrap_or(&[])) {
                    if self.child(q, Proj::Field(i)).is_none() {
                        rest |= self.types.holds(e);
                    }
                }
                (0, rest)
            }
            Ok(PNode::Array(e, _) | PNode::Slice(e) | PNode::Pat(e, _)) => (0, self.types.holds(e)),
            // A closure value: its captures are parts no row covers (`Types::holds`).
            // So is an `async` block's future (`Types::futs`).
            Ok(PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. }
                | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Dynamic(_)
                | PNode::ExTrait(..) | PNode::ExProj { .. }) => (0, self.types.holds(t)),
            Ok(
                PNode::Bool
                | PNode::Char
                | PNode::Int(_)
                | PNode::Uint(_)
                | PNode::Float(_)
                | PNode::Str
                | PNode::Never
                | PNode::Ref(_, _)
                | PNode::OutRef(_)
                | PNode::Ptr(_, _)
                | PNode::FnDef(_, _)
                | PNode::FnPtr(_, _)
                | PNode::Infer
                | PNode::Error
                | PNode::ConstValue { .. }
                | PNode::ConstParam(_)
                | PNode::ExAuto(_)
                | PNode::Foreign(_),
            )
            | Err(_) => (0, 0),
        }
    }

    fn switch_on(&self, s: Stmt) -> Option<Place> {
        let StmtKind::Switch { on, .. } = self.flow.stmt(s).kind else { return None };
        Some(on)
    }

    fn agg_row(&mut self, s: Stmt, e: ExprId, fmt: bool) {
        let StmtKind::Assign { value: Value::Aggregate(ops), .. } = self.flow.stmt(s).kind else { return };
        if fmt {
            return;
        }
        let Ok(t) = self.lower.expr_ty(e) else { return };
        let n = ops.end - ops.start;
        let node = self.types.tys.node(t);
        if matches!(node, Ok(PNode::Tuple(_) | PNode::Record(..))) {
            let mut fields = ScratchVec::with_capacity_in(crate::index32(n), self.alloc);
            fields.extend(0..n);
            self.aggs.push((s, None, fields));
        } else if let Ok(PNode::Adt(k, _)) = node {
            let Ok(Some((v, fields))) = self.lower.literal_fields(e, crate::lower::TyD::of(t), crate::index32(n)) else { return };
            let is_enum = self.types.adt(k).is_some_and(|a| a.is_enum);
            self.aggs.push((s, is_enum.then_some(v), fields));
        }
    }

    /// The constructor pattern `p` (already [`strip`]ped): its ADT, variant and each
    /// subpattern with the field it matches. `None`: not a constructor's pattern (a constant's
    /// path, a literal), more subpatterns than fields, or a field the facts do not name: no
    /// narrowing by it (stricter).
    fn ctor_fields(&mut self, p: PatId) -> Option<(ItemKey, u32, Vec<(u32, PatId), A>)> {
        let body = self.lower.body;
        let shape = *body.pats.get(p.ix())?;
        let Ok((adt, v)) = self.lower.variant_of(p) else { return None };
        let list = if let Pat::TupleStruct { elems, rest, .. } = shape {
            let n = self.types.field_count(adt, v);
            self.tuple_fields(elems, rest, crate::index32(n))?
        } else if let Pat::Struct { fields, .. } = shape {
            let fields = body.field_pats.get(fields.range()).unwrap_or(&[]);
            let mut list = Vec::with_capacity_in(fields.len(), self.alloc);
            for fp in fields {
                // An unnamed field makes the whole pattern unusable for narrowing.
                list.push((self.lower.facts.field(adt, v, fp.name)?, fp.pat));
            }
            list.sort_stable_by(|a, b| a.0.cmp(&b.0), self.alloc);
            list
        } else if matches!(shape, Pat::Path(_)) {
            Vec::new_in(self.alloc)
        } else {
            return None;
        };
        Some((adt, v, list))
    }

    /// Tuple and tuple-struct subpatterns indexed around an optional rest.
    fn tuple_fields(&self, elems: blaze_typeck::List, rest: Option<u32>, n: usize) -> Option<Vec<(u32, PatId), A>> {
        let subs = self.lower.body.pat_lists.get(elems.range()).unwrap_or(&[]);
        if subs.len() > n {
            return None;
        }
        let mut list = Vec::with_capacity_in(subs.len(), self.alloc);
        for (j, &sp) in subs.iter().enumerate() {
            list.push((crate::lower::field_index(j, subs.len(), n, rest)?, sp));
        }
        Some(list)
    }

    /// What a value matched by `pat` may still hold, from the pattern alone (for a part no row
    /// covers): the type's kinds, less the variants the pattern rules out, less the
    /// must-handle mark of an error an unguarded variant test consumes. Unknown: everything.
    fn residual(&mut self, pat: PatId, unguarded: bool, depth: u32) -> u8 {
        let body = self.lower.body;
        let p = strip(self.lower.body, pat);
        let Some(&t) = self.lower.ck.pat_ty.get(p.ix()) else { return L | M };
        if depth > MOST_PATH {
            return self.types.holds(t);
        }
        let tys = self.types.tys;
        match narrowing(body, p) {
            Narrow::Or(alts) => {
                let mut b = 0;
                for &a in body.pat_lists.get(alts.range()).unwrap_or(&[]) {
                    b |= self.residual(a, unguarded, depth + 1);
                }
                b
            }
            Narrow::Tuple(written, rest) => {
                let Ok(PNode::Tuple(l)) = tys.node(t) else { return self.types.holds(t) };
                let Ok(elems) = tys.list(l) else { return self.types.malformed_type() };
                let Some(list) = self.tuple_fields(written, rest, elems.len()) else { return self.types.holds(t) };
                let mut b = 0;
                for ((_, sub), &elem) in matched_fields(&list, l.len).zip(elems) {
                    let keep = sub.map_or(u8::MAX, |sp| self.residual(sp, unguarded, depth + 1));
                    b |= keep & self.types.holds(elem);
                }
                b
            }
            Narrow::Ctor => {
                let Ok(PNode::Adt(k, args)) = tys.node(t) else { return self.types.holds(t) };
                let args = tys.list(args).unwrap_or(&[]);
                let Some(a) = self.types.adt(k) else { return self.types.holds(t) };
                let Some((adt, v, list)) = self.ctor_fields(p) else { return self.types.holds(t) };
                if adt != k || a.boxed {
                    return self.types.holds(t);
                }
                let mut b = if unguarded && a.mark == Mark::MustHandle && a.is_enum {
                    0
                } else {
                    Types::<A>::mark_bits(a.mark)
                };
                if a.holder {
                    b |= self.types.apply(Holds::ALL_ARGS, args);
                }
                for (f, sub) in matched_fields(&list, self.types.field_count(k, v)) {
                    let fb = self.types.field_bits(k, args, v, f);
                    b |= fb & sub.map_or(u8::MAX, |sp| self.residual(sp, unguarded, depth + 1));
                }
                b
            }
            Narrow::None => self.types.holds(t),
        }
    }

    /// What a failed unguarded `pat` at row `on` proves to the later arms, into `out`: a
    /// variant of an enum ruled out when the pattern is that variant with irrefutable
    /// subpatterns; each alternative's when it is an or-pattern; at a tuple's element row when
    /// one element alone is refutable.
    fn not_facts(&mut self, on: Place, pat: PatId, depth: u32, out: &mut Vec<EdgeFact, A>) {
        if depth > MOST_PATH || self.untracked(on) {
            return;
        }
        let body = self.lower.body;
        let p = strip(self.lower.body, pat);
        match narrowing(body, p) {
            Narrow::Or(alts) => {
                for &a in body.pat_lists.get(alts.range()).unwrap_or(&[]) {
                    self.not_facts(on, a, depth + 1, out);
                }
            }
            Narrow::Tuple(elems, rest) => {
                let n = body.pat_lists.get(elems.range()).map_or(0, |l| l.len());
                let Some(t) = self.ty.get(on.index()).copied().flatten() else { return };
                let Ok(PNode::Tuple(l)) = self.types.tys.node(t) else { return };
                let arity = self.types.tys.list(l).map_or(n, |l| l.len());
                let Some(list) = self.tuple_fields(elems, rest, arity) else { return };
                let mut refutable = list.iter().filter(|&&(_, sp)| !irrefutable(body, sp));
                if let (Some(&(f, sp)), None) = (refutable.next(), refutable.next()) {
                    if let Some(c) = self.child(on, Proj::Field(f)) {
                        self.not_facts(c, sp, depth + 1, out);
                    }
                }
            }
            Narrow::Ctor => {
                let Some((adt, v, list)) = self.ctor_fields(p) else { return };
                let Some(a) = self.types.adt(adt) else { return };
                if a.boxed {
                    return;
                }
                let mut refutable = list.iter().filter(|&&(_, sp)| !irrefutable(body, sp));
                match (refutable.next(), refutable.next()) {
                    // `V(..)` failed: the row is not `V`.
                    (None, _) => {
                        if a.is_enum {
                            out.push(EdgeFact::Not { at: on, v });
                        }
                    }
                    // `V(.., p, ..)` with one refutable field failed: if the row is `V`, that
                    // field did not match `p` (facts under `V`'s `Downcast` row hold of nothing
                    // when the row is another variant, whose rows hold nothing).
                    (Some(&(f, sp)), None) => {
                        let base = if a.is_enum { self.child(on, Proj::Downcast(v)) } else { Some(on) };
                        if let Some(c) = base.and_then(|b| self.child(b, Proj::Field(f))) {
                            self.not_facts(c, sp, depth + 1, out);
                        }
                    }
                    (Some(_), Some(_)) => {}
                }
            }
            Narrow::None => {}
        }
    }

    fn arm_facts(&mut self, s: Stmt, e: ExprId) {
        let Some(on) = self.switch_on(s) else { return };
        let body = self.lower.body;
        let Some(Expr::Match { arms, .. }) = body.exprs.get(e.ix()).copied() else { return };
        let arm_ids = 0..arms.len;
        let arms = body.arms.get(arms.range()).unwrap_or(&[]);
        let mut nots: Vec<EdgeFact, A> = Vec::new_in(self.alloc);
        for (i, arm) in arm_ids.zip(arms) {
            let unguarded = arm.guard.is_none();
            for &n in nots.iter() {
                self.edges.push((s, i, n));
            }
            self.edges.push((s, i, EdgeFact::Is { at: on, pat: arm.pat, unguarded }));
            if unguarded {
                self.not_facts(on, arm.pat, 0, &mut nots);
            }
        }
    }

    fn content(&self, st: &State<A>, p: Place) -> u8 {
        let mut b = 0;
        for q in self.subtree(p) {
            b |= (st[q].bits & OWN) | (st[q].bits >> REST_SHIFT);
        }
        b
    }

    fn subtree_places(&self, p: Place) -> impl Iterator<Item = Place> + '_ {
        let local = self.flow.places[p.index()].local;
        self.rows.get(local.index()).into_iter().flat_map(|v| v.iter()).map(|&r| Place(r))
            .filter(move |&r| self.flow.is_prefix(p, r))
    }

    fn subtree(&self, p: Place) -> impl Iterator<Item = usize> + '_ {
        self.subtree_places(p).map(Place::index)
    }

    fn zero(&self, st: &mut State<A>, p: Place) {
        for q in self.subtree(p) {
            st[q].bits = 0;
            st[q].origin = None;
        }
    }

    /// A call may store anything of the target's type or leave it untouched.
    /// Its result, unlike a loan target, is cleared first by the caller.
    fn fill(&self, st: &mut State<A>, p: Place) {
        for q in self.subtree(p) {
            st[q].bits |= self.own[q] | (self.rest[q] << REST_SHIFT);
        }
    }

    /// The projections from `base` down to `q` (`None` past [`MOST_PATH`] or not under it).
    fn path(&self, base: Place, q: Place) -> Option<([Proj; PATH_LEN], usize)> {
        let mut out = [Proj::Deref; PATH_LEN];
        let mut n = 0;
        let mut cur = q;
        while cur != base {
            let row = self.flow.places.get(cur.index())?;
            *out.get_mut(n)? = row.proj?;
            n += 1;
            cur = row.parent?;
        }
        out.get_mut(..n)?.reverse();
        Some((out, n))
    }

    /// The deepest row under `base` along `path`, and whether it is the whole path.
    fn descend(&self, base: Place, path: &[Proj]) -> (Place, bool) {
        let mut cur = base;
        for &proj in path {
            match self.child(cur, proj) {
                Some(c) => cur = c,
                None => return (cur, false),
            }
        }
        (cur, true)
    }

    /// `dest` (already zeroed) written from the snapshot `src` (rows of the source with their
    /// bits, as paths from it).
    ///
    /// A matched row initially keeps *all* the source bits, even when the target's
    /// type erases its payload. Only an actual expansion into child rows of the same
    /// composite can discharge a parent's `REST`. Copied whole, a `REST` bit of a part `dest`
    /// covers stays on the parent after each covering row is moved out: `let (l, n, c) = r?;`,
    /// where `r?`'s value is a move from the `Continue` field (no rows under it) into a
    /// temporary the pattern splits into `.0`, `.1`, `.2` (blaze-cli peer.rs `run`, check-13).
    /// A source row with no counterpart under `dest` puts its bits into the deepest one (the
    /// second loop), so nothing the source may hold is lost.
    fn write_from(&self, st: &mut State<A>, dest: Place, src: Place, snap: &[SavedRow]) {
        for place in self.subtree_places(dest) {
            let q = place.index();
            let Some((path, n)) = self.path(dest, place) else {
                // The reverse walk below also retains any erased source payload.
                st[q].bits = self.own[q] | (self.rest[q] << REST_SHIFT);
                continue;
            };
            let (r, whole) = self.descend(src, &path[..n]);
            // Per-local rows are built in place index order. Filtering to a subtree
            // preserves that order and each place appears in the snapshot at most once.
            let (bits, orig) = snap.binary_search_by_key(&r, |&(x, _, _)| x).map_or((0, None), |i| {
                let (_, b, o) = snap[i];
                (b, o)
            });
            let rest = bits >> REST_SHIFT;
            if whole {
                st[q].bits = bits;
            } else {
                let expanded = rest & (self.own[q] | self.rest[q]);
                st[q].bits = (rest & self.own[q]) | ((rest & self.rest[q]) << REST_SHIFT);
                if expanded != 0 {
                    // Rows are parent-first. The matched prefix was already copied
                    // and can lose only kinds this child just took responsibility for.
                    let prefix = self.flow.place(r).depth - self.flow.place(src).depth;
                    let d = self.flow.ancestor(place, self.flow.place(dest).depth + prefix).index();
                    if self.ty[d] == self.ty[r.index()]
                        && matches!(self.ty[d].map(|t| self.types.tys.node(t)),
                            Some(Ok(PNode::Tuple(_) | PNode::Record(..) | PNode::Union(_) | PNode::Adt(..))))
                    {
                        st[d].bits &= !((expanded & !self.rest[d]) << REST_SHIFT);
                        if st[d].bits == 0 {
                            st[d].origin = None;
                        }
                    }
                }
            }
            st[q].origin = if st[q].bits != 0 { orig } else { None };
        }
        // A source row with no counterpart under `dest`: its bits go into the deepest one.
        for &(r, bits, orig) in snap {
            if bits == 0 {
                continue;
            }
            let (d, whole) = match self.path(src, r) {
                Some((path, n)) => self.descend(dest, &path[..n]),
                None => (dest, false),
            };
            if !whole {
                st[d.index()].bits |= ((bits & OWN) | (bits >> REST_SHIFT)) << REST_SHIFT;
                if st[d.index()].origin.is_none() {
                    st[d.index()].origin = orig;
                }
            }
        }
        self.masked(st, dest);
    }

    fn snapshot(&self, st: &State<A>, p: Place, v: &mut Vec<SavedRow, A>) {
        for place in self.subtree_places(p) {
            let row = st[place.index()];
            v.push((place, row.bits, row.origin));
        }
    }

    fn untracked(&self, p: Place) -> bool {
        self.deref[p.index()] || self.flow.places[p.index()].local == Local(0)
    }

    fn type_holds(&mut self, p: Place) -> u8 {
        match self.ty.get(p.index()).copied().flatten() {
            Some(t) => self.types.holds(t),
            None => 0,
        }
    }

    /// Plain `let` patterns do not switch. Use the binding initializers emitted by
    /// `bind_walk` for both lets and arms, after any guard has succeeded. A field
    /// access outside the pattern, or a later reassignment of a binding, cannot
    /// complete a destructure. Each field must come from the same owned place.
    fn find_destructures(&mut self) -> Result<(), NotChecked> {
        let lower = self.lower;
        if lower.ck.pat_defs.column::<0>().is_empty() || !self.own.iter().any(|&bits| bits & L != 0) {
            return Ok(());
        }
        let flow = self.flow;
        let mut initializers = Vec::new_in(self.alloc);
        initializers.resize(crate::index32(flow.locals), (0u32, None));
        for (i, pair) in flow.stmts.windows(2).enumerate() {
            let [first, second] = pair else { continue };
            let StmtKind::StorageLive(local) = first.kind else { continue };
            let (count, init) = initializers.get_mut(local.index()).ok_or(INDEX_BOUND)?;
            *count += 1;
            let StmtKind::Assign { dest, value: Value::Use(op) } = second.kind else { continue };
            if dest != flow.local_place(local) { continue }
            let (Operand::Move(src) | Operand::Copy(src)) = op else { continue };
            *init = Some((Stmt(table_index(self.lower.body, i + 1)?), src, matches!(op, Operand::Move(_))));
        }
        'pattern: for &p in lower.ck.pat_defs.column::<0>() {
            let Some(Pat::Struct { .. } | Pat::TupleStruct { .. }) = lower.body.pats.get(p.ix()) else { continue };
            let Ok((k, v)) = lower.variant_of(p) else { continue };
            let Some(a) = self.types.lin.adt(k) else { continue };
            if a.mark != Mark::Linear || a.holder || a.boxed || lower.facts.adt(k).is_none_or(|adt| adt.drop_impl) {
                continue;
            }
            let Some((_, _, fields)) = self.ctor_fields(p) else { continue };
            if fields.is_empty() || self.types.lin.field_count(k, v) != Some(table_index(self.lower.body, fields.len())?) {
                continue;
            }
            let mut base = None;
            let mut last = Stmt(0);
            let mut moved = false;
            for (i, &(f, pat)) in fields.iter().enumerate() {
                if crate::index32(f) != i || !matches!(lower.body.pats.get(pat.ix()),
                    Some(Pat::Bind { ann, sub: None, .. }) if ann.by_ref.is_none())
                {
                    continue 'pattern;
                }
                let Some(l) = lower.get_pat_local(pat) else { continue 'pattern };
                if !matches!(lower.identity.get(crate::index32(l)), Some(Identity::Binding(binding)) if *binding == pat) {
                    continue 'pattern;
                }
                // An or-pattern can initialize the same local in multiple blocks.
                // A single initializer cannot stand for the other alternatives.
                let Some(&(1, Some((s, src, by_move)))) = initializers.get(crate::index32(l)) else { continue 'pattern };
                let row = flow.places[src.index()];
                let Some(parent) = row.parent else { continue 'pattern };
                if row.proj != Some(Proj::Field(f)) || self.deref[src.index()]
                    || base.is_some_and(|b| b != parent || flow.stmt_block[last.index()] != flow.stmt_block[s.index()])
                {
                    continue 'pattern;
                }
                base = Some(parent);
                last = last.max(s);
                moved |= by_move;
            }
            let Some(mut at) = base else { continue };
            if a.is_enum {
                let row = flow.places[at.index()];
                let Some(parent) = row.parent else { continue };
                if row.proj != Some(Proj::Downcast(v)) || !moved {
                    continue;
                }
                at = parent;
            }
            if self.adt_of(at).is_some_and(|(adt, _)| adt == k) {
                self.destructures.push((last, at));
            }
        }
        self.destructures.sort_unstable();
        Ok(())
    }

    /// A projection move does not discharge its enclosing linear obligations.
    /// Must-handle values retain their existing payload-consumption rule.
    fn moved(&self, st: &mut State<A>, p: Place) {
        self.zero(st, p);
        let mut cur = self.flow.places[p.index()].parent;
        while let Some(a) = cur {
            st[a.index()].bits &= !M;
            cur = self.flow.places[a.index()].parent;
        }
    }

    fn found(out: &mut Vec<LinearFinding, A>, s: blaze_flow::flow::Span, kind: LinearKind, bits: u8) {
        out.push(LinearFinding { lo: s.lo, hi: s.hi, kind, must_handle: bits & L == 0 });
    }

    /// Resolve the old value at a drop or overwrite. A partially moved aggregate may
    /// have only projected rows left. Never excuse a live own mark or uncovered field
    /// on the strength of a different field's destructor.
    fn drop_finding(&mut self, st: &mut State<A>, p: Place, s: Stmt, bits: u8, ordinary: LinearKind) -> Option<LinearKind> {
        if bits == 0 {
            return None;
        }
        if bits & M != 0 {
            return Some(ordinary);
        }
        let local = self.flow.places[p.index()].local;
        let Some(ty) = self.ty[p.index()] else { return Some(ordinary) };
        let mut uses = ContextUses { state: st, pending: Vec::new_in(self.alloc) };
        let finding = self.drop_error(&mut uses, p, ty, local, s, ordinary);
        let ContextUses { pending, .. } = uses;
        if finding.is_none() && ordinary != LinearKind::HeldByFnClosure {
            // A joined row proves only that the destructor MAY run. Its
            // implicit argument move cannot discharge another obligation on
            // paths where the value was already moved or the variant empty.
            if pending.iter().any(|&lp| self.content(st, lp) != 0) {
                return Some(LinearKind::DropWithMissing);
            }
            for &lp in pending.iter() {
                st[lp.index()].consumed_at = Some(s);
            }
        }
        finding
    }

    fn drop_error(&mut self, uses: &mut ContextUses<'_, A>, p: Place, ty: PTy, local: Local, s: Stmt, ordinary: LinearKind) -> Option<LinearKind> {
        let whole = self.resolve_at(uses, ty, Some(local), s);
        let st = uses.state;
        if whole == Some(Ok(())) {
            return None;
        }
        if self.guarded_field(p.index()) || self.deref[p.index()] || st[p.index()].bits != 0 {
            return Some(whole.and_then(Result::err).unwrap_or(ordinary));
        }
        uses.pending.clear();
        let Some(rows) = self.rows.get(local.index()) else { return Some(ordinary) };
        for i in 0..rows.len() {
            let Some(&id) = self.rows.get(local.index()).and_then(|rows| rows.get(i)) else { return Some(ordinary) };
            let place = Place(id);
            let q = place.index();
            if st[q].bits == 0 || !self.flow.is_prefix(p, place) {
                continue;
            }
            let Some(&Some(ty)) = self.ty.get(q) else { return Some(ordinary) };
            match self.resolve_at(uses, ty, Some(local), s) {
                Some(Ok(())) => {}
                Some(Err(kind)) => return Some(kind),
                None => return Some(ordinary),
            }
        }
        None
    }

    fn resolve_at(&mut self, uses: &mut ContextUses<'_, A>, ty: PTy, source: Option<Local>, s: Stmt) -> Option<Result<(), LinearKind>> {
        self.resolve_captures(uses, ty, source, s, 0)
    }

    // Closure environments have no nominal ADT head. Discharge every owned capture
    // in the enclosing flow, without lending its capabilities to the closure body.
    fn resolve_captures(&mut self, uses: &mut ContextUses<'_, A>, ty: PTy, source: Option<Local>, s: Stmt, depth: u32) -> Option<Result<(), LinearKind>> {
        if depth >= MOST_TY_DEPTH {
            return None;
        }
        let bits = self.types.holds_at(ty, 0);
        // A move may have preserved an obligation erased from the destination
        // type. Resolving that type alone cannot prove teardown of the payload.
        if bits & L == 0 || bits & (M | LINEAR_PARAM) != 0 {
            return None;
        }
        if bits & LINEAR_CAPTURE == 0 {
            return self.resolve_binding(uses, ty, source, s);
        }
        let tys = self.types.tys;
        let node = tys.node(ty).ok()?;
        // A wrapper such as AssertUnwindSafe<F> holds F through an ordinary
        // field. Check each held substitution, including non-closure siblings.
        // An opaque container or fixed obligation still needs its own proof.
        if let PNode::Adt(k, list) = node {
            let a = self.types.adt(k)?;
            if a.mark != Mark::None || a.holder || a.boxed || a.holds.fixed != 0 {
                match self.resolve_binding(uses, ty, source, s)? {
                    Ok(()) => {}
                    Err(kind) => return Some(Err(kind)),
                }
            }
            return self.resolve_elements(uses, tys.list(list).ok()?, a.holds.args, source, s, depth);
        }
        if let PNode::Tuple(list) | PNode::Record(_, list) | PNode::Union(list) = node {
            let elems = tys.list(list).ok()?;
            return self.resolve_elements(uses, elems, u64::MAX, source, s, depth);
        }
        if let PNode::Array(elem, len) = node {
            let count = tys.value_u64(len);
            if count == Some(0) {
                return Some(Ok(()));
            }
            let before = uses.pending.len();
            if let Err(kind) = self.resolve_captures(uses, elem, source, s, depth + 1)? {
                return Some(Err(kind));
            }
            // Only non-Copy moves change the next element's available contexts.
            // Avoid exponential work for nested arrays of reusable contexts.
            if count == Some(1) || uses.pending.len() == before {
                return Some(Ok(()));
            }
            return self.resolve_captures(uses, elem, source, s, depth + 1);
        }
        let PNode::Closure { owner, ordinal, .. } = node else { return None };
        if owner != self.types.owner {
            return None;
        }
        let start = self.types.caps.partition_point(|&(o, _)| o < ordinal);
        let mut resolved = false;
        for i in start..self.types.caps.len() {
            let (o, capture) = self.types.caps[i];
            if o != ordinal {
                break;
            }
            let bits = self.types.holds(capture);
            if bits == 0 {
                continue;
            }
            match self.resolve_captures(uses, capture, source, s, depth + 1)? {
                Ok(()) => resolved = true,
                Err(kind) => return Some(Err(kind)),
            }
        }
        resolved.then_some(Ok(()))
    }

    fn resolve_elements(&mut self, uses: &mut ContextUses<'_, A>, elems: &[PTy], held: u64, source: Option<Local>, s: Stmt, depth: u32) -> Option<Result<(), LinearKind>> {
        if elems.len() > 64 {
            return None;
        }
        for (i, &elem) in elems.iter().enumerate() {
            if held & (1u64 << i) == 0 || self.types.holds(elem) == 0 {
                continue;
            }
            if let Err(kind) = self.resolve_captures(uses, elem, source, s, depth + 1)? {
                return Some(Err(kind));
            }
        }
        Some(Ok(()))
    }

    fn resolve_binding(&mut self, uses: &mut ContextUses<'_, A>, p_ty: PTy, source: Option<Local>, s: Stmt) -> Option<Result<(), LinearKind>> {
        if !self.types.lin.may_have_drop_with(self.types.tys, p_ty) {
            return None;
        }
        let flow = self.flow;
        let lower = self.lower;
        // StorageDead in the lowered exit sequence is authoritative for argument
        // order. ABI position alone cannot tell when a capability goes out of scope.

        if self.drop_with_env.is_none() {
            self.drop_with_env = Some(DropWithFlowEnv::build(flow, &lower.identity, self.alloc));
        }
        let Some(env) = self.drop_with_env.as_mut().and_then(|o| o.as_mut()) else {
            return Some(Err(LinearKind::DropWithMissing));
        };

        let blk = *flow.stmt_block.get(s.index())?;
        env.live_at(flow, blk, s);
        env.candidates.clear();
        env.aliases.clear();

        // Capture and closure parameter slots are not owner parameter indices.
        // Resolve both ends of a pin in this flow, including borrowed upvars.
        let binding_local = |pat| {
            lower.upvar_place(pat).map(|(p, _)| flow.places[p.index()].local.0)
                .or_else(|| lower.get_pat_local(pat))
        };
        if env.depths.is_empty() {
            env.depths.resize(crate::index32(flow.locals), 0);
            for &(pat, depth) in self.types.capabilities.iter() {
                if let Some(local) = binding_local(pat) {
                    let Some(slot) = env.depths.get_mut(crate::index32(local)) else {
                        return Some(Err(LinearKind::DropWithMissing));
                    };
                    *slot = depth;
                }
            }
        }
        // Peel single-write move temporaries (such as a binding settled before
        // two-phase borrow activation) back to their originating local for
        // region-pin lookup.
        let origin = source.map(|mut cur| {
            let mut steps = 0usize;
            while steps < self.moved_temp.len() {
                let Some(next) = self.moved_temp.get(cur.index()).copied().flatten() else { break };
                if next == cur {
                    break;
                }
                cur = next;
                steps += 1;
            }
            cur
        });
        let pinned_region_pat = origin.and_then(|src| match lower.identity.get(src.index())? {
            Identity::Binding(pat) => lower.ck.local_region_owner_of(*pat),
            Identity::Arg(_) => lower.ck.local_region_owners.iter().find_map(|&(pat, owner)| {
                (binding_local(pat) == Some(src.0)).then_some(owner)
            }),
            Identity::Return | Identity::Temp(..) => None,
        });
        let pinned = pinned_region_pat.map(binding_local);

        for l_idx in 1..flow.locals {
            let l = Local(l_idx);
            if source == Some(l) || origin == Some(l) || pinned.is_some_and(|owner| owner != Some(l_idx)) {
                continue;
            }
            if l.0 > flow.args {
                let Some(id) = lower.identity.get(l.index()).copied() else {
                    continue;
                };
                if !matches!(id, Identity::Arg(_) | Identity::Binding(_)) {
                    continue;
                }
            }
            let word = l.index() / 64;
            let bit = 1u64 << (l.index() % 64);
            if env.live_bits.get(word).copied().unwrap_or(0) & bit == 0 {
                continue;
            }
            let lp = flow.local_place(l);
            if source.is_some_and(|src| !env.brands.compatible(src, l)) {
                continue;
            }
            // bind_upvar wraps a borrowed environment field in a synthetic
            // reference. Slot::Ref deliberately hides it from ownership tracking.
            // The captured place is still readable, but only Copy values can
            // supply an owned context. Never peel a user-written &C into C.
            let (base_ty, form, shared) = if let Some(ty) = self.ty[lp.index()] {
                let (base, form) = binding_form(self.types.tys, ty);
                (base, form, false)
            } else {
                let Some(field) = lower.env_now.get(l.index() - 1) else { continue };
                let Some(ty) = field.place_ty(lower.ck) else { continue };
                let Some(through) = lower.local_ty[l.index()].wrap else { continue };
                let (base, form) = binding_form(self.types.tys, ty);
                let shared = through == Mutbl::Not;
                let form = if form != BindingForm::Owned {
                    form
                } else if matches!(lower.is_copy_pty_ans(ty, lower.body.root), Ok(crate::lower::CopyAns::Copy)) {
                    BindingForm::Owned
                } else if shared {
                    BindingForm::SharedRef
                } else {
                    BindingForm::MutRef
                };
                (base, form, shared)
            };
            // Static is the flow proof of definite initialization at the
            // root and no possibly moved descendant (Open is insufficient).
            let initialized = uses.state[lp.index()].consumed_at.is_none()
                && !uses.pending.contains(&lp)
                && blaze_flow::moves::drop_kind(flow, &env.loan_facts.init, s, lp) == blaze_flow::DropKind::Static;
            let borrow = if flow.loans.is_empty() {
                BorrowState::Unborrowed
            } else {
                let queries = env.queries.get_or_insert_with(|| blaze_flow::LocalBorrowQueries::new(flow, self.alloc));
                match queries.local_borrow_state(&env.loan_facts, s, l) {
                    LocalBorrowState::Unborrowed => BorrowState::Unborrowed,
                    LocalBorrowState::SharedBorrowed => BorrowState::SharedBorrowed,
                    LocalBorrowState::MutablyBorrowed => BorrowState::MutablyBorrowed,
                }
            };
            // Copying through &env does not grant exclusive access to the field.
            let borrow = if shared && borrow == BorrowState::Unborrowed {
                BorrowState::SharedBorrowed
            } else {
                borrow
            };
            env.candidates.push(DropWithCandidate {
                local: l.0,
                depth: env.depths[l.index()],
                converted: false,
                base_ty,
                form,
                initialized,
                borrow,
            });
        }

        // Captures are numbered by first use, so a copy may precede its source.
        // Link roots only, even for repeated edges or a cycle.
        let aliases = &mut env.aliases;
        let root = |parents: &mut [(u32, usize)], mut i: usize| {
            while parents[i].1 != i {
                let parent = parents[i].1;
                let grandparent = parents[parent].1;
                parents[i].1 = grandparent;
                i = grandparent;
            }
            i
        };
        for &(src, pat, init) in self.types.aliases.iter() {
            let (Some(from), Some(to)) = (binding_local(src), binding_local(pat)) else { continue };
            let index = |l| env.candidates.binary_search_by_key(&l, |c| c.local);
            let (Ok(i), Ok(j)) = (index(from), index(to)) else { continue };
            let (a, b) = (env.candidates[i], env.candidates[j]);
            // Test the actual binding type: &C is Copy even if C isn't, and a
            // synthetic reference to a non-Copy capture is not a copied &C.
            let Some(&ty) = lower.ck.local_ty.get(src.ix()) else { continue };
            if lower.ck.local_ty.get(pat.ix()) == Some(&ty)
                && b.form == a.form && a.base_ty == b.base_ty
                && a.initialized && b.initialized
                && a.borrow != BorrowState::MutablyBorrowed && b.borrow != BorrowState::MutablyBorrowed
                && matches!(lower.is_copy_pty_ans(ty, init), Ok(crate::lower::CopyAns::Copy))
            {
                if aliases.is_empty() {
                    for (k, c) in env.candidates.iter().enumerate() {
                        aliases.push((c.local, k));
                    }
                }
                let x = root(aliases, i);
                let y = root(aliases, j);
                // A shared loan blocks exclusive access only to that copy.
                // Keep an actually unborrowed representative when available.
                let priority = |i: usize| (env.candidates[i].depth, env.candidates[i].borrow == BorrowState::Unborrowed);
                if priority(y) > priority(x) {
                    aliases[x].1 = y;
                } else {
                    aliases[y].1 = x;
                }
            }
        }
        if !aliases.is_empty() {
            for i in 0..aliases.len() {
                let representative = root(aliases, i);
                aliases[i].1 = representative;
            }
        }
        let canonical = |local| aliases.binary_search_by_key(&local, |&(l, _)| l)
            .map_or(local, |i| aliases[aliases[i].1].0);
        if !aliases.is_empty() {
            env.candidates.retain(|c| canonical(c.local) == c.local);
        }

        let lin = self.types.lin;
        let tys = self.types.tys;
        // Only typeck can prove Provide<C>. Its Convert rows certify that exact
        // binding and target, even when the binding has a generic type. Recheck
        // liveness and borrowing at this statement, never reuse the call's state.
        let original = env.candidates.len();
        for arg in lower.ck.call_using_args.iter() {
            if !matches!(arg.pass, blaze_typeck::UsingPassMode::Convert { .. }) {
                continue;
            }
            let Some(local) = binding_local(arg.binding).map(canonical) else { continue };
            let Ok(i) = env.candidates[..original].binary_search_by_key(&local, |c| c.local) else { continue };
            let provider = env.candidates[i];
            let (base_ty, form) = binding_form(tys, arg.target_ty);
            if env.candidates[original..].iter().any(|c| c.local == local && c.base_ty == base_ty && c.form == form) {
                continue;
            }
            env.candidates.push(DropWithCandidate { base_ty, form, converted: true, ..provider });
        }
        env.candidates.sort_unstable_by_key(|c| (core::cmp::Reverse(c.depth), c.converted, c.local));
        lin.resolve_drop_with_tracking(tys, p_ty, &env.candidates, &mut |local, by_value| {
            let binding = env.candidates.iter().find(|c| c.local == local && !c.converted)
                .ok_or(LinearKind::DropWithMissing)?;
            let lp = flow.local_place(Local(local));
            if !binding.initialized || uses.pending.contains(&lp) {
                return Err(LinearKind::DropWithUninitialized);
            }
            if by_value {
                if binding.form != BindingForm::Owned {
                    return Err(LinearKind::DropWithMissing);
                }
                if !matches!(lower.is_copy_pty_ans(binding.base_ty, lower.body.root), Ok(crate::lower::CopyAns::Copy)) {
                    if binding.borrow != BorrowState::Unborrowed {
                        return Err(LinearKind::DropWithBlockedByBorrow);
                    }
                    uses.pending.push(lp);
                }
            }
            Ok(())
        })
    }

    /// A drop point: what `p` still holds is reported (when `out` is given) and cleared.
    /// If any live row in `p`'s subtree came from a partial `{ .. }` match-arm pattern
    /// (`Row::origin`), reports that exact pattern span instead of the enclosing scope's `{`.
    fn ends(&mut self, st: &mut State<A>, p: Place, s: Stmt, out: Option<&mut Vec<LinearFinding, A>>) {
        if self.untracked(p) {
            if self.deref[p.index()] {
                self.check_referent(st, p, s, out);
            }
            return;
        }
        let bits = self.ending_content(st, p);
        if let Some(kind) = self.drop_finding(st, p, s, bits, LinearKind::Dropped) {
            if let Some(out) = out {
                let span = self.subtree(p).filter(|&q| st[q].bits != 0)
                    .find_map(|q| st[q].origin).unwrap_or(self.flow.stmt(s).span);
                Self::found(out, span, kind, bits);
            }
        }
        self.zero(st, p);
    }

    fn check_referent(&mut self, st: &mut State<A>, p: Place, s: Stmt, out: Option<&mut Vec<LinearFinding, A>>) {
        if st[p.index()].open == 0 {
            return;
        }
        let bits = self.type_holds(p);
        if let Some(kind) = self.drop_finding(st, p, s, bits, LinearKind::BehindRef) {
            if let Some(out) = out {
                Self::found(out, self.flow.stmt(s).span, kind, bits);
            }
        }
    }

    /// One statement on `st`; findings go to `out` when it is given (the last pass).
    fn step(&mut self, s: Stmt, st: &mut State<A>, mut out: Option<&mut Vec<LinearFinding, A>>) {
        self.at_stmt(s);
        let row = self.flow.stmt(s);
        // Replay from the fixed point sees every use reachable from a
        // move, including uses on a back edge. A shallow whole-local write
        // (including StorageDead) does not read the old value.
        if let Some(out) = out.as_deref_mut().filter(|_| self.drop_with_env.is_some()) {
            blaze_flow::loans::for_each_access(self.flow, s, |access| {
                let place = self.flow.places[access.place.index()];
                if access.write && !access.deep && place.parent.is_none() {
                    return;
                }
                let root = self.flow.local_place(place.local);
                if let Some(at) = st[root.index()].consumed_at {
                    Self::found(out, self.flow.stmt(at).span, LinearKind::DropWithUninitialized, L);
                }
            });
        }
        match row.kind {
            StmtKind::Assign { dest, value } => {
                match value {
                    Value::Use(Operand::Move(src) | Operand::Copy(src)) => {
                        let mut snap = Vec::new_in(self.alloc);
                        self.snapshot(st, src, &mut snap);
                        if matches!(value, Value::Use(Operand::Move(_))) {
                            self.moved(st, src);
                        }
                        if let Ok(i) = self.destructures.binary_search_by_key(&s, |&(stmt, _)| stmt) {
                            st[self.destructures[i].1.index()].bits &= !L;
                        }
                        self.write_dest(st, dest, s, out.as_deref_mut());
                        if !self.untracked(dest) {
                            self.zero(st, dest);
                            self.write_from(st, dest, src, &snap);
                        }
                    }
                    Value::Use(Operand::Const) => {
                        self.write_dest(st, dest, s, out.as_deref_mut());
                        if !self.untracked(dest) {
                            self.zero(st, dest);
                            st[dest.index()].bits = self.own[dest.index()];
                        }
                    }
                    Value::Borrow { .. } => {
                        self.write_dest(st, dest, s, out.as_deref_mut());
                        if !self.untracked(dest) {
                            self.zero(st, dest);
                        }
                    }
                    Value::Aggregate(ops) => self.aggregate(st, dest, s, ops, out.as_deref_mut()),
                }
            }
            StmtKind::Call { args, dest } => {
                let kind = self.callee_at(s);
                if let Some(out) = out.as_deref_mut() {
                    let bits = self.generic_sink_at(st, s, args);
                    if bits != 0 {
                        Self::found(out, row.span, LinearKind::GenericSink, bits);
                    }
                }
                for &o in self.flow.ops(args).iter() {
                    let Operand::Move(p) = o else { continue };
                    if kind == Some(Callee::Forgets) {
                        let c = self.content(st, p);
                        if let Some(out) = out.as_deref_mut().filter(|_| c != 0) {
                            Self::found(out, row.span, LinearKind::Forgotten, c);
                        }
                    }
                    self.moved(st, p);
                }
                // The callee can construct a fresh marked value even if none
                // of its arguments carried one by value.
                if kind != Some(Callee::Forgets) {
                    for &o in self.flow.ops(args).iter() {
                        let (Operand::Move(a) | Operand::Copy(a)) = o else { continue };
                        // Aggregate projections share their root's loan set. A
                        // scalar field cannot carry its sibling's reference.
                        if let Some(ty) = self.ty[a.index()] {
                            if matches!(self.types.tys.node(ty), Ok(PNode::Bool | PNode::Char | PNode::Int(_)
                                | PNode::Uint(_) | PNode::Float(_) | PNode::Str | PNode::Never))
                            {
                                continue;
                            }
                        }
                        let ar = self.flow.places[a.index()];
                        for &(_, q) in self.mutable_loans_into(ar.local) {
                            self.fill(st, q);
                        }
                    }
                }
                // The callee may write through any reference it reaches ([`OPEN`]).
                self.reopen_reached(st, s);
                self.write_dest(st, dest, s, out.as_deref_mut());
                if !self.untracked(dest) {
                    self.zero(st, dest);
                    self.fill(st, dest);
                }
            }
            StmtKind::StorageLive(l) => {
                let p = self.flow.local_place(l);
                self.zero(st, p);
                st[p.index()].consumed_at = None;
            }
            StmtKind::StorageDead(l) => {
                if l != Local(0) {
                    let p = self.flow.local_place(l);
                    self.ends(st, p, s, out);
                }
            }
            // A drop runs code that may write through a reference it reaches ([`OPEN`]). Behind
            // a reference, the dropped place then holds nothing until it is written (it may not
            // be read): the `Drop` an assignment `self.x = v` runs first (lib.rs `AssignDone`,
            // "Assignment also runs the destructor of its left-hand operand") ends what a proof
            // left there, nothing, and the write after it overwrites nothing.
            StmtKind::Drop(p) => {
                self.ends(st, p, s, out);
                self.reopen_reached(st, s);
                if self.deref[p.index()] || self.guarded_field(p.index()) {
                    self.shut_dropped(st, p);
                }
            }
            // Rule 5: the future may be dropped here, where no code of the body runs, so a
            // linear value live across it is a finding (a must-handle error is not: the cancel
            // edge is not the body's drop, [`Pass::run`]).
            StmtKind::Suspend { .. } => {
                for l in 1..self.flow.locals {
                    let p = self.flow.local_place(Local(l));
                    if self.untracked(p) {
                        continue;
                    }
                    let c = self.content(st, p) & L;
                    if c != 0 {
                        if let Some(out) = out.as_deref_mut() {
                            Self::found(out, row.span, LinearKind::InCoroutine, c);
                        }
                    }
                }
                // Other code runs while the body is parked ([`OPEN`]).
                self.reopen_all(st);
            }
            StmtKind::Return => {
                for l in 1..self.flow.locals {
                    let p = self.flow.local_place(Local(l));
                    self.ends(st, p, s, out.as_deref_mut());
                }
            }
            StmtKind::Activate(_) | StmtKind::Mention(_) | StmtKind::Goto(_) | StmtKind::Switch { .. }
            | StmtKind::Unreachable => {}
        }
    }

    /// A write to `dest`: an overwrite of what it holds is reported; through a reference, the
    /// old value behind it is dropped untracked.
    fn write_dest(&mut self, st: &mut State<A>, dest: Place, s: Stmt, out: Option<&mut Vec<LinearFinding, A>>) {
        if self.flow.places[dest.index()].local == Local(0) {
            return;
        }
        if self.deref[dest.index()] {
            self.check_referent(st, dest, s, out);
            // Another reference may reach what was written: no proof behind one survives it.
            self.reopen_all(st);
            return;
        }
        // Reassembling a destructured value makes its own mark live again.
        let mut cur = self.flow.places[dest.index()].parent;
        while let Some(a) = cur {
            if self.own[a.index()] & L != 0 {
                st[a.index()].bits |= L;
            }
            cur = self.flow.places[a.index()].parent;
        }
        let bits = self.ending_content(st, dest);
        if let Some(kind) = self.drop_finding(st, dest, s, bits, LinearKind::Overwritten) {
            if let Some(out) = out {
                Self::found(out, self.flow.stmt(s).span, kind, bits);
            }
        }
        if self.flow.places[dest.index()].parent.is_none() {
            st[dest.index()].consumed_at = None;
        }
        self.reopen_under(st, dest);
    }

    fn aggregate(&mut self, st: &mut State<A>, dest: Place, s: Stmt, ops: blaze_flow::flow::Ops, mut out: Option<&mut Vec<LinearFinding, A>>) {
        let flow = self.flow;
        let operands = flow.ops(ops);
        // Fn and FnMut cannot consume a by-value capture through their receiver.
        // Check before moving it, while its own pin and the lexical context are live.
        if let Some(findings) = out.as_deref_mut() {
            if let Some(Ok(PNode::Closure { ordinal, .. })) = self.ty[dest.index()].map(|t| self.types.tys.node(t)) {
                if self.lower.ck.closures.column::<1>().get(crate::index32(ordinal)) != Some(&ClosureKind::FnOnce) {
                    for &op in operands {
                        let Operand::Move(src) = op else { continue };
                        let bits = self.content(st, src);
                        if self.drop_finding(st, src, s, bits, LinearKind::HeldByFnClosure).is_some() {
                            Self::found(findings, flow.stmt(s).span, LinearKind::HeldByFnClosure, bits);
                        }
                    }
                }
            }
        }
        // One flat snapshot, with an end offset per operand. Moves affect later reads.
        let mut saved = Vec::new_in(self.alloc);
        let mut ends = Vec::with_capacity_in(operands.len(), self.alloc);
        for &o in operands {
            if let Operand::Move(p) | Operand::Copy(p) = o {
                self.snapshot(st, p, &mut saved);
                if let Operand::Move(_) = o {
                    self.moved(st, p);
                }
            }
            ends.push(saved.len());
        }
        self.write_dest(st, dest, s, out);
        if self.untracked(dest) {
            return;
        }
        self.zero(st, dest);
        st[dest.index()].bits = self.own[dest.index()];
        let i = self.aggs.partition_point(|&(a, _, _)| a < s);
        let shape = self.aggs.get(i).is_some_and(|row| row.0 == s).then_some(i);
        let tys = self.types.tys;
        let node = self.ty.get(dest.index()).copied().flatten().map(|t| tys.node(t));
        let (adt, args, tuple) = if let Some(Ok(PNode::Adt(k, a))) = node {
            (Some(k), tys.list(a).unwrap_or(&[]), None)
        } else if let Some(Ok(PNode::Tuple(l) | PNode::Record(_, l))) = node {
            (None, &[][..], tys.list(l).ok())
        } else {
            (None, &[][..], None)
        };
        if adt.and_then(|k| self.types.adt(k)).is_some_and(|a| a.holder) {
            let h = self.types.apply(Holds::ALL_ARGS, args);
            st[dest.index()].bits |= h << REST_SHIFT;
        }
        let mut start = 0;
        for (j, (&operand, &end)) in operands.iter().zip(ends.iter()).enumerate() {
            let snap = &saved[start..end];
            start = end;
            let contents = || snap.iter().fold(0, |b, &(_, x, _)| b | (x & OWN) | (x >> REST_SHIFT));
            let target = shape.and_then(|i| {
                let (_, v, fields) = self.aggs.get(i)?;
                let f = *fields.get(j)?;
                Some((*v, f))
            });
            let Some((v, f)) = target else {
                // No field to put it in (an array, a closure, an unknown literal): the
                // aggregate holds it in a part no row follows.
                // A constant operand there is taken as holding what the aggregate's type holds
                // (`[Txn, Txn]`: stricter than its own mark).
                let c = if operand == Operand::Const { self.type_holds(dest) } else { contents() };
                st[dest.index()].bits |= c << REST_SHIFT;
                continue;
            };
            let (d, whole) = match v {
                Some(v) => self.descend(dest, &[Proj::Downcast(v), Proj::Field(f)]),
                None => self.descend(dest, &[Proj::Field(f)]),
            };
            if let Operand::Move(src) | Operand::Copy(src) = operand {
                if whole {
                    self.write_from(st, d, src, snap);
                } else {
                    let c = contents();
                    st[d.index()].bits |= c << REST_SHIFT;
                }
            } else {
                // A constant operand: what its field's type holds (`Err(E::NotFound)`, a unit
                // struct `(Txn, 1)`).
                let c = match (adt, tuple.and_then(|l| l.get(crate::index32(f)))) {
                    (Some(k), _) => self.types.field_bits(k, args, v.unwrap_or(0), f),
                    (None, Some(&t)) => self.types.holds(t),
                    (None, None) => self.type_holds(dest),
                };
                if whole {
                    if c != 0 {
                        st[d.index()].bits = self.own[d.index()] | (self.rest[d.index()] << REST_SHIFT);
                    }
                } else {
                    st[d.index()].bits |= c << REST_SHIFT;
                }
            }
        }
        if self.is_struct(dest) {
            st[dest.index()].bits &= !(M << REST_SHIFT);
        }
        self.masked(st, dest);
    }

    /// What edge `k` of switch `s` proves, applied to `st`. A suspension's cancel edge
    /// ([`CANCEL`]) is followed holding nothing: the future is dropped by its owner there, as an
    /// unwind is (rule 3: neither is walked; a linear value live there was the `Suspend`'s
    /// finding).
    fn edge(&mut self, s: Stmt, k: u32, st: &mut State<A>) {
        if k == CANCEL {
            st.clear();
            self.reopen_all(st);
            return;
        }
        self.at_stmt(s);
        let lo = self.edges.partition_point(|&(x, y, _)| (x, y) < (s, k));
        let hi = self.edges.partition_point(|&(x, y, _)| (x, y) <= (s, k));
        for i in lo..hi {
            let (_, _, fact) = self.edges[i];
            self.apply_fact(st, fact);
        }
    }

    fn apply_fact(&mut self, st: &mut State<A>, fact: EdgeFact) {
        match fact {
            EdgeFact::Is { at, pat, unguarded } => self.narrow(st, at, pat, unguarded, 0),
            EdgeFact::Pending { at } => {
                if !self.untracked(at) {
                    self.zero(st, at);
                }
            }
            EdgeFact::Variant { at, v } => {
                if self.deref[at.index()] {
                    let Some((k, args)) = self.adt_of(at) else { return };
                    if self.variant_empty(k, args, v) {
                        self.shut(st, at);
                    }
                    return;
                }
                if self.untracked(at) {
                    return;
                }
                let Some((k, _)) = self.adt_of(at) else { return };
                self.narrow_fields(st, at, FieldTypes::Variant(k, v), &[], None, false, 0);
            }
            EdgeFact::Not { at, v } => {
                // Behind a reference: a two-variant enum that is not `v` is the other one.
                if self.deref[at.index()] {
                    let Some((k, args)) = self.adt_of(at) else { return };
                    if self.types.adt(k).is_some_and(|a| a.variants == 2)
                        && self.variant_empty(k, args, 1 - v.min(1))
                    {
                        self.shut(st, at);
                    }
                    return;
                }
                if self.untracked(at) {
                    return;
                }
                if let Some(d) = self.child(at, Proj::Downcast(v)) {
                    self.zero(st, d);
                }
                let Some((k, _)) = self.adt_of(at) else { return };
                if self.types.adt(k).is_some_and(|a| a.variants == 2) {
                    self.narrow_fields(st, at, FieldTypes::Variant(k, 1 - v.min(1)), &[], None, false, 0);
                }
            }
        }
    }

    /// What matching `pat` proves of row `at`, applied to `st`. Every step only clears bits
    /// (a mask fixed by the pattern), so the facts of one edge apply in any order.
    /// - an or-pattern: what one of its alternatives proves (each applied to the rows as they
    ///   were, the results joined);
    /// - a tuple pattern: each element row narrowed by its subpattern; the elements no row
    ///   covers hold what their subpatterns let through ([`Pass::residual`]);
    /// - a constructor pattern: [`Pass::narrow_fields`];
    /// - anything else (a binding, `_`, a literal, a range, a slice, a reference): nothing.
    ///
    /// Through a reference: a row behind one that the pattern proves holds nothing is shut
    /// ([`OPEN`]); a row that refers to a place for its whole life ([`Pass::refs`]: `&due`,
    /// alone or as a tuple's field) passes the pattern on to that place (default binding modes
    /// match `None` against `&Option<_>` as against the option), never as a consuming test
    /// (`unguarded` false: a test through a shared reference ends no error).
    fn narrow(&mut self, st: &mut State<A>, at: Place, pat: PatId, unguarded: bool, depth: u32) {
        if depth > MOST_PATH {
            return;
        }
        if self.deref[at.index()] {
            if self.proves_empty(at, pat, depth) {
                self.shut(st, at);
            }
            let row = self.flow.places[at.index()];
            if row.proj == Some(Proj::Deref) {
                if let Some(q) = row.parent.and_then(|up| self.referent(up)) {
                    self.narrow(st, q, pat, false, depth + 1);
                }
            }
            return;
        }
        if self.untracked(at) {
            return;
        }
        if let Some(q) = self.referent(at) {
            self.narrow(st, q, pat, false, depth + 1);
            return;
        }
        let body = self.lower.body;
        let p = strip(self.lower.body, pat);
        let pat_span = body.pat_ranges.get(p.ix()).map(|r| blaze_flow::flow::Span { lo: r.start, hi: r.end });
        match narrowing(body, p) {
            // The whole state is saved and joined, not only `at`'s rows: an alternative may
            // narrow the place a reference field refers to ([`Pass::refs`]), and the
            // alternatives' facts of it must be joined, never stacked.
            Narrow::Or(alts) => {
                if alts.range().is_empty() {
                    return;
                }
                // Narrowing can only clear existing bits or give a live
                // row a pattern origin. No alternative creates a new row.
                let mut saved = Vec::new_in(self.alloc);
                saved.extend(st.occupied().map(|(p, row)| (p, row, Row::default())));
                for &a in body.pat_lists.get(alts.range()).unwrap_or(&[]) {
                    st.restore(saved.iter().map(|&(p, row, _)| (p, row)));
                    self.narrow(st, at, a, unguarded, depth + 1);
                    for (place, _, joined) in saved.iter_mut() {
                        joined.join(st[place.index()]);
                    }
                }
                st.restore(saved.iter().map(|&(p, _, joined)| (p, joined)));
            }
            Narrow::Tuple(written, rest) => {
                let Some(t) = self.ty.get(at.index()).copied().flatten() else { return };
                let tys = self.types.tys;
                let Ok(PNode::Tuple(l)) = tys.node(t) else { return };
                let elems = tys.list(l).unwrap_or(&[]);
                let Some(list) = self.tuple_fields(written, rest, elems.len()) else { return };
                self.narrow_fields(st, at, FieldTypes::Tuple(elems), &list, pat_span, unguarded, depth);
            }
            Narrow::Ctor => {
                let Some((adt, v, list)) = self.ctor_fields(p) else { return };
                if self.adt_of(at).is_none_or(|(k, _)| k != adt) {
                    return;
                }
                self.narrow_fields(st, at, FieldTypes::Variant(adt, v), &list, pat_span, unguarded, depth);
            }
            Narrow::None => {}
        }
    }

    /// A variant test clears other variants and consumes a must-handle mark when
    /// unguarded. Tuples and constructors then narrow each field, keeping uncovered
    /// obligations on the selected downcast or the parent.
    #[expect(clippy::too_many_arguments, reason = "state, row, field types, subpatterns, pattern span, guard and depth")]
    fn narrow_fields(
        &mut self,
        st: &mut State<A>,
        at: Place,
        fields: FieldTypes<'_>,
        subs: &[(u32, PatId)],
        pat_span: Option<blaze_flow::flow::Span>,
        unguarded: bool,
        depth: u32,
    ) {
        let (base, n, args, holder) = match fields {
            FieldTypes::Tuple(elems) => {
                let n = match table_index(self.lower.body, elems.len()) {
                    Ok(n) => n,
                    Err(cause) => {
                        self.types.unread.get_or_insert(cause);
                        return;
                    }
                };
                (Some(at), n, &[][..], false)
            }
            FieldTypes::Variant(k, v) => {
                let Some(a) = self.types.adt(k) else { return };
                let Some((_, args)) = self.adt_of(at) else { return };
                if a.boxed {
                    return;
                }
                let base = if a.is_enum {
                    for w in 0..a.variants {
                        if w == v {
                            continue;
                        }
                        if let Some(d) = self.child(at, Proj::Downcast(w)) {
                            self.zero(st, d);
                        }
                    }
                    if unguarded && a.mark == Mark::MustHandle {
                        st[at.index()].bits &= !M;
                    }
                    // Destructuring an owned temporary into all its fields ends
                    // the enum shell even when every binding copies (e.g. a
                    // search result carrying only a step count). Field rows
                    // still require their own moves. A test or borrow cannot
                    // consume a reusable local, nor can a wildcard or guard.
                    let local = self.flow.places[at.index()].local;
                    if unguarded && a.mark == Mark::Linear && !a.holder && !subs.is_empty()
                        && matches!(self.lower.identity.get(local.index()), Some(Identity::Temp(..)))
                        && subs.len() == crate::index32(self.types.field_count(k, v))
                        && subs.iter().all(|&(_, p)| matches!(self.lower.body.pats.get(p.ix()),
                            Some(Pat::Bind { ann, sub: None, .. }) if ann.by_ref.is_none()))
                    {
                        st[at.index()].bits &= !L;
                    }
                    self.child(at, Proj::Downcast(v))
                } else {
                    Some(at)
                };
                (base, self.types.field_count(k, v), args, a.holder)
            }
        };
        let tuple = matches!(fields, FieldTypes::Tuple(_));
        let record_origin = tuple || pat_span.is_some();
        let mut left = 0;
        let mut omitted_rest = false;
        for (f, sub) in matched_fields(subs, n) {
            if let Some(c) = base.and_then(|b| self.child(b, Proj::Field(f))) {
                if let Some(sp) = sub {
                    self.narrow(st, c, sp, unguarded, depth + 1);
                } else if st[c.index()].bits != 0 && record_origin {
                    st[c.index()].origin = pat_span;
                }
                continue;
            }
            if let (true, Some(sp)) = (tuple, sub) {
                if let Some(q) = self.field_referent(at, f) {
                    self.narrow(st, q, sp, false, depth + 1);
                }
            }
            let keep = sub.map_or(u8::MAX, |sp| self.residual(sp, unguarded, depth + 1));
            let bits = match fields {
                FieldTypes::Tuple(elems) => match elems.get(crate::index32(f)) {
                    Some(&elem) => self.types.holds(elem),
                    None => self.types.malformed_type(),
                },
                FieldTypes::Variant(k, v) => self.types.field_bits(k, args, v, f),
            };
            left |= keep & bits;
            omitted_rest |= sub.is_none() && bits != 0;
        }
        if holder {
            left |= self.types.apply(Holds::ALL_ARGS, args);
        }
        let b = base.unwrap_or(at);
        if b != at {
            st[at.index()].bits &= OWN;
        }
        st[b.index()].bits &= OWN | (left << REST_SHIFT);
        if omitted_rest && st[b.index()].bits >> REST_SHIFT != 0 && record_origin {
            st[b.index()].origin = pat_span;
        }
    }

    fn adt_of(&self, p: Place) -> Option<(ItemKey, &'t [PTy])> {
        let t = self.ty.get(p.index()).copied().flatten()?;
        let Ok(PNode::Adt(k, a)) = self.types.tys.node(t) else { return None };
        Some((k, self.types.tys.list(a).unwrap_or(&[])))
    }

    /// The block's successors, each with the switch edge it is (`Some((stmt, index))`); a
    /// suspension's cancel edge is `Some((stmt, u32::MAX))` ([`Pass::edge`]).
    fn succs(&self, b: Block, mut f: impl FnMut(Block, Option<(Stmt, u32)>)) -> Result<(), NotChecked> {
        let range = self.flow.blocks[b.index()];
        if range.end <= range.start {
            return Ok(());
        }
        let last = Stmt(range.end - 1);
        match self.flow.stmt(last).kind {
            StmtKind::Goto(t) => f(t, None),
            StmtKind::Switch { targets, .. } => {
                let edges = crate::index32(targets.start)..crate::index32(targets.end);
                let succ = self.flow.succ.get(edges).ok_or(INDEX_BOUND)?;
                for (i, &t) in (0..(targets.end - targets.start)).zip(succ) {
                    f(t, Some((last, i)));
                }
            }
            StmtKind::Suspend { resume, cancel } => {
                f(resume, None);
                f(cancel, Some((last, CANCEL)));
            }
            StmtKind::Return | StmtKind::Unreachable => {}
            StmtKind::Assign { .. } | StmtKind::Call { .. } | StmtKind::StorageLive(_) | StmtKind::StorageDead(_)
            | StmtKind::Activate(_) | StmtKind::Mention(_) | StmtKind::Drop(_) => {
                if let Some(&t) = self.flow.stmt_block.get(crate::index32(range.end)) {
                    f(t, None);
                }
            }
        }
        Ok(())
    }

    /// The rows of the flow named `of` (`None`: the owner's, `Some(e)`: closure `e`'s): each
    /// row's local, parent and projection, and the bits its type gives it (own / rest).
    fn show_layout(&self, w: &mut (dyn Write + '_), of: Option<ExprId>) -> core::fmt::Result {
        let (locals, args, rows) = (self.flow.locals, self.flow.args, self.flow.places.len());
        match of {
            None => writeln!(w, "linear flow of the owner: {locals} locals, {args} args, {rows} rows")?,
            Some(e) => writeln!(w, "linear flow of closure e{}: {locals} locals, {args} args, {rows} rows", e.ix())?,
        }
        for q in 0..rows {
            let row = self.flow.places[q];
            write!(w, "  p{q}: l{}", row.local.index())?;
            if let (Some(up), Some(proj)) = (row.parent, row.proj) {
                write!(w, " = p{}.{proj:?}", up.index())?;
            }
            let behind = if self.deref[q] { " (behind a reference: untracked)" } else { "" };
            let mask = self.mmask[q];
            writeln!(w, " type own {} rest {} may {}/{}{behind}", kinds(self.own[q]), kinds(self.rest[q]), kinds(mask), kinds(mask >> REST_SHIFT))?;
        }
        Ok(())
    }

    /// After statement `s` of the last pass: each row with a bit set in `st`, as
    /// `p<row>=<own>/<rest>` (`L` linear, `M` must-handle, `-` none), and each row behind a
    /// reference proved empty as `p<row>=shut` ([`OPEN`]).
    fn show_rows(&self, w: &mut (dyn Write + '_), s: u32, st: &State<A>) -> core::fmt::Result {
        let row = self.flow.stmt(Stmt(s));
        write!(w, "  s{s} {} {}..{}:", stmt_word(&row.kind), row.span.lo, row.span.hi)?;
        let m = self.flow.places.len();
        for q in 0..m {
            let b = st[q].bits;
            if b != 0 {
                write!(w, " p{q}={}/{}", kinds(b), kinds(b >> REST_SHIFT))?;
            }
            if self.deref[q] && st[q].open == 0 && self.open_rows.binary_search(&q).is_ok() {
                write!(w, " p{q}=shut")?;
            }
        }
        writeln!(w)
    }

    fn run(&mut self, args_live: bool, consumes_params: u64, out: &mut Vec<LinearFinding, A>, mut show: Option<&mut (dyn Write + '_)>, of: Option<ExprId>) -> Result<(), NotChecked> {
        let (nb, m) = (self.flow.blocks.len(), self.flow.places.len());
        // The dump is a test's and a debugging lane's view (`show`); a failed write to it loses
        // only the view, never a finding, so its `fmt::Result` is not the check's.
        if let Some(w) = show.as_deref_mut() {
            let _ = self.show_layout(w, of);
        }
        if nb == 0 || self.flow.stmts.is_empty() {
            return Ok(());
        }
        // Two reusable transfer buffers use place indices directly. Only the
        // nonempty rows survive at a block entry, including across back edges.
        let mut budget = MOST_STATE_BYTES;
        let mut slots = Vec::new_in(self.alloc);
        slots.resize(m, None);
        let mut entry = Vec::with_capacity_in(nb, self.alloc);
        for _ in 0..nb {
            entry.push(Vec::new_in(self.alloc));
        }
        let mut cur = State::new_in(m, self.alloc);
        let mut reached: Vec<bool, A> = Vec::new_in(self.alloc);
        reached.resize(nb, false);
        let start = self.flow.stmt_block[self.flow.entry().index()];
        if args_live {
            for l in 1..=self.flow.args {
                let param_idx = l - 1;
                if param_idx < 64 && (consumes_params & (1u64 << param_idx)) != 0 {
                    continue;
                }
                for q in self.subtree(self.flow.local_place(Local(l))) {
                    cur[q].bits = self.own[q] | (self.rest[q] << REST_SHIFT);
                }
            }
        }
        self.reopen_all(&mut cur);
        cur.join_into(&mut entry[start.index()], &mut slots, &mut budget)?;
        reached[start.index()] = true;
        let dirty_wlen = nb.div_ceil(64);
        let mut dirty_words: Vec<u64, A> = Vec::with_capacity_in(dirty_wlen, self.alloc);
        dirty_words.resize(dirty_wlen, 0u64);
        dirty_words[start.index() / 64] |= 1u64 << (start.index() % 64);
        let mut edge = State::new_in(m, self.alloc);
        let mut targets: Vec<(Block, Option<(Stmt, u32)>), A> = Vec::new_in(self.alloc);
        // Each row's bits only grow: four row bits, OPEN, origin and context move.
        let blocks = Cast::<usize, u64>::widen(nb);
        let limit = blocks.saturating_mul(Cast::<usize, u64>::widen(m)).saturating_mul(7)
            .saturating_add(blocks).saturating_add(1);
        let mut pops = 0u64;
        // Word-parallel 64-block bitset pop preserving exact lowest-block-index order.
        let mut min_dirty_word = start.index() / 64;
        while let Some(b) = {
            let mut found = None;
            for (wi, word) in dirty_words.iter_mut().enumerate().skip(min_dirty_word) {
                let w = *word;
                if w != 0 {
                    let tz = crate::index32(w.trailing_zeros());
                    *word = w & (w - 1);
                    min_dirty_word = wi;
                    found = Some(wi * 64 + tz);
                    break;
                }
            }
            found
        } {
            pops += 1;
            if pops > limit {
                return Err(NotChecked::Bound { what: "the linearity check's dataflow passes", limit });
            }
            cur.restore(entry[b].iter().copied());
            let range = self.flow.blocks[b];
            for s in range.start..range.end {
                self.step(Stmt(s), &mut cur, None);
            }
            targets.clear();
            self.succs(Block(table_index(self.lower.body, b)?), |t, e| targets.push((t, e)))?;
            for &(t, e) in targets.iter() {
                let state = if let Some((s, k)) = e {
                    edge.restore(cur.occupied());
                    self.edge(s, k, &mut edge);
                    &edge
                } else {
                    &cur
                };
                let ti = t.index();
                let changed = state.join_into(&mut entry[ti], &mut slots, &mut budget)?;
                let schedule = changed || !reached[ti];
                reached[ti] = true;
                if schedule {
                    let tw = ti / 64;
                    dirty_words[tw] |= 1u64 << (ti % 64);
                    if tw < min_dirty_word {
                        min_dirty_word = tw;
                    }
                }
            }
        }
        // The last pass: each reached block from its fixed entry, findings on.
        for b in 0..nb {
            if !reached[b] {
                continue;
            }
            cur.restore(entry[b].iter().copied());
            if let Some(w) = show.as_deref_mut() {
                let _ = writeln!(w, " b{b}:");
            }
            let range = self.flow.blocks[b];
            for s in range.start..range.end {
                self.step(Stmt(s), &mut cur, Some(&mut *out));
                if let Some(w) = show.as_deref_mut() {
                    let _ = self.show_rows(w, s, &cur);
                }
            }
        }
        Ok(())
    }
}

/// A pattern that matches every value of its type (a binding, `_`, a tuple of such).
fn irrefutable(body: &BodyView<'_>, p: PatId) -> bool {
    let mut stack = [p; PATH_LEN];
    let mut n = 1;
    while n > 0 {
        n -= 1;
        let Some(&pat) = stack.get(n) else { return false };
        match body.pats.get(pat.ix()) {
            Some(Pat::Wild | Pat::Bind { sub: None, .. }) => {}
            Some(Pat::Bind { sub: Some(s), .. }) => {
                let Some(slot) = stack.get_mut(n) else { return false };
                *slot = *s;
                n += 1;
            }
            Some(Pat::Tuple { elems, .. }) => {
                for &e in body.pat_lists.get(elems.range()).unwrap_or(&[]) {
                    let Some(slot) = stack.get_mut(n) else { return false };
                    *slot = e;
                    n += 1;
                }
            }
            Some(Pat::Missing | Pat::Ref { .. } | Pat::Lit(_) | Pat::NegLit(_) | Pat::Path(_)
                | Pat::TupleStruct { .. } | Pat::Struct { .. } | Pat::Record { .. } | Pat::Or { .. }
                | Pat::Slice { .. } | Pat::Range { .. } | Pat::Regex { .. }) | None => return false,
        }
    }
    true
}
